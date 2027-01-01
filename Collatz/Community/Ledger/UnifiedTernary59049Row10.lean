import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,10): 571 new classes

Formalizes the 571 new exact face-price Bottom-helper paths of
n-068b9d1b3c on row (2,10) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 571 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 1699 mod-19683 classes,
whose 5097 lifts are excluded; parents t=1406, 1856, 8300,
9839, 11510, 13489, 17469, 18884 mod 19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row10
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,10), `t = 175 + 59049z`: buyer `103608082 + 34828517376z`. -/
def route10r175 : Chain :=
  ⟨⟨103608082, 34828517376⟩, 16,
    [⟨⟨64682011, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨57495115, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3032011, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨89938, 30233088⟩, false, 9, 9⟩,
     ⟨⟨57495124, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103608082 34828517376 :=
  path (face J) hinv route10r175 (by decide +kernel)

/-- Row (2,10), `t = 186 + 59049z`: buyer `110096146 + 34828517376z`. -/
def route10r186 : Chain :=
  ⟨⟨110096146, 34828517376⟩, 16,
    [⟨⟨65242162, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨30547531, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16310548, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨61095538, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110096146 34828517376 :=
  path (face J) hinv route10r186 (by decide +kernel)

/-- Row (2,10), `t = 272 + 59049z`: buyer `160821010 + 34828517376z`. -/
def route10r272 : Chain :=
  ⟨⟨160821010, 34828517376⟩, 16,
    [⟨⟨89244235, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12549970, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4467250, 967458816⟩, true, 14, 14⟩,
     ⟨⟨63534322, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨100399915, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2120203, 459165024⟩, false, 5, 5⟩,
     ⟨⟨28237483, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨35738002, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160821010 34828517376 :=
  path (face J) hinv route10r272 (by decide +kernel)

/-- Row (2,10), `t = 277 + 59049z`: buyer `163770130 + 34828517376z`. -/
def route10r277 : Chain :=
  ⟨⟨163770130, 34828517376⟩, 16,
    [⟨⟨86265748, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨90880786, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163770130 34828517376 :=
  path (face J) hinv route10r277 (by decide +kernel)

/-- Row (2,10), `t = 353 + 59049z`: buyer `208596754 + 34828517376z`. -/
def route10r353 : Chain :=
  ⟨⟨208596754, 34828517376⟩, 16,
    [⟨⟨176003506, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨115756372, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨86816980, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨15451570, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨46354834, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208596754 34828517376 :=
  path (face J) hinv route10r353 (by decide +kernel)

/-- Row (2,10), `t = 484 + 59049z`: buyer `285863698 + 34828517376z`. -/
def route10r484 : Chain :=
  ⟨⟨285863698, 34828517376⟩, 16,
    [⟨⟨135673588, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨79317019, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨112933810, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨75289204, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285863698 34828517376 :=
  path (face J) hinv route10r484 (by decide +kernel)

/-- Row (2,10), `t = 610 + 59049z`: buyer `360181522 + 34828517376z`. -/
def route10r610 : Chain :=
  ⟨⟨360181522, 34828517376⟩, 16,
    [⟨⟨224859547, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨126483220, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨199875250, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨28107442, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨284587867, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360181522 34828517376 :=
  path (face J) hinv route10r610 (by decide +kernel)

/-- Row (2,10), `t = 630 + 59049z`: buyer `371978002 + 34828517376z`. -/
def route10r630 : Chain :=
  ⟨⟨371978002, 34828517376⟩, 16,
    [⟨⟨65313010, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨77408011, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨43541938, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨116112043, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨206421364, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371978002 34828517376 :=
  path (face J) hinv route10r630 (by decide +kernel)

/-- Row (2,10), `t = 992 + 59049z`: buyer `585494290 + 34828517376z`. -/
def route10r992 : Chain :=
  ⟨⟨585494290, 34828517376⟩, 16,
    [⟨⟨324907732, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨81226900, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨130109842, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 585494290 34828517376 :=
  path (face J) hinv route10r992 (by decide +kernel)

/-- Row (2,10), `t = 1109 + 59049z`: buyer `654503698 + 34828517376z`. -/
def route10r1109 : Chain :=
  ⟨⟨654503698, 34828517376⟩, 16,
    [⟨⟨552237490, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨181601524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4040146, 214990848⟩, false, 15, 15⟩,
     ⟨⟨459678763, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨145445266, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 654503698 34828517376 :=
  path (face J) hinv route10r1109 (by decide +kernel)

/-- Row (2,10), `t = 1143 + 59049z`: buyer `674557714 + 34828517376z`. -/
def route10r1143 : Chain :=
  ⟨⟨674557714, 34828517376⟩, 16,
    [⟨⟨421123060, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨187165810, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨473763250, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨157921147, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r1143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 674557714 34828517376 :=
  path (face J) hinv route10r1143 (by decide +kernel)

/-- Row (2,10), `t = 1406 + 59049z`: buyer `829681426 + 34828517376z`. -/
def route10r1406 : Chain :=
  ⟨⟨829681426, 34828517376⟩, 16,
    [⟨⟨700043698, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨147665467, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨690621364, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨28775890, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨115103467, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨810235, 34012224⟩, true, 6, 6⟩,
     ⟨⟨184373650, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 829681426 34828517376 :=
  path (face J) hinv route10r1406 (by decide +kernel)

/-- Row (2,10), `t = 1487 + 59049z`: buyer `877457170 + 34828517376z`. -/
def route10r1487 : Chain :=
  ⟨⟨877457170, 34828517376⟩, 16,
    [⟨⟨243463195, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨194990482, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 877457170 34828517376 :=
  path (face J) hinv route10r1487 (by decide +kernel)

/-- Row (2,10), `t = 1636 + 59049z`: buyer `965340946 + 34828517376z`. -/
def route10r1636 : Chain :=
  ⟨⟨965340946, 34828517376⟩, 16,
    [⟨⟨535695643, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r1636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 965340946 34828517376 :=
  path (face J) hinv route10r1636 (by decide +kernel)

/-- Row (2,10), `t = 1638 + 59049z`: buyer `966520594 + 34828517376z`. -/
def route10r1638 : Chain :=
  ⟨⟨966520594, 34828517376⟩, 16,
    [⟨⟨815501746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨536350258, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r1638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 966520594 34828517376 :=
  path (face J) hinv route10r1638 (by decide +kernel)

/-- Row (2,10), `t = 1733 + 59049z`: buyer `1022553874 + 34828517376z`. -/
def route10r1733 : Chain :=
  ⟨⟨1022553874, 34828517376⟩, 16,
    [⟨⟨359086132, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨478781515, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨567444754, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r1733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1022553874 34828517376 :=
  path (face J) hinv route10r1733 (by decide +kernel)

/-- Row (2,10), `t = 1811 + 59049z`: buyer `1068560146 + 34828517376z`. -/
def route10r1811 : Chain :=
  ⟨⟨1068560146, 34828517376⟩, 16,
    [⟨⟨592974964, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨333548434, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2198683, 71663616⟩, false, 15, 15⟩,
     ⟨⟨237457810, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1068560146 34828517376 :=
  path (face J) hinv route10r1811 (by decide +kernel)

/-- Row (2,10), `t = 1818 + 59049z`: buyer `1072688914 + 34828517376z`. -/
def route10r1818 : Chain :=
  ⟨⟨1072688914, 34828517376⟩, 16,
    [⟨⟨595266139, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r1818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1072688914 34828517376 :=
  path (face J) hinv route10r1818 (by decide +kernel)

/-- Row (2,10), `t = 1856 + 59049z`: buyer `1095102226 + 34828517376z`. -/
def route10r1856 : Chain :=
  ⟨⟨1095102226, 34828517376⟩, 16,
    [⟨⟨519745780, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨455777947, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨151926004, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨18990514, 603979776⟩, true, 26, 26⟩,
     ⟨⟨6759883, 214990848⟩, true, 15, 15⟩,
     ⟨⟨243356050, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1095102226 34828517376 :=
  path (face J) hinv route10r1856 (by decide +kernel)

/-- Row (2,10), `t = 1991 + 59049z`: buyer `1174728466 + 34828517376z`. -/
def route10r1991 : Chain :=
  ⟨⟨1174728466, 34828517376⟩, 16,
    [⟨⟨991177138, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨651890836, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨77348395, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1100066059, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨261050770, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r1991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1174728466 34828517376 :=
  path (face J) hinv route10r1991 (by decide +kernel)

/-- Row (2,10), `t = 2091 + 59049z`: buyer `1233710866 + 34828517376z`. -/
def route10r2091 : Chain :=
  ⟨⟨1233710866, 34828517376⟩, 16,
    [⟨⟨1040943538, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨365543956, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨684621883, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r2091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1233710866 34828517376 :=
  path (face J) hinv route10r2091 (by decide +kernel)

/-- Row (2,10), `t = 2138 + 59049z`: buyer `1261432594 + 34828517376z`. -/
def route10r2138 : Chain :=
  ⟨⟨1261432594, 34828517376⟩, 16,
    [⟨⟨747515611, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨147657403, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1050008212, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨350002738, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨590629618, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r2138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1261432594 34828517376 :=
  path (face J) hinv route10r2138 (by decide +kernel)

/-- Row (2,10), `t = 2164 + 59049z`: buyer `1276768018 + 34828517376z`. -/
def route10r2164 : Chain :=
  ⟨⟨1276768018, 34828517376⟩, 16,
    [⟨⟨1077273010, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨177128884, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨33211666, 905969664⟩, false, 25, 25⟩,
     ⟨⟨149452498, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨797079988, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r2164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1276768018 34828517376 :=
  path (face J) hinv route10r2164 (by decide +kernel)

/-- Row (2,10), `t = 2387 + 59049z`: buyer `1408298770 + 34828517376z`. -/
def route10r2387 : Chain :=
  ⟨⟨1408298770, 34828517376⟩, 16,
    [⟨⟨390752884, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨586129330, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨146532331, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨312955282, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r2387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1408298770 34828517376 :=
  path (face J) hinv route10r2387 (by decide +kernel)

/-- Row (2,10), `t = 2459 + 59049z`: buyer `1450766098 + 34828517376z`. -/
def route10r2459 : Chain :=
  ⟨⟨1450766098, 34828517376⟩, 16,
    [⟨⟨805072114, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨322392466, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r2459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1450766098 34828517376 :=
  path (face J) hinv route10r2459 (by decide +kernel)

/-- Row (2,10), `t = 2461 + 59049z`: buyer `1451945746 + 34828517376z`. -/
def route10r2461 : Chain :=
  ⟨⟨1451945746, 34828517376⟩, 16,
    [⟨⟨1019747899, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1208589940, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨302147515, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨805726738, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r2461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1451945746 34828517376 :=
  path (face J) hinv route10r2461 (by decide +kernel)

/-- Row (2,10), `t = 2546 + 59049z`: buyer `1502080786 + 34828517376z`. -/
def route10r2546 : Chain :=
  ⟨⟨1502080786, 34828517376⟩, 16,
    [⟨⟨833548123, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r2546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1502080786 34828517376 :=
  path (face J) hinv route10r2546 (by decide +kernel)

/-- Row (2,10), `t = 2668 + 59049z`: buyer `1574039314 + 34828517376z`. -/
def route10r2668 : Chain :=
  ⟨⟨1574039314, 34828517376⟩, 16,
    [⟨⟨747053812, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨1473997483, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨436739995, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13648123, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1473997492, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r2668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1574039314 34828517376 :=
  path (face J) hinv route10r2668 (by decide +kernel)

/-- Row (2,10), `t = 2727 + 59049z`: buyer `1608838930 + 34828517376z`. -/
def route10r2727 : Chain :=
  ⟨⟨1608838930, 34828517376⟩, 16,
    [⟨⟨1129939003, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7846795, 169869312⟩, false, 21, 21⟩,
     ⟨⟨847454356, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨892791307, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r2727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1608838930 34828517376 :=
  path (face J) hinv route10r2727 (by decide +kernel)

/-- Row (2,10), `t = 2914 + 59049z`: buyer `1719136018 + 34828517376z`. -/
def route10r2914 : Chain :=
  ⟨⟨1719136018, 34828517376⟩, 16,
    [⟨⟨953998354, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨452776564, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r2914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1719136018 34828517376 :=
  path (face J) hinv route10r2914 (by decide +kernel)

/-- Row (2,10), `t = 3033 + 59049z`: buyer `1789325074 + 34828517376z`. -/
def route10r3033 : Chain :=
  ⟨⟨1789325074, 34828517376⟩, 16,
    [⟨⟨744711220, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3681739, 71663616⟩, false, 15, 15⟩,
     ⟨⟨248237074, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r3033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1789325074 34828517376 :=
  path (face J) hinv route10r3033 (by decide +kernel)

/-- Row (2,10), `t = 3034 + 59049z`: buyer `1789914898 + 34828517376z`. -/
def route10r3034 : Chain :=
  ⟨⟨1789914898, 34828517376⟩, 16,
    [⟨⟨1510240690, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1117435051, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨372478996, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨186239188, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨397758898, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨496637803, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1789914898 34828517376 :=
  path (face J) hinv route10r3034 (by decide +kernel)

/-- Row (2,10), `t = 3269 + 59049z`: buyer `1928523538 + 34828517376z`. -/
def route10r3269 : Chain :=
  ⟨⟨1928523538, 34828517376⟩, 16,
    [⟨⟨1070193556, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨66887092, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨428560786, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r3269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1928523538 34828517376 :=
  path (face J) hinv route10r3269 (by decide +kernel)

/-- Row (2,10), `t = 3278 + 59049z`: buyer `1933831954 + 34828517376z`. -/
def route10r3278 : Chain :=
  ⟨⟨1933831954, 34828517376⟩, 16,
    [⟨⟨1073139346, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10610875, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1207281970, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨25151707, 452984832⟩, false, 24, 24⟩,
     ⟨⟨127330516, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨429740434, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r3278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1933831954 34828517376 :=
  path (face J) hinv route10r3278 (by decide +kernel)

/-- Row (2,10), `t = 3367 + 59049z`: buyer `1986326290 + 34828517376z`. -/
def route10r3367 : Chain :=
  ⟨⟨1986326290, 34828517376⟩, 16,
    [⟨⟨1675962802, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1102269970, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4087090, 71663616⟩, true, 15, 15⟩,
     ⟨⟨392360788, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨465020146, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r3367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1986326290 34828517376 :=
  path (face J) hinv route10r3367 (by decide +kernel)

/-- Row (2,10), `t = 3408 + 59049z`: buyer `2010509074 + 34828517376z`. -/
def route10r3408 : Chain :=
  ⟨⟨2010509074, 34828517376⟩, 16,
    [⟨⟨1696367026, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1882726363, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨139461211, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨353011195, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r3408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2010509074 34828517376 :=
  path (face J) hinv route10r3408 (by decide +kernel)

/-- Row (2,10), `t = 3458 + 59049z`: buyer `2040000274 + 34828517376z`. -/
def route10r3458 : Chain :=
  ⟨⟨2040000274, 34828517376⟩, 16,
    [⟨⟨1721250226, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1132055218, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨56666674, 967458816⟩, false, 14, 14⟩,
     ⟨⟨805926034, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨453333394, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r3458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2040000274 34828517376 :=
  path (face J) hinv route10r3458 (by decide +kernel)

/-- Row (2,10), `t = 3489 + 59049z`: buyer `2058284818 + 34828517376z`. -/
def route10r3489 : Chain :=
  ⟨⟨2058284818, 34828517376⟩, 16,
    [⟨⟨1736677810, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨271049851, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨571100923, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2058284818 34828517376 :=
  path (face J) hinv route10r3489 (by decide +kernel)

/-- Row (2,10), `t = 3629 + 59049z`: buyer `2140860178 + 34828517376z`. -/
def route10r3629 : Chain :=
  ⟨⟨2140860178, 34828517376⟩, 16,
    [⟨⟨1806350770, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1188025300, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1782038386, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨334131931, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1336527730, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨475746706, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r3629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2140860178 34828517376 :=
  path (face J) hinv route10r3629 (by decide +kernel)

/-- Row (2,10), `t = 3636 + 59049z`: buyer `2144988946 + 34828517376z`. -/
def route10r3636 : Chain :=
  ⟨⟨2144988946, 34828517376⟩, 16,
    [⟨⟨1694806075, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1190316475, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r3636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2144988946 34828517376 :=
  path (face J) hinv route10r3636 (by decide +kernel)

/-- Row (2,10), `t = 3762 + 59049z`: buyer `2219306770 + 34828517376z`. -/
def route10r3762 : Chain :=
  ⟨⟨2219306770, 34828517376⟩, 16,
    [⟨⟨1385502292, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨923668948, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1385501554, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨615778795, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2219306770 34828517376 :=
  path (face J) hinv route10r3762 (by decide +kernel)

/-- Row (2,10), `t = 4043 + 59049z`: buyer `2385047314 + 34828517376z`. -/
def route10r4043 : Chain :=
  ⟨⟨2385047314, 34828517376⟩, 16,
    [⟨⟨2012383666, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1985297716, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨661765906, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨530010514, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r4043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2385047314 34828517376 :=
  path (face J) hinv route10r4043 (by decide +kernel)

/-- Row (2,10), `t = 4115 + 59049z`: buyer `2427514642 + 34828517376z`. -/
def route10r4115 : Chain :=
  ⟨⟨2427514642, 34828517376⟩, 16,
    [⟨⟨2048215474, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2273228146, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1347098203, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4439899, 63700992⟩, true, 18, 18⟩,
     ⟨⟨189435700, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨539447698, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r4115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2427514642 34828517376 :=
  path (face J) hinv route10r4115 (by decide +kernel)

/-- Row (2,10), `t = 4160 + 59049z`: buyer `2454056722 + 34828517376z`. -/
def route10r4160 : Chain :=
  ⟨⟨2454056722, 34828517376⟩, 16,
    [⟨⟨2070610354, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1021370347, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨68168242, 967458816⟩, true, 14, 14⟩,
     ⟨⟨680913586, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨510685012, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨545345938, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r4160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2454056722 34828517376 :=
  path (face J) hinv route10r4160 (by decide +kernel)

/-- Row (2,10), `t = 4183 + 59049z`: buyer `2467622674 + 34828517376z`. -/
def route10r4183 : Chain :=
  ⟨⟨2467622674, 34828517376⟩, 16,
    [⟨⟨2082056626, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨216636283, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨64188523, 905969664⟩, false, 25, 25⟩,
     ⟨⟨256754107, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1369355275, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r4183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2467622674 34828517376 :=
  path (face J) hinv route10r4183 (by decide +kernel)

/-- Row (2,10), `t = 4365 + 59049z`: buyer `2574970642 + 34828517376z`. -/
def route10r4365 : Chain :=
  ⟨⟨2574970642, 34828517376⟩, 16,
    [⟨⟨2034544699, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨401885371, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1428925618, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨169545394, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1428925771, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r4365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2574970642 34828517376 :=
  path (face J) hinv route10r4365 (by decide +kernel)

/-- Row (2,10), `t = 4490 + 59049z`: buyer `2648698642 + 34828517376z`. -/
def route10r4490 : Chain :=
  ⟨⟨2648698642, 34828517376⟩, 16,
    [⟨⟨620088571, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨734919787, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r4490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2648698642 34828517376 :=
  path (face J) hinv route10r4490 (by decide +kernel)

/-- Row (2,10), `t = 4637 + 59049z`: buyer `2735402770 + 34828517376z`. -/
def route10r4637 : Chain :=
  ⟨⟨2735402770, 34828517376⟩, 16,
    [⟨⟨1517954203, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨607867282, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r4637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2735402770 34828517376 :=
  path (face J) hinv route10r4637 (by decide +kernel)

/-- Row (2,10), `t = 4682 + 59049z`: buyer `2761944850 + 34828517376z`. -/
def route10r4682 : Chain :=
  ⟨⟨2761944850, 34828517376⟩, 16,
    [⟨⟨766341586, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨230162068, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨2586402802, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨431067115, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨613765522, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r4682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2761944850 34828517376 :=
  path (face J) hinv route10r4682 (by decide +kernel)

/-- Row (2,10), `t = 4945 + 59049z`: buyer `2917068562 + 34828517376z`. -/
def route10r4945 : Chain :=
  ⟨⟨2917068562, 34828517376⟩, 16,
    [⟨⟨2461276594, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨768281428, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨50586427, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2428148530, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨768281419, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨809382907, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r4945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2917068562 34828517376 :=
  path (face J) hinv route10r4945 (by decide +kernel)

/-- Row (2,10), `t = 4949 + 59049z`: buyer `2919427858 + 34828517376z`. -/
def route10r4949 : Chain :=
  ⟨⟨2919427858, 34828517376⟩, 16,
    [⟨⟨2595046987, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1215055819, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨810037675, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨911292274, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1537805620, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r4949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2919427858 34828517376 :=
  path (face J) hinv route10r4949 (by decide +kernel)

/-- Row (2,10), `t = 5180 + 59049z`: buyer `3055677202 + 34828517376z`. -/
def route10r5180 : Chain :=
  ⟨⟨3055677202, 34828517376⟩, 16,
    [⟨⟨1450253044, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨905385835, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1695683755, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨178841620, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨2146099762, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r5180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3055677202 34828517376 :=
  path (face J) hinv route10r5180 (by decide +kernel)

/-- Row (2,10), `t = 5361 + 59049z`: buyer `3162435346 + 34828517376z`. -/
def route10r5361 : Chain :=
  ⟨⟨3162435346, 34828517376⟩, 16,
    [⟨⟨2668304818, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1754926939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1974292786, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨104113099, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨493573204, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r5361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3162435346 34828517376 :=
  path (face J) hinv route10r5361 (by decide +kernel)

/-- Row (2,10), `t = 5454 + 59049z`: buyer `3217288978 + 34828517376z`. -/
def route10r5454 : Chain :=
  ⟨⟨3217288978, 34828517376⟩, 16,
    [⟨⟨2714587570, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1785366811, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1339025140, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1506403252, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r5454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3217288978 34828517376 :=
  path (face J) hinv route10r5454 (by decide +kernel)

/-- Row (2,10), `t = 5456 + 59049z`: buyer `3218468626 + 34828517376z`. -/
def route10r5456 : Chain :=
  ⟨⟨3218468626, 34828517376⟩, 16,
    [⟨⟨1786021435, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨715215250, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r5456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3218468626 34828517376 :=
  path (face J) hinv route10r5456 (by decide +kernel)

/-- Row (2,10), `t = 5465 + 59049z`: buyer `3223777042 + 34828517376z`. -/
def route10r5465 : Chain :=
  ⟨⟨3223777042, 34828517376⟩, 16,
    [⟨⟨1530034804, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨3018882196, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨17688763, 191102976⟩, true, 18, 18⟩,
     ⟨⟨2683450900, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨447241771, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨716394898, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r5465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3223777042 34828517376 :=
  path (face J) hinv route10r5465 (by decide +kernel)

/-- Row (2,10), `t = 5580 + 59049z`: buyer `3291606802 + 34828517376z`. -/
def route10r5580 : Chain :=
  ⟨⟨3291606802, 34828517376⟩, 16,
    [⟨⟨2600775739, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨913303963, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r5580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3291606802 34828517376 :=
  path (face J) hinv route10r5580 (by decide +kernel)

/-- Row (2,10), `t = 5730 + 59049z`: buyer `3380080402 + 34828517376z`. -/
def route10r5730 : Chain :=
  ⟨⟨3380080402, 34828517376⟩, 16,
    [⟨⟨667670203, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1875704491, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r5730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3380080402 34828517376 :=
  path (face J) hinv route10r5730 (by decide +kernel)

/-- Row (2,10), `t = 5909 + 59049z`: buyer `3485658898 + 34828517376z`. -/
def route10r5909 : Chain :=
  ⟨⟨3485658898, 34828517376⟩, 16,
    [⟨⟨2941024690, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1934293051, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2448089650, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r5909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3485658898 34828517376 :=
  path (face J) hinv route10r5909 (by decide +kernel)

/-- Row (2,10), `t = 5915 + 59049z`: buyer `3489197842 + 34828517376z`. -/
def route10r5915 : Chain :=
  ⟨⟨3489197842, 34828517376⟩, 16,
    [⟨⟨2944010674, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1936256914, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨775377298, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r5915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3489197842 34828517376 :=
  path (face J) hinv route10r5915 (by decide +kernel)

/-- Row (2,10), `t = 6354 + 59049z`: buyer `3748130578 + 34828517376z`. -/
def route10r6354 : Chain :=
  ⟨⟨3748130578, 34828517376⟩, 16,
    [⟨⟨3162485170, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨493580980, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2339939476, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨20565874, 191102976⟩, true, 18, 18⟩,
     ⟨⟨519986548, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3748130578 34828517376 :=
  path (face J) hinv route10r6354 (by decide +kernel)

/-- Row (2,10), `t = 6374 + 59049z`: buyer `3759927058 + 34828517376z`. -/
def route10r6374 : Chain :=
  ⟨⟨3759927058, 34828517376⟩, 16,
    [⟨⟨2086492402, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1564869268, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1173651931, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨835539346, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r6374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3759927058 34828517376 :=
  path (face J) hinv route10r6374 (by decide +kernel)

/-- Row (2,10), `t = 6549 + 59049z`: buyer `3863146258 + 34828517376z`. -/
def route10r6549 : Chain :=
  ⟨⟨3863146258, 34828517376⟩, 16,
    [⟨⟨3052362475, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨1607828788, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2143771723, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r6549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3863146258 34828517376 :=
  path (face J) hinv route10r6549 (by decide +kernel)

/-- Row (2,10), `t = 6834 + 59049z`: buyer `4031246098 + 34828517376z`. -/
def route10r6834 : Chain :=
  ⟨⟨4031246098, 34828517376⟩, 16,
    [⟨⟨838895698, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2237055211, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3775030642, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨419447755, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2516687092, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r6834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4031246098 34828517376 :=
  path (face J) hinv route10r6834 (by decide +kernel)

/-- Row (2,10), `t = 6851 + 59049z`: buyer `4041273106 + 34828517376z`. -/
def route10r6851 : Chain :=
  ⟨⟨4041273106, 34828517376⟩, 16,
    [⟨⟨3409824178, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨560654866, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2242619506, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨210245563, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨898060690, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r6851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4041273106 34828517376 :=
  path (face J) hinv route10r6851 (by decide +kernel)

/-- Row (2,10), `t = 6914 + 59049z`: buyer `4078432018 + 34828517376z`. -/
def route10r6914 : Chain :=
  ⟨⟨4078432018, 34828517376⟩, 16,
    [⟨⟨2263240027, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨906318226, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r6914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4078432018 34828517376 :=
  path (face J) hinv route10r6914 (by decide +kernel)

/-- Row (2,10), `t = 7026 + 59049z`: buyer `4144492306 + 34828517376z`. -/
def route10r7026 : Chain :=
  ⟨⟨4144492306, 34828517376⟩, 16,
    [⟨⟨818665147, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨431230996, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1149949396, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r7026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4144492306 34828517376 :=
  path (face J) hinv route10r7026 (by decide +kernel)

/-- Row (2,10), `t = 7082 + 59049z`: buyer `4177522450 + 34828517376z`. -/
def route10r7082 : Chain :=
  ⟨⟨4177522450, 34828517376⟩, 16,
    [⟨⟨3713353291, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨978002578, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨579557044, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r7082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4177522450 34828517376 :=
  path (face J) hinv route10r7082 (by decide +kernel)

/-- Row (2,10), `t = 7141 + 59049z`: buyer `4212322066 + 34828517376z`. -/
def route10r7141 : Chain :=
  ⟨⟨4212322066, 34828517376⟩, 16,
    [⟨⟨1168769746, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3506309236, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r7141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4212322066 34828517376 :=
  path (face J) hinv route10r7141 (by decide +kernel)

/-- Row (2,10), `t = 7362 + 59049z`: buyer `4342673170 + 34828517376z`. -/
def route10r7362 : Chain :=
  ⟨⟨4342673170, 34828517376⟩, 16,
    [⟨⟨3431247931, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨762499540, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4066664212, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨112962898, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2409875092, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r7362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4342673170 34828517376 :=
  path (face J) hinv route10r7362 (by decide +kernel)

/-- Row (2,10), `t = 7364 + 59049z`: buyer `4343852818 + 34828517376z`. -/
def route10r7364 : Chain :=
  ⟨⟨4343852818, 34828517376⟩, 16,
    [⟨⟨2410529716, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2711845810, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨965300626, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r7364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4343852818 34828517376 :=
  path (face J) hinv route10r7364 (by decide +kernel)

/-- Row (2,10), `t = 7368 + 59049z`: buyer `4346212114 + 34828517376z`. -/
def route10r7368 : Chain :=
  ⟨⟨4346212114, 34828517376⟩, 16,
    [⟨⟨2411838955, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r7368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4346212114 34828517376 :=
  path (face J) hinv route10r7368 (by decide +kernel)

/-- Row (2,10), `t = 7732 + 59049z`: buyer `4560908050 + 34828517376z`. -/
def route10r7732 : Chain :=
  ⟨⟨4560908050, 34828517376⟩, 16,
    [⟨⟨2402453620, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1898235019, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1319707, 10077696⟩, false, 9, 9⟩,
     ⟨⟨2530979947, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r7732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4560908050 34828517376 :=
  path (face J) hinv route10r7732 (by decide +kernel)

/-- Row (2,10), `t = 7936 + 59049z`: buyer `4681232146 + 34828517376z`. -/
def route10r7936 : Chain :=
  ⟨⟨4681232146, 34828517376⟩, 16,
    [⟨⟨4383705268, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1095926356, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1298875636, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r7936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4681232146 34828517376 :=
  path (face J) hinv route10r7936 (by decide +kernel)

/-- Row (2,10), `t = 8300 + 59049z`: buyer `4895928082 + 34828517376z`. -/
def route10r8300 : Chain :=
  ⟨⟨4895928082, 34828517376⟩, 16,
    [⟨⟨4130939314, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2292377842, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨135998002, 967458816⟩, true, 14, 14⟩,
     ⟨⟨407994004, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨3056503771, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨679223035, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1087984018, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r8300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4895928082 34828517376 :=
  path (face J) hinv route10r8300 (by decide +kernel)

/-- Row (2,10), `t = 8372 + 59049z`: buyer `4938395410 + 34828517376z`. -/
def route10r8372 : Chain :=
  ⟨⟨4938395410, 34828517376⟩, 16,
    [⟨⟨2343808756, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨2740458610, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1097421202, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r8372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4938395410 34828517376 :=
  path (face J) hinv route10r8372 (by decide +kernel)

/-- Row (2,10), `t = 8399 + 59049z`: buyer `4954320658 + 34828517376z`. -/
def route10r8399 : Chain :=
  ⟨⟨4954320658, 34828517376⟩, 16,
    [⟨⟨4180208050, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1374647995, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨137620018, 967458816⟩, false, 14, 14⟩,
     ⟨⟨1957262482, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1100960146, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r8399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4954320658 34828517376 :=
  path (face J) hinv route10r8399 (by decide +kernel)

/-- Row (2,10), `t = 8408 + 59049z`: buyer `4959629074 + 34828517376z`. -/
def route10r8408 : Chain :=
  ⟨⟨4959629074, 34828517376⟩, 16,
    [⟨⟨2064181339, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨137767474, 967458816⟩, true, 14, 14⟩,
     ⟨⟨688060468, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨258022612, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1102139794, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r8408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4959629074 34828517376 :=
  path (face J) hinv route10r8408 (by decide +kernel)

/-- Row (2,10), `t = 8640 + 59049z`: buyer `5096468242 + 34828517376z`. -/
def route10r8640 : Chain :=
  ⟨⟨5096468242, 34828517376⟩, 16,
    [⟨⟨4772550043, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨596568754, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2828177803, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r8640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5096468242 34828517376 :=
  path (face J) hinv route10r8640 (by decide +kernel)

/-- Row (2,10), `t = 8664 + 59049z`: buyer `5110624018 + 34828517376z`. -/
def route10r8664 : Chain :=
  ⟨⟨5110624018, 34828517376⟩, 16,
    [⟨⟨3028517938, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨132939019, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1346008114, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1418016628, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5110624018 34828517376 :=
  path (face J) hinv route10r8664 (by decide +kernel)

/-- Row (2,10), `t = 8727 + 59049z`: buyer `5147782930 + 34828517376z`. -/
def route10r8727 : Chain :=
  ⟨⟨5147782930, 34828517376⟩, 16,
    [⟨⟨1016846011, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨714163339, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1807726258, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨2856653812, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r8727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5147782930 34828517376 :=
  path (face J) hinv route10r8727 (by decide +kernel)

/-- Row (2,10), `t = 8822 + 59049z`: buyer `5203816210 + 34828517376z`. -/
def route10r8822 : Chain :=
  ⟨⟨5203816210, 34828517376⟩, 16,
    [⟨⟨2887748299, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1156403602, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r8822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5203816210 34828517376 :=
  path (face J) hinv route10r8822 (by decide +kernel)

/-- Row (2,10), `t = 8825 + 59049z`: buyer `5205585682 + 34828517376z`. -/
def route10r8825 : Chain :=
  ⟨⟨5205585682, 34828517376⟩, 16,
    [⟨⟨4392212914, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2888730226, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3656049202, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r8825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5205585682 34828517376 :=
  path (face J) hinv route10r8825 (by decide +kernel)

/-- Row (2,10), `t = 9000 + 59049z`: buyer `5308804882 + 34828517376z`. -/
def route10r9000 : Chain :=
  ⟨⟨5308804882, 34828517376⟩, 16,
    [⟨⟨2796407506, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨736502356, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2946009556, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r9000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5308804882 34828517376 :=
  path (face J) hinv route10r9000 (by decide +kernel)

/-- Row (2,10), `t = 9080 + 59049z`: buyer `5355990802 + 34828517376z`. -/
def route10r9080 : Chain :=
  ⟨⟨5355990802, 34828517376⟩, 16,
    [⟨⟨4760880715, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11020555, 71663616⟩, true, 15, 15⟩,
     ⟨⟨92881099, 603979776⟩, true, 26, 26⟩,
     ⟨⟨743048596, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2821262644, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r9080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5355990802 34828517376 :=
  path (face J) hinv route10r9080 (by decide +kernel)

/-- Row (2,10), `t = 9641 + 59049z`: buyer `5686882066 + 34828517376z`. -/
def route10r9641 : Chain :=
  ⟨⟨5686882066, 34828517376⟩, 16,
    [⟨⟨3155815531, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1263751570, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r9641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5686882066 34828517376 :=
  path (face J) hinv route10r9641 (by decide +kernel)

/-- Row (2,10), `t = 9677 + 59049z`: buyer `5708115730 + 34828517376z`. -/
def route10r9677 : Chain :=
  ⟨⟨5708115730, 34828517376⟩, 16,
    [⟨⟨1583799355, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨395949835, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨10440082, 63700992⟩, false, 18, 18⟩,
     ⟨⟨1268470162, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r9677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5708115730 34828517376 :=
  path (face J) hinv route10r9677 (by decide +kernel)

/-- Row (2,10), `t = 9756 + 59049z`: buyer `5754711826 + 34828517376z`. -/
def route10r9756 : Chain :=
  ⟨⟨5754711826, 34828517376⟩, 16,
    [⟨⟨4855538098, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨757822132, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨112269970, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1596728116, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r9756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5754711826 34828517376 :=
  path (face J) hinv route10r9756 (by decide +kernel)

/-- Row (2,10), `t = 9839 + 59049z`: buyer `5803667218 + 34828517376z`. -/
def route10r9839 : Chain :=
  ⟨⟨5803667218, 34828517376⟩, 16,
    [⟨⟨2754474868, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5434801300, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨402577876, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1811600884, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2415466891, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1289703826, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r9839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5803667218 34828517376 :=
  path (face J) hinv route10r9839 (by decide +kernel)

/-- Row (2,10), `t = 9956 + 59049z`: buyer `5872676626 + 34828517376z`. -/
def route10r9956 : Chain :=
  ⟨⟨5872676626, 34828517376⟩, 16,
    [⟨⟨4955070898, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1629459154, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28642834, 169869312⟩, false, 21, 21⟩,
     ⟨⟨1305039250, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r9956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5872676626 34828517376 :=
  path (face J) hinv route10r9956 (by decide +kernel)

/-- Row (2,10), `t = 10006 + 59049z`: buyer `5902167826 + 34828517376z`. -/
def route10r10006 : Chain :=
  ⟨⟨5902167826, 34828517376⟩, 16,
    [⟨⟨4979954098, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1036320274, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3275283826, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4663441243, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r10006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5902167826 34828517376 :=
  path (face J) hinv route10r10006 (by decide +kernel)

/-- Row (2,10), `t = 10172 + 59049z`: buyer `6000078610 + 34828517376z`. -/
def route10r10172 : Chain :=
  ⟨⟨6000078610, 34828517376⟩, 16,
    [⟨⟨5062566322, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨832404340, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨148150036, 859963392⟩, false, 17, 17⟩,
     ⟨⟨468227314, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨32922235, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1333350802, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r10172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6000078610 34828517376 :=
  path (face J) hinv route10r10172 (by decide +kernel)

/-- Row (2,10), `t = 10283 + 59049z`: buyer `6065549074 + 34828517376z`. -/
def route10r10283 : Chain :=
  ⟨⟨6065549074, 34828517376⟩, 16,
    [⟨⟨2878766452, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨1797199723, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨236668276, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3365948980, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4260028978, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r10283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6065549074 34828517376 :=
  path (face J) hinv route10r10283 (by decide +kernel)

/-- Row (2,10), `t = 10365 + 59049z`: buyer `6113914642 + 34828517376z`. -/
def route10r10365 : Chain :=
  ⟨⟨6113914642, 34828517376⟩, 16,
    [⟨⟨5158615474, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3392788267, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3392788276, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r10365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6113914642 34828517376 :=
  path (face J) hinv route10r10365 (by decide +kernel)

/-- Row (2,10), `t = 10407 + 59049z`: buyer `6138687250 + 34828517376z`. -/
def route10r10407 : Chain :=
  ⟨⟨6138687250, 34828517376⟩, 16,
    [⟨⟨5179517362, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1818870292, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1277450740, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1703267659, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1916176114, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r10407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6138687250 34828517376 :=
  path (face J) hinv route10r10407 (by decide +kernel)

/-- Row (2,10), `t = 10461 + 59049z`: buyer `6170537746 + 34828517376z`. -/
def route10r10461 : Chain :=
  ⟨⟨6170537746, 34828517376⟩, 16,
    [⟨⟨5206391218, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1828307476, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3424210066, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1625162203, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3424210075, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r10461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6170537746 34828517376 :=
  path (face J) hinv route10r10461 (by decide +kernel)

/-- Row (2,10), `t = 10467 + 59049z`: buyer `6174076690 + 34828517376z`. -/
def route10r10467 : Chain :=
  ⟨⟨6174076690, 34828517376⟩, 16,
    [⟨⟨5209377202, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨856543483, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r10467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6174076690 34828517376 :=
  path (face J) hinv route10r10467 (by decide +kernel)

/-- Row (2,10), `t = 10484 + 59049z`: buyer `6184103698 + 34828517376z`. -/
def route10r10484 : Chain :=
  ⟨⟨6184103698, 34828517376⟩, 16,
    [⟨⟨5496981067, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1715868811, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1715869108, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r10484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6184103698 34828517376 :=
  path (face J) hinv route10r10484 (by decide +kernel)

/-- Row (2,10), `t = 10730 + 59049z`: buyer `6329200402 + 34828517376z`. -/
def route10r10730 : Chain :=
  ⟨⟨6329200402, 34828517376⟩, 16,
    [⟨⟨5340262834, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3512256571, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4445199730, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1406488978, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r10730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6329200402 34828517376 :=
  path (face J) hinv route10r10730 (by decide +kernel)

/-- Row (2,10), `t = 10923 + 59049z`: buyer `6443036434 + 34828517376z`. -/
def route10r10923 : Chain :=
  ⟨⟨6443036434, 34828517376⟩, 16,
    [⟨⟨2011177963, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1787713300, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨62849458, 339738624⟩, false, 22, 22⟩,
     ⟨⟨15712363, 84934656⟩, false, 20, 20⟩,
     ⟨⟨446928436, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r10923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6443036434 34828517376 :=
  path (face J) hinv route10r10923 (by decide +kernel)

/-- Row (2,10), `t = 10937 + 59049z`: buyer `6451293970 + 34828517376z`. -/
def route10r10937 : Chain :=
  ⟨⟨6451293970, 34828517376⟩, 16,
    [⟨⟨1790004916, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨47197387, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1433620882, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r10937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6451293970 34828517376 :=
  path (face J) hinv route10r10937 (by decide +kernel)

/-- Row (2,10), `t = 11000 + 59049z`: buyer `6488452882 + 34828517376z`. -/
def route10r11000 : Chain :=
  ⟨⟨6488452882, 34828517376⟩, 16,
    [⟨⟨3600630388, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2278524043, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨160208722, 859963392⟩, true, 17, 17⟩,
     ⟨⟨379754002, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1441878418, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6488452882 34828517376 :=
  path (face J) hinv route10r11000 (by decide +kernel)

/-- Row (2,10), `t = 11286 + 59049z`: buyer `6657142546 + 34828517376z`. -/
def route10r11286 : Chain :=
  ⟨⟨6657142546, 34828517376⟩, 16,
    [⟨⟨5616964018, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6234031963, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1753321483, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2078010667, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3694241170, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r11286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6657142546 34828517376 :=
  path (face J) hinv route10r11286 (by decide +kernel)

/-- Row (2,10), `t = 11313 + 59049z`: buyer `6673067794 + 34828517376z`. -/
def route10r11313 : Chain :=
  ⟨⟨6673067794, 34828517376⟩, 16,
    [⟨⟨5630400946, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2082981682, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1388654155, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1388654578, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1851539275, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6673067794 34828517376 :=
  path (face J) hinv route10r11313 (by decide +kernel)

/-- Row (2,10), `t = 11333 + 59049z`: buyer `6684864274 + 34828517376z`. -/
def route10r11333 : Chain :=
  ⟨⟨6684864274, 34828517376⟩, 16,
    [⟨⟨695554642, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1114144075, 5804752896⟩, false, 15, 15⟩,
     ⟨⟨3709624852, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨521665300, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨41264587, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1485525394, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6684864274 34828517376 :=
  path (face J) hinv route10r11333 (by decide +kernel)

/-- Row (2,10), `t = 11367 + 59049z`: buyer `6704918290 + 34828517376z`. -/
def route10r11367 : Chain :=
  ⟨⟨6704918290, 34828517376⟩, 16,
    [⟨⟨5657274802, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3720753307, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨24526450, 127401984⟩, true, 19, 19⟩,
     ⟨⟨348820651, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1569692530, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2092923739, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r11367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6704918290 34828517376 :=
  path (face J) hinv route10r11367 (by decide +kernel)

/-- Row (2,10), `t = 11377 + 59049z`: buyer `6710816530 + 34828517376z`. -/
def route10r11377 : Chain :=
  ⟨⟨6710816530, 34828517376⟩, 16,
    [⟨⟨3534915700, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3724026418, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r11377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6710816530 34828517376 :=
  path (face J) hinv route10r11377 (by decide +kernel)

/-- Row (2,10), `t = 11412 + 59049z`: buyer `6731460370 + 34828517376z`. -/
def route10r11412 : Chain :=
  ⟨⟨6731460370, 34828517376⟩, 16,
    [⟨⟨2363859883, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1181929906, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨110805931, 573308928⟩, true, 18, 18⟩,
     ⟨⟨1867741138, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r11412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6731460370 34828517376 :=
  path (face J) hinv route10r11412 (by decide +kernel)

/-- Row (2,10), `t = 11450 + 59049z`: buyer `6753873682 + 34828517376z`. -/
def route10r11450 : Chain :=
  ⟨⟨6753873682, 34828517376⟩, 16,
    [⟨⟨936980020, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨686260, 3538944⟩, false, 17, 17⟩,
     ⟨⟨1029394, 5308416⟩, true, 16, 16⟩,
     ⟨⟨111174868, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1500860818, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6753873682 34828517376 :=
  path (face J) hinv route10r11450 (by decide +kernel)

/-- Row (2,10), `t = 11457 + 59049z`: buyer `6758002450 + 34828517376z`. -/
def route10r11457 : Chain :=
  ⟨⟨6758002450, 34828517376⟩, 16,
    [⟨⟨5702064562, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨889942708, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3750211252, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r11457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6758002450 34828517376 :=
  path (face J) hinv route10r11457 (by decide +kernel)

/-- Row (2,10), `t = 11510 + 59049z`: buyer `6789263122 + 34828517376z`. -/
def route10r11510 : Chain :=
  ⟨⟨6789263122, 34828517376⟩, 16,
    [⟨⟨6034900555, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨13969675, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1883779291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1005816754, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3576237364, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r11510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6789263122 34828517376 :=
  path (face J) hinv route10r11510 (by decide +kernel)

/-- Row (2,10), `t = 11553 + 59049z`: buyer `6814625554 + 34828517376z`. -/
def route10r11553 : Chain :=
  ⟨⟨6814625554, 34828517376⟩, 16,
    [⟨⟨4038296626, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3781633051, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r11553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6814625554 34828517376 :=
  path (face J) hinv route10r11553 (by decide +kernel)

/-- Row (2,10), `t = 11567 + 59049z`: buyer `6822883090 + 34828517376z`. -/
def route10r11567 : Chain :=
  ⟨⟨6822883090, 34828517376⟩, 16,
    [⟨⟨5679323092, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2839661524, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨319822642, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨3786215275, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1516196242, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6822883090 34828517376 :=
  path (face J) hinv route10r11567 (by decide +kernel)

/-- Row (2,10), `t = 11598 + 59049z`: buyer `6841167634 + 34828517376z`. -/
def route10r11598 : Chain :=
  ⟨⟨6841167634, 34828517376⟩, 16,
    [⟨⟨5772235186, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5694543019, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4270907314, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1898181010, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6841167634 34828517376 :=
  path (face J) hinv route10r11598 (by decide +kernel)

/-- Row (2,10), `t = 11873 + 59049z`: buyer `7003369234 + 34828517376z`. -/
def route10r11873 : Chain :=
  ⟨⟨7003369234, 34828517376⟩, 16,
    [⟨⟨5829558580, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨242898292, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3886374322, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨485796475, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1556304274, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7003369234 34828517376 :=
  path (face J) hinv route10r11873 (by decide +kernel)

/-- Row (2,10), `t = 11923 + 59049z`: buyer `7032860434 + 34828517376z`. -/
def route10r11923 : Chain :=
  ⟨⟨7032860434, 34828517376⟩, 16,
    [⟨⟨2469701332, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3902737906, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r11923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7032860434 34828517376 :=
  path (face J) hinv route10r11923 (by decide +kernel)

/-- Row (2,10), `t = 11936 + 59049z`: buyer `7040528146 + 34828517376z`. -/
def route10r11936 : Chain :=
  ⟨⟨7040528146, 34828517376⟩, 16,
    [⟨⟨5940445618, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1953496468, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨103016404, 509607936⟩, false, 21, 21⟩,
     ⟨⟨6875515, 34012224⟩, true, 6, 6⟩,
     ⟨⟨1564561810, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r11936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7040528146 34828517376 :=
  path (face J) hinv route10r11936 (by decide +kernel)

/-- Row (2,10), `t = 12185 + 59049z`: buyer `7187394322 + 34828517376z`. -/
def route10r12185 : Chain :=
  ⟨⟨7187394322, 34828517376⟩, 16,
    [⟨⟨6388794955, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2243527444, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3988493236, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7187394322 34828517376 :=
  path (face J) hinv route10r12185 (by decide +kernel)

/-- Row (2,10), `t = 12188 + 59049z`: buyer `7189163794 + 34828517376z`. -/
def route10r12188 : Chain :=
  ⟨⟨7189163794, 34828517376⟩, 16,
    [⟨⟨3989475163, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5049179506, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1597591954, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r12188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7189163794 34828517376 :=
  path (face J) hinv route10r12188 (by decide +kernel)

/-- Row (2,10), `t = 12222 + 59049z`: buyer `7209217810 + 34828517376z`. -/
def route10r12222 : Chain :=
  ⟨⟨7209217810, 34828517376⟩, 16,
    [⟨⟨5696172091, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3000452788, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1000150930, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r12222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7209217810 34828517376 :=
  path (face J) hinv route10r12222 (by decide +kernel)

/-- Row (2,10), `t = 12372 + 59049z`: buyer `7297691410 + 34828517376z`. -/
def route10r12372 : Chain :=
  ⟨⟨7297691410, 34828517376⟩, 16,
    [⟨⟨1441519291, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨4049700283, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7297691410 34828517376 :=
  path (face J) hinv route10r12372 (by decide +kernel)

/-- Row (2,10), `t = 12378 + 59049z`: buyer `7301230354 + 34828517376z`. -/
def route10r12378 : Chain :=
  ⟨⟨7301230354, 34828517376⟩, 16,
    [⟨⟨5768873362, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4051664146, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7301230354 34828517376 :=
  path (face J) hinv route10r12378 (by decide +kernel)

/-- Row (2,10), `t = 12405 + 59049z`: buyer `7317155602 + 34828517376z`. -/
def route10r12405 : Chain :=
  ⟨⟨7317155602, 34828517376⟩, 16,
    [⟨⟨6173850034, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2168046100, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2030250763, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1713024082, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r12405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7317155602 34828517376 :=
  path (face J) hinv route10r12405 (by decide +kernel)

/-- Row (2,10), `t = 12463 + 59049z`: buyer `7351365394 + 34828517376z`. -/
def route10r12463 : Chain :=
  ⟨⟨7351365394, 34828517376⟩, 16,
    [⟨⟨4079485531, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7351365394 34828517376 :=
  path (face J) hinv route10r12463 (by decide +kernel)

/-- Row (2,10), `t = 12549 + 59049z`: buyer `7402090258 + 34828517376z`. -/
def route10r12549 : Chain :=
  ⟨⟨7402090258, 34828517376⟩, 16,
    [⟨⟨6245513650, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4107634219, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨162460171, 764411904⟩, false, 20, 20⟩,
     ⟨⟨4107634228, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7402090258 34828517376 :=
  path (face J) hinv route10r12549 (by decide +kernel)

/-- Row (2,10), `t = 12575 + 59049z`: buyer `7417425682 + 34828517376z`. -/
def route10r12575 : Chain :=
  ⟨⟨7417425682, 34828517376⟩, 16,
    [⟨⟨2058072148, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1736498260, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨366292603, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1648316818, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r12575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7417425682 34828517376 :=
  path (face J) hinv route10r12575 (by decide +kernel)

/-- Row (2,10), `t = 12638 + 59049z`: buyer `7454584594 + 34828517376z`. -/
def route10r12638 : Chain :=
  ⟨⟨7454584594, 34828517376⟩, 16,
    [⟨⟨4136764852, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨775643410, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1656574354, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r12638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7454584594 34828517376 :=
  path (face J) hinv route10r12638 (by decide +kernel)

/-- Row (2,10), `t = 12645 + 59049z`: buyer `7458713362 + 34828517376z`. -/
def route10r12645 : Chain :=
  ⟨⟨7458713362, 34828517376⟩, 16,
    [⟨⟨3928869586, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3492328276, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨129345499, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4139056027, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7458713362 34828517376 :=
  path (face J) hinv route10r12645 (by decide +kernel)

/-- Row (2,10), `t = 12769 + 59049z`: buyer `7531851538 + 34828517376z`. -/
def route10r12769 : Chain :=
  ⟨⟨7531851538, 34828517376⟩, 16,
    [⟨⟨6354999730, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1588749931, 7346640384⟩, false, 9, 9⟩,
     ⟨⟨7053146740, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨55102708, 254803968⟩, true, 20, 20⟩,
     ⟨⟨2089821259, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7531851538 34828517376 :=
  path (face J) hinv route10r12769 (by decide +kernel)

/-- Row (2,10), `t = 12833 + 59049z`: buyer `7569600274 + 34828517376z`. -/
def route10r12833 : Chain :=
  ⟨⟨7569600274, 34828517376⟩, 16,
    [⟨⟨6386850226, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2658186100, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1050147595, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4200590386, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r12833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7569600274 34828517376 :=
  path (face J) hinv route10r12833 (by decide +kernel)

/-- Row (2,10), `t = 12846 + 59049z`: buyer `7577267986 + 34828517376z`. -/
def route10r12846 : Chain :=
  ⟨⟨7577267986, 34828517376⟩, 16,
    [⟨⟨6393319858, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2102422708, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2993488660, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨886959595, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨3153634066, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r12846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7577267986 34828517376 :=
  path (face J) hinv route10r12846 (by decide +kernel)

/-- Row (2,10), `t = 12922 + 59049z`: buyer `7622094610 + 34828517376z`. -/
def route10r12922 : Chain :=
  ⟨⟨7622094610, 34828517376⟩, 16,
    [⟨⟨6431142322, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1338310162, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4229721010, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2379218068, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6022395739, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r12922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7622094610 34828517376 :=
  path (face J) hinv route10r12922 (by decide +kernel)

/-- Row (2,10), `t = 12926 + 59049z`: buyer `7624453906 + 34828517376z`. -/
def route10r12926 : Chain :=
  ⟨⟨7624453906, 34828517376⟩, 16,
    [⟨⟨1057757563, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1057757554, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨89349067, 408146688⟩, false, 8, 8⟩,
     ⟨⟨669362194, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1694323090, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r12926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7624453906 34828517376 :=
  path (face J) hinv route10r12926 (by decide +kernel)

/-- Row (2,10), `t = 12951 + 59049z`: buyer `7639199506 + 34828517376z`. -/
def route10r12951 : Chain :=
  ⟨⟨7639199506, 34828517376⟩, 16,
    [⟨⟨6445574578, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4769114635, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2119606507, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7639199506 34828517376 :=
  path (face J) hinv route10r12951 (by decide +kernel)

/-- Row (2,10), `t = 13005 + 59049z`: buyer `7671050002 + 34828517376z`. -/
def route10r13005 : Chain :=
  ⟨⟨7671050002, 34828517376⟩, 16,
    [⟨⟨6472448434, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4256887771, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7183498123, 32614907904⟩, true, 27, 27⟩], 16⟩

theorem row10r13005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7671050002 34828517376 :=
  path (face J) hinv route10r13005 (by decide +kernel)

/-- Row (2,10), `t = 13032 + 59049z`: buyer `7686975250 + 34828517376z`. -/
def route10r13032 : Chain :=
  ⟨⟨7686975250, 34828517376⟩, 16,
    [⟨⟨2132862580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2699404210, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨799823467, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r13032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7686975250 34828517376 :=
  path (face J) hinv route10r13032 (by decide +kernel)

/-- Row (2,10), `t = 13117 + 59049z`: buyer `7737110290 + 34828517376z`. -/
def route10r13117 : Chain :=
  ⟨⟨7737110290, 34828517376⟩, 16,
    [⟨⟨6528186802, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2146773268, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨75472498, 339738624⟩, false, 22, 22⟩,
     ⟨⟨7245359794, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r13117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7737110290 34828517376 :=
  path (face J) hinv route10r13117 (by decide +kernel)

/-- Row (2,10), `t = 13191 + 59049z`: buyer `7780757266 + 34828517376z`. -/
def route10r13191 : Chain :=
  ⟨⟨7780757266, 34828517376⟩, 16,
    [⟨⟨4317767515, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r13191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7780757266 34828517376 :=
  path (face J) hinv route10r13191 (by decide +kernel)

/-- Row (2,10), `t = 13396 + 59049z`: buyer `7901671186 + 34828517376z`. -/
def route10r13396 : Chain :=
  ⟨⟨7901671186, 34828517376⟩, 16,
    [⟨⟨5549596219, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨32517163, 143327232⟩, true, 16, 16⟩,
     ⟨⟨1644324850, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2192433076, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7901671186 34828517376 :=
  path (face J) hinv route10r13396 (by decide +kernel)

/-- Row (2,10), `t = 13454 + 59049z`: buyer `7935880978 + 34828517376z`. -/
def route10r13454 : Chain :=
  ⟨⟨7935880978, 34828517376⟩, 16,
    [⟨⟨7054116427, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6605774740, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1857874132, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨550481266, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4180217140, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r13454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7935880978 34828517376 :=
  path (face J) hinv route10r13454 (by decide +kernel)

/-- Row (2,10), `t = 13489 + 59049z`: buyer `7956524818 + 34828517376z`. -/
def route10r13489 : Chain :=
  ⟨⟨7956524818, 34828517376⟩, 16,
    [⟨⟨3725414452, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4415306059, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4967219314, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1241804818, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r13489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7956524818 34828517376 :=
  path (face J) hinv route10r13489 (by decide +kernel)

/-- Row (2,10), `t = 13556 + 59049z`: buyer `7996043026 + 34828517376z`. -/
def route10r13556 : Chain :=
  ⟨⟨7996043026, 34828517376⟩, 16,
    [⟨⟨4437235819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3743917723, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1776898450, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r13556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7996043026 34828517376 :=
  path (face J) hinv route10r13556 (by decide +kernel)

/-- Row (2,10), `t = 13574 + 59049z`: buyer `8006659858 + 34828517376z`. -/
def route10r13574 : Chain :=
  ⟨⟨8006659858, 34828517376⟩, 16,
    [⟨⟨6755619250, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2221563700, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨468611092, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨3332345554, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r13574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8006659858 34828517376 :=
  path (face J) hinv route10r13574 (by decide +kernel)

/-- Row (2,10), `t = 13678 + 59049z`: buyer `8068001554 + 34828517376z`. -/
def route10r13678 : Chain :=
  ⟨⟨8068001554, 34828517376⟩, 16,
    [⟨⟨3829149172, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨3357875764, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨314800939, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1416604267, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3357875755, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1119291922, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r13678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8068001554 34828517376 :=
  path (face J) hinv route10r13678 (by decide +kernel)

/-- Row (2,10), `t = 13732 + 59049z`: buyer `8099852050 + 34828517376z`. -/
def route10r13732 : Chain :=
  ⟨⟨8099852050, 34828517376⟩, 16,
    [⟨⟨6834250162, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4494842443, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨632087218, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨6399883099, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r13732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8099852050 34828517376 :=
  path (face J) hinv route10r13732 (by decide +kernel)

/-- Row (2,10), `t = 13737 + 59049z`: buyer `8102801170 + 34828517376z`. -/
def route10r13737 : Chain :=
  ⟨⟨8102801170, 34828517376⟩, 16,
    [⟨⟨4496479003, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r13737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8102801170 34828517376 :=
  path (face J) hinv route10r13737 (by decide +kernel)

/-- Row (2,10), `t = 13743 + 59049z`: buyer `8106340114 + 34828517376z`. -/
def route10r13743 : Chain :=
  ⟨⟨8106340114, 34828517376⟩, 16,
    [⟨⟨4270006315, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1124610715, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r13743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8106340114 34828517376 :=
  path (face J) hinv route10r13743 (by decide +kernel)

/-- Row (2,10), `t = 14107 + 59049z`: buyer `8321036050 + 34828517376z`. -/
def route10r14107 : Chain :=
  ⟨⟨8321036050, 34828517376⟩, 16,
    [⟨⟨2922064786, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4617583858, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r14107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8321036050 34828517376 :=
  path (face J) hinv route10r14107 (by decide +kernel)

/-- Row (2,10), `t = 14265 + 59049z`: buyer `8414228242 + 34828517376z`. -/
def route10r14265 : Chain :=
  ⟨⟨8414228242, 34828517376⟩, 16,
    [⟨⟨7099505074, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1167324724, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨20519380, 84934656⟩, false, 20, 20⟩,
     ⟨⟨23084299, 95551488⟩, false, 17, 17⟩,
     ⟨⟨1969860475, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r14265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8414228242 34828517376 :=
  path (face J) hinv route10r14265 (by decide +kernel)

/-- Row (2,10), `t = 14276 + 59049z`: buyer `8420716306 + 34828517376z`. -/
def route10r14276 : Chain :=
  ⟨⟨8420716306, 34828517376⟩, 16,
    [⟨⟨4672899316, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5914138555, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨4990054420, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨584112331, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1871270290, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8420716306 34828517376 :=
  path (face J) hinv route10r14276 (by decide +kernel)

/-- Row (2,10), `t = 14285 + 59049z`: buyer `8426024722 + 34828517376z`. -/
def route10r14285 : Chain :=
  ⟨⟨8426024722, 34828517376⟩, 16,
    [⟨⟨7109458354, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4675845106, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4438399915, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨208049995, 859963392⟩, true, 17, 17⟩,
     ⟨⟨2630162827, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1872449938, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8426024722 34828517376 :=
  path (face J) hinv route10r14285 (by decide +kernel)

/-- Row (2,10), `t = 14302 + 59049z`: buyer `8436051730 + 34828517376z`. -/
def route10r14302 : Chain :=
  ⟨⟨8436051730, 34828517376⟩, 16,
    [⟨⟨7117918642, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2340704692, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨438882130, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨3511057042, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1974969586, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r14302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8436051730 34828517376 :=
  path (face J) hinv route10r14302 (by decide +kernel)

/-- Row (2,10), `t = 14316 + 59049z`: buyer `8444309266 + 34828517376z`. -/
def route10r14316 : Chain :=
  ⟨⟨8444309266, 34828517376⟩, 16,
    [⟨⟨1668011707, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2342995867, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r14316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8444309266 34828517376 :=
  path (face J) hinv route10r14316 (by decide +kernel)

/-- Row (2,10), `t = 14328 + 59049z`: buyer `8451387154 + 34828517376z`. -/
def route10r14328 : Chain :=
  ⟨⟨8451387154, 34828517376⟩, 16,
    [⟨⟨2967839659, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨329759947, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨556469938, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨2344959730, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r14328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8451387154 34828517376 :=
  path (face J) hinv route10r14328 (by decide +kernel)

/-- Row (2,10), `t = 14407 + 59049z`: buyer `8497983250 + 34828517376z`. -/
def route10r14407 : Chain :=
  ⟨⟨8497983250, 34828517376⟩, 16,
    [⟨⟨7170173362, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5305249099, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2357888491, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r14407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8497983250 34828517376 :=
  path (face J) hinv route10r14407 (by decide +kernel)

/-- Row (2,10), `t = 14487 + 59049z`: buyer `8545169170 + 34828517376z`. -/
def route10r14487 : Chain :=
  ⟨⟨8545169170, 34828517376⟩, 16,
    [⟨⟨6751738603, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨2531901970, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1185490450, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨26373979, 107495424⟩, true, 14, 14⟩,
     ⟨⟨1500386356, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r14487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8545169170 34828517376 :=
  path (face J) hinv route10r14487 (by decide +kernel)

/-- Row (2,10), `t = 14584 + 59049z`: buyer `8602382098 + 34828517376z`. -/
def route10r14584 : Chain :=
  ⟨⟨8602382098, 34828517376⟩, 16,
    [⟨⟨7258259890, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1193427730, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6041727892, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r14584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8602382098 34828517376 :=
  path (face J) hinv route10r14584 (by decide +kernel)

/-- Row (2,10), `t = 14592 + 59049z`: buyer `8607100690 + 34828517376z`. -/
def route10r14592 : Chain :=
  ⟨⟨8607100690, 34828517376⟩, 16,
    [⟨⟨7262241202, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6045041899, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨4776329332, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1194082354, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2015013970, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r14592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8607100690 34828517376 :=
  path (face J) hinv route10r14592 (by decide +kernel)

/-- Row (2,10), `t = 14645 + 59049z`: buyer `8638361362 + 34828517376z`. -/
def route10r14645 : Chain :=
  ⟨⟨8638361362, 34828517376⟩, 16,
    [⟨⟨4793676859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1919635858, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8638361362 34828517376 :=
  path (face J) hinv route10r14645 (by decide +kernel)

/-- Row (2,10), `t = 14740 + 59049z`: buyer `8694394642 + 34828517376z`. -/
def route10r14740 : Chain :=
  ⟨⟨8694394642, 34828517376⟩, 16,
    [⟨⟨7335895474, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4824771346, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4070900827, 16307453952⟩, true, 26, 26⟩], 16⟩

theorem row10r14740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8694394642 34828517376 :=
  path (face J) hinv route10r14740 (by decide +kernel)

/-- Row (2,10), `t = 14852 + 59049z`: buyer `8760454930 + 34828517376z`. -/
def route10r14852 : Chain :=
  ⟨⟨8760454930, 34828517376⟩, 16,
    [⟨⟨2430715060, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1025457940, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨303839371, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1946767762, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8760454930 34828517376 :=
  path (face J) hinv route10r14852 (by decide +kernel)

/-- Row (2,10), `t = 14915 + 59049z`: buyer `8797613842 + 34828517376z`. -/
def route10r14915 : Chain :=
  ⟨⟨8797613842, 34828517376⟩, 16,
    [⟨⟨4882050676, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4634134066, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1158533515, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1830769003, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1955025298, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8797613842 34828517376 :=
  path (face J) hinv route10r14915 (by decide +kernel)

/-- Row (2,10), `t = 14924 + 59049z`: buyer `8802922258 + 34828517376z`. -/
def route10r14924 : Chain :=
  ⟨⟨8802922258, 34828517376⟩, 16,
    [⟨⟨4884996466, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨869424427, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3477697714, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1956204946, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r14924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8802922258 34828517376 :=
  path (face J) hinv route10r14924 (by decide +kernel)

/-- Row (2,10), `t = 15101 + 59049z`: buyer `8907321106 + 34828517376z`. -/
def route10r15101 : Chain :=
  ⟨⟨8907321106, 34828517376⟩, 16,
    [⟨⟨7917618763, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨4942930411, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r15101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8907321106 34828517376 :=
  path (face J) hinv route10r15101 (by decide +kernel)

/-- Row (2,10), `t = 15135 + 59049z`: buyer `8927375122 + 34828517376z`. -/
def route10r15135 : Chain :=
  ⟨⟨8927375122, 34828517376⟩, 16,
    [⟨⟨2089993627, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2477029483, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r15135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8927375122 34828517376 :=
  path (face J) hinv route10r15135 (by decide +kernel)

/-- Row (2,10), `t = 15199 + 59049z`: buyer `8965123858 + 34828517376z`. -/
def route10r15199 : Chain :=
  ⟨⟨8965123858, 34828517376⟩, 16,
    [⟨⟨4975006834, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨87451291, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1243751707, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r15199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8965123858 34828517376 :=
  path (face J) hinv route10r15199 (by decide +kernel)

/-- Row (2,10), `t = 15554 + 59049z`: buyer `9174511378 + 34828517376z`. -/
def route10r15554 : Chain :=
  ⟨⟨9174511378, 34828517376⟩, 16,
    [⟨⟨4354309108, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5091202027, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨254847538, 967458816⟩, true, 14, 14⟩,
     ⟨⟨3624498379, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨302041531, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨8155121428, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨5727602098, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2038780306, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r15554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9174511378 34828517376 :=
  path (face J) hinv route10r15554 (by decide +kernel)

/-- Row (2,10), `t = 15633 + 59049z`: buyer `9221107474 + 34828517376z`. -/
def route10r15633 : Chain :=
  ⟨⟨9221107474, 34828517376⟩, 16,
    [⟨⟨7780309426, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7675589323, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2558529595, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨639632530, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨7675589332, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r15633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9221107474 34828517376 :=
  path (face J) hinv route10r15633 (by decide +kernel)

/-- Row (2,10), `t = 15664 + 59049z`: buyer `9239392018 + 34828517376z`. -/
def route10r15664 : Chain :=
  ⟨⟨9239392018, 34828517376⟩, 16,
    [⟨⟨4385102068, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨4866840235, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨961351156, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1281801547, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7690809268, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r15664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9239392018 34828517376 :=
  path (face J) hinv route10r15664 (by decide +kernel)

/-- Row (2,10), `t = 15743 + 59049z`: buyer `9285988114 + 34828517376z`. -/
def route10r15743 : Chain :=
  ⟨⟨9285988114, 34828517376⟩, 16,
    [⟨⟨5153063698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2063552914, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r15743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9285988114 34828517376 :=
  path (face J) hinv route10r15743 (by decide +kernel)

/-- Row (2,10), `t = 16094 + 59049z`: buyer `9493016338 + 34828517376z`. -/
def route10r16094 : Chain :=
  ⟨⟨9493016338, 34828517376⟩, 16,
    [⟨⟨8009732530, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1689552955, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨5267949652, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2963221588, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1481610772, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2109559186, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r16094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9493016338 34828517376 :=
  path (face J) hinv route10r16094 (by decide +kernel)

/-- Row (2,10), `t = 16500 + 59049z`: buyer `9732484882 + 34828517376z`. -/
def route10r16500 : Chain :=
  ⟨⟨9732484882, 34828517376⟩, 16,
    [⟨⟨2700418843, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r16500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9732484882 34828517376 :=
  path (face J) hinv route10r16500 (by decide +kernel)

/-- Row (2,10), `t = 16553 + 59049z`: buyer `9763745554 + 34828517376z`. -/
def route10r16553 : Chain :=
  ⟨⟨9763745554, 34828517376⟩, 16,
    [⟨⟨8238160306, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5418185131, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1142898427, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2169721234, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r16553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9763745554 34828517376 :=
  path (face J) hinv route10r16553 (by decide +kernel)

/-- Row (2,10), `t = 16679 + 59049z`: buyer `9838063378 + 34828517376z`. -/
def route10r16679 : Chain :=
  ⟨⟨9838063378, 34828517376⟩, 16,
    [⟨⟨1364856562, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6909586354, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2186236306, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r16679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9838063378 34828517376 :=
  path (face J) hinv route10r16679 (by decide +kernel)

/-- Row (2,10), `t = 16844 + 59049z`: buyer `9935384338 + 34828517376z`. -/
def route10r16844 : Chain :=
  ⟨⟨9935384338, 34828517376⟩, 16,
    [⟨⟨4715426548, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨2943817579, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨387663220, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨86147380, 301989888⟩, false, 25, 25⟩,
     ⟨⟨6977937970, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r16844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9935384338 34828517376 :=
  path (face J) hinv route10r16844 (by decide +kernel)

/-- Row (2,10), `t = 16850 + 59049z`: buyer `9938923282 + 34828517376z`. -/
def route10r16850 : Chain :=
  ⟨⟨9938923282, 34828517376⟩, 16,
    [⟨⟨4717106164, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨2757698164, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨436276468, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2208649618, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r16850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9938923282 34828517376 :=
  path (face J) hinv route10r16850 (by decide +kernel)

/-- Row (2,10), `t = 16920 + 59049z`: buyer `9980210962 + 34828517376z`. -/
def route10r16920 : Chain :=
  ⟨⟨9980210962, 34828517376⟩, 16,
    [⟨⟨8420802994, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7009421131, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1038432763, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨173072107, 603979776⟩, false, 26, 26⟩,
     ⟨⟨5538308059, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r16920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9980210962 34828517376 :=
  path (face J) hinv route10r16920 (by decide +kernel)

/-- Row (2,10), `t = 16940 + 59049z`: buyer `9992007442 + 34828517376z`. -/
def route10r16940 : Chain :=
  ⟨⟨9992007442, 34828517376⟩, 16,
    [⟨⟨8430756274, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8317281394, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨277555762, 967458816⟩, true, 14, 14⟩,
     ⟨⟨73101106, 254803968⟩, true, 20, 20⟩,
     ⟨⟨1386213490, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2220446098, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r16940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9992007442 34828517376 :=
  path (face J) hinv route10r16940 (by decide +kernel)

/-- Row (2,10), `t = 17008 + 59049z`: buyer `10032115474 + 34828517376z`. -/
def route10r17008 : Chain :=
  ⟨⟨10032115474, 34828517376⟩, 16,
    [⟨⟨8464597426, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5567111371, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6263000299, 21743271936⟩, true, 28, 28⟩], 16⟩

theorem row10r17008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10032115474 34828517376 :=
  path (face J) hinv route10r17008 (by decide +kernel)

/-- Row (2,10), `t = 17046 + 59049z`: buyer `10054528786 + 34828517376z`. -/
def route10r17046 : Chain :=
  ⟨⟨10054528786, 34828517376⟩, 16,
    [⟨⟨8483508658, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1324053172, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨882702091, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2789774587, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10054528786 34828517376 :=
  path (face J) hinv route10r17046 (by decide +kernel)

/-- Row (2,10), `t = 17102 + 59049z`: buyer `10087558930 + 34828517376z`. -/
def route10r17102 : Chain :=
  ⟨⟨10087558930, 34828517376⟩, 16,
    [⟨⟨5597878555, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2241679762, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10087558930 34828517376 :=
  path (face J) hinv route10r17102 (by decide +kernel)

/-- Row (2,10), `t = 17147 + 59049z`: buyer `10114101010 + 34828517376z`. -/
def route10r17147 : Chain :=
  ⟨⟨10114101010, 34828517376⟩, 16,
    [⟨⟨2806303762, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨280947250, 967458816⟩, false, 14, 14⟩,
     ⟨⟨3995694226, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2247578002, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10114101010 34828517376 :=
  path (face J) hinv route10r17147 (by decide +kernel)

/-- Row (2,10), `t = 17201 + 59049z`: buyer `10145951506 + 34828517376z`. -/
def route10r17201 : Chain :=
  ⟨⟨10145951506, 34828517376⟩, 16,
    [⟨⟨5630282290, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1781456500, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1187637643, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2254655890, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10145951506 34828517376 :=
  path (face J) hinv route10r17201 (by decide +kernel)

/-- Row (2,10), `t = 17307 + 59049z`: buyer `10208472850 + 34828517376z`. -/
def route10r17307 : Chain :=
  ⟨⟨10208472850, 34828517376⟩, 16,
    [⟨⟨7169736763, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2688651307, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5664977227, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2832488596, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10208472850 34828517376 :=
  path (face J) hinv route10r17307 (by decide +kernel)

/-- Row (2,10), `t = 17321 + 59049z`: buyer `10216730386 + 34828517376z`. -/
def route10r17321 : Chain :=
  ⟨⟨10216730386, 34828517376⟩, 16,
    [⟨⟨8620366258, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2391845428, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2834779771, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3587768146, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r17321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10216730386 34828517376 :=
  path (face J) hinv route10r17321 (by decide +kernel)

/-- Row (2,10), `t = 17377 + 59049z`: buyer `10249760530 + 34828517376z`. -/
def route10r17377 : Chain :=
  ⟨⟨10249760530, 34828517376⟩, 16,
    [⟨⟨5687888923, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8098576219, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r17377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10249760530 34828517376 :=
  path (face J) hinv route10r17377 (by decide +kernel)

/-- Row (2,10), `t = 17408 + 59049z`: buyer `10268045074 + 34828517376z`. -/
def route10r17408 : Chain :=
  ⟨⟨10268045074, 34828517376⟩, 16,
    [⟨⟨2849017771, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2281787794, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10268045074 34828517376 :=
  path (face J) hinv route10r17408 (by decide +kernel)

/-- Row (2,10), `t = 17467 + 59049z`: buyer `10302844690 + 34828517376z`. -/
def route10r17467 : Chain :=
  ⟨⟨10302844690, 34828517376⟩, 16,
    [⟨⟨4889826676, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨2713506418, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2412005707, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5717346859, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r17467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10302844690 34828517376 :=
  path (face J) hinv route10r17467 (by decide +kernel)

/-- Row (2,10), `t = 17469 + 59049z`: buyer `10304024338 + 34828517376z`. -/
def route10r17469 : Chain :=
  ⟨⟨10304024338, 34828517376⟩, 16,
    [⟨⟨4890386548, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨4288501108, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5718001483, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6432751828, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3216375883, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6432751666, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r17469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10304024338 34828517376 :=
  path (face J) hinv route10r17469 (by decide +kernel)

/-- Row (2,10), `t = 17561 + 59049z`: buyer `10358288146 + 34828517376z`. -/
def route10r17561 : Chain :=
  ⟨⟨10358288146, 34828517376⟩, 16,
    [⟨⟨8739805618, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5748114034, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2301841810, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10358288146 34828517376 :=
  path (face J) hinv route10r17561 (by decide +kernel)

/-- Row (2,10), `t = 17727 + 59049z`: buyer `10456198930 + 34828517376z`. -/
def route10r17727 : Chain :=
  ⟨⟨10456198930, 34828517376⟩, 16,
    [⟨⟨8261688043, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨1835930674, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨32272219, 107495424⟩, true, 14, 14⟩,
     ⟨⟨6527753650, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1450611892, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r17727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10456198930 34828517376 :=
  path (face J) hinv route10r17727 (by decide +kernel)

/-- Row (2,10), `t = 17732 + 59049z`: buyer `10459148050 + 34828517376z`. -/
def route10r17732 : Chain :=
  ⟨⟨10459148050, 34828517376⟩, 16,
    [⟨⟨4964009716, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5804084116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1632398635, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2324255122, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10459148050 34828517376 :=
  path (face J) hinv route10r17732 (by decide +kernel)

/-- Row (2,10), `t = 17786 + 59049z`: buyer `10490998546 + 34828517376z`. -/
def route10r17786 : Chain :=
  ⟨⟨10490998546, 34828517376⟩, 16,
    [⟨⟨2910879442, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8732638324, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2331333010, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r17786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10490998546 34828517376 :=
  path (face J) hinv route10r17786 (by decide +kernel)

/-- Row (2,10), `t = 17838 + 59049z`: buyer `10521669394 + 34828517376z`. -/
def route10r17838 : Chain :=
  ⟨⟨10521669394, 34828517376⟩, 16,
    [⟨⟨8877658546, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2189542132, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨729847378, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r17838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10521669394 34828517376 :=
  path (face J) hinv route10r17838 (by decide +kernel)

/-- Row (2,10), `t = 17863 + 59049z`: buyer `10536414994 + 34828517376z`. -/
def route10r17863 : Chain :=
  ⟨⟨10536414994, 34828517376⟩, 16,
    [⟨⟨2923480891, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8770442644, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2341425547, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨4933373995, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8325068635, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r17863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10536414994 34828517376 :=
  path (face J) hinv route10r17863 (by decide +kernel)

/-- Row (2,10), `t = 18108 + 59049z`: buyer `10680921874 + 34828517376z`. -/
def route10r18108 : Chain :=
  ⟨⟨10680921874, 34828517376⟩, 16,
    [⟨⟨9012027826, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4219623451, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨2963576404, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨416752948, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨4445364628, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r18108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10680921874 34828517376 :=
  path (face J) hinv route10r18108 (by decide +kernel)

/-- Row (2,10), `t = 18191 + 59049z`: buyer `10729877266 + 34828517376z`. -/
def route10r18191 : Chain :=
  ⟨⟨10729877266, 34828517376⟩, 16,
    [⟨⟨9053333938, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5954319595, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨298052146, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2232869851, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2384417170, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r18191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10729877266 34828517376 :=
  path (face J) hinv route10r18191 (by decide +kernel)

/-- Row (2,10), `t = 18223 + 59049z`: buyer `10748751634 + 34828517376z`. -/
def route10r18223 : Chain :=
  ⟨⟨10748751634, 34828517376⟩, 16,
    [⟨⟨9069259186, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2982396763, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3355196347, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2830946932, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r18223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10748751634 34828517376 :=
  path (face J) hinv route10r18223 (by decide +kernel)

/-- Row (2,10), `t = 18227 + 59049z`: buyer `10751110930 + 34828517376z`. -/
def route10r18227 : Chain :=
  ⟨⟨10751110930, 34828517376⟩, 16,
    [⟨⟨2983051387, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2389135762, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r18227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10751110930 34828517376 :=
  path (face J) hinv route10r18227 (by decide +kernel)

/-- Row (2,10), `t = 18559 + 59049z`: buyer `10946932498 + 34828517376z`. -/
def route10r18559 : Chain :=
  ⟨⟨10946932498, 34828517376⟩, 16,
    [⟨⟨9236474290, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7688380564, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6074769970, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6074769835, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r18559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10946932498 34828517376 :=
  path (face J) hinv route10r18559 (by decide +kernel)

/-- Row (2,10), `t = 18731 + 59049z`: buyer `11048382226 + 34828517376z`. -/
def route10r18731 : Chain :=
  ⟨⟨11048382226, 34828517376⟩, 16,
    [⟨⟨9322072498, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6131067220, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨323317963, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨2455196050, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r18731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11048382226 34828517376 :=
  path (face J) hinv route10r18731 (by decide +kernel)

/-- Row (2,10), `t = 18763 + 59049z`: buyer `11067256594 + 34828517376z`. -/
def route10r18763 : Chain :=
  ⟨⟨11067256594, 34828517376⟩, 16,
    [⟨⟨9337997746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨971611003, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨575769394, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨95961556, 301989888⟩, true, 25, 25⟩,
     ⟨⟨3070770580, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r18763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11067256594 34828517376 :=
  path (face J) hinv route10r18763 (by decide +kernel)

/-- Row (2,10), `t = 18884 + 59049z`: buyer `11138625298 + 34828517376z`. -/
def route10r18884 : Chain :=
  ⟨⟨11138625298, 34828517376⟩, 16,
    [⟨⟨9271718578, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2607670891, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6181145812, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3090572884, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2475250066, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r18884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11138625298 34828517376 :=
  path (face J) hinv route10r18884 (by decide +kernel)

/-- Row (2,10), `t = 19105 + 59049z`: buyer `11268976402 + 34828517376z`. -/
def route10r19105 : Chain :=
  ⟨⟨11268976402, 34828517376⟩, 16,
    [⟨⟨5935921723, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6253481323, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r19105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11268976402 34828517376 :=
  path (face J) hinv route10r19105 (by decide +kernel)

/-- Row (2,10), `t = 19286 + 59049z`: buyer `11375734546 + 34828517376z`. -/
def route10r19286 : Chain :=
  ⟨⟨11375734546, 34828517376⟩, 16,
    [⟨⟨10111764043, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨7989542155, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨561764683, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3156362299, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5992156468, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r19286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11375734546 34828517376 :=
  path (face J) hinv route10r19286 (by decide +kernel)

/-- Row (2,10), `t = 19287 + 59049z`: buyer `11376324370 + 34828517376z`. -/
def route10r19287 : Chain :=
  ⟨⟨11376324370, 34828517376⟩, 16,
    [⟨⟨2996233579, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6313051819, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r19287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11376324370 34828517376 :=
  path (face J) hinv route10r19287 (by decide +kernel)

/-- Row (2,10), `t = 19424 + 59049z`: buyer `11457130258 + 34828517376z`. -/
def route10r19424 : Chain :=
  ⟨⟨11457130258, 34828517376⟩, 16,
    [⟨⟨9666953650, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10728945010, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨318253618, 967458816⟩, false, 14, 14⟩,
     ⟨⟨794736667, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2546028946, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r19424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11457130258 34828517376 :=
  path (face J) hinv route10r19424 (by decide +kernel)

/-- Row (2,10), `t = 19465 + 59049z`: buyer `11481313042 + 34828517376z`. -/
def route10r19465 : Chain :=
  ⟨⟨11481313042, 34828517376⟩, 16,
    [⟨⟨9687357874, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6371313067, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6371313778, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨149327659, 452984832⟩, true, 24, 24⟩,
     ⟨⟨3583863604, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r19465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11481313042 34828517376 :=
  path (face J) hinv route10r19465 (by decide +kernel)

/-- Row (2,10), `t = 19469 + 59049z`: buyer `11483672338 + 34828517376z`. -/
def route10r19469 : Chain :=
  ⟨⟨11483672338, 34828517376⟩, 16,
    [⟨⟨6372622315, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2551927186, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r19469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11483672338 34828517376 :=
  path (face J) hinv route10r19469 (by decide +kernel)

/-- Row (2,10), `t = 19649 + 59049z`: buyer `11589840658 + 34828517376z`. -/
def route10r19649 : Chain :=
  ⟨⟨11589840658, 34828517376⟩, 16,
    [⟨⟨6431538187, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨25123195, 75497472⟩, false, 23, 23⟩,
     ⟨⟨226108747, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2575520146, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r19649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11589840658 34828517376 :=
  path (face J) hinv route10r19649 (by decide +kernel)

/-- Row (2,10), `t = 19836 + 59049z`: buyer `11700137746 + 34828517376z`. -/
def route10r19836 : Chain :=
  ⟨⟨11700137746, 34828517376⟩, 16,
    [⟨⟨9871991218, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8217380683, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6492745234, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r19836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11700137746 34828517376 :=
  path (face J) hinv route10r19836 (by decide +kernel)

/-- Row (2,10), `t = 20000 + 59049z`: buyer `11796868882 + 34828517376z`. -/
def route10r20000 : Chain :=
  ⟨⟨11796868882, 34828517376⟩, 16,
    [⟨⟨1636606036, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨818302996, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1227454507, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2621526418, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r20000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11796868882 34828517376 :=
  path (face J) hinv route10r20000 (by decide +kernel)

/-- Row (2,10), `t = 20241 + 59049z`: buyer `11939016466 + 34828517376z`. -/
def route10r20241 : Chain :=
  ⟨⟨11939016466, 34828517376⟩, 16,
    [⟨⟨9433296955, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨9937958923, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6625305748, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3312652978, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r20241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11939016466 34828517376 :=
  path (face J) hinv route10r20241 (by decide +kernel)

/-- Row (2,10), `t = 20583 + 59049z`: buyer `12140736274 + 34828517376z`. -/
def route10r20583 : Chain :=
  ⟨⟨12140736274, 34828517376⟩, 16,
    [⟨⟨10243746226, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3789700939, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3368623051, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1199085076, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3368623060, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r20583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12140736274 34828517376 :=
  path (face J) hinv route10r20583 (by decide +kernel)

/-- Row (2,10), `t = 20686 + 59049z`: buyer `12201488146 + 34828517376z`. -/
def route10r20686 : Chain :=
  ⟨⟨12201488146, 34828517376⟩, 16,
    [⟨⟨8569495099, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨133898356, 382205952⟩, true, 19, 19⟩,
     ⟨⟨178531147, 509607936⟩, false, 21, 21⟩,
     ⟨⟨3385479547, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r20686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12201488146 34828517376 :=
  path (face J) hinv route10r20686 (by decide +kernel)

/-- Row (2,10), `t = 20837 + 59049z`: buyer `12290551570 + 34828517376z`. -/
def route10r20837 : Chain :=
  ⟨⟨12290551570, 34828517376⟩, 16,
    [⟨⟨5833210996, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨6820382962, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2731233682, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r20837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12290551570 34828517376 :=
  path (face J) hinv route10r20837 (by decide +kernel)

/-- Row (2,10), `t = 21012 + 59049z`: buyer `12393770770 + 34828517376z`. -/
def route10r21012 : Chain :=
  ⟨⟨12393770770, 34828517376⟩, 16,
    [⟨⟨10457244082, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6877662283, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5158246708, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7737370075, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r21012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12393770770 34828517376 :=
  path (face J) hinv route10r21012 (by decide +kernel)

/-- Row (2,10), `t = 21017 + 59049z`: buyer `12396719890 + 34828517376z`. -/
def route10r21017 : Chain :=
  ⟨⟨12396719890, 34828517376⟩, 16,
    [⟨⟨6879298843, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2754826642, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r21017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12396719890 34828517376 :=
  path (face J) hinv route10r21017 (by decide +kernel)

/-- Row (2,10), `t = 21089 + 59049z`: buyer `12439187218 + 34828517376z`. -/
def route10r21089 : Chain :=
  ⟨⟨12439187218, 34828517376⟩, 16,
    [⟨⟨10495564210, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2213908075, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨10354297780, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6902865172, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5177149003, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2764263826, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r21089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12439187218 34828517376 :=
  path (face J) hinv route10r21089 (by decide +kernel)

/-- Row (2,10), `t = 21192 + 59049z`: buyer `12499939090 + 34828517376z`. -/
def route10r21192 : Chain :=
  ⟨⟨12499939090, 34828517376⟩, 16,
    [⟨⟨1646082514, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3901825234, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6936578164, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r21192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12499939090 34828517376 :=
  path (face J) hinv route10r21192 (by decide +kernel)

/-- Row (2,10), `t = 21218 + 59049z`: buyer `12515274514 + 34828517376z`. -/
def route10r21218 : Chain :=
  ⟨⟨12515274514, 34828517376⟩, 16,
    [⟨⟨3472544116, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨536491, 1492992⟩, false, 11, 11⟩,
     ⟨⟨2604407851, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8789877298, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r21218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12515274514 34828517376 :=
  path (face J) hinv route10r21218 (by decide +kernel)

/-- Row (2,10), `t = 21294 + 59049z`: buyer `12560101138 + 34828517376z`. -/
def route10r21294 : Chain :=
  ⟨⟨12560101138, 34828517376⟩, 16,
    [⟨⟨10597585330, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8821360459, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1960302331, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6969963826, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r21294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12560101138 34828517376 :=
  path (face J) hinv route10r21294 (by decide +kernel)

/-- Row (2,10), `t = 21311 + 59049z`: buyer `12570128146 + 34828517376z`. -/
def route10r21311 : Chain :=
  ⟨⟨12570128146, 34828517376⟩, 16,
    [⟨⟨11173447243, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨3487763755, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4414201876, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨3923734996, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3487764052, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r21311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12570128146 34828517376 :=
  path (face J) hinv route10r21311 (by decide +kernel)

/-- Row (2,10), `t = 21377 + 59049z`: buyer `12609056530 + 34828517376z`. -/
def route10r21377 : Chain :=
  ⟨⟨12609056530, 34828517376⟩, 16,
    [⟨⟨5984376436, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨6997130587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4981355659, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨553483963, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2802012562, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r21377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12609056530 34828517376 :=
  path (face J) hinv route10r21377 (by decide +kernel)

/-- Row (2,10), `t = 21422 + 59049z`: buyer `12635598610 + 34828517376z`. -/
def route10r21422 : Chain :=
  ⟨⟨12635598610, 34828517376⟩, 16,
    [⟨⟨10661286322, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5916256498, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨350988850, 967458816⟩, true, 14, 14⟩,
     ⟨⟨8874384859, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨7011859636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨876482452, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨657361819, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2807910802, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r21422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12635598610 34828517376 :=
  path (face J) hinv route10r21422 (by decide +kernel)

/-- Row (2,10), `t = 21539 + 59049z`: buyer `12704608018 + 34828517376z`. -/
def route10r21539 : Chain :=
  ⟨⟨12704608018, 34828517376⟩, 16,
    [⟨⟨6029726068, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5287616155, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3525077458, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7050154699, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5287616020, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2823246226, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r21539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12704608018 34828517376 :=
  path (face J) hinv route10r21539 (by decide +kernel)

/-- Row (2,10), `t = 21626 + 59049z`: buyer `12755922706 + 34828517376z`. -/
def route10r21626 : Chain :=
  ⟨⟨12755922706, 34828517376⟩, 16,
    [⟨⟨11338597963, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨3981729556, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7078630834, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨39370132, 107495424⟩, false, 14, 14⟩,
     ⟨⟨11945189620, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r21626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12755922706 34828517376 :=
  path (face J) hinv route10r21626 (by decide +kernel)

/-- Row (2,10), `t = 21662 + 59049z`: buyer `12777156370 + 34828517376z`. -/
def route10r21662 : Chain :=
  ⟨⟨12777156370, 34828517376⟩, 16,
    [⟨⟨11357472331, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10635620914, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨7976715787, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7090414066, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1772603515, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r21662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12777156370 34828517376 :=
  path (face J) hinv route10r21662 (by decide +kernel)

/-- Row (2,10), `t = 22034 + 59049z`: buyer `12996570898 + 34828517376z`. -/
def route10r22034 : Chain :=
  ⟨⟨12996570898, 34828517376⟩, 16,
    [⟨⟨10818260308, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨225380404, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2888126866, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12996570898 34828517376 :=
  path (face J) hinv route10r22034 (by decide +kernel)

/-- Row (2,10), `t = 22106 + 59049z`: buyer `13039038226 + 34828517376z`. -/
def route10r22106 : Chain :=
  ⟨⟨13039038226, 34828517376⟩, 16,
    [⟨⟨7235739883, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2897564050, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13039038226 34828517376 :=
  path (face J) hinv route10r22106 (by decide +kernel)

/-- Row (2,10), `t = 22142 + 59049z`: buyer `13060271890 + 34828517376z`. -/
def route10r22142 : Chain :=
  ⟨⟨13060271890, 34828517376⟩, 16,
    [⟨⟨3623761531, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨905940379, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2717821099, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2902282642, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13060271890 34828517376 :=
  path (face J) hinv route10r22142 (by decide +kernel)

/-- Row (2,10), `t = 22362 + 59049z`: buyer `13190033170 + 34828517376z`. -/
def route10r22362 : Chain :=
  ⟨⟨13190033170, 34828517376⟩, 16,
    [⟨⟨11129090482, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1829882836, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨343102996, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2315945467, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r22362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13190033170 34828517376 :=
  path (face J) hinv route10r22362 (by decide +kernel)

/-- Row (2,10), `t = 22425 + 59049z`: buyer `13227192082 + 34828517376z`. -/
def route10r22425 : Chain :=
  ⟨⟨13227192082, 34828517376⟩, 16,
    [⟨⟨10451114731, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨1548313291, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1741852459, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨3670075954, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r22425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13227192082 34828517376 :=
  path (face J) hinv route10r22425 (by decide +kernel)

/-- Row (2,10), `t = 22502 + 59049z`: buyer `13272608530 + 34828517376z`. -/
def route10r22502 : Chain :=
  ⟨⟨13272608530, 34828517376⟩, 16,
    [⟨⟨3682677403, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨368683570, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2071506034, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨5524016050, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2949468562, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13272608530 34828517376 :=
  path (face J) hinv route10r22502 (by decide +kernel)

/-- Row (2,10), `t = 22557 + 59049z`: buyer `13305048850 + 34828517376z`. -/
def route10r22557 : Chain :=
  ⟨⟨13305048850, 34828517376⟩, 16,
    [⟨⟨5256315595, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2628157771, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨3691678420, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7383356884, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r22557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13305048850 34828517376 :=
  path (face J) hinv route10r22557 (by decide +kernel)

/-- Row (2,10), `t = 22562 + 59049z`: buyer `13307997970 + 34828517376z`. -/
def route10r22562 : Chain :=
  ⟨⟨13307997970, 34828517376⟩, 16,
    [⟨⟨11829331531, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨7384993435, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r22562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13307997970 34828517376 :=
  path (face J) hinv route10r22562 (by decide +kernel)

/-- Row (2,10), `t = 22585 + 59049z`: buyer `13321563922 + 34828517376z`. -/
def route10r22585 : Chain :=
  ⟨⟨13321563922, 34828517376⟩, 16,
    [⟨⟨7017120091, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨462032587, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨97460011, 254803968⟩, true, 20, 20⟩,
     ⟨⟨3696260788, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r22585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13321563922 34828517376 :=
  path (face J) hinv route10r22585 (by decide +kernel)

/-- Row (2,10), `t = 22646 + 59049z`: buyer `13357543186 + 34828517376z`. -/
def route10r22646 : Chain :=
  ⟨⟨13357543186, 34828517376⟩, 16,
    [⟨⟨7412487508, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10858132, 28311552⟩, false, 20, 20⟩,
     ⟨⟨659631691, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨130297618, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2968342930, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13357543186 34828517376 :=
  path (face J) hinv route10r22646 (by decide +kernel)

/-- Row (2,10), `t = 22659 + 59049z`: buyer `13365210898 + 34828517376z`. -/
def route10r22659 : Chain :=
  ⟨⟨13365210898, 34828517376⟩, 16,
    [⟨⟨2640041659, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨4171917682, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7416742546, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r22659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13365210898 34828517376 :=
  path (face J) hinv route10r22659 (by decide +kernel)

/-- Row (2,10), `t = 22750 + 59049z`: buyer `13418884882 + 34828517376z`. -/
def route10r22750 : Chain :=
  ⟨⟨13418884882, 34828517376⟩, 16,
    [⟨⟨7068383803, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1861631947, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7446527794, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r22750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13418884882 34828517376 :=
  path (face J) hinv route10r22750 (by decide +kernel)

/-- Row (2,10), `t = 22763 + 59049z`: buyer `13426552594 + 34828517376z`. -/
def route10r22763 : Chain :=
  ⟨⟨13426552594, 34828517376⟩, 16,
    [⟨⟨11328653746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3725391412, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14552308, 37748736⟩, false, 22, 22⟩,
     ⟨⟨4191065227, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨294684274, 764411904⟩, true, 20, 20⟩,
     ⟨⟨2983678354, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13426552594 34828517376 :=
  path (face J) hinv route10r22763 (by decide +kernel)

/-- Row (2,10), `t = 22932 + 59049z`: buyer `13526232850 + 34828517376z`. -/
def route10r22932 : Chain :=
  ⟨⟨13526232850, 34828517376⟩, 16,
    [⟨⟨3562464619, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13209211, 34012224⟩, false, 6, 6⟩,
     ⟨⟨5629573396, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4749952843, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨7506098290, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r22932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13526232850 34828517376 :=
  path (face J) hinv route10r22932 (by decide +kernel)

/-- Row (2,10), `t = 22961 + 59049z`: buyer `13543337746 + 34828517376z`. -/
def route10r22961 : Chain :=
  ⟨⟨13543337746, 34828517376⟩, 16,
    [⟨⟨6427795060, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨12682558612, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨74311867, 191102976⟩, true, 18, 18⟩,
     ⟨⟨3757795147, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3009630610, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r22961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13543337746 34828517376 :=
  path (face J) hinv route10r22961 (by decide +kernel)

/-- Row (2,10), `t = 23010 + 59049z`: buyer `13572239122 + 34828517376z`. -/
def route10r23010 : Chain :=
  ⟨⟨13572239122, 34828517376⟩, 16,
    [⟨⟨11451576754, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8473082059, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨223411339, 573308928⟩, false, 18, 18⟩,
     ⟨⟨7531628500, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9532217323, 24461180928⟩, true, 25, 25⟩], 16⟩

theorem row10r23010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13572239122 34828517376 :=
  path (face J) hinv route10r23010 (by decide +kernel)

/-- Row (2,10), `t = 23012 + 59049z`: buyer `13573418770 + 34828517376z`. -/
def route10r23012 : Chain :=
  ⟨⟨13573418770, 34828517376⟩, 16,
    [⟨⟨12065261131, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11298423700, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨397210123, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨88268914, 226492416⟩, true, 23, 23⟩,
     ⟨⟨7532283124, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r23012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13573418770 34828517376 :=
  path (face J) hinv route10r23012 (by decide +kernel)

/-- Row (2,10), `t = 23114 + 59049z`: buyer `13633580818 + 34828517376z`. -/
def route10r23114 : Chain :=
  ⟨⟨13633580818, 34828517376⟩, 16,
    [⟨⟨11503333810, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1891417195, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3029684626, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r23114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13633580818 34828517376 :=
  path (face J) hinv route10r23114 (by decide +kernel)

/-- Row (2,10), `t = 23127 + 59049z`: buyer `13641248530 + 34828517376z`. -/
def route10r23127 : Chain :=
  ⟨⟨13641248530, 34828517376⟩, 16,
    [⟨⟨11509803442, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3784961908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5677442866, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r23127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13641248530 34828517376 :=
  path (face J) hinv route10r23127 (by decide +kernel)

/-- Row (2,10), `t = 23181 + 59049z`: buyer `13673099026 + 34828517376z`. -/
def route10r23181 : Chain :=
  ⟨⟨13673099026, 34828517376⟩, 16,
    [⟨⟨5690698939, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7587598258, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7587598708, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5690698930, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7202290843, 18345885696⟩, true, 23, 23⟩], 16⟩

theorem row10r23181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13673099026 34828517376 :=
  path (face J) hinv route10r23181 (by decide +kernel)

/-- Row (2,10), `t = 23195 + 59049z`: buyer `13681356562 + 34828517376z`. -/
def route10r23195 : Chain :=
  ⟨⟨13681356562, 34828517376⟩, 16,
    [⟨⟨11543644594, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7592180923, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9608853979, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9608853835, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3040301458, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r23195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13681356562 34828517376 :=
  path (face J) hinv route10r23195 (by decide +kernel)

/-- Row (2,10), `t = 23230 + 59049z`: buyer `13702000402 + 34828517376z`. -/
def route10r23230 : Chain :=
  ⟨⟨13702000402, 34828517376⟩, 16,
    [⟨⟨3801818395, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1425681883, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨3608757307, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r23230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13702000402 34828517376 :=
  path (face J) hinv route10r23230 (by decide +kernel)

/-- Row (2,10), `t = 23517 + 59049z`: buyer `13871279890 + 34828517376z`. -/
def route10r23517 : Chain :=
  ⟨⟨13871279890, 34828517376⟩, 16,
    [⟨⟨12989657620, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3848787442, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r23517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13871279890 34828517376 :=
  path (face J) hinv route10r23517 (by decide +kernel)

/-- Row (2,10), `t = 23649 + 59049z`: buyer `13949136658 + 34828517376z`. -/
def route10r23649 : Chain :=
  ⟨⟨13949136658, 34828517376⟩, 16,
    [⟨⟨8266155058, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1935194932, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7740779860, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r23649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13949136658 34828517376 :=
  path (face J) hinv route10r23649 (by decide +kernel)

/-- Row (2,10), `t = 23761 + 59049z`: buyer `14015196946 + 34828517376z`. -/
def route10r23761 : Chain :=
  ⟨⟨14015196946, 34828517376⟩, 16,
    [⟨⟨11825322418, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨11666157931, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1944359659, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4374809236, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11666157940, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r23761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14015196946 34828517376 :=
  path (face J) hinv route10r23761 (by decide +kernel)

/-- Row (2,10), `t = 23922 + 59049z`: buyer `14110158610 + 34828517376z`. -/
def route10r23922 : Chain :=
  ⟨⟨14110158610, 34828517376⟩, 16,
    [⟨⟨13213353835, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1957533940, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2936300914, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7830135604, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r23922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14110158610 34828517376 :=
  path (face J) hinv route10r23922 (by decide +kernel)

/-- Row (2,10), `t = 24024 + 59049z`: buyer `14170320658 + 34828517376z`. -/
def route10r24024 : Chain :=
  ⟨⟨14170320658, 34828517376⟩, 16,
    [⟨⟨11956208050, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1965880315, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7863521266, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r24024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14170320658 34828517376 :=
  path (face J) hinv route10r24024 (by decide +kernel)

/-- Row (2,10), `t = 24140 + 59049z`: buyer `14238740242 + 34828517376z`. -/
def route10r24140 : Chain :=
  ⟨⟨14238740242, 34828517376⟩, 16,
    [⟨⟨6757839604, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨3950744635, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3164164498, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r24140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14238740242 34828517376 :=
  path (face J) hinv route10r24140 (by decide +kernel)

/-- Row (2,10), `t = 24286 + 59049z`: buyer `14324854546 + 34828517376z`. -/
def route10r24286 : Chain :=
  ⟨⟨14324854546, 34828517376⟩, 16,
    [⟨⟨7545602395, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨993659563, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7949276596, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r24286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14324854546 34828517376 :=
  path (face J) hinv route10r24286 (by decide +kernel)

/-- Row (2,10), `t = 24388 + 59049z`: buyer `14385016594 + 34828517376z`. -/
def route10r24388 : Chain :=
  ⟨⟨14385016594, 34828517376⟩, 16,
    [⟨⟨12137357746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6735371275, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨315720523, 764411904⟩, false, 20, 20⟩,
     ⟨⟨355185595, 859963392⟩, true, 17, 17⟩,
     ⟨⟨7982662258, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r24388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14385016594 34828517376 :=
  path (face J) hinv route10r24388 (by decide +kernel)

/-- Row (2,10), `t = 24389 + 59049z`: buyer `14385606418 + 34828517376z`. -/
def route10r24389 : Chain :=
  ⟨⟨14385606418, 34828517376⟩, 16,
    [⟨⟨12787205707, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨5987241748, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3991494772, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7577603380, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r24389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14385606418 34828517376 :=
  path (face J) hinv route10r24389 (by decide +kernel)

/-- Row (2,10), `t = 24401 + 59049z`: buyer `14392684306 + 34828517376z`. -/
def route10r24401 : Chain :=
  ⟨⟨14392684306, 34828517376⟩, 16,
    [⟨⟨12143827378, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3993458644, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1996729300, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨631777627, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3198374290, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r24401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14392684306 34828517376 :=
  path (face J) hinv route10r24401 (by decide +kernel)

/-- Row (2,10), `t = 24427 + 59049z`: buyer `14408019730 + 34828517376z`. -/
def route10r24427 : Chain :=
  ⟨⟨14408019730, 34828517376⟩, 16,
    [⟨⟨12156766642, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2529803188, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨11993141035, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨11384114356, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3997713682, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r24427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14408019730 34828517376 :=
  path (face J) hinv route10r24427 (by decide +kernel)

/-- Row (2,10), `t = 24468 + 59049z`: buyer `14432202514 + 34828517376z`. -/
def route10r24468 : Chain :=
  ⟨⟨14432202514, 34828517376⟩, 16,
    [⟨⟨12177170866, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8008847083, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨93853675, 226492416⟩, false, 23, 23⟩,
     ⟨⟨3003317659, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r24468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14432202514 34828517376 :=
  path (face J) hinv route10r24468 (by decide +kernel)

/-- Row (2,10), `t = 24597 + 59049z`: buyer `14508289810 + 34828517376z`. -/
def route10r24597 : Chain :=
  ⟨⟨14508289810, 34828517376⟩, 16,
    [⟨⟨10189635643, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4025535067, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r24597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14508289810 34828517376 :=
  path (face J) hinv route10r24597 (by decide +kernel)

/-- Row (2,10), `t = 24837 + 59049z`: buyer `14649847570 + 34828517376z`. -/
def route10r24837 : Chain :=
  ⟨⟨14649847570, 34828517376⟩, 16,
    [⟨⟨1929198034, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨8129624635, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r24837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14649847570 34828517376 :=
  path (face J) hinv route10r24837 (by decide +kernel)

/-- Row (2,10), `t = 24973 + 59049z`: buyer `14730063634 + 34828517376z`. -/
def route10r24973 : Chain :=
  ⟨⟨14730063634, 34828517376⟩, 16,
    [⟨⟨5172697243, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨68194738, 161243136⟩, true, 13, 13⟩,
     ⟨⟨2586348658, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3879522964, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨4087069426, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r24973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14730063634 34828517376 :=
  path (face J) hinv route10r24973 (by decide +kernel)

/-- Row (2,10), `t = 25139 + 59049z`: buyer `14827974418 + 34828517376z`. -/
def route10r25139 : Chain :=
  ⟨⟨14827974418, 34828517376⟩, 16,
    [⟨⟨12511103410, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4114236187, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨411888178, 967458816⟩, true, 14, 14⟩,
     ⟨⟨7810620274, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨3295105426, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14827974418 34828517376 :=
  path (face J) hinv route10r25139 (by decide +kernel)

/-- Row (2,10), `t = 25155 + 59049z`: buyer `14837411602 + 34828517376z`. -/
def route10r25155 : Chain :=
  ⟨⟨14837411602, 34828517376⟩, 16,
    [⟨⟨12519066034, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5861693467, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1736798059, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨651299275, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨4116854674, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r25155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14837411602 34828517376 :=
  path (face J) hinv route10r25155 (by decide +kernel)

/-- Row (2,10), `t = 25207 + 59049z`: buyer `14868082450 + 34828517376z`. -/
def route10r25207 : Chain :=
  ⟨⟨14868082450, 34828517376⟩, 16,
    [⟨⟨5221164754, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2936905138, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨275334859, 644972544⟩, true, 15, 15⟩,
     ⟨⟨81580699, 191102976⟩, true, 18, 18⟩,
     ⟨⟨8250729490, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r25207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14868082450 34828517376 :=
  path (face J) hinv route10r25207 (by decide +kernel)

/-- Row (2,10), `t = 25317 + 59049z`: buyer `14932963090 + 34828517376z`. -/
def route10r25317 : Chain :=
  ⟨⟨14932963090, 34828517376⟩, 16,
    [⟨⟨12599687602, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5899442203, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4143366802, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2330643835, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r25317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14932963090 34828517376 :=
  path (face J) hinv route10r25317 (by decide +kernel)

/-- Row (2,10), `t = 25560 + 59049z`: buyer `15076290322 + 34828517376z`. -/
def route10r25560 : Chain :=
  ⟨⟨15076290322, 34828517376⟩, 16,
    [⟨⟨8366270068, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1176506731, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3137351275, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r25560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15076290322 34828517376 :=
  path (face J) hinv route10r25560 (by decide +kernel)

/-- Row (2,10), `t = 25562 + 59049z`: buyer `15077469970 + 34828517376z`. -/
def route10r25562 : Chain :=
  ⟨⟨15077469970, 34828517376⟩, 16,
    [⟨⟨8366924683, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨418818610, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2353197556, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨882449074, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨3350548882, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15077469970 34828517376 :=
  path (face J) hinv route10r25562 (by decide +kernel)

/-- Row (2,10), `t = 25652 + 59049z`: buyer `15130554130 + 34828517376z`. -/
def route10r25652 : Chain :=
  ⟨⟨15130554130, 34828517376⟩, 16,
    [⟨⟨12766405042, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8396382619, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5977502866, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3362345362, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15130554130 34828517376 :=
  path (face J) hinv route10r25652 (by decide +kernel)

/-- Row (2,10), `t = 25668 + 59049z`: buyer `15139991314 + 34828517376z`. -/
def route10r25668 : Chain :=
  ⟨⟨15139991314, 34828517376⟩, 16,
    [⟨⟨11962462267, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨10633299796, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4725911188, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11682091, 26873856⟩, true, 12, 12⟩,
     ⟨⟨8401619602, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1181477755, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r25668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15139991314 34828517376 :=
  path (face J) hinv route10r25668 (by decide +kernel)

/-- Row (2,10), `t = 25679 + 59049z`: buyer `15146479378 + 34828517376z`. -/
def route10r25679 : Chain :=
  ⟨⟨15146479378, 34828517376⟩, 16,
    [⟨⟨4202610004, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3151957780, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨98498674, 226492416⟩, false, 23, 23⟩,
     ⟨⟨221622004, 509607936⟩, false, 21, 21⟩,
     ⟨⟨3365884306, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15146479378 34828517376 :=
  path (face J) hinv route10r25679 (by decide +kernel)

/-- Row (2,10), `t = 25751 + 59049z`: buyer `15188946706 + 34828517376z`. -/
def route10r25751 : Chain :=
  ⟨⟨15188946706, 34828517376⟩, 16,
    [⟨⟨8428786354, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨666730171, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3375321490, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15188946706 34828517376 :=
  path (face J) hinv route10r25751 (by decide +kernel)

/-- Row (2,10), `t = 25883 + 59049z`: buyer `15266803474 + 34828517376z`. -/
def route10r25883 : Chain :=
  ⟨⟨15266803474, 34828517376⟩, 16,
    [⟨⟨13570491979, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨4765495060, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1340295508, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨4235995666, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r25883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15266803474 34828517376 :=
  path (face J) hinv route10r25883 (by decide +kernel)

/-- Row (2,10), `t = 25913 + 59049z`: buyer `15284498194 + 34828517376z`. -/
def route10r25913 : Chain :=
  ⟨⟨15284498194, 34828517376⟩, 16,
    [⟨⟨7254166132, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨2120452660, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨167731156, 382205952⟩, true, 19, 19⟩,
     ⟨⟨9542036692, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3396555154, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r25913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15284498194 34828517376 :=
  path (face J) hinv route10r25913 (by decide +kernel)

/-- Row (2,10), `t = 26019 + 59049z`: buyer `15347019538 + 34828517376z`. -/
def route10r26019 : Chain :=
  ⟨⟨15347019538, 34828517376⟩, 16,
    [⟨⟨12949047730, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6387379156, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15789115, 35831808⟩, true, 14, 14⟩,
     ⟨⟨8516505547, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r26019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15347019538 34828517376 :=
  path (face J) hinv route10r26019 (by decide +kernel)

/-- Row (2,10), `t = 26030 + 59049z`: buyer `15353507602 + 34828517376z`. -/
def route10r26030 : Chain :=
  ⟨⟨15353507602, 34828517376⟩, 16,
    [⟨⟨2130026491, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6390079579, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3411890578, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r26030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15353507602 34828517376 :=
  path (face J) hinv route10r26030 (by decide +kernel)

/-- Row (2,10), `t = 26039 + 59049z`: buyer `15358816018 + 34828517376z`. -/
def route10r26039 : Chain :=
  ⟨⟨15358816018, 34828517376⟩, 16,
    [⟨⟨12959001010, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4261525876, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3595662811, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8888203, 20155392⟩, false, 10, 10⟩,
     ⟨⟨1348373323, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3413070226, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r26039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15358816018 34828517376 :=
  path (face J) hinv route10r26039 (by decide +kernel)

/-- Row (2,10), `t = 26053 + 59049z`: buyer `15367073554 + 34828517376z`. -/
def route10r26053 : Chain :=
  ⟨⟨15367073554, 34828517376⟩, 16,
    [⟨⟨12965968306, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1349098363, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4263817051, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r26053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15367073554 34828517376 :=
  path (face J) hinv route10r26053 (by decide +kernel)

/-- Row (2,10), `t = 26202 + 59049z`: buyer `15454957330 + 34828517376z`. -/
def route10r26202 : Chain :=
  ⟨⟨15454957330, 34828517376⟩, 16,
    [⟨⟨6105662155, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8576403355, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r26202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15454957330 34828517376 :=
  path (face J) hinv route10r26202 (by decide +kernel)

/-- Row (2,10), `t = 26561 + 59049z`: buyer `15666704146 + 34828517376z`. -/
def route10r26561 : Chain :=
  ⟨⟨15666704146, 34828517376⟩, 16,
    [⟨⟨8693907796, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5501613844, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨6520431115, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨96708043, 214990848⟩, true, 15, 15⟩,
     ⟨⟨3481489810, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r26561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15666704146 34828517376 :=
  path (face J) hinv route10r26561 (by decide +kernel)

/-- Row (2,10), `t = 26580 + 59049z`: buyer `15677910802 + 34828517376z`. -/
def route10r26580 : Chain :=
  ⟨⟨15677910802, 34828517376⟩, 16,
    [⟨⟨13228237234, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4645306900, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2175031666, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨183725515, 408146688⟩, false, 8, 8⟩,
     ⟨⟨2322653428, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨5505548923, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r26580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15677910802 34828517376 :=
  path (face J) hinv route10r26580 (by decide +kernel)

/-- Row (2,10), `t = 26657 + 59049z`: buyer `15723327250 + 34828517376z`. -/
def route10r26657 : Chain :=
  ⟨⟨15723327250, 34828517376⟩, 16,
    [⟨⟨13976290891, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨690187195, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2329381810, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8725329595, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r26657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15723327250 34828517376 :=
  path (face J) hinv route10r26657 (by decide +kernel)

/-- Row (2,10), `t = 26921 + 59049z`: buyer `15879040786 + 34828517376z`. -/
def route10r26921 : Chain :=
  ⟨⟨15879040786, 34828517376⟩, 16,
    [⟨⟨13397940658, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8811739540, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3304402507, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨826100596, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨3528675730, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r26921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15879040786 34828517376 :=
  path (face J) hinv route10r26921 (by decide +kernel)

/-- Row (2,10), `t = 26930 + 59049z`: buyer `15884349202 + 34828517376z`. -/
def route10r26930 : Chain :=
  ⟨⟨15884349202, 34828517376⟩, 16,
    [⟨⟨8814685339, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3529855378, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r26930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15884349202 34828517376 :=
  path (face J) hinv route10r26930 (by decide +kernel)

/-- Row (2,10), `t = 27027 + 59049z`: buyer `15941562130 + 34828517376z`. -/
def route10r27027 : Chain :=
  ⟨⟨15941562130, 34828517376⟩, 16,
    [⟨⟨13450693042, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨14928358123, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨14928358132, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4423217275, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1105804306, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r27027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15941562130 34828517376 :=
  path (face J) hinv route10r27027 (by decide +kernel)

/-- Row (2,10), `t = 27050 + 59049z`: buyer `15955128082 + 34828517376z`. -/
def route10r27050 : Chain :=
  ⟨⟨15955128082, 34828517376⟩, 16,
    [⟨⟨13462139314, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4426981291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11205796402, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r27050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15955128082 34828517376 :=
  path (face J) hinv route10r27050 (by decide +kernel)

/-- Row (2,10), `t = 27205 + 59049z`: buyer `16046550802 + 34828517376z`. -/
def route10r27205 : Chain :=
  ⟨⟨16046550802, 34828517376⟩, 16,
    [⟨⟨13539277234, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1113086962, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6678521803, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3169689364, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3756668500, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r27205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16046550802 34828517376 :=
  path (face J) hinv route10r27205 (by decide +kernel)

/-- Row (2,10), `t = 27389 + 59049z`: buyer `16155078418 + 34828517376z`. -/
def route10r27389 : Chain :=
  ⟨⟨16155078418, 34828517376⟩, 16,
    [⟨⟨8964920818, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13447381195, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2241230194, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3361845268, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3590017426, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r27389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16155078418 34828517376 :=
  path (face J) hinv route10r27389 (by decide +kernel)

/-- Row (2,10), `t = 27929 + 59049z`: buyer `16473583378 + 34828517376z`. -/
def route10r27929 : Chain :=
  ⟨⟨16473583378, 34828517376⟩, 16,
    [⟨⟨9141668443, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3660796306, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r27929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16473583378 34828517376 :=
  path (face J) hinv route10r27929 (by decide +kernel)

/-- Row (2,10), `t = 27947 + 59049z`: buyer `16484200210 + 34828517376z`. -/
def route10r27947 : Chain :=
  ⟨⟨16484200210, 34828517376⟩, 16,
    [⟨⟨13721340052, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9147560050, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5145502420, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3859126804, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3663155602, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r27947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16484200210 34828517376 :=
  path (face J) hinv route10r27947 (by decide +kernel)

/-- Row (2,10), `t = 27983 + 59049z`: buyer `16505433874 + 34828517376z`. -/
def route10r27983 : Chain :=
  ⟨⟨16505433874, 34828517376⟩, 16,
    [⟨⟨13926459826, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7728195826, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨458484274, 967458816⟩, true, 14, 14⟩,
     ⟨⟨11592293851, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2289835828, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨724518388, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3434753467, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3667874194, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r27983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16505433874 34828517376 :=
  path (face J) hinv route10r27983 (by decide +kernel)

/-- Row (2,10), `t = 28113 + 59049z`: buyer `16582110994 + 34828517376z`. -/
def route10r28113 : Chain :=
  ⟨⟨16582110994, 34828517376⟩, 16,
    [⟨⟨13991156146, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9201893554, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2300473387, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11646146539, 24461180928⟩, true, 25, 25⟩], 16⟩

theorem row10r28113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16582110994 34828517376 :=
  path (face J) hinv route10r28113 (by decide +kernel)

/-- Row (2,10), `t = 28186 + 59049z`: buyer `16625168146 + 34828517376z`. -/
def route10r28186 : Chain :=
  ⟨⟨16625168146, 34828517376⟩, 16,
    [⟨⟨14027485618, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2306446804, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3459670228, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7388963668, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨76968370, 161243136⟩, false, 13, 13⟩,
     ⟨⟨6567967666, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4378645108, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r28186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16625168146 34828517376 :=
  path (face J) hinv route10r28186 (by decide +kernel)

/-- Row (2,10), `t = 28208 + 59049z`: buyer `16638144274 + 34828517376z`. -/
def route10r28208 : Chain :=
  ⟨⟨16638144274, 34828517376⟩, 16,
    [⟨⟨9232988050, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1460687563, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨3697365394, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r28208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16638144274 34828517376 :=
  path (face J) hinv route10r28208 (by decide +kernel)

/-- Row (2,10), `t = 28235 + 59049z`: buyer `16654069522 + 34828517376z`. -/
def route10r28235 : Chain :=
  ⟨⟨16654069522, 34828517376⟩, 16,
    [⟨⟨4620912715, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3465684658, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2310456331, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3700904338, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r28235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16654069522 34828517376 :=
  path (face J) hinv route10r28235 (by decide +kernel)

/-- Row (2,10), `t = 28298 + 59049z`: buyer `16691228434 + 34828517376z`. -/
def route10r28298 : Chain :=
  ⟨⟨16691228434, 34828517376⟩, 16,
    [⟨⟨14083223986, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1157805748, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨289451476, 603979776⟩, true, 26, 26⟩,
     ⟨⟨144725716, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3709161874, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r28298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16691228434 34828517376 :=
  path (face J) hinv route10r28298 (by decide +kernel)

/-- Row (2,10), `t = 28483 + 59049z`: buyer `16800345874 + 34828517376z`. -/
def route10r28483 : Chain :=
  ⟨⟨16800345874, 34828517376⟩, 16,
    [⟨⟨14175291826, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3496124404, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1165374802, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r28483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16800345874 34828517376 :=
  path (face J) hinv route10r28483 (by decide +kernel)

/-- Row (2,10), `t = 28508 + 59049z`: buyer `16815091474 + 34828517376z`. -/
def route10r28508 : Chain :=
  ⟨⟨16815091474, 34828517376⟩, 16,
    [⟨⟨4665590587, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨874798219, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11809776178, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r28508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16815091474 34828517376 :=
  path (face J) hinv route10r28508 (by decide +kernel)

/-- Row (2,10), `t = 29144 + 59049z`: buyer `17190219538 + 34828517376z`. -/
def route10r29144 : Chain :=
  ⟨⟨17190219538, 34828517376⟩, 16,
    [⟨⟨2384837650, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1273349620, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨226628875, 459165024⟩, false, 5, 5⟩,
     ⟨⟨2263732651, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨3820048786, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r29144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17190219538 34828517376 :=
  path (face J) hinv route10r29144 (by decide +kernel)

/-- Row (2,10), `t = 29522 + 59049z`: buyer `17413173010 + 34828517376z`. -/
def route10r29522 : Chain :=
  ⟨⟨17413173010, 34828517376⟩, 16,
    [⟨⟨8264455156, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨16306437268, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4831537042, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨150985522, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3869594002, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r29522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17413173010 34828517376 :=
  path (face J) hinv route10r29522 (by decide +kernel)

/-- Row (2,10), `t = 29570 + 59049z`: buyer `17441484562 + 34828517376z`. -/
def route10r29570 : Chain :=
  ⟨⟨17441484562, 34828517376⟩, 16,
    [⟨⟨10335694555, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨7259088628, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨9678784843, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10888632946, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r29570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17441484562 34828517376 :=
  path (face J) hinv route10r29570 (by decide +kernel)

/-- Row (2,10), `t = 29873 + 59049z`: buyer `17620201234 + 34828517376z`. -/
def route10r29873 : Chain :=
  ⟨⟨17620201234, 34828517376⟩, 16,
    [⟨⟨4888979947, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3915600274, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r29873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17620201234 34828517376 :=
  path (face J) hinv route10r29873 (by decide +kernel)

/-- Row (2,10), `t = 29875 + 59049z`: buyer `17621380882 + 34828517376z`. -/
def route10r29875 : Chain :=
  ⟨⟨17621380882, 34828517376⟩, 16,
    [⟨⟨9282044251, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2750235346, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4641022171, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4889307259, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r29875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17621380882 34828517376 :=
  path (face J) hinv route10r29875 (by decide +kernel)

/-- Row (2,10), `t = 30114 + 59049z`: buyer `17762348818 + 34828517376z`. -/
def route10r30114 : Chain :=
  ⟨⟨17762348818, 34828517376⟩, 16,
    [⟨⟨9856841707, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r30114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17762348818 34828517376 :=
  path (face J) hinv route10r30114 (by decide +kernel)

/-- Row (2,10), `t = 30251 + 59049z`: buyer `17843154706 + 34828517376z`. -/
def route10r30251 : Chain :=
  ⟨⟨17843154706, 34828517376⟩, 16,
    [⟨⟨4950841618, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨97904827, 191102976⟩, true, 18, 18⟩,
     ⟨⟨2784848491, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4177272340, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3965145490, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r30251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17843154706 34828517376 :=
  path (face J) hinv route10r30251 (by decide +kernel)

/-- Row (2,10), `t = 30510 + 59049z`: buyer `17995919122 + 34828517376z`. -/
def route10r30510 : Chain :=
  ⟨⟨17995919122, 34828517376⟩, 16,
    [⟨⟨16852145563, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4993228315, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r30510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17995919122 34828517376 :=
  path (face J) hinv route10r30510 (by decide +kernel)

/-- Row (2,10), `t = 30665 + 59049z`: buyer `18087341842 + 34828517376z`. -/
def route10r30665 : Chain :=
  ⟨⟨18087341842, 34828517376⟩, 16,
    [⟨⟨2509297435, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨502426162, 967458816⟩, true, 14, 14⟩,
     ⟨⟨10037189746, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4019409298, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r30665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18087341842 34828517376 :=
  path (face J) hinv route10r30665 (by decide +kernel)

/-- Row (2,10), `t = 30692 + 59049z`: buyer `18103267090 + 34828517376z`. -/
def route10r30692 : Chain :=
  ⟨⟨18103267090, 34828517376⟩, 16,
    [⟨⟨5023013563, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4022948242, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r30692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18103267090 34828517376 :=
  path (face J) hinv route10r30692 (by decide +kernel)

/-- Row (2,10), `t = 30971 + 59049z`: buyer `18267827986 + 34828517376z`. -/
def route10r30971 : Chain :=
  ⟨⟨18267827986, 34828517376⟩, 16,
    [⟨⟨15413479858, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5068673362, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9622559602, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨4059517330, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r30971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18267827986 34828517376 :=
  path (face J) hinv route10r30971 (by decide +kernel)

/-- Row (2,10), `t = 31193 + 59049z`: buyer `18398768914 + 34828517376z`. -/
def route10r31193 : Chain :=
  ⟨⟨18398768914, 34828517376⟩, 16,
    [⟨⟨16354461259, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨37857547, 71663616⟩, true, 15, 15⟩,
     ⟨⟨638125588, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨957188404, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨9691532596, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r31193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18398768914 34828517376 :=
  path (face J) hinv route10r31193 (by decide +kernel)

/-- Row (2,10), `t = 31206 + 59049z`: buyer `18406436626 + 34828517376z`. -/
def route10r31206 : Chain :=
  ⟨⟨18406436626, 34828517376⟩, 16,
    [⟨⟨15530430898, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2872761940, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1276783147, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨113619979, 214990848⟩, false, 15, 15⟩,
     ⟨⟨10214264683, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r31206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18406436626 34828517376 :=
  path (face J) hinv route10r31206 (by decide +kernel)

/-- Row (2,10), `t = 31228 + 59049z`: buyer `18419412754 + 34828517376z`. -/
def route10r31228 : Chain :=
  ⟨⟨18419412754, 34828517376⟩, 16,
    [⟨⟨15541379506, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5749574347, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3833049403, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨5110732756, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r31228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18419412754 34828517376 :=
  path (face J) hinv route10r31228 (by decide +kernel)

/-- Row (2,10), `t = 31284 + 59049z`: buyer `18452442898 + 34828517376z`. -/
def route10r31284 : Chain :=
  ⟨⟨18452442898, 34828517376⟩, 16,
    [⟨⟨11519769259, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7679845684, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨607487851, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨2559948724, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r31284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18452442898 34828517376 :=
  path (face J) hinv route10r31284 (by decide +kernel)

/-- Row (2,10), `t = 31570 + 59049z`: buyer `18621132562 + 34828517376z`. -/
def route10r31570 : Chain :=
  ⟨⟨18621132562, 34828517376⟩, 16,
    [⟨⟨10333405675, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r31570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18621132562 34828517376 :=
  path (face J) hinv route10r31570 (by decide +kernel)

/-- Row (2,10), `t = 31588 + 59049z`: buyer `18631749394 + 34828517376z`. -/
def route10r31588 : Chain :=
  ⟨⟨18631749394, 34828517376⟩, 16,
    [⟨⟨15720538546, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5169648628, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4907127412, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r31588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18631749394 34828517376 :=
  path (face J) hinv route10r31588 (by decide +kernel)

/-- Row (2,10), `t = 31612 + 59049z`: buyer `18645905170 + 34828517376z`. -/
def route10r31612 : Chain :=
  ⟨⟨18645905170, 34828517376⟩, 16,
    [⟨⟨15732482482, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨646697044, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨236827, 442368⟩, false, 14, 14⟩,
     ⟨⟨13095618004, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨460392724, 859963392⟩, false, 17, 17⟩,
     ⟨⟨11640546802, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r31612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18645905170 34828517376 :=
  path (face J) hinv route10r31612 (by decide +kernel)

/-- Row (2,10), `t = 31781 + 59049z`: buyer `18745585426 + 34828517376z`. -/
def route10r31781 : Chain :=
  ⟨⟨18745585426, 34828517376⟩, 16,
    [⟨⟨15816587698, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2600617042, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15603702292, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2600616907, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4165685650, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r31781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18745585426 34828517376 :=
  path (face J) hinv route10r31781 (by decide +kernel)

/-- Row (2,10), `t = 31929 + 59049z`: buyer `18832879378 + 34828517376z`. -/
def route10r31929 : Chain :=
  ⟨⟨18832879378, 34828517376⟩, 16,
    [⟨⟨15890241970, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10450910107, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1240024978, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨5580112402, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9920199835, 18345885696⟩, true, 23, 23⟩], 16⟩

theorem row10r31929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18832879378 34828517376 :=
  path (face J) hinv route10r31929 (by decide +kernel)

/-- Row (2,10), `t = 32307 + 59049z`: buyer `19055832850 + 34828517376z`. -/
def route10r32307 : Chain :=
  ⟨⟨19055832850, 34828517376⟩, 16,
    [⟨⟨15056460523, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨3345880114, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨58814299, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2643658363, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r32307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19055832850 34828517376 :=
  path (face J) hinv route10r32307 (by decide +kernel)

/-- Row (2,10), `t = 32465 + 59049z`: buyer `19149025042 + 34828517376z`. -/
def route10r32465 : Chain :=
  ⟨⟨19149025042, 34828517376⟩, 16,
    [⟨⟨2656587124, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2241495316, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨5977320850, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4255338898, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r32465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19149025042 34828517376 :=
  path (face J) hinv route10r32465 (by decide +kernel)

/-- Row (2,10), `t = 32474 + 59049z`: buyer `19154333458 + 34828517376z`. -/
def route10r32474 : Chain :=
  ⟨⟨19154333458, 34828517376⟩, 16,
    [⟨⟨11957956075, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨532064818, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2989489042, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2657323540, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4256518546, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r32474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19154333458 34828517376 :=
  path (face J) hinv route10r32474 (by decide +kernel)

/-- Row (2,10), `t = 32605 + 59049z`: buyer `19231600402 + 34828517376z`. -/
def route10r32605 : Chain :=
  ⟨⟨19231600402, 34828517376⟩, 16,
    [⟨⟨16226662834, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3376741906, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5336085979, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6003096724, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨15195338587, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r32605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19231600402 34828517376 :=
  path (face J) hinv route10r32605 (by decide +kernel)

/-- Row (2,10), `t = 32663 + 59049z`: buyer `19265810194 + 34828517376z`. -/
def route10r32663 : Chain :=
  ⟨⟨19265810194, 34828517376⟩, 16,
    [⟨⟨16255527346, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10691155954, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨535161394, 967458816⟩, true, 14, 14⟩,
     ⟨⟨1902796075, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨7611184306, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4281291154, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r32663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19265810194 34828517376 :=
  path (face J) hinv route10r32663 (by decide +kernel)

/-- Row (2,10), `t = 32749 + 59049z`: buyer `19316535058 + 34828517376z`. -/
def route10r32749 : Chain :=
  ⟨⟨19316535058, 34828517376⟩, 16,
    [⟨⟨10719304660, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5087482516, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨12059217739, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r32749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19316535058 34828517376 :=
  path (face J) hinv route10r32749 (by decide +kernel)

/-- Row (2,10), `t = 32799 + 59049z`: buyer `19346026258 + 34828517376z`. -/
def route10r32799 : Chain :=
  ⟨⟨19346026258, 34828517376⟩, 16,
    [⟨⟨5095249714, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5367835099, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16103505268, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r32799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19346026258 34828517376 :=
  path (face J) hinv route10r32799 (by decide +kernel)

/-- Row (2,10), `t = 32866 + 59049z`: buyer `19385544466 + 34828517376z`. -/
def route10r32866 : Chain :=
  ⟨⟨19385544466, 34828517376⟩, 16,
    [⟨⟨16356553138, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨18153449947, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5378799979, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12102299956, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨141823828, 254803968⟩, true, 20, 20⟩,
     ⟨⟨5378799988, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r32866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19385544466 34828517376 :=
  path (face J) hinv route10r32866 (by decide +kernel)

/-- Row (2,10), `t = 33066 + 59049z`: buyer `19503509266 + 34828517376z`. -/
def route10r33066 : Chain :=
  ⟨⟨19503509266, 34828517376⟩, 16,
    [⟨⟨16456085938, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5411531026, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r33066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19503509266 34828517376 :=
  path (face J) hinv route10r33066 (by decide +kernel)

/-- Row (2,10), `t = 33113 + 59049z`: buyer `19531230994 + 34828517376z`. -/
def route10r33113 : Chain :=
  ⟨⟨19531230994, 34828517376⟩, 16,
    [⟨⟨10838445652, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3048312754, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4340273554, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r33113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19531230994 34828517376 :=
  path (face J) hinv route10r33113 (by decide +kernel)

/-- Row (2,10), `t = 33172 + 59049z`: buyer `19566030610 + 34828517376z`. -/
def route10r33172 : Chain :=
  ⟨⟨19566030610, 34828517376⟩, 16,
    [⟨⟨9161232436, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2714439259, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3053744146, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r33172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19566030610 34828517376 :=
  path (face J) hinv route10r33172 (by decide +kernel)

/-- Row (2,10), `t = 33193 + 59049z`: buyer `19578416914 + 34828517376z`. -/
def route10r33193 : Chain :=
  ⟨⟨19578416914, 34828517376⟩, 16,
    [⟨⟨2716157620, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5665051, 10077696⟩, false, 9, 9⟩,
     ⟨⟨5156455483, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r33193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19578416914 34828517376 :=
  path (face J) hinv route10r33193 (by decide +kernel)

/-- Row (2,10), `t = 33207 + 59049z`: buyer `19586674450 + 34828517376z`. -/
def route10r33207 : Chain :=
  ⟨⟨19586674450, 34828517376⟩, 16,
    [⟨⟨11606918194, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2901729547, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1528483051, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨10869212827, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r33207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19586674450 34828517376 :=
  path (face J) hinv route10r33207 (by decide +kernel)

/-- Row (2,10), `t = 33657 + 59049z`: buyer `19852095250 + 34828517376z`. -/
def route10r33657 : Chain :=
  ⟨⟨19852095250, 34828517376⟩, 16,
    [⟨⟨16750205362, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4647586996, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨11016502516, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r33657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19852095250 34828517376 :=
  path (face J) hinv route10r33657 (by decide +kernel)

/-- Row (2,10), `t = 33669 + 59049z`: buyer `19859173138 + 34828517376z`. -/
def route10r33669 : Chain :=
  ⟨⟨19859173138, 34828517376⟩, 16,
    [⟨⟨10460799019, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨86097106, 150994944⟩, false, 24, 24⟩,
     ⟨⟨4649244427, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9298488907, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1377553780, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r33669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19859173138 34828517376 :=
  path (face J) hinv route10r33669 (by decide +kernel)

/-- Row (2,10), `t = 33748 + 59049z`: buyer `19905769234 + 34828517376z`. -/
def route10r33748 : Chain :=
  ⟨⟨19905769234, 34828517376⟩, 16,
    [⟨⟨9447464692, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5242671730, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨64724338, 113246208⟩, true, 22, 22⟩,
     ⟨⟨11046287764, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r33748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19905769234 34828517376 :=
  path (face J) hinv route10r33748 (by decide +kernel)

/-- Row (2,10), `t = 33876 + 59049z`: buyer `19981266706 + 34828517376z`. -/
def route10r33876 : Chain :=
  ⟨⟨19981266706, 34828517376⟩, 16,
    [⟨⟨16859193778, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4677827410, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨346505716, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2772045874, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r33876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19981266706 34828517376 :=
  path (face J) hinv route10r33876 (by decide +kernel)

/-- Row (2,10), `t = 33896 + 59049z`: buyer `19993063186 + 34828517376z`. -/
def route10r33896 : Chain :=
  ⟨⟨19993063186, 34828517376⟩, 16,
    [⟨⟨9488895220, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨18722356372, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨109701307, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1386841204, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4442902930, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r33896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19993063186 34828517376 :=
  path (face J) hinv route10r33896 (by decide +kernel)

/-- Row (2,10), `t = 33930 + 59049z`: buyer `20013117202 + 34828517376z`. -/
def route10r33930 : Chain :=
  ⟨⟨20013117202, 34828517376⟩, 16,
    [⟨⟨15812833339, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨11105858251, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2776464523, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11105858260, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r33930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20013117202 34828517376 :=
  path (face J) hinv route10r33930 (by decide +kernel)

/-- Row (2,10), `t = 33932 + 59049z`: buyer `20014296850 + 34828517376z`. -/
def route10r33932 : Chain :=
  ⟨⟨20014296850, 34828517376⟩, 16,
    [⟨⟨9498972916, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨11106512875, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4164942331, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4447621522, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r33932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20014296850 34828517376 :=
  path (face J) hinv route10r33932 (by decide +kernel)

/-- Row (2,10), `t = 34229 + 59049z`: buyer `20189474578 + 34828517376z`. -/
def route10r34229 : Chain :=
  ⟨⟨20189474578, 34828517376⟩, 16,
    [⟨⟨5601862036, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨498505492, 859963392⟩, false, 17, 17⟩,
     ⟨⟨8402792500, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4486549906, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r34229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20189474578 34828517376 :=
  path (face J) hinv route10r34229 (by decide +kernel)

/-- Row (2,10), `t = 34571 + 59049z`: buyer `20391194386 + 34828517376z`. -/
def route10r34571 : Chain :=
  ⟨⟨20391194386, 34828517376⟩, 16,
    [⟨⟨11315664235, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4531376530, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r34571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20391194386 34828517376 :=
  path (face J) hinv route10r34571 (by decide +kernel)

/-- Row (2,10), `t = 34605 + 59049z`: buyer `20411248402 + 34828517376z`. -/
def route10r34605 : Chain :=
  ⟨⟨20411248402, 34828517376⟩, 16,
    [⟨⟨17221990834, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12742641883, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨55997938, 95551488⟩, true, 17, 17⟩,
     ⟨⟨5663396395, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r34605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20411248402 34828517376 :=
  path (face J) hinv route10r34605 (by decide +kernel)

/-- Row (2,10), `t = 34658 + 59049z`: buyer `20442509074 + 34828517376z`. -/
def route10r34658 : Chain :=
  ⟨⟨20442509074, 34828517376⟩, 16,
    [⟨⟨18171119179, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6381078706, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1063513108, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11344140244, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r34658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20442509074 34828517376 :=
  path (face J) hinv route10r34658 (by decide +kernel)

/-- Row (2,10), `t = 34890 + 59049z`: buyer `20579348242 + 34828517376z`. -/
def route10r34890 : Chain :=
  ⟨⟨20579348242, 34828517376⟩, 16,
    [⟨⟨4065056443, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨5710038004, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨571648564, 967458816⟩, false, 14, 14⟩,
     ⟨⟨5710038139, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5710038130, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r34890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20579348242 34828517376 :=
  path (face J) hinv route10r34890 (by decide +kernel)

/-- Row (2,10), `t = 35027 + 59049z`: buyer `20660154130 + 34828517376z`. -/
def route10r35027 : Chain :=
  ⟨⟨20660154130, 34828517376⟩, 16,
    [⟨⟨18364581451, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11464917787, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r35027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20660154130 34828517376 :=
  path (face J) hinv route10r35027 (by decide +kernel)

/-- Row (2,10), `t = 35124 + 59049z`: buyer `20717367058 + 34828517376z`. -/
def route10r35124 : Chain :=
  ⟨⟨20717367058, 34828517376⟩, 16,
    [⟨⟨12276958258, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨11496666898, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r35124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20717367058 34828517376 :=
  path (face J) hinv route10r35124 (by decide +kernel)

/-- Row (2,10), `t = 35295 + 59049z`: buyer `20818226962 + 34828517376z`. -/
def route10r35295 : Chain :=
  ⟨⟨20818226962, 34828517376⟩, 16,
    [⟨⟨4112242363, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨361019890, 603979776⟩, true, 26, 26⟩,
     ⟨⟨114228955, 191102976⟩, true, 18, 18⟩,
     ⟨⟨11552636980, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r35295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20818226962 34828517376 :=
  path (face J) hinv route10r35295 (by decide +kernel)

/-- Row (2,10), `t = 35477 + 59049z`: buyer `20925574930 + 34828517376z`. -/
def route10r35477 : Chain :=
  ⟨⟨20925574930, 34828517376⟩, 16,
    [⟨⟨18600511051, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨17418310228, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5382091, 8957952⟩, true, 12, 12⟩,
     ⟨⟨11612207476, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r35477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20925574930 34828517376 :=
  path (face J) hinv route10r35477 (by decide +kernel)

/-- Row (2,10), `t = 35569 + 59049z`: buyer `20979838738 + 34828517376z`. -/
def route10r35569 : Chain :=
  ⟨⟨20979838738, 34828517376⟩, 16,
    [⟨⟨17701738930, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨11642320027, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨19646415019, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2455801876, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨6070555, 10077696⟩, false, 9, 9⟩,
     ⟨⟨6548805019, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r35569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20979838738 34828517376 :=
  path (face J) hinv route10r35569 (by decide +kernel)

/-- Row (2,10), `t = 35800 + 59049z`: buyer `21116088082 + 34828517376z`. -/
def route10r35800 : Chain :=
  ⟨⟨21116088082, 34828517376⟩, 16,
    [⟨⟨17576893108, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5858964370, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r35800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21116088082 34828517376 :=
  path (face J) hinv route10r35800 (by decide +kernel)

/-- Row (2,10), `t = 35858 + 59049z`: buyer `21150297874 + 34828517376z`. -/
def route10r35858 : Chain :=
  ⟨⟨21150297874, 34828517376⟩, 16,
    [⟨⟨17845563826, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3301006708, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨11736912754, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨587508274, 967458816⟩, false, 14, 14⟩,
     ⟨⟨8355673234, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4700066194, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r35858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21150297874 34828517376 :=
  path (face J) hinv route10r35858 (by decide +kernel)

/-- Row (2,10), `t = 35930 + 59049z`: buyer `21192765202 + 34828517376z`. -/
def route10r35930 : Chain :=
  ⟨⟨21192765202, 34828517376⟩, 16,
    [⟨⟨11760479092, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨183757483, 301989888⟩, false, 25, 25⟩,
     ⟨⟨4709503378, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r35930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21192765202 34828517376 :=
  path (face J) hinv route10r35930 (by decide +kernel)

/-- Row (2,10), `t = 35956 + 59049z`: buyer `21208100626 + 34828517376z`. -/
def route10r35956 : Chain :=
  ⟨⟨21208100626, 34828517376⟩, 16,
    [⟨⟨17894334898, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5884494580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9930084715, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨523656811, 859963392⟩, true, 17, 17⟩,
     ⟨⟨4413370987, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8826741874, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r35956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21208100626 34828517376 :=
  path (face J) hinv route10r35956 (by decide +kernel)

/-- Row (2,10), `t = 35982 + 59049z`: buyer `21223436050 + 34828517376z`. -/
def route10r35982 : Chain :=
  ⟨⟨21223436050, 34828517376⟩, 16,
    [⟨⟨17907274162, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨17666248843, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1104140530, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5888749618, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r35982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21223436050 34828517376 :=
  path (face J) hinv route10r35982 (by decide +kernel)

/-- Row (2,10), `t = 36479 + 59049z`: buyer `21516578578 + 34828517376z`. -/
def route10r36479 : Chain :=
  ⟨⟨21516578578, 34828517376⟩, 16,
    [⟨⟨18154613170, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨11940172507, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨186565195, 301989888⟩, true, 25, 25⟩,
     ⟨⟨78707188, 127401984⟩, false, 19, 19⟩,
     ⟨⟨4781461906, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r36479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21516578578 34828517376 :=
  path (face J) hinv route10r36479 (by decide +kernel)

/-- Row (2,10), `t = 36483 + 59049z`: buyer `21518937874 + 34828517376z`. -/
def route10r36483 : Chain :=
  ⟨⟨21518937874, 34828517376⟩, 16,
    [⟨⟨18156603826, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨11941481746, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11941481755, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r36483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21518937874 34828517376 :=
  path (face J) hinv route10r36483 (by decide +kernel)

/-- Row (2,10), `t = 36528 + 59049z`: buyer `21545479954 + 34828517376z`. -/
def route10r36528 : Chain :=
  ⟨⟨21545479954, 34828517376⟩, 16,
    [⟨⟨12767691826, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨236438731, 382205952⟩, true, 19, 19⟩,
     ⟨⟨3191922964, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨5978105362, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r36528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21545479954 34828517376 :=
  path (face J) hinv route10r36528 (by decide +kernel)

/-- Row (2,10), `t = 36567 + 59049z`: buyer `21568483090 + 34828517376z`. -/
def route10r36567 : Chain :=
  ⟨⟨21568483090, 34828517376⟩, 16,
    [⟨⟨18198407602, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13465097803, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨44379595, 71663616⟩, true, 15, 15⟩,
     ⟨⟨11968975828, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15148235035, 24461180928⟩, true, 25, 25⟩], 16⟩

theorem row10r36567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21568483090 34828517376 :=
  path (face J) hinv route10r36567 (by decide +kernel)

/-- Row (2,10), `t = 36574 + 59049z`: buyer `21572611858 + 34828517376z`. -/
def route10r36574 : Chain :=
  ⟨⟨21572611858, 34828517376⟩, 16,
    [⟨⟨18201891250, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10100756530, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11971267003, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r36574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21572611858 34828517376 :=
  path (face J) hinv route10r36574 (by decide +kernel)

/-- Row (2,10), `t = 36838 + 59049z`: buyer `21728325394 + 34828517376z`. -/
def route10r36838 : Chain :=
  ⟨⟨21728325394, 34828517376⟩, 16,
    [⟨⟨18333274546, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12057676948, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9043257556, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨18086515156, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5722686523, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r36838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21728325394 34828517376 :=
  path (face J) hinv route10r36838 (by decide +kernel)

/-- Row (2,10), `t = 36944 + 59049z`: buyer `21790846738 + 34828517376z`. -/
def route10r36944 : Chain :=
  ⟨⟨21790846738, 34828517376⟩, 16,
    [⟨⟨19369641547, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1511546482, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨717394132, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨12092371858, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r36944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21790846738 34828517376 :=
  path (face J) hinv route10r36944 (by decide +kernel)

/-- Row (2,10), `t = 37062 + 59049z`: buyer `21860445970 + 34828517376z`. -/
def route10r37062 : Chain :=
  ⟨⟨21860445970, 34828517376⟩, 16,
    [⟨⟨18444751282, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8636225563, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨10235526571, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1024708402, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨5117763250, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨6065497243, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r37062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21860445970 34828517376 :=
  path (face J) hinv route10r37062 (by decide +kernel)

/-- Row (2,10), `t = 37118 + 59049z`: buyer `21893476114 + 34828517376z`. -/
def route10r37118 : Chain :=
  ⟨⟨21893476114, 34828517376⟩, 16,
    [⟨⟨12149323867, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨608152114, 967458816⟩, true, 14, 14⟩,
     ⟨⟨10250992018, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4865216914, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r37118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21893476114 34828517376 :=
  path (face J) hinv route10r37118 (by decide +kernel)

/-- Row (2,10), `t = 37152 + 59049z`: buyer `21913530130 + 34828517376z`. -/
def route10r37152 : Chain :=
  ⟨⟨21913530130, 34828517376⟩, 16,
    [⟨⟨10400366836, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨9120339316, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3040113115, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12160452466, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3040113106, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r37152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21913530130 34828517376 :=
  path (face J) hinv route10r37152 (by decide +kernel)

/-- Row (2,10), `t = 37197 + 59049z`: buyer `21940072210 + 34828517376z`. -/
def route10r37197 : Chain :=
  ⟨⟨21940072210, 34828517376⟩, 16,
    [⟨⟨18511935922, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13697079058, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨7704606898, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨20545618843, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨18262772308, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3043795348, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r37197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21940072210 34828517376 :=
  path (face J) hinv route10r37197 (by decide +kernel)

/-- Row (2,10), `t = 37393 + 59049z`: buyer `22055677714 + 34828517376z`. -/
def route10r37393 : Chain :=
  ⟨⟨22055677714, 34828517376⟩, 16,
    [⟨⟨10467831412, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5808902770, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨12239334235, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r37393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22055677714 34828517376 :=
  path (face J) hinv route10r37393 (by decide +kernel)

/-- Row (2,10), `t = 37575 + 59049z`: buyer `22163025682 + 34828517376z`. -/
def route10r37575 : Chain :=
  ⟨⟨22163025682, 34828517376⟩, 16,
    [⟨⟨12298904731, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r37575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22163025682 34828517376 :=
  path (face J) hinv route10r37575 (by decide +kernel)

/-- Row (2,10), `t = 37581 + 59049z`: buyer `22166564626 + 34828517376z`. -/
def route10r37581 : Chain :=
  ⟨⟨22166564626, 34828517376⟩, 16,
    [⟨⟨13135742002, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨21647035, 34012224⟩, false, 6, 6⟩,
     ⟨⟨5189428756, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3283935508, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨12300868594, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r37581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22166564626 34828517376 :=
  path (face J) hinv route10r37581 (by decide +kernel)

/-- Row (2,10), `t = 37748 + 59049z`: buyer `22265065234 + 34828517376z`. -/
def route10r37748 : Chain :=
  ⟨⟨22265065234, 34828517376⟩, 16,
    [⟨⟨18786148786, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12355529428, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18533294443, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1544441140, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4947792274, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r37748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22265065234 34828517376 :=
  path (face J) hinv route10r37748 (by decide +kernel)

/-- Row (2,10), `t = 37791 + 59049z`: buyer `22290427666 + 34828517376z`. -/
def route10r37791 : Chain :=
  ⟨⟨22290427666, 34828517376⟩, 16,
    [⟨⟨18807548338, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8806094875, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1956909970, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨773100235, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9277202836, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r37791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22290427666 34828517376 :=
  path (face J) hinv route10r37791 (by decide +kernel)

/-- Row (2,10), `t = 37845 + 59049z`: buyer `22322278162 + 34828517376z`. -/
def route10r37845 : Chain :=
  ⟨⟨22322278162, 34828517376⟩, 16,
    [⟨⟨13935688363, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨206687755, 322486272⟩, false, 14, 14⟩,
     ⟨⟨72581707, 113246208⟩, true, 22, 22⟩,
     ⟨⟨1741961044, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨12387278539, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r37845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22322278162 34828517376 :=
  path (face J) hinv route10r37845 (by decide +kernel)

/-- Row (2,10), `t = 37874 + 59049z`: buyer `22339383058 + 34828517376z`. -/
def route10r37874 : Chain :=
  ⟨⟨22339383058, 34828517376⟩, 16,
    [⟨⟨18848854450, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5229887572, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨551589652, 859963392⟩, false, 17, 17⟩,
     ⟨⟨12396769714, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨122575483, 191102976⟩, true, 18, 18⟩,
     ⟨⟨4964307346, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r37874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22339383058 34828517376 :=
  path (face J) hinv route10r37874 (by decide +kernel)

/-- Row (2,10), `t = 37881 + 59049z`: buyer `22343511826 + 34828517376z`. -/
def route10r37881 : Chain :=
  ⟨⟨22343511826, 34828517376⟩, 16,
    [⟨⟨18852338098, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13948944427, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4649648203, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨387470683, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2324824075, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6199530859, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r37881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22343511826 34828517376 :=
  path (face J) hinv route10r37881 (by decide +kernel)

/-- Row (2,10), `t = 38025 + 59049z`: buyer `22428446482 + 34828517376z`. -/
def route10r38025 : Chain :=
  ⟨⟨22428446482, 34828517376⟩, 16,
    [⟨⟨12446194420, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨437561515, 679477248⟩, true, 23, 23⟩,
     ⟨⟨4667322907, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r38025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22428446482 34828517376 :=
  path (face J) hinv route10r38025 (by decide +kernel)

/-- Row (2,10), `t = 38127 + 59049z`: buyer `22488608530 + 34828517376z`. -/
def route10r38127 : Chain :=
  ⟨⟨22488608530, 34828517376⟩, 16,
    [⟨⟨18974763442, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7897234267, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3119895019, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12479580082, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7019763796, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r38127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22488608530 34828517376 :=
  path (face J) hinv route10r38127 (by decide +kernel)

/-- Row (2,10), `t = 38207 + 59049z`: buyer `22535794450 + 34828517376z`. -/
def route10r38207 : Chain :=
  ⟨⟨22535794450, 34828517376⟩, 16,
    [⟨⟨12505764916, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨219827899, 339738624⟩, false, 22, 22⟩,
     ⟨⟨625994290, 967458816⟩, false, 14, 14⟩,
     ⟨⟨8903029906, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨5007954322, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r38207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22535794450 34828517376 :=
  path (face J) hinv route10r38207 (by decide +kernel)

/-- Row (2,10), `t = 38296 + 59049z`: buyer `22588288786 + 34828517376z`. -/
def route10r38296 : Chain :=
  ⟨⟨22588288786, 34828517376⟩, 16,
    [⟨⟨19058868658, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12534895540, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1322039764, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨5949178939, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r38296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22588288786 34828517376 :=
  path (face J) hinv route10r38296 (by decide +kernel)

/-- Row (2,10), `t = 38303 + 59049z`: buyer `22592417554 + 34828517376z`. -/
def route10r38303 : Chain :=
  ⟨⟨22592417554, 34828517376⟩, 16,
    [⟨⟨12537186715, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r38303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22592417554 34828517376 :=
  path (face J) hinv route10r38303 (by decide +kernel)

/-- Row (2,10), `t = 38504 + 59049z`: buyer `22710972178 + 34828517376z`. -/
def route10r38504 : Chain :=
  ⟨⟨22710972178, 34828517376⟩, 16,
    [⟨⟨19162382770, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4042065115, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨6301488052, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6301488340, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨664610059, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨5046882706, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r38504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22710972178 34828517376 :=
  path (face J) hinv route10r38504 (by decide +kernel)

/-- Row (2,10), `t = 38567 + 59049z`: buyer `22748131090 + 34828517376z`. -/
def route10r38567 : Chain :=
  ⟨⟨22748131090, 34828517376⟩, 16,
    [⟨⟨18935394994, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17973832114, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20220561172, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1577949490, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5055140242, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r38567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22748131090 34828517376 :=
  path (face J) hinv route10r38567 (by decide +kernel)

/-- Row (2,10), `t = 38571 + 59049z`: buyer `22750490386 + 34828517376z`. -/
def route10r38571 : Chain :=
  ⟨⟨22750490386, 34828517376⟩, 16,
    [⟨⟨19195726258, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12624905899, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1775377396, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2367169867, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨12624905908, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r38571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22750490386 34828517376 :=
  path (face J) hinv route10r38571 (by decide +kernel)

/-- Row (2,10), `t = 38608 + 59049z`: buyer `22772313874 + 34828517376z`. -/
def route10r38608 : Chain :=
  ⟨⟨22772313874, 34828517376⟩, 16,
    [⟨⟨10807953652, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨5997646450, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3554160859, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨666405163, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨18955524628, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3159254098, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r38608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22772313874 34828517376 :=
  path (face J) hinv route10r38608 (by decide +kernel)

/-- Row (2,10), `t = 38667 + 59049z`: buyer `22807113490 + 34828517376z`. -/
def route10r38667 : Chain :=
  ⟨⟨22807113490, 34828517376⟩, 16,
    [⟨⟨12656327707, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r38667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22807113490 34828517376 :=
  path (face J) hinv route10r38667 (by decide +kernel)

/-- Row (2,10), `t = 38878 + 59049z`: buyer `22931566354 + 34828517376z`. -/
def route10r38878 : Chain :=
  ⟨⟨22931566354, 34828517376⟩, 16,
    [⟨⟨19348509106, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6362695099, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9059384242, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6039589492, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r38878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22931566354 34828517376 :=
  path (face J) hinv route10r38878 (by decide +kernel)

/-- Row (2,10), `t = 38969 + 59049z`: buyer `22985240338 + 34828517376z`. -/
def route10r38969 : Chain :=
  ⟨⟨22985240338, 34828517376⟩, 16,
    [⟨⟨20431324747, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1594396891, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨6377587723, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12107451700, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r38969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22985240338 34828517376 :=
  path (face J) hinv route10r38969 (by decide +kernel)

/-- Row (2,10), `t = 39026 + 59049z`: buyer `23018860306 + 34828517376z`. -/
def route10r39026 : Chain :=
  ⟨⟨23018860306, 34828517376⟩, 16,
    [⟨⟨12773832148, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2694480148, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨7185280402, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5115302290, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r39026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23018860306 34828517376 :=
  path (face J) hinv route10r39026 (by decide +kernel)

/-- Row (2,10), `t = 39166 + 59049z`: buyer `23101435666 + 34828517376z`. -/
def route10r39166 : Chain :=
  ⟨⟨23101435666, 34828517376⟩, 16,
    [⟨⟨19491836338, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4056219154, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨801228475, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7211056276, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨18252986203, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r39166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23101435666 34828517376 :=
  path (face J) hinv route10r39166 (by decide +kernel)

/-- Row (2,10), `t = 39219 + 59049z`: buyer `23132696338 + 34828517376z`. -/
def route10r39219 : Chain :=
  ⟨⟨23132696338, 34828517376⟩, 16,
    [⟨⟨12837003058, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3209250763, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1523140498, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨6854132242, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨12185123995, 18345885696⟩, true, 23, 23⟩], 16⟩

theorem row10r39219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23132696338 34828517376 :=
  path (face J) hinv route10r39219 (by decide +kernel)

/-- Row (2,10), `t = 39337 + 59049z`: buyer `23202295570 + 34828517376z`. -/
def route10r39337 : Chain :=
  ⟨⟨23202295570, 34828517376⟩, 16,
    [⟨⟨11012026996, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨6110892658, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5431904587, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨6437812843, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r39337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23202295570 34828517376 :=
  path (face J) hinv route10r39337 (by decide +kernel)

/-- Row (2,10), `t = 39638 + 59049z`: buyer `23379832594 + 34828517376z`. -/
def route10r39638 : Chain :=
  ⟨⟨23379832594, 34828517376⟩, 16,
    [⟨⟨19726733746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4161107899, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨9730609588, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1621768267, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨810884116, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨5195518354, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r39638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23379832594 34828517376 :=
  path (face J) hinv route10r39638 (by decide +kernel)

/-- Row (2,10), `t = 39792 + 59049z`: buyer `23470665490 + 34828517376z`. -/
def route10r39792 : Chain :=
  ⟨⟨23470665490, 34828517376⟩, 16,
    [⟨⟨19803374002, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12363148891, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨2442103444, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨144880651, 214990848⟩, false, 15, 15⟩,
     ⟨⟨6512275963, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r39792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23470665490 34828517376 :=
  path (face J) hinv route10r39792 (by decide +kernel)

/-- Row (2,10), `t = 39800 + 59049z`: buyer `23475384082 + 34828517376z`. -/
def route10r39800 : Chain :=
  ⟨⟨23475384082, 34828517376⟩, 16,
    [⟨⟨19807355314, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6513585202, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12365634475, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨7327783378, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨11737692082, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨5216752018, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r39800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23475384082 34828517376 :=
  path (face J) hinv route10r39800 (by decide +kernel)

/-- Row (2,10), `t = 39845 + 59049z`: buyer `23501926162 + 34828517376z`. -/
def route10r39845 : Chain :=
  ⟨⟨23501926162, 34828517376⟩, 16,
    [⟨⟨19829750194, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13041899371, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9284711563, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4890712267, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5222650258, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r39845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23501926162 34828517376 :=
  path (face J) hinv route10r39845 (by decide +kernel)

/-- Row (2,10), `t = 39854 + 59049z`: buyer `23507234578 + 34828517376z`. -/
def route10r39854 : Chain :=
  ⟨⟨23507234578, 34828517376⟩, 16,
    [⟨⟨13044845170, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5223829906, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r39854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23507234578 34828517376 :=
  path (face J) hinv route10r39854 (by decide +kernel)

/-- Row (2,10), `t = 39976 + 59049z`: buyer `23579193106 + 34828517376z`. -/
def route10r39976 : Chain :=
  ⟨⟨23579193106, 34828517376⟩, 16,
    [⟨⟨14720374171, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8280210475, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6542388523, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1840046770, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨18630473563, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r39976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23579193106 34828517376 :=
  path (face J) hinv route10r39976 (by decide +kernel)

/-- Row (2,10), `t = 40034 + 59049z`: buyer `23613402898 + 34828517376z`. -/
def route10r40034 : Chain :=
  ⟨⟨23613402898, 34828517376⟩, 16,
    [⟨⟨19923808690, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13103761042, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9827820811, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨9328751794, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨5247422866, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23613402898 34828517376 :=
  path (face J) hinv route10r40034 (by decide +kernel)

/-- Row (2,10), `t = 40083 + 59049z`: buyer `23642304274 + 34828517376z`. -/
def route10r40083 : Chain :=
  ⟨⟨23642304274, 34828517376⟩, 16,
    [⟨⟨18680339179, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨7005127186, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨12453559435, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6559899634, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1639974907, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r40083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23642304274 34828517376 :=
  path (face J) hinv route10r40083 (by decide +kernel)

/-- Row (2,10), `t = 40142 + 59049z`: buyer `23677103890 + 34828517376z`. -/
def route10r40142 : Chain :=
  ⟨⟨23677103890, 34828517376⟩, 16,
    [⟨⟨11237375476, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨6569555284, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨153973972, 226492416⟩, false, 23, 23⟩,
     ⟨⟨1847687698, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨461921851, 679477248⟩, false, 23, 23⟩,
     ⟨⟨5261578642, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23677103890 34828517376 :=
  path (face J) hinv route10r40142 (by decide +kernel)

/-- Row (2,10), `t = 40439 + 59049z`: buyer `23852281618 + 34828517376z`. -/
def route10r40439 : Chain :=
  ⟨⟨23852281618, 34828517376⟩, 16,
    [⟨⟨6618160882, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2355780907, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨9423123634, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨5300507026, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23852281618 34828517376 :=
  path (face J) hinv route10r40439 (by decide +kernel)

/-- Row (2,10), `t = 40473 + 59049z`: buyer `23872335634 + 34828517376z`. -/
def route10r40473 : Chain :=
  ⟨⟨23872335634, 34828517376⟩, 16,
    [⟨⟨12574728235, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨19871175700, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3311862580, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r40473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23872335634 34828517376 :=
  path (face J) hinv route10r40473 (by decide +kernel)

/-- Row (2,10), `t = 40493 + 59049z`: buyer `23884132114 + 34828517376z`. -/
def route10r40493 : Chain :=
  ⟨⟨23884132114, 34828517376⟩, 16,
    [⟨⟨11335633012, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨3313499131, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5307584914, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23884132114 34828517376 :=
  path (face J) hinv route10r40493 (by decide +kernel)

/-- Row (2,10), `t = 40509 + 59049z`: buyer `23893569298 + 34828517376z`. -/
def route10r40509 : Chain :=
  ⟨⟨23893569298, 34828517376⟩, 16,
    [⟨⟨14916637684, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2359858699, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨13259233522, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16781217202, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5593739131, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r40509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23893569298 34828517376 :=
  path (face J) hinv route10r40509 (by decide +kernel)

/-- Row (2,10), `t = 40668 + 59049z`: buyer `23987351314 + 34828517376z`. -/
def route10r40668 : Chain :=
  ⟨⟨23987351314, 34828517376⟩, 16,
    [⟨⟨20239327666, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3158828155, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨14975185330, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨13311275851, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r40668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23987351314 34828517376 :=
  path (face J) hinv route10r40668 (by decide +kernel)

/-- Row (2,10), `t = 40772 + 59049z`: buyer `24048693010 + 34828517376z`. -/
def route10r40772 : Chain :=
  ⟨⟨24048693010, 34828517376⟩, 16,
    [⟨⟨20291084722, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4280150683, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨20017974196, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3336329035, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1668164500, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5344154002, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24048693010 34828517376 :=
  path (face J) hinv route10r40772 (by decide +kernel)

/-- Row (2,10), `t = 40853 + 59049z`: buyer `24096468754 + 34828517376z`. -/
def route10r40853 : Chain :=
  ⟨⟨24096468754, 34828517376⟩, 16,
    [⟨⟨20331395506, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13371828274, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5354770834, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r40853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24096468754 34828517376 :=
  path (face J) hinv route10r40853 (by decide +kernel)

/-- Row (2,10), `t = 41105 + 59049z`: buyer `24245104402 + 34828517376z`. -/
def route10r41105 : Chain :=
  ⟨⟨24245104402, 34828517376⟩, 16,
    [⟨⟨20456806834, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨11352074482, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨673475122, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2020425364, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨13454310484, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨946006228, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨14030731, 20155392⟩, true, 10, 10⟩,
     ⟨⟨1261341595, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5387800978, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r41105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24245104402 34828517376 :=
  path (face J) hinv route10r41105 (by decide +kernel)

/-- Row (2,10), `t = 41222 + 59049z`: buyer `24314113810 + 34828517376z`. -/
def route10r41222 : Chain :=
  ⟨⟨24314113810, 34828517376⟩, 16,
    [⟨⟨11539706356, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨10119454363, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10119454354, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨15179181490, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3373151410, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5403136402, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r41222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24314113810 34828517376 :=
  path (face J) hinv route10r41222 (by decide +kernel)

/-- Row (2,10), `t = 41309 + 59049z`: buyer `24365428498 + 34828517376z`. -/
def route10r41309 : Chain :=
  ⟨⟨24365428498, 34828517376⟩, 16,
    [⟨⟨21658158667, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1690135147, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨6266827, 8957952⟩, true, 12, 12⟩,
     ⟨⟨75201940, 107495424⟩, false, 14, 14⟩,
     ⟨⟨22816825588, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r41309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24365428498 34828517376 :=
  path (face J) hinv route10r41309 (by decide +kernel)

/-- Row (2,10), `t = 41312 + 59049z`: buyer `24367197970 + 34828517376z`. -/
def route10r41312 : Chain :=
  ⟨⟨24367197970, 34828517376⟩, 16,
    [⟨⟨13522063762, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨59423131, 84934656⟩, false, 20, 20⟩,
     ⟨⟨5414932882, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r41312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24367197970 34828517376 :=
  path (face J) hinv route10r41312 (by decide +kernel)

/-- Row (2,10), `t = 41487 + 59049z`: buyer `24470417170 + 34828517376z`. -/
def route10r41487 : Chain :=
  ⟨⟨24470417170, 34828517376⟩, 16,
    [⟨⟨13579343083, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r41487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24470417170 34828517376 :=
  path (face J) hinv route10r41487 (by decide +kernel)

/-- Row (2,10), `t = 41490 + 59049z`: buyer `24472186642 + 34828517376z`. -/
def route10r41490 : Chain :=
  ⟨⟨24472186642, 34828517376⟩, 16,
    [⟨⟨20648407474, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1697540626, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨20370487051, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨13580325010, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r41490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24472186642 34828517376 :=
  path (face J) hinv route10r41490 (by decide +kernel)

/-- Row (2,10), `t = 41519 + 59049z`: buyer `24489291538 + 34828517376z`. -/
def route10r41519 : Chain :=
  ⟨⟨24489291538, 34828517376⟩, 16,
    [⟨⟨6794908507, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5442064786, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r41519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24489291538 34828517376 :=
  path (face J) hinv route10r41519 (by decide +kernel)

/-- Row (2,10), `t = 41760 + 59049z`: buyer `24631439122 + 34828517376z`. -/
def route10r41760 : Chain :=
  ⟨⟨24631439122, 34828517376⟩, 16,
    [⟨⟨20782776754, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10251524116, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨10251524242, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1281440530, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨13668698836, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13668698827, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r41760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24631439122 34828517376 :=
  path (face J) hinv route10r41760 (by decide +kernel)

/-- Row (2,10), `t = 41787 + 59049z`: buyer `24647364370 + 34828517376z`. -/
def route10r41787 : Chain :=
  ⟨⟨24647364370, 34828517376⟩, 16,
    [⟨⟨19474460731, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3419384050, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12982973842, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨854846011, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨15387228235, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r41787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24647364370 34828517376 :=
  path (face J) hinv route10r41787 (by decide +kernel)

/-- Row (2,10), `t = 41843 + 59049z`: buyer `24680394514 + 34828517376z`. -/
def route10r41843 : Chain :=
  ⟨⟨24680394514, 34828517376⟩, 16,
    [⟨⟨11713546612, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨13695865588, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5135949586, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1925981083, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5484532114, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r41843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24680394514 34828517376 :=
  path (face J) hinv route10r41843 (by decide +kernel)

/-- Row (2,10), `t = 41850 + 59049z`: buyer `24684523282 + 34828517376z`. -/
def route10r41850 : Chain :=
  ⟨⟨24684523282, 34828517376⟩, 16,
    [⟨⟨20827566514, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5778909883, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1284202162, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨13698156763, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r41850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24684523282 34828517376 :=
  path (face J) hinv route10r41850 (by decide +kernel)

/-- Row (2,10), `t = 41883 + 59049z`: buyer `24703987474 + 34828517376z`. -/
def route10r41883 : Chain :=
  ⟨⟨24703987474, 34828517376⟩, 16,
    [⟨⟨20843989426, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3253199995, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨6854479003, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r41883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24703987474 34828517376 :=
  path (face J) hinv route10r41883 (by decide +kernel)

/-- Row (2,10), `t = 41929 + 59049z`: buyer `24731119378 + 34828517376z`. -/
def route10r41929 : Chain :=
  ⟨⟨24731119378, 34828517376⟩, 16,
    [⟨⟨15439516075, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5146505236, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6862007188, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3431003572, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r41929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24731119378 34828517376 :=
  path (face J) hinv route10r41929 (by decide +kernel)

/-- Row (2,10), `t = 42034 + 59049z`: buyer `24793050898 + 34828517376z`. -/
def route10r42034 : Chain :=
  ⟨⟨24793050898, 34828517376⟩, 16,
    [⟨⟨20919136690, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13758381874, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4782610, 6718464⟩, false, 10, 10⟩,
     ⟨⟨2176618996, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨23217269428, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r42034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24793050898 34828517376 :=
  path (face J) hinv route10r42034 (by decide +kernel)

/-- Row (2,10), `t = 42040 + 59049z`: buyer `24796589842 + 34828517376z`. -/
def route10r42040 : Chain :=
  ⟨⟨24796589842, 34828517376⟩, 16,
    [⟨⟨20922122674, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5160129652, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1720043218, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨90705403, 127401984⟩, true, 19, 19⟩,
     ⟨⟨23220583444, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r42040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24796589842 34828517376 :=
  path (face J) hinv route10r42040 (by decide +kernel)

/-- Row (2,10), `t = 42107 + 59049z`: buyer `24836108050 + 34828517376z`. -/
def route10r42107 : Chain :=
  ⟨⟨24836108050, 34828517376⟩, 16,
    [⟨⟨20955466162, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3445568884, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11038270411, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨7752530107, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨5168353339, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5168353330, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8721596242, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r42107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24836108050 34828517376 :=
  path (face J) hinv route10r42107 (by decide +kernel)

/-- Row (2,10), `t = 42210 + 59049z`: buyer `24896859922 + 34828517376z`. -/
def route10r42210 : Chain :=
  ⟨⟨24896859922, 34828517376⟩, 16,
    [⟨⟨21006725554, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13815988507, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11657240308, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3885746770, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r42210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24896859922 34828517376 :=
  path (face J) hinv route10r42210 (by decide +kernel)

/-- Row (2,10), `t = 42716 + 59049z`: buyer `25195310866 + 34828517376z`. -/
def route10r42716 : Chain :=
  ⟨⟨25195310866, 34828517376⟩, 16,
    [⟨⟨6990803794, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20972411380, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5598957970, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r42716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25195310866 34828517376 :=
  path (face J) hinv route10r42716 (by decide +kernel)

/-- Row (2,10), `t = 42759 + 59049z`: buyer `25220673298 + 34828517376z`. -/
def route10r42759 : Chain :=
  ⟨⟨25220673298, 34828517376⟩, 16,
    [⟨⟨8856642475, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4428321202, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨415155115, 573308928⟩, true, 18, 18⟩,
     ⟨⟨123008923, 169869312⟩, true, 21, 21⟩,
     ⟨⟨13995681931, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r42759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25220673298 34828517376 :=
  path (face J) hinv route10r42759 (by decide +kernel)

/-- Row (2,10), `t = 42948 + 59049z`: buyer `25332150034 + 34828517376z`. -/
def route10r42948 : Chain :=
  ⟨⟨25332150034, 34828517376⟩, 16,
    [⟨⟨21374001586, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3514385899, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r42948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25332150034 34828517376 :=
  path (face J) hinv route10r42948 (by decide +kernel)

/-- Row (2,10), `t = 42975 + 59049z`: buyer `25348075282 + 34828517376z`. -/
def route10r42975 : Chain :=
  ⟨⟨25348075282, 34828517376⟩, 16,
    [⟨⟨17802763435, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7033190491, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r42975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25348075282 34828517376 :=
  path (face J) hinv route10r42975 (by decide +kernel)

/-- Row (2,10), `t = 43157 + 59049z`: buyer `25455423250 + 34828517376z`. -/
def route10r43157 : Chain :=
  ⟨⟨25455423250, 34828517376⟩, 16,
    [⟨⟨7062975739, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5656760722, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r43157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25455423250 34828517376 :=
  path (face J) hinv route10r43157 (by decide +kernel)

/-- Row (2,10), `t = 43351 + 59049z`: buyer `25569849106 + 34828517376z`. -/
def route10r43351 : Chain :=
  ⟨⟨25569849106, 34828517376⟩, 16,
    [⟨⟨12135690100, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨10101668779, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1773681211, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨23944696372, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r43351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25569849106 34828517376 :=
  path (face J) hinv route10r43351 (by decide +kernel)

/-- Row (2,10), `t = 43671 + 59049z`: buyer `25758592786 + 34828517376z`. -/
def route10r43671 : Chain :=
  ⟨⟨25758592786, 34828517376⟩, 16,
    [⟨⟨21733812658, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7632175636, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨10720641835, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨12060722098, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6030361099, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10720641970, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7147094932, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7147094491, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8040481291, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨14294189035, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r43671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25758592786 34828517376 :=
  path (face J) hinv route10r43671 (by decide +kernel)

/-- Row (2,10), `t = 43765 + 59049z`: buyer `25814036242 + 34828517376z`. -/
def route10r43765 : Chain :=
  ⟨⟨25814036242, 34828517376⟩, 16,
    [⟨⟨12251583604, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨14324956210, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3021670450, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨24173363611, 32614907904⟩, true, 27, 27⟩], 16⟩

theorem row10r43765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25814036242 34828517376 :=
  path (face J) hinv route10r43765 (by decide +kernel)

/-- Row (2,10), `t = 44072 + 59049z`: buyer `25995112210 + 34828517376z`. -/
def route10r44072 : Chain :=
  ⟨⟨25995112210, 34828517376⟩, 16,
    [⟨⟨23106766411, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨53487883, 71663616⟩, true, 15, 15⟩,
     ⟨⟨14425440427, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3851127730, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨13692898612, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r44072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25995112210 34828517376 :=
  path (face J) hinv route10r44072 (by decide +kernel)

/-- Row (2,10), `t = 44831 + 59049z`: buyer `26442788626 + 34828517376z`. -/
def route10r44831 : Chain :=
  ⟨⟨26442788626, 34828517376⟩, 16,
    [⟨⟨12549995380, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨24762154132, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1834233652, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3668467348, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨229279195, 301989888⟩, false, 25, 25⟩,
     ⟨⟨5876175250, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r44831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26442788626 34828517376 :=
  path (face J) hinv route10r44831 (by decide +kernel)

/-- Row (2,10), `t = 44967 + 59049z`: buyer `26523004690 + 34828517376z`. -/
def route10r44967 : Chain :=
  ⟨⟨26523004690, 34828517376⟩, 16,
    [⟨⟨22378785202, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7858668052, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨18627953995, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9313976980, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨13261502386, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨3104658964, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7359191668, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r44967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26523004690 34828517376 :=
  path (face J) hinv route10r44967 (by decide +kernel)

/-- Row (2,10), `t = 45056 + 59049z`: buyer `26575499026 + 34828517376z`. -/
def route10r45056 : Chain :=
  ⟨⟨26575499026, 34828517376⟩, 16,
    [⟨⟨7373756980, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14747514004, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10498962610, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨5905666450, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r45056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26575499026 34828517376 :=
  path (face J) hinv route10r45056 (by decide +kernel)

/-- Row (2,10), `t = 45303 + 59049z`: buyer `26721185554 + 34828517376z`. -/
def route10r45303 : Chain :=
  ⟨⟨26721185554, 34828517376⟩, 16,
    [⟨⟨15834776626, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨146618299, 191102976⟩, true, 18, 18⟩,
     ⟨⟨14828359636, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r45303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26721185554 34828517376 :=
  path (face J) hinv route10r45303 (by decide +kernel)

/-- Row (2,10), `t = 45398 + 59049z`: buyer `26777218834 + 34828517376z`. -/
def route10r45398 : Chain :=
  ⟨⟨26777218834, 34828517376⟩, 16,
    [⟨⟨14859454123, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5950493074, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r45398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26777218834 34828517376 :=
  path (face J) hinv route10r45398 (by decide +kernel)

/-- Row (2,10), `t = 45405 + 59049z`: buyer `26781347602 + 34828517376z`. -/
def route10r45405 : Chain :=
  ⟨⟨26781347602, 34828517376⟩, 16,
    [⟨⟨22596762034, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨25079195179, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14861745298, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r45405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26781347602 34828517376 :=
  path (face J) hinv route10r45405 (by decide +kernel)

/-- Row (2,10), `t = 45407 + 59049z`: buyer `26782527250 + 34828517376z`. -/
def route10r45407 : Chain :=
  ⟨⟨26782527250, 34828517376⟩, 16,
    [⟨⟨3715599979, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3135037483, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨5951672722, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r45407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26782527250 34828517376 :=
  path (face J) hinv route10r45407 (by decide +kernel)

/-- Row (2,10), `t = 45530 + 59049z`: buyer `26855075602 + 34828517376z`. -/
def route10r45530 : Chain :=
  ⟨⟨26855075602, 34828517376⟩, 16,
    [⟨⟨23871178315, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨18861178123, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7451329618, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14145883444, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r45530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26855075602 34828517376 :=
  path (face J) hinv route10r45530 (by decide +kernel)

/-- Row (2,10), `t = 45794 + 59049z`: buyer `27010789138 + 34828517376z`. -/
def route10r45794 : Chain :=
  ⟨⟨27010789138, 34828517376⟩, 16,
    [⟨⟨22790353330, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4807340155, 6198727824⟩, false, 4, 4⟩,
     ⟨⟨7494534523, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14227905394, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6002397586, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r45794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27010789138 34828517376 :=
  path (face J) hinv route10r45794 (by decide +kernel)

/-- Row (2,10), `t = 45854 + 59049z`: buyer `27046178578 + 34828517376z`. -/
def route10r45854 : Chain :=
  ⟨⟨27046178578, 34828517376⟩, 16,
    [⟨⟨24041047627, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨15008707675, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r45854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27046178578 34828517376 :=
  path (face J) hinv route10r45854 (by decide +kernel)

/-- Row (2,10), `t = 45873 + 59049z`: buyer `27057385234 + 34828517376z`. -/
def route10r45873 : Chain :=
  ⟨⟨27057385234, 34828517376⟩, 16,
    [⟨⟨22829668786, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7507463284, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6334422283, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8445895723, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨74231506, 95551488⟩, true, 17, 17⟩,
     ⟨⟨11261194930, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r45873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27057385234 34828517376 :=
  path (face J) hinv route10r45873 (by decide +kernel)

/-- Row (2,10), `t = 46059 + 59049z`: buyer `27167092498 + 34828517376z`. -/
def route10r46059 : Chain :=
  ⟨⟨27167092498, 34828517376⟩, 16,
    [⟨⟨16099017778, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨10481131, 13436928⟩, true, 11, 11⟩,
     ⟨⟨7537903156, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r46059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27167092498 34828517376 :=
  path (face J) hinv route10r46059 (by decide +kernel)

/-- Row (2,10), `t = 46224 + 59049z`: buyer `27264413458 + 34828517376z`. -/
def route10r46224 : Chain :=
  ⟨⟨27264413458, 34828517376⟩, 16,
    [⟨⟨23004348850, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6382889659, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨7564906162, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14361501844, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨15129812530, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r46224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27264413458 34828517376 :=
  path (face J) hinv route10r46224 (by decide +kernel)

/-- Row (2,10), `t = 46263 + 59049z`: buyer `27287416594 + 34828517376z`. -/
def route10r46263 : Chain :=
  ⟨⟨27287416594, 34828517376⟩, 16,
    [⟨⟨23023757746, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨22713866443, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨25553099890, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2158477300, 2754990144⟩, false, 6, 6⟩,
     ⟨⟨15142577707, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨133089067, 169869312⟩, false, 21, 21⟩,
     ⟨⟨6388274836, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9582412411, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r46263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27287416594 34828517376 :=
  path (face J) hinv route10r46263 (by decide +kernel)

/-- Row (2,10), `t = 46395 + 59049z`: buyer `27365273362 + 34828517376z`. -/
def route10r46395 : Chain :=
  ⟨⟨27365273362, 34828517376⟩, 16,
    [⟨⟨17084005435, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11389336498, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨949111444, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨15185782612, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r46395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27365273362 34828517376 :=
  path (face J) hinv route10r46395 (by decide +kernel)

/-- Row (2,10), `t = 46419 + 59049z`: buyer `27379429138 + 34828517376z`. -/
def route10r46419 : Chain :=
  ⟨⟨27379429138, 34828517376⟩, 16,
    [⟨⟨23101393330, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7596819028, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15193638100, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7596818866, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4807362043, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r46419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27379429138 34828517376 :=
  path (face J) hinv route10r46419 (by decide +kernel)

/-- Row (2,10), `t = 46627 + 59049z`: buyer `27502112530 + 34828517376z`. -/
def route10r46627 : Chain :=
  ⟨⟨27502112530, 34828517376⟩, 16,
    [⟨⟨23204907442, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨1609634386, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7630859314, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r46627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27502112530 34828517376 :=
  path (face J) hinv route10r46627 (by decide +kernel)

/-- Row (2,10), `t = 46668 + 59049z`: buyer `27526295314 + 34828517376z`. -/
def route10r46668 : Chain :=
  ⟨⟨27526295314, 34828517376⟩, 16,
    [⟨⟨23225311666, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8155939348, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1074033163, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨15275138356, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r46668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27526295314 34828517376 :=
  path (face J) hinv route10r46668 (by decide +kernel)

/-- Row (2,10), `t = 46757 + 59049z`: buyer `27578789650 + 34828517376z`. -/
def route10r46757 : Chain :=
  ⟨⟨27578789650, 34828517376⟩, 16,
    [⟨⟨15304268980, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33627538, 42467328⟩, false, 19, 19⟩,
     ⟨⟨538040683, 679477248⟩, true, 23, 23⟩,
     ⟨⟨6128619922, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r46757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27578789650 34828517376 :=
  path (face J) hinv route10r46757 (by decide +kernel)

/-- Row (2,10), `t = 46770 + 59049z`: buyer `27586457362 + 34828517376z`. -/
def route10r46770 : Chain :=
  ⟨⟨27586457362, 34828517376⟩, 16,
    [⟨⟨23276073394, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3827131003, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15308524018, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r46770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27586457362 34828517376 :=
  path (face J) hinv route10r46770 (by decide +kernel)

/-- Row (2,10), `t = 46793 + 59049z`: buyer `27600023314 + 34828517376z`. -/
def route10r46793 : Chain :=
  ⟨⟨27600023314, 34828517376⟩, 16,
    [⟨⟨23287519666, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7658026075, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨766667314, 967458816⟩, false, 14, 14⟩,
     ⟨⟨10903712914, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6133338514, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r46793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27600023314 34828517376 :=
  path (face J) hinv route10r46793 (by decide +kernel)

/-- Row (2,10), `t = 46942 + 59049z`: buyer `27687907090 + 34828517376z`. -/
def route10r46942 : Chain :=
  ⟨⟨27687907090, 34828517376⟩, 16,
    [⟨⟨23361671602, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨15364821403, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨19446102100, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨17285424139, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨8642712043, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r46942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27687907090 34828517376 :=
  path (face J) hinv route10r46942 (by decide +kernel)

/-- Row (2,10), `t = 47070 + 59049z`: buyer `27763404562 + 34828517376z`. -/
def route10r47070 : Chain :=
  ⟨⟨27763404562, 34828517376⟩, 16,
    [⟨⟨17332556788, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7703358580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2888759476, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨19499126194, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6499708795, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r47070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27763404562 34828517376 :=
  path (face J) hinv route10r47070 (by decide +kernel)

/-- Row (2,10), `t = 47121 + 59049z`: buyer `27793485586 + 34828517376z`. -/
def route10r47121 : Chain :=
  ⟨⟨27793485586, 34828517376⟩, 16,
    [⟨⟨5490071227, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨406671931, 509607936⟩, true, 21, 21⟩,
     ⟨⟨15423409972, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨26027004331, 32614907904⟩, true, 27, 27⟩], 16⟩

theorem row10r47121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27793485586 34828517376 :=
  path (face J) hinv route10r47121 (by decide +kernel)

/-- Row (2,10), `t = 47123 + 59049z`: buyer `27794665234 + 34828517376z`. -/
def route10r47123 : Chain :=
  ⟨⟨27794665234, 34828517376⟩, 16,
    [⟨⟨24706369099, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨228762667, 286654464⟩, false, 17, 17⟩,
     ⟨⟨4880270548, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15424064596, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r47123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27794665234 34828517376 :=
  path (face J) hinv route10r47123 (by decide +kernel)

/-- Row (2,10), `t = 47128 + 59049z`: buyer `27797614354 + 34828517376z`. -/
def route10r47128 : Chain :=
  ⟨⟨27797614354, 34828517376⟩, 16,
    [⟨⟨14642364763, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨15425701147, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r47128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27797614354 34828517376 :=
  path (face J) hinv route10r47128 (by decide +kernel)

/-- Row (2,10), `t = 47134 + 59049z`: buyer `27801153298 + 34828517376z`. -/
def route10r47134 : Chain :=
  ⟨⟨27801153298, 34828517376⟩, 16,
    [⟨⟨23457223090, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13017092347, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨3254273083, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨15427665010, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r47134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27801153298 34828517376 :=
  path (face J) hinv route10r47134 (by decide +kernel)

/-- Row (2,10), `t = 47214 + 59049z`: buyer `27848339218 + 34828517376z`. -/
def route10r47214 : Chain :=
  ⟨⟨27848339218, 34828517376⟩, 16,
    [⟨⟨22003626043, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15453849835, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6519592891, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨326347723, 408146688⟩, false, 8, 8⟩,
     ⟨⟨2750453236, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨5795193691, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r47214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27848339218 34828517376 :=
  path (face J) hinv route10r47214 (by decide +kernel)

/-- Row (2,10), `t = 47589 + 59049z`: buyer `28069523218 + 34828517376z`. -/
def route10r47589 : Chain :=
  ⟨⟨28069523218, 34828517376⟩, 16,
    [⟨⟨23683660210, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5841221716, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨14785592788, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨15576591250, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r47589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28069523218 34828517376 :=
  path (face J) hinv route10r47589 (by decide +kernel)

/-- Row (2,10), `t = 47616 + 59049z`: buyer `28085448466 + 34828517376z`. -/
def route10r47616 : Chain :=
  ⟨⟨28085448466, 34828517376⟩, 16,
    [⟨⟨23697097138, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8766803602, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4931327026, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1095850450, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨7792714315, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r47616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28085448466 34828517376 :=
  path (face J) hinv route10r47616 (by decide +kernel)

/-- Row (2,10), `t = 47666 + 59049z`: buyer `28114939666 + 34828517376z`. -/
def route10r47666 : Chain :=
  ⟨⟨28114939666, 34828517376⟩, 16,
    [⟨⟨23721980338, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13164013810, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨780970546, 967458816⟩, true, 14, 14⟩,
     ⟨⟨7800897115, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨24991057684, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨16270219, 20155392⟩, false, 10, 10⟩,
     ⟨⟨5850672571, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6247764370, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r47666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28114939666 34828517376 :=
  path (face J) hinv route10r47666 (by decide +kernel)

/-- Row (2,10), `t = 47670 + 59049z`: buyer `28117298962 + 34828517376z`. -/
def route10r47670 : Chain :=
  ⟨⟨28117298962, 34828517376⟩, 16,
    [⟨⟨23723970994, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨15603103387, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2194186420, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨274273291, 339738624⟩, false, 22, 22⟩,
     ⟨⟨27458299, 34012224⟩, true, 6, 6⟩,
     ⟨⟨8776745659, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r47670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28117298962 34828517376 :=
  path (face J) hinv route10r47670 (by decide +kernel)

/-- Row (2,10), `t = 47675 + 59049z`: buyer `28120248082 + 34828517376z`. -/
def route10r47675 : Chain :=
  ⟨⟨28120248082, 34828517376⟩, 16,
    [⟨⟨15604739947, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5851777483, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨243824059, 301989888⟩, false, 25, 25⟩,
     ⟨⟨6248944018, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r47675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28120248082 34828517376 :=
  path (face J) hinv route10r47675 (by decide +kernel)

/-- Row (2,10), `t = 47760 + 59049z`: buyer `28170383122 + 34828517376z`. -/
def route10r47760 : Chain :=
  ⟨⟨28170383122, 34828517376⟩, 16,
    [⟨⟨16693560370, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3908140372, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15632561332, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r47760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28170383122 34828517376 :=
  path (face J) hinv route10r47760 (by decide +kernel)

/-- Row (2,10), `t = 47773 + 59049z`: buyer `28178050834 + 34828517376z`. -/
def route10r47773 : Chain :=
  ⟨⟨28178050834, 34828517376⟩, 16,
    [⟨⟨3909204091, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1855344907, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨8795709163, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7421379643, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r47773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28178050834 34828517376 :=
  path (face J) hinv route10r47773 (by decide +kernel)

/-- Row (2,10), `t = 47862 + 59049z`: buyer `28230545170 + 34828517376z`. -/
def route10r47862 : Chain :=
  ⟨⟨28230545170, 34828517376⟩, 16,
    [⟨⟨9913607083, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3916486747, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r47862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28230545170 34828517376 :=
  path (face J) hinv route10r47862 (by decide +kernel)

/-- Row (2,10), `t = 47945 + 59049z`: buyer `28279500562 + 34828517376z`. -/
def route10r47945 : Chain :=
  ⟨⟨28279500562, 34828517376⟩, 16,
    [⟨⟨15693113755, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨785541682, 967458816⟩, true, 14, 14⟩,
     ⟨⟨5884917652, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4413688210, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6284333458, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r47945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28279500562 34828517376 :=
  path (face J) hinv route10r47945 (by decide +kernel)

/-- Row (2,10), `t = 48220 + 59049z`: buyer `28441702162 + 34828517376z`. -/
def route10r48220 : Chain :=
  ⟨⟨28441702162, 34828517376⟩, 16,
    [⟨⟨15783124123, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r48220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28441702162 34828517376 :=
  path (face J) hinv route10r48220 (by decide +kernel)

/-- Row (2,10), `t = 48226 + 59049z`: buyer `28445241106 + 34828517376z`. -/
def route10r48226 : Chain :=
  ⟨⟨28445241106, 34828517376⟩, 16,
    [⟨⟨24000672178, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨3946271995, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨23677631794, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3946271986, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15785087986, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r48226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28445241106 34828517376 :=
  path (face J) hinv route10r48226 (by decide +kernel)

/-- Row (2,10), `t = 48265 + 59049z`: buyer `28468244242 + 34828517376z`. -/
def route10r48265 : Chain :=
  ⟨⟨28468244242, 34828517376⟩, 16,
    [⟨⟨14995618363, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨555393268, 679477248⟩, true, 23, 23⟩,
     ⟨⟨4998539476, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨7898926546, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r48265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28468244242 34828517376 :=
  path (face J) hinv route10r48265 (by decide +kernel)

/-- Row (2,10), `t = 48431 + 59049z`: buyer `28566155026 + 34828517376z`. -/
def route10r48431 : Chain :=
  ⟨⟨28566155026, 34828517376⟩, 16,
    [⟨⟨24102693298, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7926093307, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11285394571, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨17833710043, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨25392138004, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨495380827, 603979776⟩, false, 26, 26⟩,
     ⟨⟨6348034450, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r48431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28566155026 34828517376 :=
  path (face J) hinv route10r48431 (by decide +kernel)

/-- Row (2,10), `t = 48446 + 59049z`: buyer `28575002386 + 34828517376z`. -/
def route10r48446 : Chain :=
  ⟨⟨28575002386, 34828517376⟩, 16,
    [⟨⟨25400002123, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨15857096203, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7928548084, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4233333682, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15051853108, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r48446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28575002386 34828517376 :=
  path (face J) hinv route10r48446 (by decide +kernel)

/-- Row (2,10), `t = 48447 + 59049z`: buyer `28575592210 + 34828517376z`. -/
def route10r48447 : Chain :=
  ⟨⟨28575592210, 34828517376⟩, 16,
    [⟨⟨24110655922, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨23786135371, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7928711803, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7928711794, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r48447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28575592210 34828517376 :=
  path (face J) hinv route10r48447 (by decide +kernel)

/-- Row (2,10), `t = 48590 + 59049z`: buyer `28659937042 + 34828517376z`. -/
def route10r48590 : Chain :=
  ⟨⟨28659937042, 34828517376⟩, 16,
    [⟨⟨24181821874, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13419193195, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15904228978, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r48590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28659937042 34828517376 :=
  path (face J) hinv route10r48590 (by decide +kernel)

/-- Row (2,10), `t = 48670 + 59049z`: buyer `28707122962 + 34828517376z`. -/
def route10r48670 : Chain :=
  ⟨⟨28707122962, 34828517376⟩, 16,
    [⟨⟨24221634994, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨15930413803, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1991301652, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5973905179, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r48670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28707122962 34828517376 :=
  path (face J) hinv route10r48670 (by decide +kernel)

/-- Row (2,10), `t = 48944 + 59049z`: buyer `28868734738 + 34828517376z`. -/
def route10r48944 : Chain :=
  ⟨⟨28868734738, 34828517376⟩, 16,
    [⟨⟨24357994930, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16020096859, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨801909298, 967458816⟩, true, 14, 14⟩,
     ⟨⟨1501884082, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4505652244, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6415274386, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r48944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28868734738 34828517376 :=
  path (face J) hinv route10r48944 (by decide +kernel)

/-- Row (2,10), `t = 48948 + 59049z`: buyer `28871094034 + 34828517376z`. -/
def route10r48948 : Chain :=
  ⟨⟨28871094034, 34828517376⟩, 16,
    [⟨⟨16021406107, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r48948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28871094034 34828517376 :=
  path (face J) hinv route10r48948 (by decide +kernel)

/-- Row (2,10), `t = 49205 + 59049z`: buyer `29022678802 + 34828517376z`. -/
def route10r49205 : Chain :=
  ⟨⟨29022678802, 34828517376⟩, 16,
    [⟨⟨13774435444, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨27178073236, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨159246523, 191102976⟩, true, 18, 18⟩,
     ⟨⟨503297650, 603979776⟩, false, 26, 26⟩,
     ⟨⟨6449484178, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r49205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29022678802 34828517376 :=
  path (face J) hinv route10r49205 (by decide +kernel)

/-- Row (2,10), `t = 49254 + 59049z`: buyer `29051580178 + 34828517376z`. -/
def route10r49254 : Chain :=
  ⟨⟨29051580178, 34828517376⟩, 16,
    [⟨⟨24512270770, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨18136758475, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8060781547, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r49254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29051580178 34828517376 :=
  path (face J) hinv route10r49254 (by decide +kernel)

/-- Row (2,10), `t = 49312 + 59049z`: buyer `29085789970 + 34828517376z`. -/
def route10r49312 : Chain :=
  ⟨⟨29085789970, 34828517376⟩, 16,
    [⟨⟨16140547099, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r49312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29085789970 34828517376 :=
  path (face J) hinv route10r49312 (by decide +kernel)

/-- Row (2,10), `t = 49331 + 59049z`: buyer `29096996626 + 34828517376z`. -/
def route10r49331 : Chain :=
  ⟨⟨29096996626, 34828517376⟩, 16,
    [⟨⟨24550590898, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8073382996, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1513759348, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨4036691314, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨957925810, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨6465999250, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r49331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29096996626 34828517376 :=
  path (face J) hinv route10r49331 (by decide +kernel)

/-- Row (2,10), `t = 49335 + 59049z`: buyer `29099355922 + 34828517376z`. -/
def route10r49335 : Chain :=
  ⟨⟨29099355922, 34828517376⟩, 16,
    [⟨⟨8074037620, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18166583476, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2270822932, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5109351931, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r49335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29099355922 34828517376 :=
  path (face J) hinv route10r49335 (by decide +kernel)

/-- Row (2,10), `t = 49773 + 59049z`: buyer `29357698834 + 34828517376z`. -/
def route10r49773 : Chain :=
  ⟨⟨29357698834, 34828517376⟩, 16,
    [⟨⟨24770558386, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8698577428, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨16291437202, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9163933426, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r49773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29357698834 34828517376 :=
  path (face J) hinv route10r49773 (by decide +kernel)

/-- Row (2,10), `t = 49862 + 59049z`: buyer `29410193170 + 34828517376z`. -/
def route10r49862 : Chain :=
  ⟨⟨29410193170, 34828517376⟩, 16,
    [⟨⟨16320567826, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6535598482, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r49862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29410193170 34828517376 :=
  path (face J) hinv route10r49862 (by decide +kernel)

/-- Row (2,10), `t = 49944 + 59049z`: buyer `29458558738 + 34828517376z`. -/
def route10r49944 : Chain :=
  ⟨⟨29458558738, 34828517376⟩, 16,
    [⟨⟨24855658930, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16347407275, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3065138866, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨16347407284, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r49944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29458558738 34828517376 :=
  path (face J) hinv route10r49944 (by decide +kernel)

/-- Row (2,10), `t = 50035 + 59049z`: buyer `29512232722 + 34828517376z`. -/
def route10r50035 : Chain :=
  ⟨⟨29512232722, 34828517376⟩, 16,
    [⟨⟨24900946354, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16377192523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16377192532, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r50035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29512232722 34828517376 :=
  path (face J) hinv route10r50035 (by decide +kernel)

/-- Row (2,10), `t = 50040 + 59049z`: buyer `29515181842 + 34828517376z`. -/
def route10r50040 : Chain :=
  ⟨⟨29515181842, 34828517376⟩, 16,
    [⟨⟨16378829083, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r50040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29515181842 34828517376 :=
  path (face J) hinv route10r50040 (by decide +kernel)

/-- Row (2,10), `t = 50046 + 59049z`: buyer `29518720786 + 34828517376z`. -/
def route10r50046 : Chain :=
  ⟨⟨29518720786, 34828517376⟩, 16,
    [⟨⟨24906420658, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13821294043, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4095198235, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r50046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29518720786 34828517376 :=
  path (face J) hinv route10r50046 (by decide +kernel)

/-- Row (2,10), `t = 50213 + 59049z`: buyer `29617221394 + 34828517376z`. -/
def route10r50213 : Chain :=
  ⟨⟨29617221394, 34828517376⟩, 16,
    [⟨⟨24989530546, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16435453780, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨216678322, 254803968⟩, false, 20, 20⟩,
     ⟨⟨27734816980, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨182822347, 214990848⟩, true, 15, 15⟩,
     ⟨⟨6581604754, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r50213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29617221394 34828517376 :=
  path (face J) hinv route10r50213 (by decide +kernel)

/-- Row (2,10), `t = 50397 + 59049z`: buyer `29725749010 + 34828517376z`. -/
def route10r50397 : Chain :=
  ⟨⟨29725749010, 34828517376⟩, 16,
    [⟨⟨16495678900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3092939794, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r50397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29725749010 34828517376 :=
  path (face J) hinv route10r50397 (by decide +kernel)

/-- Row (2,10), `t = 50495 + 59049z`: buyer `29783551762 + 34828517376z`. -/
def route10r50495 : Chain :=
  ⟨⟨29783551762, 34828517376⟩, 16,
    [⟨⟨5229485083, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨16527755323, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r50495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29783551762 34828517376 :=
  path (face J) hinv route10r50495 (by decide +kernel)

/-- Row (2,10), `t = 50582 + 59049z`: buyer `29834866450 + 34828517376z`. -/
def route10r50582 : Chain :=
  ⟨⟨29834866450, 34828517376⟩, 16,
    [⟨⟨25173168562, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16556231323, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨828746290, 967458816⟩, false, 14, 14⟩,
     ⟨⟨9312880123, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6629970322, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r50582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29834866450 34828517376 :=
  path (face J) hinv route10r50582 (by decide +kernel)

/-- Row (2,10), `t = 50591 + 59049z`: buyer `29840174866 + 34828517376z`. -/
def route10r50591 : Chain :=
  ⟨⟨29840174866, 34828517376⟩, 16,
    [⟨⟨2069897140, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨129368539, 150994944⟩, false, 24, 24⟩,
     ⟨⟨4139792596, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3104845588, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6631149970, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r50591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29840174866 34828517376 :=
  path (face J) hinv route10r50591 (by decide +kernel)

/-- Row (2,10), `t = 50876 + 59049z`: buyer `30008274706 + 34828517376z`. -/
def route10r50876 : Chain :=
  ⟨⟨30008274706, 34828517376⟩, 16,
    [⟨⟨26674021963, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨61745419, 71663616⟩, true, 15, 15⟩,
     ⟨⟨2081557675, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1561168180, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨15806827828, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r50876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30008274706 34828517376 :=
  path (face J) hinv route10r50876 (by decide +kernel)

/-- Row (2,10), `t = 50933 + 59049z`: buyer `30041894674 + 34828517376z`. -/
def route10r50933 : Chain :=
  ⟨⟨30041894674, 34828517376⟩, 16,
    [⟨⟨25006675924, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12503337940, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1408213810, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨8335558603, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6675976594, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r50933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30041894674 34828517376 :=
  path (face J) hinv route10r50933 (by decide +kernel)

/-- Row (2,10), `t = 50937 + 59049z`: buyer `30044253970 + 34828517376z`. -/
def route10r50937 : Chain :=
  ⟨⟨30044253970, 34828517376⟩, 16,
    [⟨⟨23738669803, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨16672426516, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16672426642, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5275259956, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r50937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30044253970 34828517376 :=
  path (face J) hinv route10r50937 (by decide +kernel)

/-- Row (2,10), `t = 51037 + 59049z`: buyer `30103236370 + 34828517376z`. -/
def route10r51037 : Chain :=
  ⟨⟨30103236370, 34828517376⟩, 16,
    [⟨⟨25399605682, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨16705157563, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16705157554, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨743289787, 859963392⟩, false, 17, 17⟩,
     ⟨⟨14094976699, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r51037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30103236370 34828517376 :=
  path (face J) hinv route10r51037 (by decide +kernel)

/-- Row (2,10), `t = 51221 + 59049z`: buyer `30211763986 + 34828517376z`. -/
def route10r51221 : Chain :=
  ⟨⟨30211763986, 34828517376⟩, 16,
    [⟨⟨16765382683, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20141175988, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨6713725330, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r51221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30211763986 34828517376 :=
  path (face J) hinv route10r51221 (by decide +kernel)

/-- Row (2,10), `t = 51846 + 59049z`: buyer `30580403986 + 34828517376z`. -/
def route10r51846 : Chain :=
  ⟨⟨30580403986, 34828517376⟩, 16,
    [⟨⟨25802215858, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4027049083, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨19091195659, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5369398804, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4242487924, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r51846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30580403986 34828517376 :=
  path (face J) hinv route10r51846 (by decide +kernel)

/-- Row (2,10), `t = 52004 + 59049z`: buyer `30673596178 + 34828517376z`. -/
def route10r52004 : Chain :=
  ⟨⟨30673596178, 34828517376⟩, 16,
    [⟨⟨25880846770, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9574687540, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9574687666, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨8510833108, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6816354706, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r52004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30673596178 34828517376 :=
  path (face J) hinv route10r52004 (by decide +kernel)

/-- Row (2,10), `t = 52243 + 59049z`: buyer `30814564114 + 34828517376z`. -/
def route10r52243 : Chain :=
  ⟨⟨30814564114, 34828517376⟩, 16,
    [⟨⟨14624881012, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨8549946964, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨801557524, 905969664⟩, false, 25, 25⟩,
     ⟨⟨12173654962, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8115769972, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r52243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30814564114 34828517376 :=
  path (face J) hinv route10r52243 (by decide +kernel)

/-- Row (2,10), `t = 52265 + 59049z`: buyer `30827540242 + 34828517376z`. -/
def route10r52265 : Chain :=
  ⟨⟨30827540242, 34828517376⟩, 16,
    [⟨⟨26010737074, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8553547378, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2706395851, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨6850564498, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r52265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30827540242 34828517376 :=
  path (face J) hinv route10r52265 (by decide +kernel)

/-- Row (2,10), `t = 52314 + 59049z`: buyer `30856441618 + 34828517376z`. -/
def route10r52314 : Chain :=
  ⟨⟨30856441618, 34828517376⟩, 16,
    [⟨⟨7223821723, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8126799508, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2407940596, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨17123132971, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r52314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30856441618 34828517376 :=
  path (face J) hinv route10r52314 (by decide +kernel)

/-- Row (2,10), `t = 52346 + 59049z`: buyer `30875315986 + 34828517376z`. -/
def route10r52346 : Chain :=
  ⟨⟨30875315986, 34828517376⟩, 16,
    [⟨⟨8566803451, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6861181330, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r52346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30875315986 34828517376 :=
  path (face J) hinv route10r52346 (by decide +kernel)

/-- Row (2,10), `t = 52405 + 59049z`: buyer `30910115602 + 34828517376z`. -/
def route10r52405 : Chain :=
  ⟨⟨30910115602, 34828517376⟩, 16,
    [⟨⟨26080410034, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨12864688660, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1608085972, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨17152917076, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12211403698, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨17152918219, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r52405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30910115602 34828517376 :=
  path (face J) hinv route10r52405 (by decide +kernel)

/-- Row (2,10), `t = 52486 + 59049z`: buyer `30957891346 + 34828517376z`. -/
def route10r52486 : Chain :=
  ⟨⟨30957891346, 34828517376⟩, 16,
    [⟨⟨26120720818, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨17179430356, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12884572756, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨14495144338, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8153518708, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r52486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30957891346 34828517376 :=
  path (face J) hinv route10r52486 (by decide +kernel)

/-- Row (2,10), `t = 52499 + 59049z`: buyer `30965559058 + 34828517376z`. -/
def route10r52499 : Chain :=
  ⟨⟨30965559058, 34828517376⟩, 16,
    [⟨⟨26127190450, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨17183685394, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨604113940, 679477248⟩, true, 23, 23⟩,
     ⟨⟨8591843476, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨33561883, 37748736⟩, true, 22, 22⟩,
     ⟨⟨6881235346, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r52499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30965559058 34828517376 :=
  path (face J) hinv route10r52499 (by decide +kernel)

/-- Row (2,10), `t = 52855 + 59049z`: buyer `31175536402 + 34828517376z`. -/
def route10r52855 : Chain :=
  ⟨⟨31175536402, 34828517376⟩, 16,
    [⟨⟨14597050420, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8650103986, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10947787867, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨4865683474, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r52855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31175536402 34828517376 :=
  path (face J) hinv route10r52855 (by decide +kernel)

/-- Row (2,10), `t = 52938 + 59049z`: buyer `31224491794 + 34828517376z`. -/
def route10r52938 : Chain :=
  ⟨⟨31224491794, 34828517376⟩, 16,
    [⟨⟨26345664946, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨19493296498, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1082960875, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨17327372500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4331843668, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r52938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31224491794 34828517376 :=
  path (face J) hinv route10r52938 (by decide +kernel)

/-- Row (2,10), `t = 52958 + 59049z`: buyer `31236288274 + 34828517376z`. -/
def route10r52958 : Chain :=
  ⟨⟨31236288274, 34828517376⟩, 16,
    [⟨⟨17333920882, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨867674674, 967458816⟩, false, 14, 14⟩,
     ⟨⟨4333480219, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6941397394, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r52958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31236288274 34828517376 :=
  path (face J) hinv route10r52958 (by decide +kernel)

/-- Row (2,10), `t = 52969 + 59049z`: buyer `31242776338 + 34828517376z`. -/
def route10r52969 : Chain :=
  ⟨⟨31242776338, 34828517376⟩, 16,
    [⟨⟨14828114548, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨29257067179, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8668760635, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨29257067188, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r52969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31242776338 34828517376 :=
  path (face J) hinv route10r52969 (by decide +kernel)

/-- Row (2,10), `t = 53489 + 59049z`: buyer `31549484818 + 34828517376z`. -/
def route10r53489 : Chain :=
  ⟨⟨31549484818, 34828517376⟩, 16,
    [⟨⟨14973681268, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨17507722708, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨461629396, 509607936⟩, false, 21, 21⟩,
     ⟨⟨30810043, 34012224⟩, true, 6, 6⟩,
     ⟨⟨7010996626, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r53489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31549484818 34828517376 :=
  path (face J) hinv route10r53489 (by decide +kernel)

/-- Row (2,10), `t = 53584 + 59049z`: buyer `31605518098 + 34828517376z`. -/
def route10r53584 : Chain :=
  ⟨⟨31605518098, 34828517376⟩, 16,
    [⟨⟨26667155890, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨17538817195, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2081021716, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨17538817204, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨24972261211, 27518828544⟩, true, 22, 22⟩], 16⟩

theorem row10r53584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31605518098 34828517376 :=
  path (face J) hinv route10r53584 (by decide +kernel)

/-- Row (2,10), `t = 53628 + 59049z`: buyer `31631470354 + 34828517376z`. -/
def route10r53628 : Chain :=
  ⟨⟨31631470354, 34828517376⟩, 16,
    [⟨⟨26689053106, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8776609426, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4936842802, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨22215792619, 24461180928⟩, true, 25, 25⟩], 16⟩

theorem row10r53628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31631470354 34828517376 :=
  path (face J) hinv route10r53628 (by decide +kernel)

/-- Row (2,10), `t = 53771 + 59049z`: buyer `31715815186 + 34828517376z`. -/
def route10r53771 : Chain :=
  ⟨⟨31715815186, 34828517376⟩, 16,
    [⟨⟨17600024251, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11137515346, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r53771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31715815186 34828517376 :=
  path (face J) hinv route10r53771 (by decide +kernel)

/-- Row (2,10), `t = 53777 + 59049z`: buyer `31719354130 + 34828517376z`. -/
def route10r53777 : Chain :=
  ⟨⟨31719354130, 34828517376⟩, 16,
    [⟨⟨17601988114, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26402982283, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨28194981652, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨825093163, 905969664⟩, false, 25, 25⟩,
     ⟨⟨7048745362, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r53777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31719354130 34828517376 :=
  path (face J) hinv route10r53777 (by decide +kernel)

/-- Row (2,10), `t = 53853 + 59049z`: buyer `31764180754 + 34828517376z`. -/
def route10r53853 : Chain :=
  ⟨⟨31764180754, 34828517376⟩, 16,
    [⟨⟨25097624299, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨17626863700, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13220147764, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨13220147755, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5577249844, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r53853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31764180754 34828517376 :=
  path (face J) hinv route10r53853 (by decide +kernel)

/-- Row (2,10), `t = 53903 + 59049z`: buyer `31793671954 + 34828517376z`. -/
def route10r53903 : Chain :=
  ⟨⟨31793671954, 34828517376⟩, 16,
    [⟨⟨26825910706, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8821614610, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2791214011, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨28261041940, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨465202315, 509607936⟩, true, 21, 21⟩,
     ⟨⟨7065260434, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r53903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31793671954 34828517376 :=
  path (face J) hinv route10r53903 (by decide +kernel)

/-- Row (2,10), `t = 53944 + 59049z`: buyer `31817854738 + 34828517376z`. -/
def route10r53944 : Chain :=
  ⟨⟨31817854738, 34828517376⟩, 16,
    [⟨⟨15101052148, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨17656648948, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8380011124, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r53944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31817854738 34828517376 :=
  path (face J) hinv route10r53944 (by decide +kernel)

/-- Row (2,10), `t = 54030 + 59049z`: buyer `31868579602 + 34828517376z`. -/
def route10r54030 : Chain :=
  ⟨⟨31868579602, 34828517376⟩, 16,
    [⟨⟨19895397355, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1657949716, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨21857716, 23887872⟩, false, 15, 15⟩,
     ⟨⟨6631792948, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4421199412, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r54030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31868579602 34828517376 :=
  path (face J) hinv route10r54030 (by decide +kernel)

/-- Row (2,10), `t = 54225 + 59049z`: buyer `31983595282 + 34828517376z`. -/
def route10r54225 : Chain :=
  ⟨⟨31983595282, 34828517376⟩, 16,
    [⟨⟨26986158514, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4211831476, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨17748623179, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r54225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31983595282 34828517376 :=
  path (face J) hinv route10r54225 (by decide +kernel)

/-- Row (2,10), `t = 54308 + 59049z`: buyer `32032550674 + 34828517376z`. -/
def route10r54308 : Chain :=
  ⟨⟨32032550674, 34828517376⟩, 16,
    [⟨⟨15202948852, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨17775789940, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9998881867, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨16016275378, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨7118344594, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r54308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32032550674 34828517376 :=
  path (face J) hinv route10r54308 (by decide +kernel)

/-- Row (2,10), `t = 54316 + 59049z`: buyer `32037269266 + 34828517376z`. -/
def route10r54316 : Chain :=
  ⟨⟨32037269266, 34828517376⟩, 16,
    [⟨⟨27031445938, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5625199540, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨13333806100, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨17778408427, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r54316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32037269266 34828517376 :=
  path (face J) hinv route10r54316 (by decide +kernel)

/-- Row (2,10), `t = 54712 + 59049z`: buyer `32270839570 + 34828517376z`. -/
def route10r54712 : Chain :=
  ⟨⟨32270839570, 34828517376⟩, 16,
    [⟨⟨8954011675, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r54712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32270839570 34828517376 :=
  path (face J) hinv route10r54712 (by decide +kernel)

/-- Row (2,10), `t = 54862 + 59049z`: buyer `32359313170 + 34828517376z`. -/
def route10r54862 : Chain :=
  ⟨⟨32359313170, 34828517376⟩, 16,
    [⟨⟨11363489947, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨17957119915, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r54862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32359313170 34828517376 :=
  path (face J) hinv route10r54862 (by decide +kernel)

/-- Row (2,10), `t = 54953 + 59049z`: buyer `32412987154 + 34828517376z`. -/
def route10r54953 : Chain :=
  ⟨⟨32412987154, 34828517376⟩, 16,
    [⟨⟨27348457906, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13490178868, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨17986905163, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r54953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32412987154 34828517376 :=
  path (face J) hinv route10r54953 (by decide +kernel)

/-- Row (2,10), `t = 55053 + 59049z`: buyer `32471969554 + 34828517376z`. -/
def route10r55053 : Chain :=
  ⟨⟨32471969554, 34828517376⟩, 16,
    [⟨⟨17104576555, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6757363540, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2850762772, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨4504909051, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r55053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32471969554 34828517376 :=
  path (face J) hinv route10r55053 (by decide +kernel)

/-- Row (2,10), `t = 55159 + 59049z`: buyer `32534490898 + 34828517376z`. -/
def route10r55159 : Chain :=
  ⟨⟨32534490898, 34828517376⟩, 16,
    [⟨⟨9027165556, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3213283060, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨12853132210, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8568754804, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r55159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32534490898 34828517376 :=
  path (face J) hinv route10r55159 (by decide +kernel)

/-- Row (2,10), `t = 55248 + 59049z`: buyer `32586985234 + 34828517376z`. -/
def route10r55248 : Chain :=
  ⟨⟨32586985234, 34828517376⟩, 16,
    [⟨⟨27495268786, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4291290235, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1130216338, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨22886881588, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9041730868, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r55248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32586985234 34828517376 :=
  path (face J) hinv route10r55248 (by decide +kernel)

/-- Row (2,10), `t = 55250 + 59049z`: buyer `32588164882 + 34828517376z`. -/
def route10r55250 : Chain :=
  ⟨⟨32588164882, 34828517376⟩, 16,
    [⟨⟨28967257675, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1271539387, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨6781544011, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9042058162, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17165782324, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r55250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32588164882 34828517376 :=
  path (face J) hinv route10r55250 (by decide +kernel)

/-- Row (2,10), `t = 55440 + 59049z`: buyer `32700231442 + 34828517376z`. -/
def route10r55440 : Chain :=
  ⟨⟨32700231442, 34828517376⟩, 16,
    [⟨⟨27590820274, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4306203316, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨478467019, 509607936⟩, false, 21, 21⟩,
     ⟨⟨9073152667, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r55440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32700231442 34828517376 :=
  path (face J) hinv route10r55440 (by decide +kernel)

/-- Row (2,10), `t = 55523 + 59049z`: buyer `32749186834 + 34828517376z`. -/
def route10r55523 : Chain :=
  ⟨⟨32749186834, 34828517376⟩, 16,
    [⟨⟨9086736052, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2425865716, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨11500400404, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2156325076, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨7277597074, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r55523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32749186834 34828517376 :=
  path (face J) hinv route10r55523 (by decide +kernel)

/-- Row (2,10), `t = 55541 + 59049z`: buyer `32759803666 + 34828517376z`. -/
def route10r55541 : Chain :=
  ⟨⟨32759803666, 34828517376⟩, 16,
    [⟨⟨27641084338, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨5112946036, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨9089681842, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨909994546, 967458816⟩, false, 14, 14⟩,
     ⟨⟨12942144658, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7279956370, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r55541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32759803666 34828517376 :=
  path (face J) hinv route10r55541 (by decide +kernel)

/-- Row (2,10), `t = 55597 + 59049z`: buyer `32792833810 + 34828517376z`. -/
def route10r55597 : Chain :=
  ⟨⟨32792833810, 34828517376⟩, 16,
    [⟨⟨2274711634, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2878931890, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨18197693074, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨269899867, 286654464⟩, true, 17, 17⟩,
     ⟨⟨30708607060, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r55597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32792833810 34828517376 :=
  path (face J) hinv route10r55597 (by decide +kernel)

/-- Row (2,10), `t = 55812 + 59049z`: buyer `32919645970 + 34828517376z`. -/
def route10r55812 : Chain :=
  ⟨⟨32919645970, 34828517376⟩, 16,
    [⟨⟨27775951282, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9134032402, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨481677490, 509607936⟩, true, 21, 21⟩,
     ⟨⟨120419371, 127401984⟩, false, 19, 19⟩,
     ⟨⟨11560259764, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r55812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32919645970 34828517376 :=
  path (face J) hinv route10r55812 (by decide +kernel)

/-- Row (2,10), `t = 56035 + 59049z`: buyer `33051176722 + 34828517376z`. -/
def route10r56035 : Chain :=
  ⟨⟨33051176722, 34828517376⟩, 16,
    [⟨⟨27886930354, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨6971732587, 7346640384⟩, false, 9, 9⟩,
     ⟨⟨18341055028, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9563419, 10077696⟩, false, 9, 9⟩,
     ⟨⟨8704836667, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r56035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33051176722 34828517376 :=
  path (face J) hinv route10r56035 (by decide +kernel)

/-- Row (2,10), `t = 56043 + 59049z`: buyer `33055895314 + 34828517376z`. -/
def route10r56043 : Chain :=
  ⟨⟨33055895314, 34828517376⟩, 16,
    [⟨⟨26118238267, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18343673515, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r56043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33055895314 34828517376 :=
  path (face J) hinv route10r56043 (by decide +kernel)

/-- Row (2,10), `t = 56136 + 59049z`: buyer `33110748946 + 34828517376z`. -/
def route10r56136 : Chain :=
  ⟨⟨33110748946, 34828517376⟩, 16,
    [⟨⟨15503158171, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18374113387, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r56136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33110748946 34828517376 :=
  path (face J) hinv route10r56136 (by decide +kernel)

/-- Row (2,10), `t = 56145 + 59049z`: buyer `33116057362 + 34828517376z`. -/
def route10r56145 : Chain :=
  ⟨⟨33116057362, 34828517376⟩, 16,
    [⟨⟨27941673394, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9812165140, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4594264795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7752821842, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r56145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33116057362 34828517376 :=
  path (face J) hinv route10r56145 (by decide +kernel)

/-- Row (2,10), `t = 56158 + 59049z`: buyer `33123725074 + 34828517376z`. -/
def route10r56158 : Chain :=
  ⟨⟨33123725074, 34828517376⟩, 16,
    [⟨⟨27948143026, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10339489243, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2297664370, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9190657108, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r56158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33123725074 34828517376 :=
  path (face J) hinv route10r56158 (by decide +kernel)

/-- Row (2,10), `t = 56168 + 59049z`: buyer `33129623314 + 34828517376z`. -/
def route10r56168 : Chain :=
  ⟨⟨33129623314, 34828517376⟩, 16,
    [⟨⟨29448554059, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9192293659, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r56168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33129623314 34828517376 :=
  path (face J) hinv route10r56168 (by decide +kernel)

/-- Row (2,10), `t = 56340 + 59049z`: buyer `33231073042 + 34828517376z`. -/
def route10r56340 : Chain :=
  ⟨⟨33231073042, 34828517376⟩, 16,
    [⟨⟨28038717874, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨31118992939, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1641040651, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨324156178, 339738624⟩, true, 22, 22⟩,
     ⟨⟨6915331828, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2593249435, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨9220442356, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r56340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33231073042 34828517376 :=
  path (face J) hinv route10r56340 (by decide +kernel)

/-- Row (2,10), `t = 56509 + 59049z`: buyer `33330753298 + 34828517376z`. -/
def route10r56509 : Chain :=
  ⟨⟨33330753298, 34828517376⟩, 16,
    [⟨⟨28122823090, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨7030705771, 7346640384⟩, false, 9, 9⟩,
     ⟨⟨31212337780, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5852313298, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4389234994, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4624050043, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r56509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33330753298 34828517376 :=
  path (face J) hinv route10r56509 (by decide +kernel)

/-- Row (2,10), `t = 56552 + 59049z`: buyer `33356115730 + 34828517376z`. -/
def route10r56552 : Chain :=
  ⟨⟨33356115730, 34828517376⟩, 16,
    [⟨⟨2313784315, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2779676308, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨13882705876, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20824058836, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r56552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33356115730 34828517376 :=
  path (face J) hinv route10r56552 (by decide +kernel)

/-- Row (2,10), `t = 56704 + 59049z`: buyer `33445768978 + 34828517376z`. -/
def route10r56704 : Chain :=
  ⟨⟨33445768978, 34828517376⟩, 16,
    [⟨⟨28219867570, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨8808762196, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨290000404, 301989888⟩, true, 25, 25⟩,
     ⟨⟨9280012852, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r56704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33445768978 34828517376 :=
  path (face J) hinv route10r56704 (by decide +kernel)

/-- Row (2,10), `t = 56756 + 59049z`: buyer `33476439826 + 34828517376z`. -/
def route10r56756 : Chain :=
  ⟨⟨33476439826, 34828517376⟩, 16,
    [⟨⟨28245746098, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4644261460, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13932785620, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨31348764235, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨32691835, 34012224⟩, true, 6, 6⟩,
     ⟨⟨7439208850, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r56756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33476439826 34828517376 :=
  path (face J) hinv route10r56756 (by decide +kernel)

/-- Row (2,10), `t = 56835 + 59049z`: buyer `33523035922 + 34828517376z`. -/
def route10r56835 : Chain :=
  ⟨⟨33523035922, 34828517376⟩, 16,
    [⟨⟨15910347124, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨13952177524, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨9301451707, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2325362923, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨20928266290, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r56835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33523035922 34828517376 :=
  path (face J) hinv route10r56835 (by decide +kernel)

/-- Row (2,10), `t = 56860 + 59049z`: buyer `33537781522 + 34828517376z`. -/
def route10r56860 : Chain :=
  ⟨⟨33537781522, 34828517376⟩, 16,
    [⟨⟨18611086132, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1962887995, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨13249493938, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8832995956, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r56860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33537781522 34828517376 :=
  path (face J) hinv route10r56860 (by decide +kernel)

/-- Row (2,10), `t = 57068 + 59049z`: buyer `33660464914 + 34828517376z`. -/
def route10r57068 : Chain :=
  ⟨⟨33660464914, 34828517376⟩, 16,
    [⟨⟨29920413259, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨328344715, 339738624⟩, false, 22, 22⟩,
     ⟨⟨9339583348, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r57068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33660464914 34828517376 :=
  path (face J) hinv route10r57068 (by decide +kernel)

/-- Row (2,10), `t = 57134 + 59049z`: buyer `33699393298 + 34828517376z`. -/
def route10r57134 : Chain :=
  ⟨⟨33699393298, 34828517376⟩, 16,
    [⟨⟨15994047988, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨18700769179, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨936094258, 967458816⟩, true, 14, 14⟩,
     ⟨⟨10519182667, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨7488754066, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33699393298 34828517376 :=
  path (face J) hinv route10r57134 (by decide +kernel)

/-- Row (2,10), `t = 57179 + 59049z`: buyer `33725935378 + 34828517376z`. -/
def route10r57179 : Chain :=
  ⟨⟨33725935378, 34828517376⟩, 16,
    [⟨⟨16006645108, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨9357749074, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7494652306, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33725935378 34828517376 :=
  path (face J) hinv route10r57179 (by decide +kernel)

/-- Row (2,10), `t = 57224 + 59049z`: buyer `33752477458 + 34828517376z`. -/
def route10r57224 : Chain :=
  ⟨⟨33752477458, 34828517376⟩, 16,
    [⟨⟨18730227124, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14047670386, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨329242267, 339738624⟩, true, 22, 22⟩,
     ⟨⟨7500550546, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33752477458 34828517376 :=
  path (face J) hinv route10r57224 (by decide +kernel)

/-- Row (2,10), `t = 57395 + 59049z`: buyer `33853337362 + 34828517376z`. -/
def route10r57395 : Chain :=
  ⟨⟨33853337362, 34828517376⟩, 16,
    [⟨⟨4696549300, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨660452203, 679477248⟩, false, 23, 23⟩,
     ⟨⟨5283617707, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨220150738, 226492416⟩, true, 23, 23⟩,
     ⟨⟨7522963858, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33853337362 34828517376 :=
  path (face J) hinv route10r57395 (by decide +kernel)

/-- Row (2,10), `t = 57589 + 59049z`: buyer `33967763218 + 34828517376z`. -/
def route10r57589 : Chain :=
  ⟨⟨33967763218, 34828517376⟩, 16,
    [⟨⟨16121418868, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨18849695419, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨994026907, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨8946242164, 9172942848⟩, false, 22, 22⟩], 16⟩

theorem row10r57589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33967763218 34828517376 :=
  path (face J) hinv route10r57589 (by decide +kernel)

/-- Row (2,10), `t = 57591 + 59049z`: buyer `33968942866 + 34828517376z`. -/
def route10r57591 : Chain :=
  ⟨⟨33968942866, 34828517376⟩, 16,
    [⟨⟨16121978740, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨21206643796, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨10603322290, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨18850350043, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r57591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33968942866 34828517376 :=
  path (face J) hinv route10r57591 (by decide +kernel)

/-- Row (2,10), `t = 57620 + 59049z`: buyer `33986047762 + 34828517376z`. -/
def route10r57620 : Chain :=
  ⟨⟨33986047762, 34828517376⟩, 16,
    [⟨⟨28675727794, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9429921019, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨944056882, 967458816⟩, true, 14, 14⟩,
     ⟨⟨2357480251, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3978247915, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7552455058, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33986047762 34828517376 :=
  path (face J) hinv route10r57620 (by decide +kernel)

/-- Row (2,10), `t = 57636 + 59049z`: buyer `33995484946 + 34828517376z`. -/
def route10r57636 : Chain :=
  ⟨⟨33995484946, 34828517376⟩, 16,
    [⟨⟨28683690418, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨13430315035, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨14148809236, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨139899115, 143327232⟩, false, 16, 16⟩,
     ⟨⟨11938057876, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨9432539506, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r57636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33995484946 34828517376 :=
  path (face J) hinv route10r57636 (by decide +kernel)

/-- Row (2,10), `t = 57950 + 59049z`: buyer `34180689682 + 34828517376z`. -/
def route10r57950 : Chain :=
  ⟨⟨34180689682, 34828517376⟩, 16,
    [⟨⟨30382835275, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨889118164, 905969664⟩, true, 25, 25⟩,
     ⟨⟨18967854484, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r57950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34180689682 34828517376 :=
  path (face J) hinv route10r57950 (by decide +kernel)

/-- Row (2,10), `t = 57953 + 59049z`: buyer `34182459154 + 34828517376z`. -/
def route10r57953 : Chain :=
  ⟨⟨34182459154, 34828517376⟩, 16,
    [⟨⟨16223315572, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨18968836411, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨24007433716, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9484418260, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨500154868, 509607936⟩, false, 21, 21⟩,
     ⟨⟨14226627250, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7596102034, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r57953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34182459154 34828517376 :=
  path (face J) hinv route10r57953 (by decide +kernel)

/-- Row (2,10), `t = 58042 + 59049z`: buyer `34234953490 + 34828517376z`. -/
def route10r58042 : Chain :=
  ⟨⟨34234953490, 34828517376⟩, 16,
    [⟨⟨28885742002, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨18997967035, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27049839796, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8014767346, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r58042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34234953490 34828517376 :=
  path (face J) hinv route10r58042 (by decide +kernel)

/-- Row (2,10), `t = 58250 + 59049z`: buyer `34357636882 + 34828517376z`. -/
def route10r58250 : Chain :=
  ⟨⟨34357636882, 34828517376⟩, 16,
    [⟨⟨28599071410, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨27146774962, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨30540121876, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9533023732, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7635030418, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r58250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34357636882 34828517376 :=
  path (face J) hinv route10r58250 (by decide +kernel)

/-- Row (2,10), `t = 58405 + 59049z`: buyer `34449059602 + 34828517376z`. -/
def route10r58405 : Chain :=
  ⟨⟨34449059602, 34828517376⟩, 16,
    [⟨⟨29066394034, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨9073003348, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1344148651, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨19116780724, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r58405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34449059602 34828517376 :=
  path (face J) hinv route10r58405 (by decide +kernel)

/-- Row (2,10), `t = 58507 + 59049z`: buyer `34509221650 + 34828517376z`. -/
def route10r58507 : Chain :=
  ⟨⟨34509221650, 34828517376⟩, 16,
    [⟨⟨12118464667, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4787541595, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6059232370, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨9088848532, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨19150166386, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r58507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34509221650 34828517376 :=
  path (face J) hinv route10r58507 (by decide +kernel)

/-- Row (2,10), `t = 58639 + 59049z`: buyer `34587078418 + 34828517376z`. -/
def route10r58639 : Chain :=
  ⟨⟨34587078418, 34828517376⟩, 16,
    [⟨⟨29182847410, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨2399171419, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨12145805362, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨21592542898, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨28790057044, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r58639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34587078418 34828517376 :=
  path (face J) hinv route10r58639 (by decide +kernel)

/-- Row (2,10), `t = 58716 + 59049z`: buyer `34632494866 + 34828517376z`. -/
def route10r58716 : Chain :=
  ⟨⟨34632494866, 34828517376⟩, 16,
    [⟨⟨29221167538, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10810448020, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7206965362, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9609287131, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r58716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34632494866 34828517376 :=
  path (face J) hinv route10r58716 (by decide +kernel)

/-- Row (2,10), `t = 58718 + 59049z`: buyer `34633674514 + 34828517376z`. -/
def route10r58718 : Chain :=
  ⟨⟨34633674514, 34828517376⟩, 16,
    [⟨⟨21621632491, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨962046514, 967458816⟩, true, 14, 14⟩,
     ⟨⟨9609614443, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7696372114, 7739670528⟩, false, 17, 17⟩], 16⟩

theorem row10r58718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34633674514 34828517376 :=
  path (face J) hinv route10r58718 (by decide +kernel)

/-- Row (2,10), `t = 58769 + 59049z`: buyer `34663755538 + 34828517376z`. -/
def route10r58769 : Chain :=
  ⟨⟨34663755538, 34828517376⟩, 16,
    [⟨⟨30812227147, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨112710475, 113246208⟩, true, 22, 22⟩,
     ⟨⟨19235921716, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r58769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34663755538 34828517376 :=
  path (face J) hinv route10r58769 (by decide +kernel)

/-- Row (2,10), `t = 59000 + 59049z`: buyer `34800004882 + 34828517376z`. -/
def route10r59000 : Chain :=
  ⟨⟨34800004882, 34828517376⟩, 16,
    [⟨⟨20622225115, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨4073525947, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1206970651, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨14483647819, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨16294103794, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r59000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34800004882 34828517376 :=
  path (face J) hinv route10r59000 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row10
