import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on rows (2,9)-(2,10): 149+337 new classes

Formalizes the 149+337 new exact face-price Bottom-helper paths of
n-dcfbaaf40d on rows (2,9) and (2,10) (t lists in note.md, mod
19683), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 486 whole ternary progressions only (each 1/19683
of its row parameter, not lifts of the 222+454 mod-6561 classes,
whose 666+1362 lifts are excluded; row-9 parents 2322, 2842,
4917, 5403 and row-10 parents 209, 575, 1019, 1046, 1061, 1603,
2396, 2523, 3233, 3513, 3800, 3926, 6113 mod 6561 have all
three lifts paid by separate certificates, no mod-6561
certificate): no whole row is closed, neither callback is
discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Rows910
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 135 + 19683z`: buyer `40054546 + 5804752896z`. -/
def route9r135 : Chain :=
  ⟨⟨40054546, 5804752896⟩, 15,
    [⟨⟨37508788, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨25005844, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨520948, 75497472⟩, false, 23, 23⟩,
     ⟨⟨8901010, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40054546 5804752896 :=
  path (face J) hinv route9r135 (by decide +kernel)

/-- Row (2,9), `t = 234 + 19683z`: buyer `69250834 + 5804752896z`. -/
def route9r234 : Chain :=
  ⟨⟨69250834, 5804752896⟩, 15,
    [⟨⟨28821970, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1923634, 161243136⟩, false, 13, 13⟩,
     ⟨⟨27358354, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨15389074, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69250834 5804752896 :=
  path (face J) hinv route9r234 (by decide +kernel)

/-- Row (2,9), `t = 543 + 19683z`: buyer `160378642 + 5804752896z`. -/
def route9r543 : Chain :=
  ⟨⟨160378642, 5804752896⟩, 15,
    [⟨⟨142558795, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨16687252, 603979776⟩, true, 26, 26⟩,
     ⟨⟨25030900, 905969664⟩, false, 25, 25⟩,
     ⟨⟨112639051, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨84479284, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160378642 5804752896 :=
  path (face J) hinv route9r543 (by decide +kernel)

/-- Row (2,9), `t = 606 + 19683z`: buyer `178958098 + 5804752896z`. -/
def route9r606 : Chain :=
  ⟨⟨178958098, 5804752896⟩, 15,
    [⟨⟨159073867, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨55861012, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1163764, 37748736⟩, false, 22, 22⟩,
     ⟨⟨552340, 17915904⟩, false, 13, 13⟩,
     ⟨⟨167583988, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178958098 5804752896 :=
  path (face J) hinv route9r606 (by decide +kernel)

/-- Row (2,9), `t = 620 + 19683z`: buyer `183086866 + 5804752896z`. -/
def route9r620 : Chain :=
  ⟨⟨183086866, 5804752896⟩, 15,
    [⟨⟨85725172, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨57150100, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨19050004, 603979776⟩, false, 26, 26⟩,
     ⟨⟨8036722, 254803968⟩, true, 20, 20⟩,
     ⟨⟨32146939, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183086866 5804752896 :=
  path (face J) hinv route9r620 (by decide +kernel)

/-- Row (2,9), `t = 635 + 19683z`: buyer `187510546 + 5804752896z`. -/
def route9r635 : Chain :=
  ⟨⟨187510546, 5804752896⟩, 15,
    [⟨⟨98770987, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨39020635, 1207959552⟩, true, 27, 27⟩], 15⟩

theorem row9r635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187510546 5804752896 :=
  path (face J) hinv route9r635 (by decide +kernel)

/-- Row (2,9), `t = 720 + 19683z`: buyer `212578066 + 5804752896z`. -/
def route9r720 : Chain :=
  ⟨⟨212578066, 5804752896⟩, 15,
    [⟨⟨176948587, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨47239570, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212578066 5804752896 :=
  path (face J) hinv route9r720 (by decide +kernel)

/-- Row (2,9), `t = 1440 + 19683z`: buyer `424914706 + 5804752896z`. -/
def route9r1440 : Chain :=
  ⟨⟨424914706, 5804752896⟩, 15,
    [⟨⟨353696212, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12434635, 169869312⟩, false, 21, 21⟩,
     ⟨⟨88423858, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨94425490, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r1440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424914706 5804752896 :=
  path (face J) hinv route9r1440 (by decide +kernel)

/-- Row (2,9), `t = 1506 + 19683z`: buyer `444378898 + 5804752896z`. -/
def route9r1506 : Chain :=
  ⟨⟨444378898, 5804752896⟩, 15,
    [⟨⟨395003467, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨369898075, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r1506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444378898 5804752896 :=
  path (face J) hinv route9r1506 (by decide +kernel)

/-- Row (2,9), `t = 1674 + 19683z`: buyer `493924114 + 5804752896z`. -/
def route9r1674 : Chain :=
  ⟨⟨493924114, 5804752896⟩, 15,
    [⟨⟨205569595, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨411139243, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨21681172, 254803968⟩, true, 20, 20⟩,
     ⟨⟨411139252, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨246962098, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨109760914, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r1674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 493924114 5804752896 :=
  path (face J) hinv route9r1674 (by decide +kernel)

/-- Row (2,9), `t = 1747 + 19683z`: buyer `515452690 + 5804752896z`. -/
def route9r1747 : Chain :=
  ⟨⟨515452690, 5804752896⟩, 15,
    [⟨⟨321794578, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨9545419, 107495424⟩, false, 14, 14⟩,
     ⟨⟨114545035, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨214529707, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨407271259, 4586471424⟩, true, 21, 21⟩], 15⟩

theorem row9r1747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 515452690 5804752896 :=
  path (face J) hinv route9r1747 (by decide +kernel)

/-- Row (2,9), `t = 1758 + 19683z`: buyer `518696722 + 5804752896z`. -/
def route9r1758 : Chain :=
  ⟨⟨518696722, 5804752896⟩, 15,
    [⟨⟨461063755, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨91074322, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨431759755, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨273222964, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r1758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 518696722 5804752896 :=
  path (face J) hinv route9r1758 (by decide +kernel)

/-- Row (2,9), `t = 1841 + 19683z`: buyer `543174418 + 5804752896z`. -/
def route9r1841 : Chain :=
  ⟨⟨543174418, 5804752896⟩, 15,
    [⟨⟨226067410, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4470571, 47775744⟩, true, 16, 16⟩,
     ⟨⟨254325835, 2717908992⟩, false, 25, 25⟩], 15⟩

theorem row9r1841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 543174418 5804752896 :=
  path (face J) hinv route9r1841 (by decide +kernel)

/-- Row (2,9), `t = 1901 + 19683z`: buyer `560869138 + 5804752896z`. -/
def route9r1901 : Chain :=
  ⟨⟨560869138, 5804752896⟩, 15,
    [⟨⟨221577931, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨466863787, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r1901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 560869138 5804752896 :=
  path (face J) hinv route9r1901 (by decide +kernel)

/-- Row (2,9), `t = 2083 + 19683z`: buyer `614543122 + 5804752896z`. -/
def route9r2083 : Chain :=
  ⟨⟨614543122, 5804752896⟩, 15,
    [⟨⟨511541659, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r2083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 614543122 5804752896 :=
  path (face J) hinv route9r2083 (by decide +kernel)

/-- Row (2,9), `t = 2113 + 19683z`: buyer `623390482 + 5804752896z`. -/
def route9r2113 : Chain :=
  ⟨⟨623390482, 5804752896⟩, 15,
    [⟨⟨437827060, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨138531250, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨518906260, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨180379, 1679616⟩, false, 8, 8⟩,
     ⟨⟨164185147, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r2113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 623390482 5804752896 :=
  path (face J) hinv route9r2113 (by decide +kernel)

/-- Row (2,9), `t = 2322 + 19683z`: buyer `685027090 + 5804752896z`. -/
def route9r2322 : Chain :=
  ⟨⟨685027090, 5804752896⟩, 15,
    [⟨⟨641488564, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨106914763, 905969664⟩, true, 25, 25⟩,
     ⟨⟨71276491, 603979776⟩, false, 26, 26⟩,
     ⟨⟨152228242, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r2322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 685027090 5804752896 :=
  path (face J) hinv route9r2322 (by decide +kernel)

/-- Row (2,9), `t = 2448 + 19683z`: buyer `722186002 + 5804752896z`. -/
def route9r2448 : Chain :=
  ⟨⟨722186002, 5804752896⟩, 15,
    [⟨⟨300571444, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨56357371, 452984832⟩, false, 24, 24⟩,
     ⟨⟨338144050, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨150285682, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨160485778, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r2448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722186002 5804752896 :=
  path (face J) hinv route9r2448 (by decide +kernel)

/-- Row (2,9), `t = 2491 + 19683z`: buyer `734867218 + 5804752896z`. -/
def route9r2491 : Chain :=
  ⟨⟨734867218, 5804752896⟩, 15,
    [⟨⟨688160980, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨212635, 1679616⟩, false, 8, 8⟩,
     ⟨⟨305849323, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r2491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 734867218 5804752896 :=
  path (face J) hinv route9r2491 (by decide +kernel)

/-- Row (2,9), `t = 2599 + 19683z`: buyer `766717714 + 5804752896z`. -/
def route9r2599 : Chain :=
  ⟨⟨766717714, 5804752896⟩, 15,
    [⟨⟨319105396, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2493010, 18874368⟩, false, 21, 21⟩,
     ⟨⟨201933883, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r2599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 766717714 5804752896 :=
  path (face J) hinv route9r2599 (by decide +kernel)

/-- Row (2,9), `t = 2683 + 19683z`: buyer `791490322 + 5804752896z`. -/
def route9r2683 : Chain :=
  ⟨⟨791490322, 5804752896⟩, 15,
    [⟨⟨658831348, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨208458388, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨494123563, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨247061755, 1811939328⟩, false, 26, 26⟩], 15⟩

theorem row9r2683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 791490322 5804752896 :=
  path (face J) hinv route9r2683 (by decide +kernel)

/-- Row (2,9), `t = 2691 + 19683z`: buyer `793849618 + 5804752896z`. -/
def route9r2691 : Chain :=
  ⟨⟨793849618, 5804752896⟩, 15,
    [⟨⟨660795211, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨139386484, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨330397579, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨92924299, 679477248⟩, false, 23, 23⟩,
     ⟨⟨176411026, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r2691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 793849618 5804752896 :=
  path (face J) hinv route9r2691 (by decide +kernel)

/-- Row (2,9), `t = 2811 + 19683z`: buyer `829239058 + 5804752896z`. -/
def route9r2811 : Chain :=
  ⟨⟨829239058, 5804752896⟩, 15,
    [⟨⟨690253147, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r2811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 829239058 5804752896 :=
  path (face J) hinv route9r2811 (by decide +kernel)

/-- Row (2,9), `t = 2842 + 19683z`: buyer `838381330 + 5804752896z`. -/
def route9r2842 : Chain :=
  ⟨⟨838381330, 5804752896⟩, 15,
    [⟨⟨588822004, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨697863115, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨220808251, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r2842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 838381330 5804752896 :=
  path (face J) hinv route9r2842 (by decide +kernel)

/-- Row (2,9), `t = 2975 + 19683z`: buyer `877604626 + 5804752896z`. -/
def route9r2975 : Chain :=
  ⟨⟨877604626, 5804752896⟩, 15,
    [⟨⟨231138667, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨273941938, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨45657019, 301989888⟩, false, 25, 25⟩,
     ⟨⟨86677003, 573308928⟩, false, 18, 18⟩,
     ⟨⟨182628082, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r2975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 877604626 5804752896 :=
  path (face J) hinv route9r2975 (by decide +kernel)

/-- Row (2,9), `t = 3113 + 19683z`: buyer `918302482 + 5804752896z`. -/
def route9r3113 : Chain :=
  ⟨⟨918302482, 5804752896⟩, 15,
    [⟨⟨544179250, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨764388955, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r3113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 918302482 5804752896 :=
  path (face J) hinv route9r3113 (by decide +kernel)

/-- Row (2,9), `t = 3198 + 19683z`: buyer `943370002 + 5804752896z`. -/
def route9r3198 : Chain :=
  ⟨⟨943370002, 5804752896⟩, 15,
    [⟨⟨838551115, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨921259, 5668704⟩, false, 5, 5⟩,
     ⟨⟨220852756, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨785254996, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r3198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 943370002 5804752896 :=
  path (face J) hinv route9r3198 (by decide +kernel)

/-- Row (2,9), `t = 3216 + 19683z`: buyer `948678418 + 5804752896z`. -/
def route9r3216 : Chain :=
  ⟨⟨948678418, 5804752896⟩, 15,
    [⟨⟨843269707, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨166571794, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨98709211, 603979776⟩, false, 26, 26⟩,
     ⟨⟨499715380, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r3216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 948678418 5804752896 :=
  path (face J) hinv route9r3216 (by decide +kernel)

/-- Row (2,9), `t = 3539 + 19683z`: buyer `1043934994 + 5804752896z`. -/
def route9r3539 : Chain :=
  ⟨⟨1043934994, 5804752896⟩, 15,
    [⟨⟨868964635, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r3539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1043934994 5804752896 :=
  path (face J) hinv route9r3539 (by decide +kernel)

/-- Row (2,9), `t = 3599 + 19683z`: buyer `1061629714 + 5804752896z`. -/
def route9r3599 : Chain :=
  ⟨⟨1061629714, 5804752896⟩, 15,
    [⟨⟨629113906, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨110461618, 603979776⟩, true, 26, 26⟩,
     ⟨⟨157278484, 859963392⟩, false, 17, 17⟩,
     ⟨⟨441846802, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r3599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1061629714 5804752896 :=
  path (face J) hinv route9r3599 (by decide +kernel)

/-- Row (2,9), `t = 3945 + 19683z`: buyer `1163669266 + 5804752896z`. -/
def route9r3945 : Chain :=
  ⟨⟨1163669266, 5804752896⟩, 15,
    [⟨⟨1034372683, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨60539410, 301989888⟩, true, 25, 25⟩,
     ⟨⟨612961588, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r3945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1163669266 5804752896 :=
  path (face J) hinv route9r3945 (by decide +kernel)

/-- Row (2,9), `t = 3947 + 19683z`: buyer `1164259090 + 5804752896z`. -/
def route9r3947 : Chain :=
  ⟨⟨1164259090, 5804752896⟩, 15,
    [⟨⟨306636139, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨484560811, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r3947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1164259090 5804752896 :=
  path (face J) hinv route9r3947 (by decide +kernel)

/-- Row (2,9), `t = 4311 + 19683z`: buyer `1271607058 + 5804752896z`. -/
def route9r4311 : Chain :=
  ⟨⟨1271607058, 5804752896⟩, 15,
    [⟨⟨529238683, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨282579346, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r4311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1271607058 5804752896 :=
  path (face J) hinv route9r4311 (by decide +kernel)

/-- Row (2,9), `t = 4431 + 19683z`: buyer `1306996498 + 5804752896z`. -/
def route9r4431 : Chain :=
  ⟨⟨1306996498, 5804752896⟩, 15,
    [⟨⟨1161774667, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨305981803, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨815951476, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨271983826, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1306996498 5804752896 :=
  path (face J) hinv route9r4431 (by decide +kernel)

/-- Row (2,9), `t = 4674 + 19683z`: buyer `1378660114 + 5804752896z`. -/
def route9r4674 : Chain :=
  ⟨⟨1378660114, 5804752896⟩, 15,
    [⟨⟨1225475659, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨242069266, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨286896907, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨726207796, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r4674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1378660114 5804752896 :=
  path (face J) hinv route9r4674 (by decide +kernel)

/-- Row (2,9), `t = 4917 + 19683z`: buyer `1450323730 + 5804752896z`. -/
def route9r4917 : Chain :=
  ⟨⟨1450323730, 5804752896⟩, 15,
    [⟨⟨1289176651, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2984203, 11943936⟩, true, 14, 14⟩,
     ⟨⟨301809970, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨763956532, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r4917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1450323730 5804752896 :=
  path (face J) hinv route9r4917 (by decide +kernel)

/-- Row (2,9), `t = 4964 + 19683z`: buyer `1464184594 + 5804752896z`. -/
def route9r4964 : Chain :=
  ⟨⟨1464184594, 5804752896⟩, 15,
    [⟨⟨514171819, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1218777652, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1218777643, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r4964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1464184594 5804752896 :=
  path (face J) hinv route9r4964 (by decide +kernel)

/-- Row (2,9), `t = 4995 + 19683z`: buyer `1473326866 + 5804752896z`. -/
def route9r4995 : Chain :=
  ⟨⟨1473326866, 5804752896⟩, 15,
    [⟨⟨1226387611, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨327405970, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r4995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1473326866 5804752896 :=
  path (face J) hinv route9r4995 (by decide +kernel)

/-- Row (2,9), `t = 5125 + 19683z`: buyer `1511665426 + 5804752896z`. -/
def route9r5125 : Chain :=
  ⟨⟨1511665426, 5804752896⟩, 15,
    [⟨⟨157287547, 603979776⟩, true, 26, 26⟩,
     ⟨⟨12441691, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1415587924, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r5125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1511665426 5804752896 :=
  path (face J) hinv route9r5125 (by decide +kernel)

/-- Row (2,9), `t = 5403 + 19683z`: buyer `1593650962 + 5804752896z`. -/
def route9r5403 : Chain :=
  ⟨⟨1593650962, 5804752896⟩, 15,
    [⟨⟨1416578635, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3279115, 11943936⟩, true, 14, 14⟩,
     ⟨⟨839454130, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨165818098, 603979776⟩, false, 26, 26⟩,
     ⟨⟨373090699, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨663272299, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r5403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1593650962 5804752896 :=
  path (face J) hinv route9r5403 (by decide +kernel)

/-- Row (2,9), `t = 5580 + 19683z`: buyer `1645850386 + 5804752896z`. -/
def route9r5580 : Chain :=
  ⟨⟨1645850386, 5804752896⟩, 15,
    [⟨⟨1369995058, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨45718066, 161243136⟩, false, 13, 13⟩,
     ⟨⟨650212498, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨365744530, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r5580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1645850386 5804752896 :=
  path (face J) hinv route9r5580 (by decide +kernel)

/-- Row (2,9), `t = 5657 + 19683z`: buyer `1668558610 + 5804752896z`. -/
def route9r5657 : Chain :=
  ⟨⟨1668558610, 5804752896⟩, 15,
    [⟨⟨1388897236, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨347224411, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨130209211, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1562510548, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1562509387, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r5657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1668558610 5804752896 :=
  path (face J) hinv route9r5657 (by decide +kernel)

/-- Row (2,9), `t = 5692 + 19683z`: buyer `1678880530 + 5804752896z`. -/
def route9r5692 : Chain :=
  ⟨⟨1678880530, 5804752896⟩, 15,
    [⟨⟨1397489131, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r5692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1678880530 5804752896 :=
  path (face J) hinv route9r5692 (by decide +kernel)

/-- Row (2,9), `t = 5723 + 19683z`: buyer `1688022802 + 5804752896z`. -/
def route9r5723 : Chain :=
  ⟨⟨1688022802, 5804752896⟩, 15,
    [⟨⟨1405099099, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨351274708, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨46889515, 161243136⟩, true, 13, 13⟩,
     ⟨⟨296388091, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r5723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1688022802 5804752896 :=
  path (face J) hinv route9r5723 (by decide +kernel)

/-- Row (2,9), `t = 5813 + 19683z`: buyer `1714564882 + 5804752896z`. -/
def route9r5813 : Chain :=
  ⟨⟨1714564882, 5804752896⟩, 15,
    [⟨⟨225786322, 764411904⟩, true, 20, 20⟩,
     ⟨⟨254009620, 859963392⟩, true, 17, 17⟩,
     ⟨⟨713596276, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r5813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1714564882 5804752896 :=
  path (face J) hinv route9r5813 (by decide +kernel)

/-- Row (2,9), `t = 5918 + 19683z`: buyer `1745530642 + 5804752896z`. -/
def route9r5918 : Chain :=
  ⟨⟨1745530642, 5804752896⟩, 15,
    [⟨⟨726484123, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r5918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1745530642 5804752896 :=
  path (face J) hinv route9r5918 (by decide +kernel)

/-- Row (2,9), `t = 5934 + 19683z`: buyer `1750249234 + 5804752896z`. -/
def route9r5934 : Chain :=
  ⟨⟨1750249234, 5804752896⟩, 15,
    [⟨⟨1555777099, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨364223764, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨45527995, 150994944⟩, true, 24, 24⟩,
     ⟨⟨728447986, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r5934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1750249234 5804752896 :=
  path (face J) hinv route9r5934 (by decide +kernel)

/-- Row (2,9), `t = 6021 + 19683z`: buyer `1775906578 + 5804752896z`. -/
def route9r6021 : Chain :=
  ⟨⟨1775906578, 5804752896⟩, 15,
    [⟨⟨1478252980, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨623638027, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1578583828, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨23097691, 75497472⟩, false, 23, 23⟩,
     ⟨⟨394645906, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r6021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1775906578 5804752896 :=
  path (face J) hinv route9r6021 (by decide +kernel)

/-- Row (2,9), `t = 6300 + 19683z`: buyer `1858187026 + 5804752896z`. -/
def route9r6300 : Chain :=
  ⟨⟨1858187026, 5804752896⟩, 15,
    [⟨⟨1546742683, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨412930450, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r6300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1858187026 5804752896 :=
  path (face J) hinv route9r6300 (by decide +kernel)

/-- Row (2,9), `t = 6363 + 19683z`: buyer `1876766482 + 5804752896z`. -/
def route9r6363 : Chain :=
  ⟨⟨1876766482, 5804752896⟩, 15,
    [⟨⟨781104052, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨439371028, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨417059218, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r6363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1876766482 5804752896 :=
  path (face J) hinv route9r6363 (by decide +kernel)

/-- Row (2,9), `t = 6420 + 19683z`: buyer `1893576466 + 5804752896z`. -/
def route9r6420 : Chain :=
  ⟨⟨1893576466, 5804752896⟩, 15,
    [⟨⟨1576200619, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r6420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1893576466 5804752896 :=
  path (face J) hinv route9r6420 (by decide +kernel)

/-- Row (2,9), `t = 6487 + 19683z`: buyer `1913335570 + 5804752896z`. -/
def route9r6487 : Chain :=
  ⟨⟨1913335570, 5804752896⟩, 15,
    [⟨⟨1343796724, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨796323979, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨503923771, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r6487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1913335570 5804752896 :=
  path (face J) hinv route9r6487 (by decide +kernel)

/-- Row (2,9), `t = 6571 + 19683z`: buyer `1938108178 + 5804752896z`. -/
def route9r6571 : Chain :=
  ⟨⟨1938108178, 5804752896⟩, 15,
    [⟨⟨680597659, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8972722, 26873856⟩, true, 12, 12⟩,
     ⟨⟨340298866, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨510448276, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1613268523, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r6571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1938108178 5804752896 :=
  path (face J) hinv route9r6571 (by decide +kernel)

/-- Row (2,9), `t = 6602 + 19683z`: buyer `1947250450 + 5804752896z`. -/
def route9r6602 : Chain :=
  ⟨⟨1947250450, 5804752896⟩, 15,
    [⟨⟨1620878491, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r6602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1947250450 5804752896 :=
  path (face J) hinv route9r6602 (by decide +kernel)

/-- Row (2,9), `t = 6719 + 19683z`: buyer `1981755154 + 5804752896z`. -/
def route9r6719 : Chain :=
  ⟨⟨1981755154, 5804752896⟩, 15,
    [⟨⟨1237199986, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1649600011, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨824799988, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨309299995, 905969664⟩, true, 25, 25⟩], 15⟩

theorem row9r6719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1981755154 5804752896 :=
  path (face J) hinv route9r6719 (by decide +kernel)

/-- Row (2,9), `t = 6753 + 19683z`: buyer `1991782162 + 5804752896z`. -/
def route9r6753 : Chain :=
  ⟨⟨1991782162, 5804752896⟩, 15,
    [⟨⟨1770473035, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1657946395, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r6753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1991782162 5804752896 :=
  path (face J) hinv route9r6753 (by decide +kernel)

/-- Row (2,9), `t = 6861 + 19683z`: buyer `2023632658 + 5804752896z`. -/
def route9r6861 : Chain :=
  ⟨⟨2023632658, 5804752896⟩, 15,
    [⟨⟨1798784587, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4163851, 11943936⟩, true, 14, 14⟩,
     ⟨⟨7402411, 21233664⟩, true, 18, 18⟩,
     ⟨⟨210557332, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1065946420, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r6861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2023632658 5804752896 :=
  path (face J) hinv route9r6861 (by decide +kernel)

/-- Row (2,9), `t = 6921 + 19683z`: buyer `2041327378 + 5804752896z`. -/
def route9r6921 : Chain :=
  ⟨⟨2041327378, 5804752896⟩, 15,
    [⟨⟨849593755, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨453628306, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r6921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2041327378 5804752896 :=
  path (face J) hinv route9r6921 (by decide +kernel)

/-- Row (2,9), `t = 7010 + 19683z`: buyer `2067574546 + 5804752896z`. -/
def route9r7010 : Chain :=
  ⟨⟨2067574546, 5804752896⟩, 15,
    [⟨⟨1936164916, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨408409876, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1260523, 3538944⟩, false, 17, 17⟩,
     ⟨⟨860517739, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r7010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2067574546 5804752896 :=
  path (face J) hinv route9r7010 (by decide +kernel)

/-- Row (2,9), `t = 7118 + 19683z`: buyer `2099425042 + 5804752896z`. -/
def route9r7118 : Chain :=
  ⟨⟨2099425042, 5804752896⟩, 15,
    [⟨⟨873773812, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3413179, 9437184⟩, true, 20, 20⟩,
     ⟨⟨4319803, 11943936⟩, false, 14, 14⟩,
     ⟨⟨873773524, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨327665179, 905969664⟩, false, 25, 25⟩], 15⟩

theorem row9r7118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2099425042 5804752896 :=
  path (face J) hinv route9r7118 (by decide +kernel)

/-- Row (2,9), `t = 7167 + 19683z`: buyer `2113875730 + 5804752896z`. -/
def route9r7167 : Chain :=
  ⟨⟨2113875730, 5804752896⟩, 15,
    [⟨⟨1879000651, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨156583387, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1759576267, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1979523316, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r7167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2113875730 5804752896 :=
  path (face J) hinv route9r7167 (by decide +kernel)

/-- Row (2,9), `t = 7181 + 19683z`: buyer `2118004498 + 5804752896z`. -/
def route9r7181 : Chain :=
  ⟨⟨2118004498, 5804752896⟩, 15,
    [⟨⟨991694836, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨440753266, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨743771026, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨92971378, 254803968⟩, true, 20, 20⟩,
     ⟨⟨371885563, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r7181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2118004498 5804752896 :=
  path (face J) hinv route9r7181 (by decide +kernel)

/-- Row (2,9), `t = 7202 + 19683z`: buyer `2124197650 + 5804752896z`. -/
def route9r7202 : Chain :=
  ⟨⟨2124197650, 5804752896⟩, 15,
    [⟨⟨1768168180, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨442041778, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨663063067, 1811939328⟩, false, 26, 26⟩], 15⟩

theorem row9r7202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2124197650 5804752896 :=
  path (face J) hinv route9r7202 (by decide +kernel)

/-- Row (2,9), `t = 7326 + 19683z`: buyer `2160766738 + 5804752896z`. -/
def route9r7326 : Chain :=
  ⟨⟨2160766738, 5804752896⟩, 15,
    [⟨⟨1798608052, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨758787796, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1080383410, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨480170386, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r7326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2160766738 5804752896 :=
  path (face J) hinv route9r7326 (by decide +kernel)

/-- Row (2,9), `t = 7541 + 19683z`: buyer `2224172818 + 5804752896z`. -/
def route9r7541 : Chain :=
  ⟨⟨2224172818, 5804752896⟩, 15,
    [⟨⟨1318028338, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨65087794, 169869312⟩, true, 21, 21⟩,
     ⟨⟨329507092, 859963392⟩, false, 17, 17⟩,
     ⟨⟨925693426, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r7541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2224172818 5804752896 :=
  path (face J) hinv route9r7541 (by decide +kernel)

/-- Row (2,9), `t = 7578 + 19683z`: buyer `2235084562 + 5804752896z`. -/
def route9r7578 : Chain :=
  ⟨⟨2235084562, 5804752896⟩, 15,
    [⟨⟨2093028436, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1532980, 3981312⟩, true, 14, 14⟩,
     ⟨⟨58139668, 150994944⟩, false, 24, 24⟩,
     ⟨⟨165561778, 429981696⟩, true, 16, 16⟩,
     ⟨⟨496685458, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r7578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2235084562 5804752896 :=
  path (face J) hinv route9r7578 (by decide +kernel)

/-- Row (2,9), `t = 7833 + 19683z`: buyer `2310287122 + 5804752896z`. -/
def route9r7833 : Chain :=
  ⟨⟨2310287122, 5804752896⟩, 15,
    [⟨⟨2053588555, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4753675, 11943936⟩, true, 14, 14⟩,
     ⟨⟨961533883, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨811294228, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1216941364, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r7833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2310287122 5804752896 :=
  path (face J) hinv route9r7833 (by decide +kernel)

/-- Row (2,9), `t = 8027 + 19683z`: buyer `2367500050 + 5804752896z`. -/
def route9r8027 : Chain :=
  ⟨⟨2367500050, 5804752896⟩, 15,
    [⟨⟨1970691499, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r8027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2367500050 5804752896 :=
  path (face J) hinv route9r8027 (by decide +kernel)

/-- Row (2,9), `t = 8081 + 19683z`: buyer `2383425298 + 5804752896z`. -/
def route9r8081 : Chain :=
  ⟨⟨2383425298, 5804752896⟩, 15,
    [⟨⟨1412400178, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨919531, 2239488⟩, true, 10, 10⟩,
     ⟨⟨17437042, 42467328⟩, false, 19, 19⟩,
     ⟨⟨4359259, 10616832⟩, false, 17, 17⟩,
     ⟨⟨1983947572, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r8081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2383425298 5804752896 :=
  path (face J) hinv route9r8081 (by decide +kernel)

/-- Row (2,9), `t = 8148 + 19683z`: buyer `2403184402 + 5804752896z`. -/
def route9r8148 : Chain :=
  ⟨⟨2403184402, 5804752896⟩, 15,
    [⟨⟨2136163915, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨187536916, 452984832⟩, false, 24, 24⟩,
     ⟨⟨62512075, 150994944⟩, false, 24, 24⟩,
     ⟨⟨46884052, 113246208⟩, true, 22, 22⟩,
     ⟨⟨1000197460, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r8148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2403184402 5804752896 :=
  path (face J) hinv route9r8148 (by decide +kernel)

/-- Row (2,9), `t = 8658 + 19683z`: buyer `2553589522 + 5804752896z`. -/
def route9r8658 : Chain :=
  ⟨⟨2553589522, 5804752896⟩, 15,
    [⟨⟨2125591156, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨70933042, 161243136⟩, false, 13, 13⟩,
     ⟨⟨1008825490, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨567464338, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r8658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2553589522 5804752896 :=
  path (face J) hinv route9r8658 (by decide +kernel)

/-- Row (2,9), `t = 8674 + 19683z`: buyer `2558308114 + 5804752896z`. -/
def route9r8674 : Chain :=
  ⟨⟨2558308114, 5804752896⟩, 15,
    [⟨⟨1796781556, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨168448267, 382205952⟩, false, 19, 19⟩,
     ⟨⟨1064759410, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨14037355, 31850496⟩, false, 17, 17⟩,
     ⟨⟨673793083, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r8674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2558308114 5804752896 :=
  path (face J) hinv route9r8674 (by decide +kernel)

/-- Row (2,9), `t = 8747 + 19683z`: buyer `2579836690 + 5804752896z`. -/
def route9r8747 : Chain :=
  ⟨⟨2579836690, 5804752896⟩, 15,
    [⟨⟨509597371, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨113243860, 254803968⟩, true, 20, 20⟩,
     ⟨⟨2147439124, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r8747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2579836690 5804752896 :=
  path (face J) hinv route9r8747 (by decide +kernel)

/-- Row (2,9), `t = 8805 + 19683z`: buyer `2596941586 + 5804752896z`. -/
def route9r8805 : Chain :=
  ⟨⟨2596941586, 5804752896⟩, 15,
    [⟨⟨2308392523, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨730389844, 1632586752⟩, false, 10, 10⟩,
     ⟨⟨810628948, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨540419284, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1367936308, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r8805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2596941586 5804752896 :=
  path (face J) hinv route9r8805 (by decide +kernel)

/-- Row (2,9), `t = 8825 + 19683z`: buyer `2602839826 + 5804752896z`. -/
def route9r8825 : Chain :=
  ⟨⟨2602839826, 5804752896⟩, 15,
    [⟨⟨1218705067, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨135411643, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2437411348, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨609352651, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨270823348, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r8825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2602839826 5804752896 :=
  path (face J) hinv route9r8825 (by decide +kernel)

/-- Row (2,9), `t = 8830 + 19683z`: buyer `2604314386 + 5804752896z`. -/
def route9r8830 : Chain :=
  ⟨⟨2604314386, 5804752896⟩, 15,
    [⟨⟨1083907099, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r8830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2604314386 5804752896 :=
  path (face J) hinv route9r8830 (by decide +kernel)

/-- Row (2,9), `t = 8859 + 19683z`: buyer `2612866834 + 5804752896z`. -/
def route9r8859 : Chain :=
  ⟨⟨2612866834, 5804752896⟩, 15,
    [⟨⟨2322548299, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1631199538, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨67966642, 150994944⟩, true, 24, 24⟩,
     ⟨⟨224011, 497664⟩, true, 11, 11⟩,
     ⟨⟨543733300, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r8859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2612866834 5804752896 :=
  path (face J) hinv route9r8859 (by decide +kernel)

/-- Row (2,9), `t = 8883 + 19683z`: buyer `2619944722 + 5804752896z`. -/
def route9r8883 : Chain :=
  ⟨⟨2619944722, 5804752896⟩, 15,
    [⟨⟨2453427892, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨34075387, 75497472⟩, true, 23, 23⟩,
     ⟨⟨204452299, 452984832⟩, true, 24, 24⟩,
     ⟨⟨582209938, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r8883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2619944722 5804752896 :=
  path (face J) hinv route9r8883 (by decide +kernel)

/-- Row (2,9), `t = 8981 + 19683z`: buyer `2648846098 + 5804752896z`. -/
def route9r8981 : Chain :=
  ⟨⟨2648846098, 5804752896⟩, 15,
    [⟨⟨1102441051, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r8981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2648846098 5804752896 :=
  path (face J) hinv route9r8981 (by decide +kernel)

/-- Row (2,9), `t = 9342 + 19683z`: buyer `2755309330 + 5804752896z`. -/
def route9r9342 : Chain :=
  ⟨⟨2755309330, 5804752896⟩, 15,
    [⟨⟨2580189076, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨286687675, 603979776⟩, false, 26, 26⟩,
     ⟨⟨612290962, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r9342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2755309330 5804752896 :=
  path (face J) hinv route9r9342 (by decide +kernel)

/-- Row (2,9), `t = 9403 + 19683z`: buyer `2773298962 + 5804752896z`. -/
def route9r9403 : Chain :=
  ⟨⟨2773298962, 5804752896⟩, 15,
    [⟨⟨1947776500, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨616288690, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨1154237995, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨802459, 1679616⟩, false, 8, 8⟩,
     ⟨⟨730416187, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r9403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2773298962 5804752896 :=
  path (face J) hinv route9r9403 (by decide +kernel)

/-- Row (2,9), `t = 9423 + 19683z`: buyer `2779197202 + 5804752896z`. -/
def route9r9423 : Chain :=
  ⟨⟨2779197202, 5804752896⟩, 15,
    [⟨⟨1156692754, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨144586603, 301989888⟩, true, 25, 25⟩,
     ⟨⟨17155540, 35831808⟩, true, 14, 14⟩,
     ⟨⟨2259163, 4718592⟩, true, 19, 19⟩,
     ⟨⟨1156692628, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨617599378, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r9423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2779197202 5804752896 :=
  path (face J) hinv route9r9423 (by decide +kernel)

/-- Row (2,9), `t = 9577 + 19683z`: buyer `2824613650 + 5804752896z`. -/
def route9r9577 : Chain :=
  ⟨⟨2824613650, 5804752896⟩, 15,
    [⟨⟨1175594932, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨220424050, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1983816532, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨661272148, 1358954496⟩, false, 24, 24⟩], 15⟩

theorem row9r9577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2824613650 5804752896 :=
  path (face J) hinv route9r9577 (by decide +kernel)

/-- Row (2,9), `t = 9755 + 19683z`: buyer `2877107986 + 5804752896z`. -/
def route9r9755 : Chain :=
  ⟨⟨2877107986, 5804752896⟩, 15,
    [⟨⟨1704952882, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2809675, 5668704⟩, false, 5, 5⟩,
     ⟨⟨63146386, 127401984⟩, true, 19, 19⟩,
     ⟨⟨252585748, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1197442900, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r9755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2877107986 5804752896 :=
  path (face J) hinv route9r9755 (by decide +kernel)

/-- Row (2,9), `t = 9909 + 19683z`: buyer `2922524434 + 5804752896z`. -/
def route9r9909 : Chain :=
  ⟨⟨2922524434, 5804752896⟩, 15,
    [⟨⟨2432690155, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨649449874, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r9909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2922524434 5804752896 :=
  path (face J) hinv route9r9909 (by decide +kernel)

/-- Row (2,9), `t = 10211 + 19683z`: buyer `3011587858 + 5804752896z`. -/
def route9r10211 : Chain :=
  ⟨⟨3011587858, 5804752896⟩, 15,
    [⟨⟨2506825963, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r10211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3011587858 5804752896 :=
  path (face J) hinv route9r10211 (by decide +kernel)

/-- Row (2,9), `t = 10432 + 19683z`: buyer `3076763410 + 5804752896z`. -/
def route9r10432 : Chain :=
  ⟨⟨3076763410, 5804752896⟩, 15,
    [⟨⟨1440606187, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3561067, 6718464⟩, false, 10, 10⟩,
     ⟨⟨180075691, 339738624⟩, true, 22, 22⟩,
     ⟨⟨468946, 884736⟩, true, 15, 15⟩,
     ⟨⟨320134708, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r10432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3076763410 5804752896 :=
  path (face J) hinv route9r10432 (by decide +kernel)

/-- Row (2,9), `t = 10506 + 19683z`: buyer `3098586898 + 5804752896z`. -/
def route9r10506 : Chain :=
  ⟨⟨3098586898, 5804752896⟩, 15,
    [⟨⟨2754299467, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1632177010, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨362706004, 679477248⟩, true, 23, 23⟩,
     ⟨⟨80601355, 150994944⟩, false, 24, 24⟩,
     ⟨⟨1632177460, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r10506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3098586898 5804752896 :=
  path (face J) hinv route9r10506 (by decide +kernel)

/-- Row (2,9), `t = 10879 + 19683z`: buyer `3208589074 + 5804752896z`. -/
def route9r10879 : Chain :=
  ⟨⟨3208589074, 5804752896⟩, 15,
    [⟨⟨1335404242, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨70421707, 127401984⟩, true, 19, 19⟩,
     ⟨⟨751164850, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1502329771, 2717908992⟩, false, 25, 25⟩], 15⟩

theorem row9r10879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3208589074 5804752896 :=
  path (face J) hinv route9r10879 (by decide +kernel)

/-- Row (2,9), `t = 10952 + 19683z`: buyer `3230117650 + 5804752896z`. -/
def route9r10952 : Chain :=
  ⟨⟨3230117650, 5804752896⟩, 15,
    [⟨⟨2552191723, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨378102475, 679477248⟩, true, 23, 23⟩,
     ⟨⟨9969499, 17915904⟩, true, 13, 13⟩,
     ⟨⟨1344364363, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r10952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3230117650 5804752896 :=
  path (face J) hinv route9r10952 (by decide +kernel)

/-- Row (2,9), `t = 11121 + 19683z`: buyer `3279957778 + 5804752896z`. -/
def route9r11121 : Chain :=
  ⟨⟨3279957778, 5804752896⟩, 15,
    [⟨⟨2730215323, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r11121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3279957778 5804752896 :=
  path (face J) hinv route9r11121 (by decide +kernel)

/-- Row (2,9), `t = 11478 + 19683z`: buyer `3385241362 + 5804752896z`. -/
def route9r11478 : Chain :=
  ⟨⟨3385241362, 5804752896⟩, 15,
    [⟨⟨3009103435, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2377563058, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1408926322, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1504551700, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨1783172404, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r11478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3385241362 5804752896 :=
  path (face J) hinv route9r11478 (by decide +kernel)

/-- Row (2,9), `t = 11529 + 19683z`: buyer `3400281874 + 5804752896z`. -/
def route9r11529 : Chain :=
  ⟨⟨3400281874, 5804752896⟩, 15,
    [⟨⟨3184168852, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨298515826, 509607936⟩, false, 21, 21⟩,
     ⟨⟨66336850, 113246208⟩, true, 22, 22⟩,
     ⟨⟨2830372084, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨755618194, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r11529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3400281874 5804752896 :=
  path (face J) hinv route9r11529 (by decide +kernel)

/-- Row (2,9), `t = 11541 + 19683z`: buyer `3403820818 + 5804752896z`. -/
def route9r11541 : Chain :=
  ⟨⟨3403820818, 5804752896⟩, 15,
    [⟨⟨3025618507, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨756404596, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨1416658996, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨10505620, 17915904⟩, false, 13, 13⟩,
     ⟨⟨3187482868, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r11541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3403820818 5804752896 :=
  path (face J) hinv route9r11541 (by decide +kernel)

/-- Row (2,9), `t = 11547 + 19683z`: buyer `3405590290 + 5804752896z`. -/
def route9r11547 : Chain :=
  ⟨⟨3405590290, 5804752896⟩, 15,
    [⟨⟨2834791003, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨756797842, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r11547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3405590290 5804752896 :=
  path (face J) hinv route9r11547 (by decide +kernel)

/-- Row (2,9), `t = 11637 + 19683z`: buyer `3432132370 + 5804752896z`. -/
def route9r11637 : Chain :=
  ⟨⟨3432132370, 5804752896⟩, 15,
    [⟨⟨1428442228, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1071331723, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨535665835, 905969664⟩, false, 25, 25⟩,
     ⟨⟨762696082, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r11637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3432132370 5804752896 :=
  path (face J) hinv route9r11637 (by decide +kernel)

/-- Row (2,9), `t = 11818 + 19683z`: buyer `3485511442 + 5804752896z`. -/
def route9r11818 : Chain :=
  ⟨⟨3485511442, 5804752896⟩, 15,
    [⟨⟨2901316843, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r11818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3485511442 5804752896 :=
  path (face J) hinv route9r11818 (by decide +kernel)

/-- Row (2,9), `t = 11934 + 19683z`: buyer `3519721234 + 5804752896z`. -/
def route9r11934 : Chain :=
  ⟨⟨3519721234, 5804752896⟩, 15,
    [⟨⟨2929792852, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨91556020, 150994944⟩, false, 24, 24⟩,
     ⟨⟨782160274, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r11934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3519721234 5804752896 :=
  path (face J) hinv route9r11934 (by decide +kernel)

/-- Row (2,9), `t = 11964 + 19683z`: buyer `3528568594 + 5804752896z`. -/
def route9r11964 : Chain :=
  ⟨⟨3528568594, 5804752896⟩, 15,
    [⟨⟨3136505419, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨275358484, 452984832⟩, true, 24, 24⟩,
     ⟨⟨734289364, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1858669876, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r11964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3528568594 5804752896 :=
  path (face J) hinv route9r11964 (by decide +kernel)

/-- Row (2,9), `t = 12023 + 19683z`: buyer `3545968402 + 5804752896z`. -/
def route9r12023 : Chain :=
  ⟨⟨3545968402, 5804752896⟩, 15,
    [⟨⟨2101314610, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨622611595, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨51884299, 84934656⟩, true, 20, 20⟩,
     ⟨⟨525328660, 859963392⟩, false, 17, 17⟩,
     ⟨⟨2951640820, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r12023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3545968402 5804752896 :=
  path (face J) hinv route9r12023 (by decide +kernel)

/-- Row (2,9), `t = 12335 + 19683z`: buyer `3637980946 + 5804752896z`. -/
def route9r12335 : Chain :=
  ⟨⟨3637980946, 5804752896⟩, 15,
    [⟨⟨851690098, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1514115730, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨425844955, 679477248⟩, false, 23, 23⟩,
     ⟨⟨79845931, 127401984⟩, true, 19, 19⟩,
     ⟨⟨189264466, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r12335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3637980946 5804752896 :=
  path (face J) hinv route9r12335 (by decide +kernel)

/-- Row (2,9), `t = 12887 + 19683z`: buyer `3800772370 + 5804752896z`. -/
def route9r12887 : Chain :=
  ⟨⟨3800772370, 5804752896⟩, 15,
    [⟨⟨2252309554, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨444900619, 679477248⟩, false, 23, 23⟩,
     ⟨⟨563077396, 859963392⟩, false, 17, 17⟩,
     ⟨⟨3163737970, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r12887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3800772370 5804752896 :=
  path (face J) hinv route9r12887 (by decide +kernel)

/-- Row (2,9), `t = 13136 + 19683z`: buyer `3874205458 + 5804752896z`. -/
def route9r13136 : Chain :=
  ⟨⟨3874205458, 5804752896⟩, 15,
    [⟨⟨3627971092, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨170061076, 254803968⟩, false, 20, 20⟩,
     ⟨⟨3627969940, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1612431595, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r13136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3874205458 5804752896 :=
  path (face J) hinv route9r13136 (by decide +kernel)

/-- Row (2,9), `t = 13167 + 19683z`: buyer `3883347730 + 5804752896z`. -/
def route9r13167 : Chain :=
  ⟨⟨3883347730, 5804752896⟩, 15,
    [⟨⟨808118290, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨255693682, 382205952⟩, true, 19, 19⟩,
     ⟨⟨18940267, 28311552⟩, false, 20, 20⟩,
     ⟨⟨862966162, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r13167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3883347730 5804752896 :=
  path (face J) hinv route9r13167 (by decide +kernel)

/-- Row (2,9), `t = 13179 + 19683z`: buyer `3886886674 + 5804752896z`. -/
def route9r13179 : Chain :=
  ⟨⟨3886886674, 5804752896⟩, 15,
    [⟨⟨3455010379, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3235418740, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7109074, 10616832⟩, true, 17, 17⟩,
     ⟨⟨202213684, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2047413556, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r13179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3886886674 5804752896 :=
  path (face J) hinv route9r13179 (by decide +kernel)

/-- Row (2,9), `t = 13244 + 19683z`: buyer `3906055954 + 5804752896z`. -/
def route9r13244 : Chain :=
  ⟨⟨3906055954, 5804752896⟩, 15,
    [⟨⟨1625687668, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨609632875, 905969664⟩, false, 25, 25⟩], 15⟩

theorem row9r13244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3906055954 5804752896 :=
  path (face J) hinv route9r13244 (by decide +kernel)

/-- Row (2,9), `t = 13395 + 19683z`: buyer `3950587666 + 5804752896z`. -/
def route9r13395 : Chain :=
  ⟨⟨3950587666, 5804752896⟩, 15,
    [⟨⟨3511633483, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2080967986, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨520241995, 764411904⟩, true, 20, 20⟩,
     ⟨⟨205527700, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1644221620, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r13395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3950587666 5804752896 :=
  path (face J) hinv route9r13395 (by decide +kernel)

/-- Row (2,9), `t = 13437 + 19683z`: buyer `3962973970 + 5804752896z`. -/
def route9r13437 : Chain :=
  ⟨⟨3962973970, 5804752896⟩, 15,
    [⟨⟨3298753522, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨110082610, 161243136⟩, false, 13, 13⟩,
     ⟨⟨1565619346, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨880660882, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r13437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3962973970 5804752896 :=
  path (face J) hinv route9r13437 (by decide +kernel)

/-- Row (2,9), `t = 13456 + 19683z`: buyer `3968577298 + 5804752896z`. -/
def route9r13456 : Chain :=
  ⟨⟨3968577298, 5804752896⟩, 15,
    [⟨⟨3303417691, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r13456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3968577298 5804752896 :=
  path (face J) hinv route9r13456 (by decide +kernel)

/-- Row (2,9), `t = 13514 + 19683z`: buyer `3985682194 + 5804752896z`. -/
def route9r13514 : Chain :=
  ⟨⟨3985682194, 5804752896⟩, 15,
    [⟨⟨2099453995, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨51838354, 75497472⟩, true, 23, 23⟩,
     ⟨⟨3317655691, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r13514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3985682194 5804752896 :=
  path (face J) hinv route9r13514 (by decide +kernel)

/-- Row (2,9), `t = 13607 + 19683z`: buyer `4013109010 + 5804752896z`. -/
def route9r13607 : Chain :=
  ⟨⟨4013109010, 5804752896⟩, 15,
    [⟨⟨792712891, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1670242708, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨156585259, 226492416⟩, true, 23, 23⟩,
     ⟨⟨3340485595, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r13607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4013109010 5804752896 :=
  path (face J) hinv route9r13607 (by decide +kernel)

/-- Row (2,9), `t = 13638 + 19683z`: buyer `4022251282 + 5804752896z`. -/
def route9r13638 : Chain :=
  ⟨⟨4022251282, 5804752896⟩, 15,
    [⟨⟨3575334475, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2118716722, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨470825938, 679477248⟩, true, 23, 23⟩,
     ⟨⟨3348095563, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r13638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4022251282 5804752896 :=
  path (face J) hinv route9r13638 (by decide +kernel)

/-- Row (2,9), `t = 13667 + 19683z`: buyer `4030803730 + 5804752896z`. -/
def route9r13667 : Chain :=
  ⟨⟨4030803730, 5804752896⟩, 15,
    [⟨⟨1061610859, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨419401819, 603979776⟩, false, 26, 26⟩,
     ⟨⟨398104075, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1677607282, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r13667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4030803730 5804752896 :=
  path (face J) hinv route9r13667 (by decide +kernel)

/-- Row (2,9), `t = 13908 + 19683z`: buyer `4101877522 + 5804752896z`. -/
def route9r13908 : Chain :=
  ⟨⟨4101877522, 5804752896⟩, 15,
    [⟨⟨3646113355, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨120036628, 169869312⟩, true, 21, 21⟩,
     ⟨⟨3414375892, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1823056660, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨2160659764, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r13908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4101877522 5804752896 :=
  path (face J) hinv route9r13908 (by decide +kernel)

/-- Row (2,9), `t = 13994 + 19683z`: buyer `4127239954 + 5804752896z`. -/
def route9r13994 : Chain :=
  ⟨⟨4127239954, 5804752896⟩, 15,
    [⟨⟨2445771826, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨429435892, 603979776⟩, false, 26, 26⟩,
     ⟨⟨429436180, 603979776⟩, true, 26, 26⟩,
     ⟨⟨53679538, 75497472⟩, true, 23, 23⟩,
     ⟨⟨3435487444, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r13994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4127239954 5804752896 :=
  path (face J) hinv route9r13994 (by decide +kernel)

/-- Row (2,9), `t = 14153 + 19683z`: buyer `4174130962 + 5804752896z`. -/
def route9r14153 : Chain :=
  ⟨⟨4174130962, 5804752896⟩, 15,
    [⟨⟨1099359595, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨217157419, 301989888⟩, true, 25, 25⟩,
     ⟨⟨3474519211, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r14153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4174130962 5804752896 :=
  path (face J) hinv route9r14153 (by decide +kernel)

/-- Row (2,9), `t = 14441 + 19683z`: buyer `4259065618 + 5804752896z`. -/
def route9r14441 : Chain :=
  ⟨⟨4259065618, 5804752896⟩, 15,
    [⟨⟨1495638955, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1772609131, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r14441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4259065618 5804752896 :=
  path (face J) hinv route9r14441 (by decide +kernel)

/-- Row (2,9), `t = 14670 + 19683z`: buyer `4326600466 + 5804752896z`. -/
def route9r14670 : Chain :=
  ⟨⟨4326600466, 5804752896⟩, 15,
    [⟨⟨1800716914, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨450179227, 603979776⟩, true, 26, 26⟩,
     ⟨⟨961466770, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r14670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4326600466 5804752896 :=
  path (face J) hinv route9r14670 (by decide +kernel)

/-- Row (2,9), `t = 14730 + 19683z`: buyer `4344295186 + 5804752896z`. -/
def route9r14730 : Chain :=
  ⟨⟨4344295186, 5804752896⟩, 15,
    [⟨⟨3616162795, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r14730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4344295186 5804752896 :=
  path (face J) hinv route9r14730 (by decide +kernel)

/-- Row (2,9), `t = 14880 + 19683z`: buyer `4388531986 + 5804752896z`. -/
def route9r14880 : Chain :=
  ⟨⟨4388531986, 5804752896⟩, 15,
    [⟨⟨3900917323, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨9029899, 11943936⟩, true, 14, 14⟩,
     ⟨⟨342467371, 452984832⟩, true, 24, 24⟩,
     ⟨⟨3652985332, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2311654708, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r14880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4388531986 5804752896 :=
  path (face J) hinv route9r14880 (by decide +kernel)

/-- Row (2,9), `t = 15156 + 19683z`: buyer `4469927698 + 5804752896z`. -/
def route9r15156 : Chain :=
  ⟨⟨4469927698, 5804752896⟩, 15,
    [⟨⟨3720738475, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨993317266, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r15156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4469927698 5804752896 :=
  path (face J) hinv route9r15156 (by decide +kernel)

/-- Row (2,9), `t = 15227 + 19683z`: buyer `4490866450 + 5804752896z`. -/
def route9r15227 : Chain :=
  ⟨⟨4490866450, 5804752896⟩, 15,
    [⟨⟨887084731, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨700906420, 905969664⟩, true, 25, 25⟩,
     ⟨⟨4205438740, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨934541938, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r15227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4490866450 5804752896 :=
  path (face J) hinv route9r15227 (by decide +kernel)

/-- Row (2,9), `t = 15245 + 19683z`: buyer `4496174866 + 5804752896z`. -/
def route9r15245 : Chain :=
  ⟨⟨4496174866, 5804752896⟩, 15,
    [⟨⟨3552533227, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2806939828, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3742586443, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r15245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4496174866 5804752896 :=
  path (face J) hinv route9r15245 (by decide +kernel)

/-- Row (2,9), `t = 15258 + 19683z`: buyer `4500008722 + 5804752896z`. -/
def route9r15258 : Chain :=
  ⟨⟨4500008722, 5804752896⟩, 15,
    [⟨⟨4000007755, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1872888859, 2415919104⟩, true, 28, 28⟩], 15⟩

theorem row9r15258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4500008722 5804752896 :=
  path (face J) hinv route9r15258 (by decide +kernel)

/-- Row (2,9), `t = 15366 + 19683z`: buyer `4531859218 + 5804752896z`. -/
def route9r15366 : Chain :=
  ⟨⟨4531859218, 5804752896⟩, 15,
    [⟨⟨4028319307, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨176826043, 226492416⟩, false, 23, 23⟩,
     ⟨⟨29470987, 37748736⟩, true, 22, 22⟩,
     ⟨⟨235768114, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2387152180, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r15366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4531859218 5804752896 :=
  path (face J) hinv route9r15366 (by decide +kernel)

/-- Row (2,9), `t = 15444 + 19683z`: buyer `4554862354 + 5804752896z`. -/
def route9r15444 : Chain :=
  ⟨⟨4554862354, 5804752896⟩, 15,
    [⟨⟨4265367220, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1895718763, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1012191634, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r15444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4554862354 5804752896 :=
  path (face J) hinv route9r15444 (by decide +kernel)

/-- Row (2,9), `t = 15609 + 19683z`: buyer `4603522834 + 5804752896z`. -/
def route9r15609 : Chain :=
  ⟨⟨4603522834, 5804752896⟩, 15,
    [⟨⟨4092020299, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3831942187, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2424900916, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r15609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4603522834 5804752896 :=
  path (face J) hinv route9r15609 (by decide +kernel)

/-- Row (2,9), `t = 15663 + 19683z`: buyer `4619448082 + 5804752896z`. -/
def route9r15663 : Chain :=
  ⟨⟨4619448082, 5804752896⟩, 15,
    [⟨⟨720974674, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3845198260, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r15663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4619448082 5804752896 :=
  path (face J) hinv route9r15663 (by decide +kernel)

/-- Row (2,9), `t = 15903 + 19683z`: buyer `4690226962 + 5804752896z`. -/
def route9r15903 : Chain :=
  ⟨⟨4690226962, 5804752896⟩, 15,
    [⟨⟨4392128404, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3904114267, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4169090836, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2928085426, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1042272658, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r15903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4690226962 5804752896 :=
  path (face J) hinv route9r15903 (by decide +kernel)

/-- Row (2,9), `t = 15964 + 19683z`: buyer `4708216594 + 5804752896z`. -/
def route9r15964 : Chain :=
  ⟨⟨4708216594, 5804752896⟩, 15,
    [⟨⟨3306730996, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨310006027, 382205952⟩, false, 19, 19⟩,
     ⟨⟨489886066, 603979776⟩, true, 26, 26⟩,
     ⟨⟨25833835, 31850496⟩, false, 17, 17⟩,
     ⟨⟨1240024123, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r15964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4708216594 5804752896 :=
  path (face J) hinv route9r15964 (by decide +kernel)

/-- Row (2,9), `t = 16048 + 19683z`: buyer `4732989202 + 5804752896z`. -/
def route9r16048 : Chain :=
  ⟨⟨4732989202, 5804752896⟩, 15,
    [⟨⟨1662064795, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1969854571, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r16048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4732989202 5804752896 :=
  path (face J) hinv route9r16048 (by decide +kernel)

/-- Row (2,9), `t = 16199 + 19683z`: buyer `4777520914 + 5804752896z`. -/
def route9r16199 : Chain :=
  ⟨⟨4777520914, 5804752896⟩, 15,
    [⟨⟨943707835, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1988388523, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r16199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4777520914 5804752896 :=
  path (face J) hinv route9r16199 (by decide +kernel)

/-- Row (2,9), `t = 16337 + 19683z`: buyer `4818218770 + 5804752896z`. -/
def route9r16337 : Chain :=
  ⟨⟨4818218770, 5804752896⟩, 15,
    [⟨⟨4010653675, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r16337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4818218770 5804752896 :=
  path (face J) hinv route9r16337 (by decide +kernel)

/-- Row (2,9), `t = 16794 + 19683z`: buyer `4952993554 + 5804752896z`. -/
def route9r16794 : Chain :=
  ⟨⟨4952993554, 5804752896⟩, 15,
    [⟨⟨4122839323, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1100665234, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r16794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4952993554 5804752896 :=
  path (face J) hinv route9r16794 (by decide +kernel)

/-- Row (2,9), `t = 16824 + 19683z`: buyer `4961840914 + 5804752896z`. -/
def route9r16824 : Chain :=
  ⟨⟨4961840914, 5804752896⟩, 15,
    [⟨⟨4410525259, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10209547, 11943936⟩, true, 14, 14⟩,
     ⟨⟨774413227, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2065101931, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2613644596, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r16824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4961840914 5804752896 :=
  path (face J) hinv route9r16824 (by decide +kernel)

/-- Row (2,9), `t = 16884 + 19683z`: buyer `4979535634 + 5804752896z`. -/
def route9r16884 : Chain :=
  ⟨⟨4979535634, 5804752896⟩, 15,
    [⟨⟨2072466388, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨368854516, 429981696⟩, false, 16, 16⟩,
     ⟨⟨327870676, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1165762324, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨218580427, 254803968⟩, true, 20, 20⟩,
     ⟨⟨1106563474, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r16884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4979535634 5804752896 :=
  path (face J) hinv route9r16884 (by decide +kernel)

/-- Row (2,9), `t = 17371 + 19683z`: buyer `5123157778 + 5804752896z`. -/
def route9r17371 : Chain :=
  ⟨⟨5123157778, 5804752896⟩, 15,
    [⟨⟨4264482907, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2023963570, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1349309044, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r17371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5123157778 5804752896 :=
  path (face J) hinv route9r17371 (by decide +kernel)

/-- Row (2,9), `t = 17553 + 19683z`: buyer `5176831762 + 5804752896z`. -/
def route9r17553 : Chain :=
  ⟨⟨5176831762, 5804752896⟩, 15,
    [⟨⟨4601628235, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨134661268, 150994944⟩, true, 24, 24⟩,
     ⟨⟨4309160788, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2726890804, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r17553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5176831762 5804752896 :=
  path (face J) hinv route9r17553 (by decide +kernel)

/-- Row (2,9), `t = 17595 + 19683z`: buyer `5189218066 + 5804752896z`. -/
def route9r17595 : Chain :=
  ⟨⟨5189218066, 5804752896⟩, 15,
    [⟨⟨1079867764, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨28473076, 31850496⟩, false, 17, 17⟩,
     ⟨⟨2733415282, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1153159570, 1289945088⟩, false, 16, 16⟩], 15⟩

theorem row9r17595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5189218066 5804752896 :=
  path (face J) hinv route9r17595 (by decide +kernel)

/-- Row (2,9), `t = 17634 + 19683z`: buyer `5200719634 + 5804752896z`. -/
def route9r17634 : Chain :=
  ⟨⟨5200719634, 5804752896⟩, 15,
    [⟨⟨4622861899, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨684868276, 764411904⟩, false, 20, 20⟩,
     ⟨⟨135282619, 150994944⟩, true, 24, 24⟩,
     ⟨⟨4329044884, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r17634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5200719634 5804752896 :=
  path (face J) hinv route9r17634 (by decide +kernel)

/-- Row (2,9), `t = 17796 + 19683z`: buyer `5248495378 + 5804752896z`. -/
def route9r17796 : Chain :=
  ⟨⟨5248495378, 5804752896⟩, 15,
    [⟨⟨4665329227, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10799371, 11943936⟩, true, 14, 14⟩,
     ⟨⟨2184406516, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2764639540, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r17796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5248495378 5804752896 :=
  path (face J) hinv route9r17796 (by decide +kernel)

/-- Row (2,9), `t = 17897 + 19683z`: buyer `5278281490 + 5804752896z`. -/
def route9r17897 : Chain :=
  ⟨⟨5278281490, 5804752896⟩, 15,
    [⟨⟨4942807723, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1853552818, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2471403835, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨205950322, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1098401716, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r17897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5278281490 5804752896 :=
  path (face J) hinv route9r17897 (by decide +kernel)

/-- Row (2,9), `t = 17975 + 19683z`: buyer `5301284626 + 5804752896z`. -/
def route9r17975 : Chain :=
  ⟨⟨5301284626, 5804752896⟩, 15,
    [⟨⟨4412754523, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r17975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5301284626 5804752896 :=
  path (face J) hinv route9r17975 (by decide +kernel)

/-- Row (2,9), `t = 18039 + 19683z`: buyer `5320158994 + 5804752896z`. -/
def route9r18039 : Chain :=
  ⟨⟨5320158994, 5804752896⟩, 15,
    [⟨⟨4729030219, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10946827, 11943936⟩, true, 14, 14⟩,
     ⟨⟨4428465355, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1868258836, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2802388276, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r18039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5320158994 5804752896 :=
  path (face J) hinv route9r18039 (by decide +kernel)

/-- Row (2,9), `t = 18151 + 19683z`: buyer `5353189138 + 5804752896z`. -/
def route9r18151 : Chain :=
  ⟨⟨5353189138, 5804752896⟩, 15,
    [⟨⟨3759715828, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2227979764, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨66088756, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1548955, 1679616⟩, false, 8, 8⟩,
     ⟨⟨1409893435, 1528823808⟩, false, 21, 21⟩], 15⟩

theorem row9r18151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5353189138 5804752896 :=
  path (face J) hinv route9r18151 (by decide +kernel)

/-- Row (2,9), `t = 18525 + 19683z`: buyer `5463486226 + 5804752896z`. -/
def route9r18525 : Chain :=
  ⟨⟨5463486226, 5804752896⟩, 15,
    [⟨⟨4856432203, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨959295250, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨852706891, 905969664⟩, true, 25, 25⟩,
     ⟨⟨71058907, 75497472⟩, false, 23, 23⟩,
     ⟨⟨2877885748, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r18525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5463486226 5804752896 :=
  path (face J) hinv route9r18525 (by decide +kernel)

/-- Row (2,9), `t = 19475 + 19683z`: buyer `5743652626 + 5804752896z`. -/
def route9r19475 : Chain :=
  ⟨⟨5743652626, 5804752896⟩, 15,
    [⟨⟨2390489371, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r19475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5743652626 5804752896 :=
  path (face J) hinv route9r19475 (by decide +kernel)

/-- Row (2,9), `t = 19551 + 19683z`: buyer `5766065938 + 5804752896z`. -/
def route9r19551 : Chain :=
  ⟨⟨5766065938, 5804752896⟩, 15,
    [⟨⟨5125391947, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4799635435, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r19551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5766065938 5804752896 :=
  path (face J) hinv route9r19551 (by decide +kernel)

/-- Row (2,9), `t = 19652 + 19683z`: buyer `5795852050 + 5804752896z`. -/
def route9r19652 : Chain :=
  ⟨⟨5795852050, 5804752896⟩, 15,
    [⟨⟨2713741426, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1717289515, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨3618321931, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨603053650, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r19652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5795852050 5804752896 :=
  path (face J) hinv route9r19652 (by decide +kernel)

/-- Row (2,10), `t = 43 + 19683z`: buyer `25751314 + 11609505792z`. -/
def route10r43 : Chain :=
  ⟨⟨25751314, 11609505792⟩, 16,
    [⟨⟨21727666, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨21435211, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2679355, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨24114610, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨20346715, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r43_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25751314 11609505792 :=
  path (face J) hinv route10r43 (by decide +kernel)

/-- Row (2,10), `t = 52 + 19683z`: buyer `31059730 + 11609505792z`. -/
def route10r52 : Chain :=
  ⟨⟨31059730, 11609505792⟩, 16,
    [⟨⟨26206642, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨29085643, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨807931, 301989888⟩, false, 25, 25⟩,
     ⟨⟨14542795, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3231739, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r52_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31059730 11609505792 :=
  path (face J) hinv route10r52 (by decide +kernel)

/-- Row (2,10), `t = 200 + 19683z`: buyer `118353682 + 11609505792z`. -/
def route10r200 : Chain :=
  ⟨⟨118353682, 11609505792⟩, 16,
    [⟨⟨98516827, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3287602, 322486272⟩, true, 14, 14⟩,
     ⟨⟨2308987, 226492416⟩, false, 23, 23⟩,
     ⟨⟨62342578, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨26300818, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118353682 11609505792 :=
  path (face J) hinv route10r200 (by decide +kernel)

/-- Row (2,10), `t = 209 + 19683z`: buyer `123662098 + 11609505792z`. -/
def route10r209 : Chain :=
  ⟨⟨123662098, 11609505792⟩, 16,
    [⟨⟨115802452, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3053332, 286654464⟩, false, 17, 17⟩,
     ⟨⟨14475115, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨102934450, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨27480466, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123662098 11609505792 :=
  path (face J) hinv route10r209 (by decide +kernel)

/-- Row (2,10), `t = 295 + 19683z`: buyer `174386962 + 11609505792z`. -/
def route10r295 : Chain :=
  ⟨⟨174386962, 11609505792⟩, 16,
    [⟨⟨81651691, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨201835, 13436928⟩, false, 11, 11⟩,
     ⟨⟨10206379, 679477248⟩, true, 23, 23⟩,
     ⟨⟨26578, 1769472⟩, true, 16, 16⟩,
     ⟨⟨18144820, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174386962 11609505792 :=
  path (face J) hinv route10r295 (by decide +kernel)

/-- Row (2,10), `t = 312 + 19683z`: buyer `184413970 + 11609505792z`. -/
def route10r312 : Chain :=
  ⟨⟨184413970, 11609505792⟩, 16,
    [⟨⟨172693108, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨64759924, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨9594100, 603979776⟩, false, 26, 26⟩,
     ⟨⟨43173451, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨38376244, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184413970 11609505792 :=
  path (face J) hinv route10r312 (by decide +kernel)

/-- Row (2,10), `t = 332 + 19683z`: buyer `196210450 + 11609505792z`. -/
def route10r332 : Chain :=
  ⟨⟨196210450, 11609505792⟩, 16,
    [⟨⟨174409291, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨34451218, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨20415538, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨5103883, 301989888⟩, false, 25, 25⟩,
     ⟨⟨103353652, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196210450 11609505792 :=
  path (face J) hinv route10r332 (by decide +kernel)

/-- Row (2,10), `t = 336 + 19683z`: buyer `198569746 + 11609505792z`. -/
def route10r336 : Chain :=
  ⟨⟨198569746, 11609505792⟩, 16,
    [⟨⟨167543218, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨58835476, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨10330507, 603979776⟩, false, 26, 26⟩,
     ⟨⟨46487188, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨69730939, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198569746 11609505792 :=
  path (face J) hinv route10r336 (by decide +kernel)

/-- Row (2,10), `t = 408 + 19683z`: buyer `241037074 + 11609505792z`. -/
def route10r408 : Chain :=
  ⟨⟨241037074, 11609505792⟩, 16,
    [⟨⟨203375026, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨100318834, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨56429362, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨84644020, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241037074 11609505792 :=
  path (face J) hinv route10r408 (by decide +kernel)

/-- Row (2,10), `t = 442 + 19683z`: buyer `261091090 + 11609505792z`. -/
def route10r442 : Chain :=
  ⟨⟨261091090, 11609505792⟩, 16,
    [⟨⟨137529460, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨217330507, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261091090 11609505792 :=
  path (face J) hinv route10r442 (by decide +kernel)

/-- Row (2,10), `t = 460 + 19683z`: buyer `271707922 + 11609505792z`. -/
def route10r460 : Chain :=
  ⟨⟨271707922, 11609505792⟩, 16,
    [⟨⟨229253554, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨56541970, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨226167922, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨838603, 35831808⟩, false, 14, 14⟩,
     ⟨⟨254438875, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271707922 11609505792 :=
  path (face J) hinv route10r460 (by decide +kernel)

/-- Row (2,10), `t = 555 + 19683z`: buyer `327741202 + 11609505792z`. -/
def route10r555 : Chain :=
  ⟨⟨327741202, 11609505792⟩, 16,
    [⟨⟨258956011, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨38363851, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1011547, 35831808⟩, true, 14, 14⟩,
     ⟨⟨136404811, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327741202 11609505792 :=
  path (face J) hinv route10r555 (by decide +kernel)

/-- Row (2,10), `t = 575 + 19683z`: buyer `339537682 + 11609505792z`. -/
def route10r575 : Chain :=
  ⟨⟨339537682, 11609505792⟩, 16,
    [⟨⟨301811275, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨282628756, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨50301874, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨178851124, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339537682 11609505792 :=
  path (face J) hinv route10r575 (by decide +kernel)

/-- Row (2,10), `t = 621 + 19683z`: buyer `366669586 + 11609505792z`. -/
def route10r621 : Chain :=
  ⟨⟨366669586, 11609505792⟩, 16,
    [⟨⟨193142827, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨325928404, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨217285579, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨28613746, 905969664⟩, true, 25, 25⟩,
     ⟨⟨152606674, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366669586 11609505792 :=
  path (face J) hinv route10r621 (by decide +kernel)

/-- Row (2,10), `t = 636 + 19683z`: buyer `375516946 + 11609505792z`. -/
def route10r636 : Chain :=
  ⟨⟨375516946, 11609505792⟩, 16,
    [⟨⟨296704747, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨111264274, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨156288907, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1159003, 35831808⟩, true, 14, 14⟩,
     ⟨⟨65934388, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375516946 11609505792 :=
  path (face J) hinv route10r636 (by decide +kernel)

/-- Row (2,10), `t = 745 + 19683z`: buyer `439807762 + 11609505792z`. -/
def route10r745 : Chain :=
  ⟨⟨439807762, 11609505792⟩, 16,
    [⟨⟨208736884, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨173751211, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨68642452, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨183046546, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439807762 11609505792 :=
  path (face J) hinv route10r745 (by decide +kernel)

/-- Row (2,10), `t = 853 + 19683z`: buyer `503508754 + 11609505792z`. -/
def route10r853 : Chain :=
  ⟨⟨503508754, 11609505792⟩, 16,
    [⟨⟨424835506, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨209558683, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5900491, 136048896⟩, false, 8, 8⟩,
     ⟨⟨251754283, 5804752896⟩, false, 15, 15⟩,
     ⟨⟨55945396, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨117876763, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 503508754 11609505792 :=
  path (face J) hinv route10r853 (by decide +kernel)

/-- Row (2,10), `t = 893 + 19683z`: buyer `527101714 + 11609505792z`. -/
def route10r893 : Chain :=
  ⟨⟨527101714, 11609505792⟩, 16,
    [⟨⟨444742066, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨438755995, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14641714, 322486272⟩, true, 14, 14⟩,
     ⟨⟨246800242, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨54844498, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨117133714, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 527101714 11609505792 :=
  path (face J) hinv route10r893 (by decide +kernel)

/-- Row (2,10), `t = 988 + 19683z`: buyer `583134994 + 11609505792z`. -/
def route10r988 : Chain :=
  ⟨⟨583134994, 11609505792⟩, 16,
    [⟨⟨485397739, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583134994 11609505792 :=
  path (face J) hinv route10r988 (by decide +kernel)

/-- Row (2,10), `t = 1019 + 19683z`: buyer `601419538 + 11609505792z`. -/
def route10r1019 : Chain :=
  ⟨⟨601419538, 11609505792⟩, 16,
    [⟨⟨375463252, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨250308820, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨50118292, 967458816⟩, true, 14, 14⟩,
     ⟨⟨500617675, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨133648786, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r1019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601419538 11609505792 :=
  path (face J) hinv route10r1019 (by decide +kernel)

/-- Row (2,10), `t = 1046 + 19683z`: buyer `617344786 + 11609505792z`. -/
def route10r1046 : Chain :=
  ⟨⟨617344786, 11609505792⟩, 16,
    [⟨⟨292997620, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨513873739, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1693675, 31850496⟩, false, 17, 17⟩,
     ⟨⟨137187730, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r1046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 617344786 11609505792 :=
  path (face J) hinv route10r1046 (by decide +kernel)

/-- Row (2,10), `t = 1061 + 19683z`: buyer `626192146 + 11609505792z`. -/
def route10r1061 : Chain :=
  ⟨⟨626192146, 11609505792⟩, 16,
    [⟨⟨556615243, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨48866068, 905969664⟩, true, 25, 25⟩,
     ⟨⟨130309588, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨329846068, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r1061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 626192146 11609505792 :=
  path (face J) hinv route10r1061 (by decide +kernel)

/-- Row (2,10), `t = 1091 + 19683z`: buyer `643886866 + 11609505792z`. -/
def route10r1091 : Chain :=
  ⟨⟨643886866, 11609505792⟩, 16,
    [⟨⟨305594740, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨602963092, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨33497947, 603979776⟩, false, 26, 26⟩,
     ⟨⟨267983506, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨143085970, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r1091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643886866 11609505792 :=
  path (face J) hinv route10r1091 (by decide +kernel)

/-- Row (2,10), `t = 1443 + 19683z`: buyer `851504914 + 11609505792z`. -/
def route10r1443 : Chain :=
  ⟨⟨851504914, 11609505792⟩, 16,
    [⟨⟨718457266, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨252297748, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨708787099, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r1443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 851504914 11609505792 :=
  path (face J) hinv route10r1443 (by decide +kernel)

/-- Row (2,10), `t = 1587 + 19683z`: buyer `936439570 + 11609505792z`. -/
def route10r1587 : Chain :=
  ⟨⟨936439570, 11609505792⟩, 16,
    [⟨⟨790120882, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨584614603, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨48717883, 603979776⟩, true, 26, 26⟩,
     ⟨⟨18269227, 226492416⟩, false, 23, 23⟩,
     ⟨⟨584614612, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r1587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 936439570 11609505792 :=
  path (face J) hinv route10r1587 (by decide +kernel)

/-- Row (2,10), `t = 1603 + 19683z`: buyer `945876754 + 11609505792z`. -/
def route10r1603 : Chain :=
  ⟨⟨945876754, 11609505792⟩, 16,
    [⟨⟨664319476, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨249119794, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨787341556, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5189995, 63700992⟩, false, 18, 18⟩,
     ⟨⟨249119803, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r1603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 945876754 11609505792 :=
  path (face J) hinv route10r1603 (by decide +kernel)

/-- Row (2,10), `t = 1647 + 19683z`: buyer `971829010 + 11609505792z`. -/
def route10r1647 : Chain :=
  ⟨⟨971829010, 11609505792⟩, 16,
    [⟨⟨910062100, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨42659092, 509607936⟩, false, 21, 21⟩,
     ⟨⟨910060948, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨404472043, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r1647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 971829010 11609505792 :=
  path (face J) hinv route10r1647 (by decide +kernel)

/-- Row (2,10), `t = 1701 + 19683z`: buyer `1003679506 + 11609505792z`. -/
def route10r1701 : Chain :=
  ⟨⟨1003679506, 11609505792⟩, 16,
    [⟨⟨417728116, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨156648043, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r1701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1003679506 11609505792 :=
  path (face J) hinv route10r1701 (by decide +kernel)

/-- Row (2,10), `t = 1802 + 19683z`: buyer `1063251730 + 11609505792z`. -/
def route10r1802 : Chain :=
  ⟨⟨1063251730, 11609505792⟩, 16,
    [⟨⟨897118642, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨442521874, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨29534770, 322486272⟩, true, 14, 14⟩,
     ⟨⟨105012523, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨420050098, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨236278162, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r1802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1063251730 11609505792 :=
  path (face J) hinv route10r1802 (by decide +kernel)

/-- Row (2,10), `t = 1807 + 19683z`: buyer `1066200850 + 11609505792z`. -/
def route10r1807 : Chain :=
  ⟨⟨1066200850, 11609505792⟩, 16,
    [⟨⟨887498587, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r1807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1066200850 11609505792 :=
  path (face J) hinv route10r1807 (by decide +kernel)

/-- Row (2,10), `t = 1836 + 19683z`: buyer `1083305746 + 11609505792z`. -/
def route10r1836 : Chain :=
  ⟨⟨1083305746, 11609505792⟩, 16,
    [⟨⟨570630187, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14089618, 150994944⟩, true, 24, 24⟩,
     ⟨⟨901736587, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r1836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1083305746 11609505792 :=
  path (face J) hinv route10r1836 (by decide +kernel)

/-- Row (2,10), `t = 1838 + 19683z`: buyer `1084485394 + 11609505792z`. -/
def route10r1838 : Chain :=
  ⟨⟨1084485394, 11609505792⟩, 16,
    [⟨⟨915034546, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨902718514, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨30124594, 322486272⟩, false, 14, 14⟩,
     ⟨⟨428438674, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨240996754, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r1838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1084485394 11609505792 :=
  path (face J) hinv route10r1838 (by decide +kernel)

/-- Row (2,10), `t = 1852 + 19683z`: buyer `1092742930 + 11609505792z`. -/
def route10r1852 : Chain :=
  ⟨⟨1092742930, 11609505792⟩, 16,
    [⟨⟨575601211, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨682193908, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨12805579, 136048896⟩, true, 8, 8⟩,
     ⟨⟨20235979, 214990848⟩, true, 15, 15⟩,
     ⟨⟨454796020, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r1852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1092742930 11609505792 :=
  path (face J) hinv route10r1852 (by decide +kernel)

/-- Row (2,10), `t = 1898 + 19683z`: buyer `1119874834 + 11609505792z`. -/
def route10r1898 : Chain :=
  ⟨⟨1119874834, 11609505792⟩, 16,
    [⟨⟨995444299, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨589892914, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨131087314, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨932176459, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r1898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1119874834 11609505792 :=
  path (face J) hinv route10r1898 (by decide +kernel)

/-- Row (2,10), `t = 1980 + 19683z`: buyer `1168240402 + 11609505792z`. -/
def route10r1980 : Chain :=
  ⟨⟨1168240402, 11609505792⟩, 16,
    [⟨⟨985702834, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨153842356, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1602523, 15925248⟩, false, 16, 16⟩,
     ⟨⟨486217819, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r1980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1168240402 11609505792 :=
  path (face J) hinv route10r1980 (by decide +kernel)

/-- Row (2,10), `t = 2076 + 19683z`: buyer `1224863506 + 11609505792z`. -/
def route10r2076 : Chain :=
  ⟨⟨1224863506, 11609505792⟩, 16,
    [⟨⟨725845042, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨127446004, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨127446292, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨15930802, 150994944⟩, true, 24, 24⟩,
     ⟨⟨1019568340, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r2076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1224863506 11609505792 :=
  path (face J) hinv route10r2076 (by decide +kernel)

/-- Row (2,10), `t = 2243 + 19683z`: buyer `1323364114 + 11609505792z`. -/
def route10r2243 : Chain :=
  ⟨⟨1323364114, 11609505792⟩, 16,
    [⟨⟨1116588466, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨550779796, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8168914, 71663616⟩, false, 15, 15⟩,
     ⟨⟨154906795, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨294080914, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1323364114 11609505792 :=
  path (face J) hinv route10r2243 (by decide +kernel)

/-- Row (2,10), `t = 2264 + 19683z`: buyer `1335750418 + 11609505792z`. -/
def route10r2264 : Chain :=
  ⟨⟨1335750418, 11609505792⟩, 16,
    [⟨⟨1127039410, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨277967467, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨938140210, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r2264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1335750418 11609505792 :=
  path (face J) hinv route10r2264 (by decide +kernel)

/-- Row (2,10), `t = 2378 + 19683z`: buyer `1402990354 + 11609505792z`. -/
def route10r2378 : Chain :=
  ⟨⟨1402990354, 11609505792⟩, 16,
    [⟨⟨1167839956, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨123170644, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨311775634, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1402990354 11609505792 :=
  path (face J) hinv route10r2378 (by decide +kernel)

/-- Row (2,10), `t = 2396 + 19683z`: buyer `1413607186 + 11609505792z`. -/
def route10r2396 : Chain :=
  ⟨⟨1413607186, 11609505792⟩, 16,
    [⟨⟨1323762004, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨10341874, 84934656⟩, false, 20, 20⟩,
     ⟨⟨31025620, 254803968⟩, true, 20, 20⟩,
     ⟨⟨588338578, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨314134930, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1413607186 11609505792 :=
  path (face J) hinv route10r2396 (by decide +kernel)

/-- Row (2,10), `t = 2414 + 19683z`: buyer `1424224018 + 11609505792z`. -/
def route10r2414 : Chain :=
  ⟨⟨1424224018, 11609505792⟩, 16,
    [⟨⟨592757362, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨148189339, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨316494226, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1424224018 11609505792 :=
  path (face J) hinv route10r2414 (by decide +kernel)

/-- Row (2,10), `t = 2444 + 19683z`: buyer `1441918738 + 11609505792z`. -/
def route10r2444 : Chain :=
  ⟨⟨1441918738, 11609505792⟩, 16,
    [⟨⟨1200243691, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r2444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1441918738 11609505792 :=
  path (face J) hinv route10r2444 (by decide +kernel)

/-- Row (2,10), `t = 2495 + 19683z`: buyer `1471999762 + 11609505792z`. -/
def route10r2495 : Chain :=
  ⟨⟨1471999762, 11609505792⟩, 16,
    [⟨⟨612641467, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨327111058, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1471999762 11609505792 :=
  path (face J) hinv route10r2495 (by decide +kernel)

/-- Row (2,10), `t = 2519 + 19683z`: buyer `1486155538 + 11609505792z`. -/
def route10r2519 : Chain :=
  ⟨⟨1486155538, 11609505792⟩, 16,
    [⟨⟨1321027147, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3057931, 23887872⟩, true, 15, 15⟩,
     ⟨⟨115974955, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1237066228, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨782830900, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r2519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1486155538 11609505792 :=
  path (face J) hinv route10r2519 (by decide +kernel)

/-- Row (2,10), `t = 2523 + 19683z`: buyer `1488514834 + 11609505792z`. -/
def route10r2523 : Chain :=
  ⟨⟨1488514834, 11609505792⟩, 16,
    [⟨⟨1255934386, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨441041428, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨929272555, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨619515019, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨309757330, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨522715771, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r2523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1488514834 11609505792 :=
  path (face J) hinv route10r2523 (by decide +kernel)

/-- Row (2,10), `t = 2557 + 19683z`: buyer `1508568850 + 11609505792z`. -/
def route10r2557 : Chain :=
  ⟨⟨1508568850, 11609505792⟩, 16,
    [⟨⟨1272854962, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨264879028, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨12416203, 95551488⟩, false, 17, 17⟩,
     ⟨⟨627861403, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r2557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1508568850 11609505792 :=
  path (face J) hinv route10r2557 (by decide +kernel)

/-- Row (2,10), `t = 2565 + 19683z`: buyer `1513287442 + 11609505792z`. -/
def route10r2565 : Chain :=
  ⟨⟨1513287442, 11609505792⟩, 16,
    [⟨⟨797122603, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1477819, 11337408⟩, false, 6, 6⟩,
     ⟨⟨629824987, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨157456315, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨629825266, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r2565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1513287442 11609505792 :=
  path (face J) hinv route10r2565 (by decide +kernel)

/-- Row (2,10), `t = 2657 + 19683z`: buyer `1567551250 + 11609505792z`. -/
def route10r2657 : Chain :=
  ⟨⟨1567551250, 11609505792⟩, 16,
    [⟨⟨1304819371, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨348344722, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r2657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1567551250 11609505792 :=
  path (face J) hinv route10r2657 (by decide +kernel)

/-- Row (2,10), `t = 2708 + 19683z`: buyer `1597632274 + 11609505792z`. -/
def route10r2708 : Chain :=
  ⟨⟨1597632274, 11609505792⟩, 16,
    [⟨⟨1420117579, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨664929307, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r2708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1597632274 11609505792 :=
  path (face J) hinv route10r2708 (by decide +kernel)

/-- Row (2,10), `t = 2762 + 19683z`: buyer `1629482770 + 11609505792z`. -/
def route10r2762 : Chain :=
  ⟨⟨1629482770, 11609505792⟩, 16,
    [⟨⟨1448429131, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨63579835, 452984832⟩, false, 24, 24⟩,
     ⟨⟨10596619, 75497472⟩, true, 23, 23⟩,
     ⟨⟨84773170, 603979776⟩, false, 26, 26⟩,
     ⟨⟨858328372, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r2762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1629482770 11609505792 :=
  path (face J) hinv route10r2762 (by decide +kernel)

/-- Row (2,10), `t = 3053 + 19683z`: buyer `1801121554 + 11609505792z`. -/
def route10r3053 : Chain :=
  ⟨⟨1801121554, 11609505792⟩, 16,
    [⟨⟨1519696306, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨281107828, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨93702610, 603979776⟩, false, 26, 26⟩,
     ⟨⟨400249234, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1801121554 11609505792 :=
  path (face J) hinv route10r3053 (by decide +kernel)

/-- Row (2,10), `t = 3103 + 19683z`: buyer `1830612754 + 11609505792z`. -/
def route10r3103 : Chain :=
  ⟨⟨1830612754, 11609505792⟩, 16,
    [⟨⟨642848923, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨761895019, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r3103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1830612754 11609505792 :=
  path (face J) hinv route10r3103 (by decide +kernel)

/-- Row (2,10), `t = 3107 + 19683z`: buyer `1832972050 + 11609505792z`. -/
def route10r3107 : Chain :=
  ⟨⟨1832972050, 11609505792⟩, 16,
    [⟨⟨1546570162, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨762876946, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨305495371, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨160919371, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨429118228, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨407327122, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1832972050 11609505792 :=
  path (face J) hinv route10r3107 (by decide +kernel)

/-- Row (2,10), `t = 3161 + 19683z`: buyer `1864822546 + 11609505792z`. -/
def route10r3161 : Chain :=
  ⟨⟨1864822546, 11609505792⟩, 16,
    [⟨⟨885062260, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨776133019, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨51800626, 322486272⟩, true, 14, 14⟩,
     ⟨⟨582099787, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨61393330, 382205952⟩, false, 19, 19⟩,
     ⟨⟨414405010, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1864822546 11609505792 :=
  path (face J) hinv route10r3161 (by decide +kernel)

/-- Row (2,10), `t = 3168 + 19683z`: buyer `1868951314 + 11609505792z`. -/
def route10r3168 : Chain :=
  ⟨⟨1868951314, 11609505792⟩, 16,
    [⟨⟨984468178, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨525642580, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨72923572, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1555702804, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1868951314 11609505792 :=
  path (face J) hinv route10r3168 (by decide +kernel)

/-- Row (2,10), `t = 3233 + 19683z`: buyer `1907289874 + 11609505792z`. -/
def route10r3233 : Chain :=
  ⟨⟨1907289874, 11609505792⟩, 16,
    [⟨⟨1609275826, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1786067506, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨52980274, 322486272⟩, true, 14, 14⟩,
     ⟨⟨49612987, 301989888⟩, true, 25, 25⟩,
     ⟨⟨111629170, 679477248⟩, false, 23, 23⟩,
     ⟨⟨423842194, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1907289874 11609505792 :=
  path (face J) hinv route10r3233 (by decide +kernel)

/-- Row (2,10), `t = 3285 + 19683z`: buyer `1937960722 + 11609505792z`. -/
def route10r3285 : Chain :=
  ⟨⟨1937960722, 11609505792⟩, 16,
    [⟨⟨1635154354, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨765614107, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨226848619, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨85068235, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1209858994, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨806572891, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r3285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1937960722 11609505792 :=
  path (face J) hinv route10r3285 (by decide +kernel)

/-- Row (2,10), `t = 3319 + 19683z`: buyer `1958014738 + 11609505792z`. -/
def route10r3319 : Chain :=
  ⟨⟨1958014738, 11609505792⟩, 16,
    [⟨⟨1652074930, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1629838603, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9064882, 53747712⟩, false, 13, 13⟩,
     ⟨⟨407459476, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨305594740, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r3319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1958014738 11609505792 :=
  path (face J) hinv route10r3319 (by decide +kernel)

/-- Row (2,10), `t = 3476 + 19683z`: buyer `2050617106 + 11609505792z`. -/
def route10r3476 : Chain :=
  ⟨⟨2050617106, 11609505792⟩, 16,
    [⟨⟨1706920219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨455692690, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2050617106 11609505792 :=
  path (face J) hinv route10r3476 (by decide +kernel)

/-- Row (2,10), `t = 3503 + 19683z`: buyer `2066542354 + 11609505792z`. -/
def route10r3503 : Chain :=
  ⟨⟨2066542354, 11609505792⟩, 16,
    [⟨⟨1720176283, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨57403954, 322486272⟩, true, 14, 14⟩,
     ⟨⟨204102955, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨816411826, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨459231634, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2066542354 11609505792 :=
  path (face J) hinv route10r3503 (by decide +kernel)

/-- Row (2,10), `t = 3513 + 19683z`: buyer `2072440594 + 11609505792z`. -/
def route10r3513 : Chain :=
  ⟨⟨2072440594, 11609505792⟩, 16,
    [⟨⟨1748621746, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1293814450, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨862542964, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨161726770, 905969664⟩, false, 25, 25⟩,
     ⟨⟨272913940, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1293814459, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r3513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2072440594 11609505792 :=
  path (face J) hinv route10r3513 (by decide +kernel)

/-- Row (2,10), `t = 3521 + 19683z`: buyer `2077159186 + 11609505792z`. -/
def route10r3521 : Chain :=
  ⟨⟨2077159186, 11609505792⟩, 16,
    [⟨⟨864506836, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨972570331, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨972570322, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨519289867, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨461590930, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2077159186 11609505792 :=
  path (face J) hinv route10r3521 (by decide +kernel)

/-- Row (2,10), `t = 3657 + 19683z`: buyer `2157375250 + 11609505792z`. -/
def route10r3657 : Chain :=
  ⟨⟨2157375250, 11609505792⟩, 16,
    [⟨⟨1820285362, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨639222292, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨897892498, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨505064530, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r3657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2157375250 11609505792 :=
  path (face J) hinv route10r3657 (by decide +kernel)

/-- Row (2,10), `t = 3722 + 19683z`: buyer `2195713810 + 11609505792z`. -/
def route10r3722 : Chain :=
  ⟨⟨2195713810, 11609505792⟩, 16,
    [⟨⟨1042106356, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨650581867, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨85673332, 452984832⟩, true, 24, 24⟩,
     ⟨⟨57115540, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1542119986, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r3722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2195713810 11609505792 :=
  path (face J) hinv route10r3722 (by decide +kernel)

/-- Row (2,10), `t = 3746 + 19683z`: buyer `2209869586 + 11609505792z`. -/
def route10r3746 : Chain :=
  ⟨⟨2209869586, 11609505792⟩, 16,
    [⟨⟨919740466, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨218258731, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨873034930, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨491082130, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2209869586 11609505792 :=
  path (face J) hinv route10r3746 (by decide +kernel)

/-- Row (2,10), `t = 3800 + 19683z`: buyer `2241720082 + 11609505792z`. -/
def route10r3800 : Chain :=
  ⟨⟨2241720082, 11609505792⟩, 16,
    [⟨⟨1891451314, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨787215826, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨62270002, 322486272⟩, true, 14, 14⟩,
     ⟨⟨932996530, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1574432020, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨13837771, 71663616⟩, true, 15, 15⟩,
     ⟨⟨498160018, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2241720082 11609505792 :=
  path (face J) hinv route10r3800 (by decide +kernel)

/-- Row (2,10), `t = 3896 + 19683z`: buyer `2298343186 + 11609505792z`. -/
def route10r3896 : Chain :=
  ⟨⟨2298343186, 11609505792⟩, 16,
    [⟨⟨2042971723, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨302662324, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨14946283, 75497472⟩, false, 23, 23⟩,
     ⟨⟨1913125780, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2298343186 11609505792 :=
  path (face J) hinv route10r3896 (by decide +kernel)

/-- Row (2,10), `t = 3926 + 19683z`: buyer `2316037906 + 11609505792z`. -/
def route10r3926 : Chain :=
  ⟨⟨2316037906, 11609505792⟩, 16,
    [⟨⟨1954156978, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1084418290, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨64334386, 322486272⟩, true, 14, 14⟩,
     ⟨⟨386006347, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨963927442, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨542209195, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨120490930, 603979776⟩, true, 26, 26⟩,
     ⟨⟨722945620, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨514675090, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2316037906 11609505792 :=
  path (face J) hinv route10r3926 (by decide +kernel)

/-- Row (2,10), `t = 3977 + 19683z`: buyer `2346118930 + 11609505792z`. -/
def route10r3977 : Chain :=
  ⟨⟨2346118930, 11609505792⟩, 16,
    [⟨⟨2085439051, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4827403, 23887872⟩, true, 15, 15⟩,
     ⟨⟨976446964, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1235815732, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r3977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2346118930 11609505792 :=
  path (face J) hinv route10r3977 (by decide +kernel)

/-- Row (2,10), `t = 3989 + 19683z`: buyer `2353196818 + 11609505792z`. -/
def route10r3989 : Chain :=
  ⟨⟨2353196818, 11609505792⟩, 16,
    [⟨⟨1958785579, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨489696427, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2091730708, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨183636082, 905969664⟩, false, 25, 25⟩,
     ⟨⟨522932626, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r3989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2353196818 11609505792 :=
  path (face J) hinv route10r3989 (by decide +kernel)

/-- Row (2,10), `t = 4130 + 19683z`: buyer `2436362002 + 11609505792z`. -/
def route10r4130 : Chain :=
  ⟨⟨2436362002, 11609505792⟩, 16,
    [⟨⟨2055680434, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨507002932, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7519636, 35831808⟩, false, 14, 14⟩,
     ⟨⟨2281513204, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r4130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2436362002 11609505792 :=
  path (face J) hinv route10r4130 (by decide +kernel)

/-- Row (2,10), `t = 4169 + 19683z`: buyer `2459365138 + 11609505792z`. -/
def route10r4169 : Chain :=
  ⟨⟨2459365138, 11609505792⟩, 16,
    [⟨⟨2075089330, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2047159387, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨68315698, 322486272⟩, false, 14, 14⟩,
     ⟨⟨1727290738, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨546525586, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r4169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2459365138 11609505792 :=
  path (face J) hinv route10r4169 (by decide +kernel)

/-- Row (2,10), `t = 4260 + 19683z`: buyer `2513039122 + 11609505792z`. -/
def route10r4260 : Chain :=
  ⟨⟨2513039122, 11609505792⟩, 16,
    [⟨⟨2120376754, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2091837259, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨98054875, 452984832⟩, true, 24, 24⟩,
     ⟨⟨992805652, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2091837268, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r4260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2513039122 11609505792 :=
  path (face J) hinv route10r4260 (by decide +kernel)

/-- Row (2,10), `t = 4284 + 19683z`: buyer `2527194898 + 11609505792z`. -/
def route10r4284 : Chain :=
  ⟨⟨2527194898, 11609505792⟩, 16,
    [⟨⟨1996795963, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1051810219, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r4284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2527194898 11609505792 :=
  path (face J) hinv route10r4284 (by decide +kernel)

/-- Row (2,10), `t = 4448 + 19683z`: buyer `2623926034 + 11609505792z`. -/
def route10r4448 : Chain :=
  ⟨⟨2623926034, 11609505792⟩, 16,
    [⟨⟨2184138802, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨583094674, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r4448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2623926034 11609505792 :=
  path (face J) hinv route10r4448 (by decide +kernel)

/-- Row (2,10), `t = 4806 + 19683z`: buyer `2835083026 + 11609505792z`. -/
def route10r4806 : Chain :=
  ⟨⟨2835083026, 11609505792⟩, 16,
    [⟨⟨2392101298, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2359904491, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨995584690, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨132894514, 544195584⟩, true, 10, 10⟩,
     ⟨⟨1680049099, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨2520073684, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨884964187, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r4806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2835083026 11609505792 :=
  path (face J) hinv route10r4806 (by decide +kernel)

/-- Row (2,10), `t = 4808 + 19683z`: buyer `2836262674 + 11609505792z`. -/
def route10r4808 : Chain :=
  ⟨⟨2836262674, 11609505792⟩, 16,
    [⟨⟨2360886427, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1890841780, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨630280594, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r4808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2836262674 11609505792 :=
  path (face J) hinv route10r4808 (by decide +kernel)

/-- Row (2,10), `t = 4831 + 19683z`: buyer `2849828626 + 11609505792z`. -/
def route10r4831 : Chain :=
  ⟨⟨2849828626, 11609505792⟩, 16,
    [⟨⟨1352555380, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨750572146, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2783035, 11337408⟩, false, 6, 6⟩,
     ⟨⟨15636916, 63700992⟩, true, 18, 18⟩,
     ⟨⟨593044660, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r4831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2849828626 11609505792 :=
  path (face J) hinv route10r4831 (by decide +kernel)

/-- Row (2,10), `t = 4853 + 19683z`: buyer `2862804754 + 11609505792z`. -/
def route10r4853 : Chain :=
  ⟨⟨2862804754, 11609505792⟩, 16,
    [⟨⟨1191489940, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨595744939, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨636178834, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r4853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2862804754 11609505792 :=
  path (face J) hinv route10r4853 (by decide +kernel)

/-- Row (2,10), `t = 4905 + 19683z`: buyer `2893475602 + 11609505792z`. -/
def route10r4905 : Chain :=
  ⟨⟨2893475602, 11609505792⟩, 16,
    [⟨⟨2441370034, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨338696731, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨127011250, 509607936⟩, true, 21, 21⟩,
     ⟨⟨301063762, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r4905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2893475602 11609505792 :=
  path (face J) hinv route10r4905 (by decide +kernel)

/-- Row (2,10), `t = 5015 + 19683z`: buyer `2958356242 + 11609505792z`. -/
def route10r5015 : Chain :=
  ⟨⟨2958356242, 11609505792⟩, 16,
    [⟨⟨2496113074, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨526523851, 2066242608⟩, false, 4, 4⟩,
     ⟨⟨2462516308, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨76953682, 301989888⟩, false, 25, 25⟩,
     ⟨⟨18261451, 71663616⟩, true, 15, 15⟩,
     ⟨⟨657412498, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r5015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2958356242 11609505792 :=
  path (face J) hinv route10r5015 (by decide +kernel)

/-- Row (2,10), `t = 5069 + 19683z`: buyer `2990206738 + 11609505792z`. -/
def route10r5069 : Chain :=
  ⟨⟨2990206738, 11609505792⟩, 16,
    [⟨⟨2522986930, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨700039252, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨77782132, 301989888⟩, false, 25, 25⟩,
     ⟨⟨295328980, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨65628658, 254803968⟩, true, 20, 20⟩,
     ⟨⟨664490386, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r5069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2990206738 11609505792 :=
  path (face J) hinv route10r5069 (by decide +kernel)

/-- Row (2,10), `t = 5074 + 19683z`: buyer `2993155858 + 11609505792z`. -/
def route10r5074 : Chain :=
  ⟨⟨2993155858, 11609505792⟩, 16,
    [⟨⟨2525475250, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨175182418, 679477248⟩, true, 23, 23⟩,
     ⟨⟨1245741643, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r5074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2993155858 11609505792 :=
  path (face J) hinv route10r5074 (by decide +kernel)

/-- Row (2,10), `t = 5087 + 19683z`: buyer `3000823570 + 11609505792z`. -/
def route10r5087 : Chain :=
  ⟨⟨3000823570, 11609505792⟩, 16,
    [⟨⟨624466459, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨666849682, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r5087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3000823570 11609505792 :=
  path (face J) hinv route10r5087 (by decide +kernel)

/-- Row (2,10), `t = 5114 + 19683z`: buyer `3016748818 + 11609505792z`. -/
def route10r5114 : Chain :=
  ⟨⟨3016748818, 11609505792⟩, 16,
    [⟨⟨1431777268, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨2511121906, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2383604146, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2681554708, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨176563243, 679477248⟩, true, 23, 23⟩,
     ⟨⟨670388626, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r5114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3016748818 11609505792 :=
  path (face J) hinv route10r5114 (by decide +kernel)

/-- Row (2,10), `t = 5199 + 19683z`: buyer `3066883858 + 11609505792z`. -/
def route10r5199 : Chain :=
  ⟨⟨3066883858, 11609505792⟩, 16,
    [⟨⟨2587683250, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2552853979, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨201934738, 764411904⟩, false, 20, 20⟩,
     ⟨⟨908706322, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1615477915, 6115295232⟩, true, 23, 23⟩], 16⟩

theorem row10r5199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3066883858 11609505792 :=
  path (face J) hinv route10r5199 (by decide +kernel)

/-- Row (2,10), `t = 5238 + 19683z`: buyer `3089886994 + 11609505792z`. -/
def route10r5238 : Chain :=
  ⟨⟨3089886994, 11609505792⟩, 16,
    [⟨⟨1627594795, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨643000411, 2415919104⟩, true, 28, 28⟩], 16⟩

theorem row10r5238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3089886994 11609505792 :=
  path (face J) hinv route10r5238 (by decide +kernel)

/-- Row (2,10), `t = 5348 + 19683z`: buyer `3154767634 + 11609505792z`. -/
def route10r5348 : Chain :=
  ⟨⟨3154767634, 11609505792⟩, 16,
    [⟨⟨2661835186, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2626007860, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨623163988, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨246188242, 905969664⟩, true, 25, 25⟩,
     ⟨⟨103860658, 382205952⟩, false, 19, 19⟩,
     ⟨⟨701059474, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r5348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3154767634 11609505792 :=
  path (face J) hinv route10r5348 (by decide +kernel)

/-- Row (2,10), `t = 5445 + 19683z`: buyer `3211980562 + 11609505792z`. -/
def route10r5445 : Chain :=
  ⟨⟨3211980562, 11609505792⟩, 16,
    [⟨⟨2710108594, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨751958866, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2673631531, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r5445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3211980562 11609505792 :=
  path (face J) hinv route10r5445 (by decide +kernel)

/-- Row (2,10), `t = 5598 + 19683z`: buyer `3302223634 + 11609505792z`. -/
def route10r5598 : Chain :=
  ⟨⟨3302223634, 11609505792⟩, 16,
    [⟨⟨1739442898, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨85898386, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2748749275, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r5598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3302223634 11609505792 :=
  path (face J) hinv route10r5598 (by decide +kernel)

/-- Row (2,10), `t = 5794 + 19683z`: buyer `3417829138 + 11609505792z`. -/
def route10r5794 : Chain :=
  ⟨⟨3417829138, 11609505792⟩, 16,
    [⟨⟨2133733906, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨63293131, 214990848⟩, false, 15, 15⟩,
     ⟨⟨759517579, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨1422489259, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2700506971, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r5794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3417829138 11609505792 :=
  path (face J) hinv route10r5794 (by decide +kernel)

/-- Row (2,10), `t = 5871 + 19683z`: buyer `3463245586 + 11609505792z`. -/
def route10r5871 : Chain :=
  ⟨⟨3463245586, 11609505792⟩, 16,
    [⟨⟨1368195787, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2882782891, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r5871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3463245586 11609505792 :=
  path (face J) hinv route10r5871 (by decide +kernel)

/-- Row (2,10), `t = 5962 + 19683z`: buyer `3516919570 + 11609505792z`. -/
def route10r5962 : Chain :=
  ⟨⟨3516919570, 11609505792⟩, 16,
    [⟨⟨2927460763, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r5962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3516919570 11609505792 :=
  path (face J) hinv route10r5962 (by decide +kernel)

/-- Row (2,10), `t = 6077 + 19683z`: buyer `3584749330 + 11609505792z`. -/
def route10r6077 : Chain :=
  ⟨⟨3584749330, 11609505792⟩, 16,
    [⟨⟨3024632242, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1118970676, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨372990196, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨29504107, 95551488⟩, true, 17, 17⟩,
     ⟨⟨796610962, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3584749330 11609505792 :=
  path (face J) hinv route10r6077 (by decide +kernel)

/-- Row (2,10), `t = 6096 + 19683z`: buyer `3595955986 + 11609505792z`. -/
def route10r6096 : Chain :=
  ⟨⟨3595955986, 11609505792⟩, 16,
    [⟨⟨1706674420, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨1496625076, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨280617202, 905969664⟩, false, 25, 25⟩,
     ⟨⟨420925771, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨22197259, 71663616⟩, false, 15, 15⟩,
     ⟨⟨2244937618, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r6096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3595955986 11609505792 :=
  path (face J) hinv route10r6096 (by decide +kernel)

/-- Row (2,10), `t = 6113 + 19683z`: buyer `3605982994 + 11609505792z`. -/
def route10r6113 : Chain :=
  ⟨⟨3605982994, 11609505792⟩, 16,
    [⟨⟨3042548146, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1688398066, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨100166194, 322486272⟩, true, 14, 14⟩,
     ⟨⟨3001596724, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨158287348, 509607936⟩, false, 21, 21⟩,
     ⟨⟨2251196722, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨801329554, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3605982994 11609505792 :=
  path (face J) hinv route10r6113 (by decide +kernel)

/-- Row (2,10), `t = 6166 + 19683z`: buyer `3637243666 + 11609505792z`. -/
def route10r6166 : Chain :=
  ⟨⟨3637243666, 11609505792⟩, 16,
    [⟨⟨3406069972, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1052443, 3359232⟩, false, 9, 9⟩,
     ⟨⟨1513808875, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3637243666 11609505792 :=
  path (face J) hinv route10r6166 (by decide +kernel)

/-- Row (2,10), `t = 6220 + 19683z`: buyer `3669094162 + 11609505792z`. -/
def route10r6220 : Chain :=
  ⟨⟨3669094162, 11609505792⟩, 16,
    [⟨⟨1527064948, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11930194, 37748736⟩, false, 22, 22⟩,
     ⟨⟨966345787, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r6220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3669094162 11609505792 :=
  path (face J) hinv route10r6220 (by decide +kernel)

/-- Row (2,10), `t = 6262 + 19683z`: buyer `3693866770 + 11609505792z`. -/
def route10r6262 : Chain :=
  ⟨⟨3693866770, 11609505792⟩, 16,
    [⟨⟨3074750452, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨972870292, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2306062891, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1153031419, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r6262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3693866770 11609505792 :=
  path (face J) hinv route10r6262 (by decide +kernel)

/-- Row (2,10), `t = 6302 + 19683z`: buyer `3717459730 + 11609505792z`. -/
def route10r6302 : Chain :=
  ⟨⟨3717459730, 11609505792⟩, 16,
    [⟨⟨3136606642, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3481187698, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨386798635, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3481188148, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1547194132, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨826102162, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3717459730 11609505792 :=
  path (face J) hinv route10r6302 (by decide +kernel)

/-- Row (2,10), `t = 6326 + 19683z`: buyer `3731615506 + 11609505792z`. -/
def route10r6326 : Chain :=
  ⟨⟨3731615506, 11609505792⟩, 16,
    [⟨⟨3106172251, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r6326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3731615506 11609505792 :=
  path (face J) hinv route10r6326 (by decide +kernel)

/-- Row (2,10), `t = 6361 + 19683z`: buyer `3752259346 + 11609505792z`. -/
def route10r6361 : Chain :=
  ⟨⟨3752259346, 11609505792⟩, 16,
    [⟨⟨3165968818, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨658832914, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨390419506, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1171258516, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2964748123, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r6361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3752259346 11609505792 :=
  path (face J) hinv route10r6361 (by decide +kernel)

/-- Row (2,10), `t = 6383 + 19683z`: buyer `3765235474 + 11609505792z`. -/
def route10r6383 : Chain :=
  ⟨⟨3765235474, 11609505792⟩, 16,
    [⟨⟨3176917426, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1567078642, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨836718994, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3765235474 11609505792 :=
  path (face J) hinv route10r6383 (by decide +kernel)

/-- Row (2,10), `t = 6408 + 19683z`: buyer `3779981074 + 11609505792z`. -/
def route10r6408 : Chain :=
  ⟨⟨3779981074, 11609505792⟩, 16,
    [⟨⟨995550571, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1179911602, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨196651963, 603979776⟩, false, 26, 26⟩,
     ⟨⟨373331467, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨786607858, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r6408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3779981074 11609505792 :=
  path (face J) hinv route10r6408 (by decide +kernel)

/-- Row (2,10), `t = 6419 + 19683z`: buyer `3786469138 + 11609505792z`. -/
def route10r6419 : Chain :=
  ⟨⟨3786469138, 11609505792⟩, 16,
    [⟨⟨3151832050, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨841437586, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3786469138 11609505792 :=
  path (face J) hinv route10r6419 (by decide +kernel)

/-- Row (2,10), `t = 6477 + 19683z`: buyer `3820678930 + 11609505792z`. -/
def route10r6477 : Chain :=
  ⟨⟨3820678930, 11609505792⟩, 16,
    [⟨⟨2264106034, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3180308059, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r6477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3820678930 11609505792 :=
  path (face J) hinv route10r6477 (by decide +kernel)

/-- Row (2,10), `t = 6586 + 19683z`: buyer `3884969746 + 11609505792z`. -/
def route10r6586 : Chain :=
  ⟨⟨3884969746, 11609505792⟩, 16,
    [⟨⟨3277943218, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨808455826, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨454756402, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3638051227, 10871635968⟩, true, 27, 27⟩], 16⟩

theorem row10r6586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3884969746 11609505792 :=
  path (face J) hinv route10r6586 (by decide +kernel)

/-- Row (2,10), `t = 6690 + 19683z`: buyer `3946311442 + 11609505792z`. -/
def route10r6690 : Chain :=
  ⟨⟨3946311442, 11609505792⟩, 16,
    [⟨⟨3284883739, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r6690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3946311442 11609505792 :=
  path (face J) hinv route10r6690 (by decide +kernel)

/-- Row (2,10), `t = 6712 + 19683z`: buyer `3959287570 + 11609505792z`. -/
def route10r6712 : Chain :=
  ⟨⟨3959287570, 11609505792⟩, 16,
    [⟨⟨2085550651, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1647842491, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3959287570 11609505792 :=
  path (face J) hinv route10r6712 (by decide +kernel)

/-- Row (2,10), `t = 6720 + 19683z`: buyer `3964006162 + 11609505792z`. -/
def route10r6720 : Chain :=
  ⟨⟨3964006162, 11609505792⟩, 16,
    [⟨⟨2349040690, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨412451506, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨587260180, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨1649806354, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3964006162 11609505792 :=
  path (face J) hinv route10r6720 (by decide +kernel)

/-- Row (2,10), `t = 6735 + 19683z`: buyer `3972853522 + 11609505792z`. -/
def route10r6735 : Chain :=
  ⟨⟨3972853522, 11609505792⟩, 16,
    [⟨⟨3352095154, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1177141780, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1240116436, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2790264754, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3306978226, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2480232907, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2480232916, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1653488596, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3972853522 11609505792 :=
  path (face J) hinv route10r6735 (by decide +kernel)

/-- Row (2,10), `t = 6770 + 19683z`: buyer `3993497362 + 11609505792z`. -/
def route10r6770 : Chain :=
  ⟨⟨3993497362, 11609505792⟩, 16,
    [⟨⟨3739681108, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12985003, 37748736⟩, false, 22, 22⟩,
     ⟨⟨701190091, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨3899899, 11337408⟩, true, 6, 6⟩,
     ⟨⟨887443858, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3993497362 11609505792 :=
  path (face J) hinv route10r6770 (by decide +kernel)

/-- Row (2,10), `t = 6824 + 19683z`: buyer `4025347858 + 11609505792z`. -/
def route10r6824 : Chain :=
  ⟨⟨4025347858, 11609505792⟩, 16,
    [⟨⟨1675336564, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2513005012, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨894521746, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4025347858 11609505792 :=
  path (face J) hinv route10r6824 (by decide +kernel)

/-- Row (2,10), `t = 6893 + 19683z`: buyer `4066045714 + 11609505792z`. -/
def route10r6893 : Chain :=
  ⟨⟨4066045714, 11609505792⟩, 16,
    [⟨⟨3614262859, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨211534354, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2141785396, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r6893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4066045714 11609505792 :=
  path (face J) hinv route10r6893 (by decide +kernel)

/-- Row (2,10), `t = 6894 + 19683z`: buyer `4066635538 + 11609505792z`. -/
def route10r6894 : Chain :=
  ⟨⟨4066635538, 11609505792⟩, 16,
    [⟨⟨1071048043, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1692520363, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r6894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4066635538 11609505792 :=
  path (face J) hinv route10r6894 (by decide +kernel)

/-- Row (2,10), `t = 6928 + 19683z`: buyer `4086689554 + 11609505792z`. -/
def route10r6928 : Chain :=
  ⟨⟨4086689554, 11609505792⟩, 16,
    [⟨⟨3448144306, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3401733547, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1913475115, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨908153227, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨75679435, 214990848⟩, true, 15, 15⟩,
     ⟨⟨637825042, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r6928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4086689554 11609505792 :=
  path (face J) hinv route10r6928 (by decide +kernel)

/-- Row (2,10), `t = 6986 + 19683z`: buyer `4120899346 + 11609505792z`. -/
def route10r6986 : Chain :=
  ⟨⟨4120899346, 11609505792⟩, 16,
    [⟨⟨3477008818, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3430209556, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨321582187, 905969664⟩, true, 25, 25⟩,
     ⟨⟨60296635, 169869312⟩, true, 21, 21⟩,
     ⟨⟨915755410, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r6986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4120899346 11609505792 :=
  path (face J) hinv route10r6986 (by decide +kernel)

/-- Row (2,10), `t = 7042 + 19683z`: buyer `4153929490 + 11609505792z`. -/
def route10r7042 : Chain :=
  ⟨⟨4153929490, 11609505792⟩, 16,
    [⟨⟨1971493876, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨3889916587, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3457703602, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3889916596, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r7042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4153929490 11609505792 :=
  path (face J) hinv route10r7042 (by decide +kernel)

/-- Row (2,10), `t = 7076 + 19683z`: buyer `4173983506 + 11609505792z`. -/
def route10r7076 : Chain :=
  ⟨⟨4173983506, 11609505792⟩, 16,
    [⟨⟨1737198235, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨927551890, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4173983506 11609505792 :=
  path (face J) hinv route10r7076 (by decide +kernel)

/-- Row (2,10), `t = 7136 + 19683z`: buyer `4209372946 + 11609505792z`. -/
def route10r7136 : Chain :=
  ⟨⟨4209372946, 11609505792⟩, 16,
    [⟨⟨3741664843, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨328486258, 905969664⟩, false, 25, 25⟩,
     ⟨⟨875963314, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨985459060, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨875963602, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r7136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4209372946 11609505792 :=
  path (face J) hinv route10r7136 (by decide +kernel)

/-- Row (2,10), `t = 7483 + 19683z`: buyer `4414041874 + 11609505792z`. -/
def route10r7483 : Chain :=
  ⟨⟨4414041874, 11609505792⟩, 16,
    [⟨⟨459277435, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨36329563, 95551488⟩, true, 17, 17⟩,
     ⟨⟨4133496916, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r7483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4414041874 11609505792 :=
  path (face J) hinv route10r7483 (by decide +kernel)

/-- Row (2,10), `t = 7490 + 19683z`: buyer `4418170642 + 11609505792z`. -/
def route10r7490 : Chain :=
  ⟨⟨4418170642, 11609505792⟩, 16,
    [⟨⟨3727831474, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1838828116, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1551511252, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2209085362, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨981815698, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4418170642 11609505792 :=
  path (face J) hinv route10r7490 (by decide +kernel)

/-- Row (2,10), `t = 7495 + 19683z`: buyer `4421119762 + 11609505792z`. -/
def route10r7495 : Chain :=
  ⟨⟨4421119762, 11609505792⟩, 16,
    [⟨⟨3730319794, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨920027764, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨776273428, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨345010411, 905969664⟩, false, 25, 25⟩,
     ⟨⟨3493230427, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r7495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4421119762 11609505792 :=
  path (face J) hinv route10r7495 (by decide +kernel)

/-- Row (2,10), `t = 7580 + 19683z`: buyer `4471254802 + 11609505792z`. -/
def route10r7580 : Chain :=
  ⟨⟨4471254802, 11609505792⟩, 16,
    [⟨⟨2791382356, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨116307604, 301989888⟩, false, 25, 25⟩,
     ⟨⟨294403627, 764411904⟩, true, 20, 20⟩,
     ⟨⟨16355755, 42467328⟩, false, 19, 19⟩,
     ⟨⟨993612178, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4471254802 11609505792 :=
  path (face J) hinv route10r7580 (by decide +kernel)

/-- Row (2,10), `t = 7607 + 19683z`: buyer `4487180050 + 11609505792z`. -/
def route10r7607 : Chain :=
  ⟨⟨4487180050, 11609505792⟩, 16,
    [⟨⟨3786058162, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4201986610, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨124643890, 322486272⟩, true, 14, 14⟩,
     ⟨⟨1867549618, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨262624114, 679477248⟩, false, 23, 23⟩,
     ⟨⟨997151122, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4487180050 11609505792 :=
  path (face J) hinv route10r7607 (by decide +kernel)

/-- Row (2,10), `t = 7622 + 19683z`: buyer `4496027410 + 11609505792z`. -/
def route10r7622 : Chain :=
  ⟨⟨4496027410, 11609505792⟩, 16,
    [⟨⟨3996468811, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3157703947, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨467807986, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1052567947, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2368277812, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r7622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4496027410 11609505792 :=
  path (face J) hinv route10r7622 (by decide +kernel)

/-- Row (2,10), `t = 7641 + 19683z`: buyer `4507234066 + 11609505792z`. -/
def route10r7641 : Chain :=
  ⟨⟨4507234066, 11609505792⟩, 16,
    [⟨⟨3802978738, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1875896020, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1055191636, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨43966315, 113246208⟩, false, 22, 22⟩,
     ⟨⟨2110383028, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r7641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4507234066 11609505792 :=
  path (face J) hinv route10r7641 (by decide +kernel)

/-- Row (2,10), `t = 7652 + 19683z`: buyer `4513722130 + 11609505792z`. -/
def route10r7652 : Chain :=
  ⟨⟨4513722130, 11609505792⟩, 16,
    [⟨⟨3808453042, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3757192660, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1878596308, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨939298123, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨704473588, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1003049362, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4513722130 11609505792 :=
  path (face J) hinv route10r7652 (by decide +kernel)

/-- Row (2,10), `t = 7724 + 19683z`: buyer `4556189458 + 11609505792z`. -/
def route10r7724 : Chain :=
  ⟨⟨4556189458, 11609505792⟩, 16,
    [⟨⟨3844284850, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨948135547, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2399968171, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨112498507, 286654464⟩, true, 17, 17⟩,
     ⟨⟨1422203275, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1012486546, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4556189458 11609505792 :=
  path (face J) hinv route10r7724 (by decide +kernel)

/-- Row (2,10), `t = 7769 + 19683z`: buyer `4582731538 + 11609505792z`. -/
def route10r7769 : Chain :=
  ⟨⟨4582731538, 11609505792⟩, 16,
    [⟨⟨3866679730, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1907317819, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨127298098, 322486272⟩, true, 14, 14⟩,
     ⟨⟨476829451, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1609299604, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨28288459, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1018384786, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4582731538 11609505792 :=
  path (face J) hinv route10r7769 (by decide +kernel)

/-- Row (2,10), `t = 7782 + 19683z`: buyer `4590399250 + 11609505792z`. -/
def route10r7782 : Chain :=
  ⟨⟨4590399250, 11609505792⟩, 16,
    [⟨⟨3821018203, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨955254484, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨50374747, 127401984⟩, true, 19, 19⟩,
     ⟨⟨201498994, 509607936⟩, true, 21, 21⟩,
     ⟨⟨805996027, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r7782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4590399250 11609505792 :=
  path (face J) hinv route10r7782 (by decide +kernel)

/-- Row (2,10), `t = 7827 + 19683z`: buyer `4616941330 + 11609505792z`. -/
def route10r7827 : Chain :=
  ⟨⟨4616941330, 11609505792⟩, 16,
    [⟨⟨607992274, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨683991316, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1921555828, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r7827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4616941330 11609505792 :=
  path (face J) hinv route10r7827 (by decide +kernel)

/-- Row (2,10), `t = 7921 + 19683z`: buyer `4672384786 + 11609505792z`. -/
def route10r7921 : Chain :=
  ⟨⟨4672384786, 11609505792⟩, 16,
    [⟨⟨3942324658, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨972315604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1351963, 3359232⟩, false, 9, 9⟩,
     ⟨⟨1230586939, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r7921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4672384786 11609505792 :=
  path (face J) hinv route10r7921 (by decide +kernel)

/-- Row (2,10), `t = 7931 + 19683z`: buyer `4678283026 + 11609505792z`. -/
def route10r7931 : Chain :=
  ⟨⟨4678283026, 11609505792⟩, 16,
    [⟨⟨3894172084, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1642853899, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨4158474004, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨60846427, 150994944⟩, false, 24, 24⟩,
     ⟨⟨1039618450, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4678283026 11609505792 :=
  path (face J) hinv route10r7931 (by decide +kernel)

/-- Row (2,10), `t = 7958 + 19683z`: buyer `4694208274 + 11609505792z`. -/
def route10r7958 : Chain :=
  ⟨⟨4694208274, 11609505792⟩, 16,
    [⟨⟨3907428148, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3907428571, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨55010260, 136048896⟩, true, 8, 8⟩,
     ⟨⟨206055730, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1043157394, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r7958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4694208274 11609505792 :=
  path (face J) hinv route10r7958 (by decide +kernel)

/-- Row (2,10), `t = 8148 + 19683z`: buyer `4806274834 + 11609505792z`. -/
def route10r8148 : Chain :=
  ⟨⟨4806274834, 11609505792⟩, 16,
    [⟨⟨4055294386, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3000533707, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2000355796, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3000533716, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r8148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4806274834 11609505792 :=
  path (face J) hinv route10r8148 (by decide +kernel)

/-- Row (2,10), `t = 8164 + 19683z`: buyer `4815712018 + 11609505792z`. -/
def route10r8164 : Chain :=
  ⟨⟨4815712018, 11609505792⟩, 16,
    [⟨⟨3382228468, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2004283531, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1268335675, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r8164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4815712018 11609505792 :=
  path (face J) hinv route10r8164 (by decide +kernel)

/-- Row (2,10), `t = 8206 + 19683z`: buyer `4840484626 + 11609505792z`. -/
def route10r8206 : Chain :=
  ⟨⟨4840484626, 11609505792⟩, 16,
    [⟨⟨1699813531, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨22409650, 53747712⟩, true, 13, 13⟩,
     ⟨⟨849906802, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1274860180, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨4029187627, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4840484626 11609505792 :=
  path (face J) hinv route10r8206 (by decide +kernel)

/-- Row (2,10), `t = 8233 + 19683z`: buyer `4856409874 + 11609505792z`. -/
def route10r8233 : Chain :=
  ⟨⟨4856409874, 11609505792⟩, 16,
    [⟨⟨2304897652, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨1279054450, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨757958194, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4042443700, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4856409874 11609505792 :=
  path (face J) hinv route10r8233 (by decide +kernel)

/-- Row (2,10), `t = 8260 + 19683z`: buyer `4872335122 + 11609505792z`. -/
def route10r8260 : Chain :=
  ⟨⟨4872335122, 11609505792⟩, 16,
    [⟨⟨4111032754, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4055699764, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1283248756, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r8260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4872335122 11609505792 :=
  path (face J) hinv route10r8260 (by decide +kernel)

/-- Row (2,10), `t = 8280 + 19683z`: buyer `4884131602 + 11609505792z`. -/
def route10r8280 : Chain :=
  ⟨⟨4884131602, 11609505792⟩, 16,
    [⟨⟨3049139314, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4065519115, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2032759540, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨762284827, 1811939328⟩, true, 26, 26⟩], 16⟩

theorem row10r8280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4884131602 11609505792 :=
  path (face J) hinv route10r8280 (by decide +kernel)

/-- Row (2,10), `t = 8297 + 19683z`: buyer `4894158610 + 11609505792z`. -/
def route10r8297 : Chain :=
  ⟨⟨4894158610, 11609505792⟩, 16,
    [⟨⟨4350363211, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4073865499, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r8297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4894158610 11609505792 :=
  path (face J) hinv route10r8297 (by decide +kernel)

/-- Row (2,10), `t = 8301 + 19683z`: buyer `4896517906 + 11609505792z`. -/
def route10r8301 : Chain :=
  ⟨⟨4896517906, 11609505792⟩, 16,
    [⟨⟨4131436978, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1450820116, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨4075829362, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4896517906 11609505792 :=
  path (face J) hinv route10r8301 (by decide +kernel)

/-- Row (2,10), `t = 8381 + 19683z`: buyer `4943703826 + 11609505792z`. -/
def route10r8381 : Chain :=
  ⟨⟨4943703826, 11609505792⟩, 16,
    [⟨⟨2057553307, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1098600850, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r8381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4943703826 11609505792 :=
  path (face J) hinv route10r8381 (by decide +kernel)

/-- Row (2,10), `t = 8504 + 19683z`: buyer `5016252178 + 11609505792z`. -/
def route10r8504 : Chain :=
  ⟨⟨5016252178, 11609505792⟩, 16,
    [⟨⟨4458890827, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨371574235, 859963392⟩, false, 17, 17⟩,
     ⟨⟨4175495371, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4697432308, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r8504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5016252178 11609505792 :=
  path (face J) hinv route10r8504 (by decide +kernel)

/-- Row (2,10), `t = 8622 + 19683z`: buyer `5085851410 + 11609505792z`. -/
def route10r8622 : Chain :=
  ⟨⟨5085851410, 11609505792⟩, 16,
    [⟨⟨4291187122, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4762607986, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨24805243, 56623104⟩, false, 21, 21⟩,
     ⟨⟨1058357035, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨223247188, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1058357332, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r8622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5085851410 11609505792 :=
  path (face J) hinv route10r8622 (by decide +kernel)

/-- Row (2,10), `t = 8624 + 19683z`: buyer `5087031058 + 11609505792z`. -/
def route10r8624 : Chain :=
  ⟨⟨5087031058, 11609505792⟩, 16,
    [⟨⟨4292182450, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4234411252, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4234411378, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4521805588, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨223299019, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1130451346, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r8624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5087031058 11609505792 :=
  path (face J) hinv route10r8624 (by decide +kernel)

/-- Row (2,10), `t = 8691 + 19683z`: buyer `5126549266 + 11609505792z`. -/
def route10r8691 : Chain :=
  ⟨⟨5126549266, 11609505792⟩, 16,
    [⟨⟨3037955122, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨150022450, 339738624⟩, true, 22, 22⟩,
     ⟨⟨759488788, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨2133652978, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r8691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5126549266 11609505792 :=
  path (face J) hinv route10r8691 (by decide +kernel)

/-- Row (2,10), `t = 8934 + 19683z`: buyer `5269876498 + 11609505792z`. -/
def route10r8934 : Chain :=
  ⟨⟨5269876498, 11609505792⟩, 16,
    [⟨⟨4386610603, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5269876498 11609505792 :=
  path (face J) hinv route10r8934 (by decide +kernel)

/-- Row (2,10), `t = 8957 + 19683z`: buyer `5283442450 + 11609505792z`. -/
def route10r8957 : Chain :=
  ⟨⟨5283442450, 11609505792⟩, 16,
    [⟨⟨4457904562, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4397902804, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨824606740, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1174098322, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r8957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5283442450 11609505792 :=
  path (face J) hinv route10r8957 (by decide +kernel)

/-- Row (2,10), `t = 8961 + 19683z`: buyer `5285801746 + 11609505792z`. -/
def route10r8961 : Chain :=
  ⟨⟨5285801746, 11609505792⟩, 16,
    [⟨⟨3132326962, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨549983179, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨24471307, 53747712⟩, true, 13, 13⟩,
     ⟨⟨824975227, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4399866676, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r8961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5285801746 11609505792 :=
  path (face J) hinv route10r8961 (by decide +kernel)

/-- Row (2,10), `t = 8993 + 19683z`: buyer `5304676114 + 11609505792z`. -/
def route10r8993 : Chain :=
  ⟨⟨5304676114, 11609505792⟩, 16,
    [⟨⟨2207788786, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1178816914, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r8993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5304676114 11609505792 :=
  path (face J) hinv route10r8993 (by decide +kernel)

/-- Row (2,10), `t = 9025 + 19683z`: buyer `5323550482 + 11609505792z`. -/
def route10r9025 : Chain :=
  ⟨⟨5323550482, 11609505792⟩, 16,
    [⟨⟨2804174740, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨262891378, 573308928⟩, false, 18, 18⟩,
     ⟨⟨2215644148, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4431288475, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r9025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5323550482 11609505792 :=
  path (face J) hinv route10r9025 (by decide +kernel)

/-- Row (2,10), `t = 9084 + 19683z`: buyer `5358350098 + 11609505792z`. -/
def route10r9084 : Chain :=
  ⟨⟨5358350098, 11609505792⟩, 16,
    [⟨⟨4521107890, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1587659284, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2822505499, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1786116754, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨2822505490, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨557531947, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1411252795, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨940835179, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1881670267, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r9084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5358350098 11609505792 :=
  path (face J) hinv route10r9084 (by decide +kernel)

/-- Row (2,10), `t = 9090 + 19683z`: buyer `5361889042 + 11609505792z`. -/
def route10r9090 : Chain :=
  ⟨⟨5361889042, 11609505792⟩, 16,
    [⟨⟨4524093874, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5021101387, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3765826036, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2231600635, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨557900155, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r9090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5361889042 11609505792 :=
  path (face J) hinv route10r9090 (by decide +kernel)

/-- Row (2,10), `t = 9232 + 19683z`: buyer `5445644050 + 11609505792z`. -/
def route10r9232 : Chain :=
  ⟨⟨5445644050, 11609505792⟩, 16,
    [⟨⟨4532918356, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨537841396, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨2151365554, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1434243700, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r9232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5445644050 11609505792 :=
  path (face J) hinv route10r9232 (by decide +kernel)

/-- Row (2,10), `t = 9290 + 19683z`: buyer `5479853842 + 11609505792z`. -/
def route10r9290 : Chain :=
  ⟨⟨5479853842, 11609505792⟩, 16,
    [⟨⟨4623626674, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1155906667, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨4561394356, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨152218162, 322486272⟩, false, 14, 14⟩,
     ⟨⟨2164880530, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1217745298, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5479853842 11609505792 :=
  path (face J) hinv route10r9290 (by decide +kernel)

/-- Row (2,10), `t = 9294 + 19683z`: buyer `5482213138 + 11609505792z`. -/
def route10r9294 : Chain :=
  ⟨⟨5482213138, 11609505792⟩, 16,
    [⟨⟨1082906299, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨240645844, 509607936⟩, true, 21, 21⟩,
     ⟨⟨4563358228, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r9294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5482213138 11609505792 :=
  path (face J) hinv route10r9294 (by decide +kernel)

/-- Row (2,10), `t = 9323 + 19683z`: buyer `5499318034 + 11609505792z`. -/
def route10r9323 : Chain :=
  ⟨⟨5499318034, 11609505792⟩, 16,
    [⟨⟨4888282699, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1546683220, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1716598612, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1144399060, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2896760116, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r9323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5499318034 11609505792 :=
  path (face J) hinv route10r9323 (by decide +kernel)

/-- Row (2,10), `t = 9333 + 19683z`: buyer `5505216274 + 11609505792z`. -/
def route10r9333 : Chain :=
  ⟨⟨5505216274, 11609505792⟩, 16,
    [⟨⟨2577659563, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨45310411, 95551488⟩, false, 17, 17⟩,
     ⟨⟨1288829899, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨572813236, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r9333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5505216274 11609505792 :=
  path (face J) hinv route10r9333 (by decide +kernel)

/-- Row (2,10), `t = 9350 + 19683z`: buyer `5515243282 + 11609505792z`. -/
def route10r9350 : Chain :=
  ⟨⟨5515243282, 11609505792⟩, 16,
    [⟨⟨4902438475, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3443138866, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨143464114, 301989888⟩, true, 25, 25⟩,
     ⟨⟨472843, 995328⟩, true, 12, 12⟩,
     ⟨⟨1147713076, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r9350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5515243282 11609505792 :=
  path (face J) hinv route10r9350 (by decide +kernel)

/-- Row (2,10), `t = 9384 + 19683z`: buyer `5535297298 + 11609505792z`. -/
def route10r9384 : Chain :=
  ⟨⟨5535297298, 11609505792⟩, 16,
    [⟨⟨4670407090, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2303772562, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17084251, 35831808⟩, true, 14, 14⟩,
     ⟨⟨971904052, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r9384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5535297298 11609505792 :=
  path (face J) hinv route10r9384 (by decide +kernel)

/-- Row (2,10), `t = 9411 + 19683z`: buyer `5551222546 + 11609505792z`. -/
def route10r9411 : Chain :=
  ⟨⟨5551222546, 11609505792⟩, 16,
    [⟨⟨2310400603, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r9411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5551222546 11609505792 :=
  path (face J) hinv route10r9411 (by decide +kernel)

/-- Row (2,10), `t = 9480 + 19683z`: buyer `5591920402 + 11609505792z`. -/
def route10r9480 : Chain :=
  ⟨⟨5591920402, 11609505792⟩, 16,
    [⟨⟨2653977844, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨3491008372, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4654677835, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r9480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5591920402 11609505792 :=
  path (face J) hinv route10r9480 (by decide +kernel)

/-- Row (2,10), `t = 9596 + 19683z`: buyer `5660339986 + 11609505792z`. -/
def route10r9596 : Chain :=
  ⟨⟨5660339986, 11609505792⟩, 16,
    [⟨⟨4711629844, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨419284468, 859963392⟩, false, 17, 17⟩,
     ⟨⟨1987718932, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨372697300, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1257853330, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5660339986 11609505792 :=
  path (face J) hinv route10r9596 (by decide +kernel)

/-- Row (2,10), `t = 9614 + 19683z`: buyer `5670956818 + 11609505792z`. -/
def route10r9614 : Chain :=
  ⟨⟨5670956818, 11609505792⟩, 16,
    [⟨⟨4784869810, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨885087604, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨590058388, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1260212626, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5670956818 11609505792 :=
  path (face J) hinv route10r9614 (by decide +kernel)

/-- Row (2,10), `t = 9659 + 19683z`: buyer `5697498898 + 11609505792z`. -/
def route10r9659 : Chain :=
  ⟨⟨5697498898, 11609505792⟩, 16,
    [⟨⟨2704086388, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨2371280338, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1266110866, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5697498898 11609505792 :=
  path (face J) hinv route10r9659 (by decide +kernel)

/-- Row (2,10), `t = 9709 + 19683z`: buyer `5726990098 + 11609505792z`. -/
def route10r9709 : Chain :=
  ⟨⟨5726990098, 11609505792⟩, 16,
    [⟨⟨2383554484, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨446916466, 905969664⟩, false, 25, 25⟩,
     ⟨⟨4022248276, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1340749396, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r9709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5726990098 11609505792 :=
  path (face J) hinv route10r9709 (by decide +kernel)

/-- Row (2,10), `t = 9713 + 19683z`: buyer `5729349394 + 11609505792z`. -/
def route10r9713 : Chain :=
  ⟨⟨5729349394, 11609505792⟩, 16,
    [⟨⟨2384536411, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1273188754, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5729349394 11609505792 :=
  path (face J) hinv route10r9713 (by decide +kernel)

/-- Row (2,10), `t = 9718 + 19683z`: buyer `5732298514 + 11609505792z`. -/
def route10r9718 : Chain :=
  ⟨⟨5732298514, 11609505792⟩, 16,
    [⟨⟨4836626866, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4771527643, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨566152939, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2264611762, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨894661435, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r9718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5732298514 11609505792 :=
  path (face J) hinv route10r9718 (by decide +kernel)

/-- Row (2,10), `t = 9763 + 19683z`: buyer `5758840594 + 11609505792z`. -/
def route10r9763 : Chain :=
  ⟨⟨5758840594, 11609505792⟩, 16,
    [⟨⟨4859021746, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2396810548, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4044617812, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨4550195035, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r9763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5758840594 11609505792 :=
  path (face J) hinv route10r9763 (by decide +kernel)

/-- Row (2,10), `t = 9794 + 19683z`: buyer `5777125138 + 11609505792z`. -/
def route10r9794 : Chain :=
  ⟨⟨5777125138, 11609505792⟩, 16,
    [⟨⟨4874449330, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5409946162, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨160475698, 322486272⟩, true, 14, 14⟩,
     ⟨⟨1202210290, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨15849451, 31850496⟩, false, 17, 17⟩,
     ⟨⟨1283805586, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5777125138 11609505792 :=
  path (face J) hinv route10r9794 (by decide +kernel)

/-- Row (2,10), `t = 9798 + 19683z`: buyer `5779484434 + 11609505792z`. -/
def route10r9798 : Chain :=
  ⟨⟨5779484434, 11609505792⟩, 16,
    [⟨⟨3424879666, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨5644027, 11337408⟩, false, 6, 6⟩,
     ⟨⟨126847378, 254803968⟩, true, 20, 20⟩,
     ⟨⟨507389716, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨2405402452, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r9798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5779484434 11609505792 :=
  path (face J) hinv route10r9798 (by decide +kernel)

/-- Row (2,10), `t = 9819 + 19683z`: buyer `5791870738 + 11609505792z`. -/
def route10r9819 : Chain :=
  ⟨⟨5791870738, 11609505792⟩, 16,
    [⟨⟨4886890930, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1355938642, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4067815924, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨15889906, 31850496⟩, true, 17, 17⟩,
     ⟨⟨1205278795, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r9819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5791870738 11609505792 :=
  path (face J) hinv route10r9819 (by decide +kernel)

/-- Row (2,10), `t = 9875 + 19683z`: buyer `5824900882 + 11609505792z`. -/
def route10r9875 : Chain :=
  ⟨⟨5824900882, 11609505792⟩, 16,
    [⟨⟨4848609259, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1294422418, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5824900882 11609505792 :=
  path (face J) hinv route10r9875 (by decide +kernel)

/-- Row (2,10), `t = 9902 + 19683z`: buyer `5840826130 + 11609505792z`. -/
def route10r9902 : Chain :=
  ⟨⟨5840826130, 11609505792⟩, 16,
    [⟨⟨2772110836, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨4861865323, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨162245170, 322486272⟩, true, 14, 14⟩,
     ⟨⟨1823199499, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1297961362, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r9902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5840826130 11609505792 :=
  path (face J) hinv route10r9902 (by decide +kernel)

/-- Row (2,10), `t = 10026 + 19683z`: buyer `5913964306 + 11609505792z`. -/
def route10r10026 : Chain :=
  ⟨⟨5913964306, 11609505792⟩, 16,
    [⟨⟨4922745067, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r10026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5913964306 11609505792 :=
  path (face J) hinv route10r10026 (by decide +kernel)

/-- Row (2,10), `t = 10074 + 19683z`: buyer `5942275858 + 11609505792z`. -/
def route10r10074 : Chain :=
  ⟨⟨5942275858, 11609505792⟩, 16,
    [⟨⟨5013795250, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3709733554, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4173450283, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2473155730, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨463716658, 905969664⟩, false, 25, 25⟩,
     ⟨⟨782521876, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨3709733563, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r10074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5942275858 11609505792 :=
  path (face J) hinv route10r10074 (by decide +kernel)

/-- Row (2,10), `t = 10082 + 19683z`: buyer `5946994450 + 11609505792z`. -/
def route10r10082 : Chain :=
  ⟨⟨5946994450, 11609505792⟩, 16,
    [⟨⟨5017776562, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4950239131, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨165194290, 322486272⟩, true, 14, 14⟩,
     ⟨⟨1856339668, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2784509659, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2784509650, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1486748683, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨1321554322, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5946994450 11609505792 :=
  path (face J) hinv route10r10082 (by decide +kernel)

/-- Row (2,10), `t = 10162 + 19683z`: buyer `5994180370 + 11609505792z`. -/
def route10r10162 : Chain :=
  ⟨⟨5994180370, 11609505792⟩, 16,
    [⟨⟨3157428340, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1871068690, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨280977211, 544195584⟩, false, 10, 10⟩,
     ⟨⟨3996120331, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨2494758196, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r10162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5994180370 11609505792 :=
  path (face J) hinv route10r10162 (by decide +kernel)

/-- Row (2,10), `t = 10218 + 19683z`: buyer `6027210514 + 11609505792z`. -/
def route10r10218 : Chain :=
  ⟨⟨6027210514, 11609505792⟩, 16,
    [⟨⟨5085458866, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1785840148, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨940689460, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1254252619, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1411034194, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r10218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6027210514 11609505792 :=
  path (face J) hinv route10r10218 (by decide +kernel)

/-- Row (2,10), `t = 10359 + 19683z`: buyer `6110375698 + 11609505792z`. -/
def route10r10359 : Chain :=
  ⟨⟨6110375698, 11609505792⟩, 16,
    [⟨⟨4827951163, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4291512148, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5086236619, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r10359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6110375698 11609505792 :=
  path (face J) hinv route10r10359 (by decide +kernel)

/-- Row (2,10), `t = 10360 + 19683z`: buyer `6110965522 + 11609505792z`. -/
def route10r10360 : Chain :=
  ⟨⟨6110965522, 11609505792⟩, 16,
    [⟨⟨2543363794, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨134122699, 254803968⟩, true, 20, 20⟩,
     ⟨⟨1430642098, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2861284267, 5435817984⟩, false, 26, 26⟩], 16⟩

theorem row10r10360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6110965522 11609505792 :=
  path (face J) hinv route10r10360 (by decide +kernel)

/-- Row (2,10), `t = 10361 + 19683z`: buyer `6111555346 + 11609505792z`. -/
def route10r10361 : Chain :=
  ⟨⟨6111555346, 11609505792⟩, 16,
    [⟨⟨5156624818, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2146170322, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨5087218546, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4292341012, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨37725643, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1358123410, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6111555346 11609505792 :=
  path (face J) hinv route10r10361 (by decide +kernel)

/-- Row (2,10), `t = 10377 + 19683z`: buyer `6120992530 + 11609505792z`. -/
def route10r10377 : Chain :=
  ⟨⟨6120992530, 11609505792⟩, 16,
    [⟨⟨5164587442, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1273768498, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3821305492, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5731958251, 10871635968⟩, true, 27, 27⟩], 16⟩

theorem row10r10377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6120992530 11609505792 :=
  path (face J) hinv route10r10377 (by decide +kernel)

/-- Row (2,10), `t = 10481 + 19683z`: buyer `6182334226 + 11609505792z`. -/
def route10r10481 : Chain :=
  ⟨⟨6182334226, 11609505792⟩, 16,
    [⟨⟨5146134427, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r10481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6182334226 11609505792 :=
  path (face J) hinv route10r10481 (by decide +kernel)

/-- Row (2,10), `t = 10487 + 19683z`: buyer `6185873170 + 11609505792z`. -/
def route10r10487 : Chain :=
  ⟨⟨6185873170, 11609505792⟩, 16,
    [⟨⟨5219330482, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2896357618, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨171829810, 322486272⟩, true, 14, 14⟩,
     ⟨⟨1287270091, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1448178859, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5149080667, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1287269812, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1374638482, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6185873170 11609505792 :=
  path (face J) hinv route10r10487 (by decide +kernel)

/-- Row (2,10), `t = 10632 + 19683z`: buyer `6271397650 + 11609505792z`. -/
def route10r10632 : Chain :=
  ⟨⟨6271397650, 11609505792⟩, 16,
    [⟨⟨5291491762, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨652533778, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨978800500, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨3915201970, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨5220270235, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r10632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6271397650 11609505792 :=
  path (face J) hinv route10r10632 (by decide +kernel)

/-- Row (2,10), `t = 10676 + 19683z`: buyer `6297349906 + 11609505792z`. -/
def route10r10676 : Chain :=
  ⟨⟨6297349906, 11609505792⟩, 16,
    [⟨⟨5313388978, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5897106802, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1310468212, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1474276564, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨5241872242, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1399411090, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6297349906 11609505792 :=
  path (face J) hinv route10r10676 (by decide +kernel)

/-- Row (2,10), `t = 10691 + 19683z`: buyer `6306197266 + 11609505792z`. -/
def route10r10691 : Chain :=
  ⟨⟨6306197266, 11609505792⟩, 16,
    [⟨⟨5605508683, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1401377140, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨2624618548, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨19463572, 35831808⟩, false, 14, 14⟩,
     ⟨⟨5905391860, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r10691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6306197266 11609505792 :=
  path (face J) hinv route10r10691 (by decide +kernel)

/-- Row (2,10), `t = 10694 + 19683z`: buyer `6307966738 + 11609505792z`. -/
def route10r10694 : Chain :=
  ⟨⟨6307966738, 11609505792⟩, 16,
    [⟨⟨5250710107, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1401770386, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6307966738 11609505792 :=
  path (face J) hinv route10r10694 (by decide +kernel)

/-- Row (2,10), `t = 10739 + 19683z`: buyer `6334508818 + 11609505792z`. -/
def route10r10739 : Chain :=
  ⟨⟨6334508818, 11609505792⟩, 16,
    [⟨⟨2636401780, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1977301387, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨988650667, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1407668626, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6334508818 11609505792 :=
  path (face J) hinv route10r10739 (by decide +kernel)

/-- Row (2,10), `t = 10760 + 19683z`: buyer `6346895122 + 11609505792z`. -/
def route10r10760 : Chain :=
  ⟨⟨6346895122, 11609505792⟩, 16,
    [⟨⟨5355192754, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1485875764, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5283113842, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2228813650, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r10760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6346895122 11609505792 :=
  path (face J) hinv route10r10760 (by decide +kernel)

/-- Row (2,10), `t = 10766 + 19683z`: buyer `6350434066 + 11609505792z`. -/
def route10r10766 : Chain :=
  ⟨⟨6350434066, 11609505792⟩, 16,
    [⟨⟨3013975540, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨2643029812, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨104533876, 191102976⟩, false, 18, 18⟩,
     ⟨⟨660757339, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1411207570, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r10766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6350434066 11609505792 :=
  path (face J) hinv route10r10766 (by decide +kernel)

/-- Row (2,10), `t = 10932 + 19683z`: buyer `6448344850 + 11609505792z`. -/
def route10r10932 : Chain :=
  ⟨⟨6448344850, 11609505792⟩, 16,
    [⟨⟨5440790962, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5367559915, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨318436786, 573308928⟩, true, 18, 18⟩,
     ⟨⟨955310356, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨5367559924, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r10932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6448344850 11609505792 :=
  path (face J) hinv route10r10932 (by decide +kernel)

/-- Row (2,10), `t = 10987 + 19683z`: buyer `6480785170 + 11609505792z`. -/
def route10r10987 : Chain :=
  ⟨⟨6480785170, 11609505792⟩, 16,
    [⟨⟨5468162482, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6068883403, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨63217531, 113246208⟩, false, 22, 22⟩,
     ⟨⟨2697281515, 4831838208⟩, true, 29, 29⟩], 16⟩

theorem row10r10987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6480785170 11609505792 :=
  path (face J) hinv route10r10987 (by decide +kernel)

/-- Row (2,10), `t = 11088 + 19683z`: buyer `6540357394 + 11609505792z`. -/
def route10r11088 : Chain :=
  ⟨⟨6540357394, 11609505792⟩, 16,
    [⟨⟨5167689787, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1020778228, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨340259410, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r11088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6540357394 11609505792 :=
  path (face J) hinv route10r11088 (by decide +kernel)

/-- Row (2,10), `t = 11207 + 19683z`: buyer `6610546450 + 11609505792z`. -/
def route10r11207 : Chain :=
  ⟨⟨6610546450, 11609505792⟩, 16,
    [⟨⟨5502575467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2063465803, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1469010322, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6610546450 11609505792 :=
  path (face J) hinv route10r11207 (by decide +kernel)

/-- Row (2,10), `t = 11234 + 19683z`: buyer `6626471698 + 11609505792z`. -/
def route10r11234 : Chain :=
  ⟨⟨6626471698, 11609505792⟩, 16,
    [⟨⟨5515831540, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨184068658, 322486272⟩, false, 14, 14⟩,
     ⟨⟨2617865362, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1472549266, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6626471698 11609505792 :=
  path (face J) hinv route10r11234 (by decide +kernel)

/-- Row (2,10), `t = 11267 + 19683z`: buyer `6645935890 + 11609505792z`. -/
def route10r11267 : Chain :=
  ⟨⟨6645935890, 11609505792⟩, 16,
    [⟨⟨5907498571, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4667653387, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨328194379, 573308928⟩, true, 18, 18⟩,
     ⟨⟨5532033556, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3500739892, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r11267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6645935890 11609505792 :=
  path (face J) hinv route10r11267 (by decide +kernel)

/-- Row (2,10), `t = 11323 + 19683z`: buyer `6678966034 + 11609505792z`. -/
def route10r11323 : Chain :=
  ⟨⟨6678966034, 11609505792⟩, 16,
    [⟨⟨5635377586, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5559527476, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1759069396, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨390904210, 679477248⟩, true, 23, 23⟩,
     ⟨⟨1759069243, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r11323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6678966034 11609505792 :=
  path (face J) hinv route10r11323 (by decide +kernel)

/-- Row (2,10), `t = 11364 + 19683z`: buyer `6703148818 + 11609505792z`. -/
def route10r11364 : Chain :=
  ⟨⟨6703148818, 11609505792⟩, 16,
    [⟨⟨3972236338, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨784639243, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨993059092, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨5579657074, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6703148818 11609505792 :=
  path (face J) hinv route10r11364 (by decide +kernel)

/-- Row (2,10), `t = 11504 + 19683z`: buyer `6785724178 + 11609505792z`. -/
def route10r11504 : Chain :=
  ⟨⟨6785724178, 11609505792⟩, 16,
    [⟨⟨1412098066, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨446796658, 764411904⟩, true, 20, 20⟩,
     ⟨⟨33096043, 56623104⟩, false, 21, 21⟩,
     ⟨⟨1507938706, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6785724178 11609505792 :=
  path (face J) hinv route10r11504 (by decide +kernel)

/-- Row (2,10), `t = 11595 + 19683z`: buyer `6839398162 + 11609505792z`. -/
def route10r11595 : Chain :=
  ⟨⟨6839398162, 11609505792⟩, 16,
    [⟨⟨5770742194, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2026488340, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1801323019, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4269802708, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨533725300, 905969664⟩, false, 25, 25⟩,
     ⟨⟨200146987, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2846535067, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r11595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6839398162 11609505792 :=
  path (face J) hinv route10r11595 (by decide +kernel)

/-- Row (2,10), `t = 11618 + 19683z`: buyer `6852964114 + 11609505792z`. -/
def route10r11618 : Chain :=
  ⟨⟨6852964114, 11609505792⟩, 16,
    [⟨⟨6091523659, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨601631947, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1015253938, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨356522644, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2852181172, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r11618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6852964114 11609505792 :=
  path (face J) hinv route10r11618 (by decide +kernel)

/-- Row (2,10), `t = 11630 + 19683z`: buyer `6860042002 + 11609505792z`. -/
def route10r11630 : Chain :=
  ⟨⟨6860042002, 11609505792⟩, 16,
    [⟨⟨5788160434, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1606008916, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1427563531, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨677534932, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨150563314, 254803968⟩, true, 20, 20⟩,
     ⟨⟨1524453778, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6860042002 11609505792 :=
  path (face J) hinv route10r11630 (by decide +kernel)

/-- Row (2,10), `t = 11660 + 19683z`: buyer `6877736722 + 11609505792z`. -/
def route10r11660 : Chain :=
  ⟨⟨6877736722, 11609505792⟩, 16,
    [⟨⟨5803090354, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4830454315, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨805075723, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨679282642, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨5724982900, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6877736722 11609505792 :=
  path (face J) hinv route10r11660 (by decide +kernel)

/-- Row (2,10), `t = 11666 + 19683z`: buyer `6881275666 + 11609505792z`. -/
def route10r11666 : Chain :=
  ⟨⟨6881275666, 11609505792⟩, 16,
    [⟨⟨5727928690, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1529172370, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6881275666 11609505792 :=
  path (face J) hinv route10r11666 (by decide +kernel)

/-- Row (2,10), `t = 11712 + 19683z`: buyer `6908407570 + 11609505792z`. -/
def route10r11712 : Chain :=
  ⟨⟨6908407570, 11609505792⟩, 16,
    [⟨⟨5828968882, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1437628276, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨22462939, 37748736⟩, false, 22, 22⟩,
     ⟨⟨6469327252, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r11712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6908407570 11609505792 :=
  path (face J) hinv route10r11712 (by decide +kernel)

/-- Row (2,10), `t = 11724 + 19683z`: buyer `6915485458 + 11609505792z`. -/
def route10r11724 : Chain :=
  ⟨⟨6915485458, 11609505792⟩, 16,
    [⟨⟨6475955284, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨269831467, 452984832⟩, true, 24, 24⟩,
     ⟨⟨5756404699, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6915485458 11609505792 :=
  path (face J) hinv route10r11724 (by decide +kernel)

/-- Row (2,10), `t = 11754 + 19683z`: buyer `6933180178 + 11609505792z`. -/
def route10r11754 : Chain :=
  ⟨⟨6933180178, 11609505792⟩, 16,
    [⟨⟨1826022763, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨721391707, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨684758539, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨2885566834, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r11754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6933180178 11609505792 :=
  path (face J) hinv route10r11754 (by decide +kernel)

/-- Row (2,10), `t = 11815 + 19683z`: buyer `6969159442 + 11609505792z`. -/
def route10r11815 : Chain :=
  ⟨⟨6969159442, 11609505792⟩, 16,
    [⟨⟨3670997563, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5801082571, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6969159442 11609505792 :=
  path (face J) hinv route10r11815 (by decide +kernel)

/-- Row (2,10), `t = 11833 + 19683z`: buyer `6979776274 + 11609505792z`. -/
def route10r11833 : Chain :=
  ⟨⟨6979776274, 11609505792⟩, 16,
    [⟨⟨5889186226, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1452479986, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨172340155, 286654464⟩, false, 17, 17⟩,
     ⟨⟨6536159947, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r11833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6979776274 11609505792 :=
  path (face J) hinv route10r11833 (by decide +kernel)

/-- Row (2,10), `t = 11900 + 19683z`: buyer `7019294482 + 11609505792z`. -/
def route10r11900 : Chain :=
  ⟨⟨7019294482, 11609505792⟩, 16,
    [⟨⟨5922529714, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1249283611, 2066242608⟩, false, 4, 4⟩,
     ⟨⟨5842814644, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨308117179, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1559843218, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r11900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7019294482 11609505792 :=
  path (face J) hinv route10r11900 (by decide +kernel)

/-- Row (2,10), `t = 11997 + 19683z`: buyer `7076507410 + 11609505792z`. -/
def route10r11997 : Chain :=
  ⟨⟨7076507410, 11609505792⟩, 16,
    [⟨⟨1863771499, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨368152363, 603979776⟩, true, 26, 26⟩,
     ⟨⟨5890438315, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7076507410 11609505792 :=
  path (face J) hinv route10r11997 (by decide +kernel)

/-- Row (2,10), `t = 12024 + 19683z`: buyer `7092432658 + 11609505792z`. -/
def route10r12024 : Chain :=
  ⟨⟨7092432658, 11609505792⟩, 16,
    [⟨⟨5984240050, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5903694379, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14593483, 23887872⟩, true, 15, 15⟩,
     ⟨⟨5903694388, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7092432658 11609505792 :=
  path (face J) hinv route10r12024 (by decide +kernel)

/-- Row (2,10), `t = 12026 + 19683z`: buyer `7093612306 + 11609505792z`. -/
def route10r12026 : Chain :=
  ⟨⟨7093612306, 11609505792⟩, 16,
    [⟨⟨5904676315, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨38922427, 63700992⟩, true, 18, 18⟩,
     ⟨⟨2952338347, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1476169138, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨23065138, 37748736⟩, false, 22, 22⟩,
     ⟨⟨1576358290, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7093612306 11609505792 :=
  path (face J) hinv route10r12026 (by decide +kernel)

/-- Row (2,10), `t = 12141 + 19683z`: buyer `7161442066 + 11609505792z`. -/
def route10r12141 : Chain :=
  ⟨⟨7161442066, 11609505792⟩, 16,
    [⟨⟨2514854827, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2980568683, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r12141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7161442066 11609505792 :=
  path (face J) hinv route10r12141 (by decide +kernel)

/-- Row (2,10), `t = 12233 + 19683z`: buyer `7215705874 + 11609505792z`. -/
def route10r12233 : Chain :=
  ⟨⟨7215705874, 11609505792⟩, 16,
    [⟨⟨6088251826, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6006306196, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨187697044, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1603490194, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7215705874 11609505792 :=
  path (face J) hinv route10r12233 (by decide +kernel)

/-- Row (2,10), `t = 12305 + 19683z`: buyer `7258173202 + 11609505792z`. -/
def route10r12305 : Chain :=
  ⟨⟨7258173202, 11609505792⟩, 16,
    [⟨⟨1510413931, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1612927378, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7258173202 11609505792 :=
  path (face J) hinv route10r12305 (by decide +kernel)

/-- Row (2,10), `t = 12332 + 19683z`: buyer `7274098450 + 11609505792z`. -/
def route10r12332 : Chain :=
  ⟨⟨7274098450, 11609505792⟩, 16,
    [⟨⟨3452355316, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨6054911794, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1513727947, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨718429483, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2873717938, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1616466322, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7274098450 11609505792 :=
  path (face J) hinv route10r12332 (by decide +kernel)

/-- Row (2,10), `t = 12440 + 19683z`: buyer `7337799442 + 11609505792z`. -/
def route10r12440 : Chain :=
  ⟨⟨7337799442, 11609505792⟩, 16,
    [⟨⟨6191268274, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1526984020, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨15098356, 23887872⟩, false, 15, 15⟩,
     ⟨⟨429464242, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1630622098, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7337799442 11609505792 :=
  path (face J) hinv route10r12440 (by decide +kernel)

/-- Row (2,10), `t = 12534 + 19683z`: buyer `7393242898 + 11609505792z`. -/
def route10r12534 : Chain :=
  ⟨⟨7393242898, 11609505792⟩, 16,
    [⟨⟨1460393659, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨144236395, 226492416⟩, true, 23, 23⟩,
     ⟨⟨6154086898, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1538521714, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r12534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7393242898 11609505792 :=
  path (face J) hinv route10r12534 (by decide +kernel)

/-- Row (2,10), `t = 12543 + 19683z`: buyer `7398551314 + 11609505792z`. -/
def route10r12543 : Chain :=
  ⟨⟨7398551314, 11609505792⟩, 16,
    [⟨⟨5845768939, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨4618879156, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6158505547, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7398551314 11609505792 :=
  path (face J) hinv route10r12543 (by decide +kernel)

/-- Row (2,10), `t = 12566 + 19683z`: buyer `7412117266 + 11609505792z`. -/
def route10r12566 : Chain :=
  ⟨⟨7412117266, 11609505792⟩, 16,
    [⟨⟨6253973938, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6169797748, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54226738, 84934656⟩, true, 20, 20⟩,
     ⟨⟨144604594, 226492416⟩, true, 23, 23⟩,
     ⟨⟨192806155, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1647137170, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7412117266 11609505792 :=
  path (face J) hinv route10r12566 (by decide +kernel)

/-- Row (2,10), `t = 12634 + 19683z`: buyer `7452225298 + 11609505792z`. -/
def route10r12634 : Chain :=
  ⟨⟨7452225298, 11609505792⟩, 16,
    [⟨⟨6287815090, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6203183410, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2944089010, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1962726004, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r12634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7452225298 11609505792 :=
  path (face J) hinv route10r12634 (by decide +kernel)

/-- Row (2,10), `t = 12674 + 19683z`: buyer `7475818258 + 11609505792z`. -/
def route10r12674 : Chain :=
  ⟨⟨7475818258, 11609505792⟩, 16,
    [⟨⟨6307721650, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3500337394, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨207661618, 322486272⟩, true, 14, 14⟩,
     ⟨⟨3111411124, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3111410836, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1661292946, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7475818258 11609505792 :=
  path (face J) hinv route10r12674 (by decide +kernel)

/-- Row (2,10), `t = 12725 + 19683z`: buyer `7505899282 + 11609505792z`. -/
def route10r12725 : Chain :=
  ⟨⟨7505899282, 11609505792⟩, 16,
    [⟨⟨6671910475, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6247861291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3953724724, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r12725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7505899282 11609505792 :=
  path (face J) hinv route10r12725 (by decide +kernel)

/-- Row (2,10), `t = 12752 + 19683z`: buyer `7521824530 + 11609505792z`. -/
def route10r12752 : Chain :=
  ⟨⟨7521824530, 11609505792⟩, 16,
    [⟨⟨1173959506, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨6261117364, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7521824530 11609505792 :=
  path (face J) hinv route10r12752 (by decide +kernel)

/-- Row (2,10), `t = 12820 + 19683z`: buyer `7561932562 + 11609505792z`. -/
def route10r12820 : Chain :=
  ⟨⟨7561932562, 11609505792⟩, 16,
    [⟨⟨3588964084, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨5310986923, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1573625755, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨49175803, 75497472⟩, true, 23, 23⟩,
     ⟨⟨6294503026, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r12820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7561932562 11609505792 :=
  path (face J) hinv route10r12820 (by decide +kernel)

/-- Row (2,10), `t = 12863 + 19683z`: buyer `7587294994 + 11609505792z`. -/
def route10r12863 : Chain :=
  ⟨⟨7587294994, 11609505792⟩, 16,
    [⟨⟨6401780146, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7105066354, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1184177755, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨6744262420, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨789451723, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1686065554, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7587294994 11609505792 :=
  path (face J) hinv route10r12863 (by decide +kernel)

/-- Row (2,10), `t = 12908 + 19683z`: buyer `7613837074 + 11609505792z`. -/
def route10r12908 : Chain :=
  ⟨⟨7613837074, 11609505792⟩, 16,
    [⟨⟨6424175026, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨792213499, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1691963794, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r12908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7613837074 11609505792 :=
  path (face J) hinv route10r12908 (by decide +kernel)

/-- Row (2,10), `t = 13016 + 19683z`: buyer `7677538066 + 11609505792z`. -/
def route10r13016 : Chain :=
  ⟨⟨7677538066, 11609505792⟩, 16,
    [⟨⟨6477922738, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3195366139, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3033101458, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1706119570, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7677538066 11609505792 :=
  path (face J) hinv route10r13016 (by decide +kernel)

/-- Row (2,10), `t = 13020 + 19683z`: buyer `7679897362 + 11609505792z`. -/
def route10r13020 : Chain :=
  ⟨⟨7679897362, 11609505792⟩, 16,
    [⟨⟨1517016763, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨3196348075, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r13020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7679897362 11609505792 :=
  path (face J) hinv route10r13020 (by decide +kernel)

/-- Row (2,10), `t = 13059 + 19683z`: buyer `7702900498 + 11609505792z`. -/
def route10r13059 : Chain :=
  ⟨⟨7702900498, 11609505792⟩, 16,
    [⟨⟨6499322290, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨801480475, 1207959552⟩, true, 27, 27⟩], 16⟩

theorem row10r13059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7702900498 11609505792 :=
  path (face J) hinv route10r13059 (by decide +kernel)

/-- Row (2,10), `t = 13089 + 19683z`: buyer `7720595218 + 11609505792z`. -/
def route10r13089 : Chain :=
  ⟨⟨7720595218, 11609505792⟩, 16,
    [⟨⟨6426572779, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7720595218 11609505792 :=
  path (face J) hinv route10r13089 (by decide +kernel)

/-- Row (2,10), `t = 13147 + 19683z`: buyer `7754805010 + 11609505792z`. -/
def route10r13147 : Chain :=
  ⟨⟨7754805010, 11609505792⟩, 16,
    [⟨⟨3680503156, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨6455048779, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨907741234, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨7261929883, 10871635968⟩, true, 27, 27⟩], 16⟩

theorem row10r13147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7754805010 11609505792 :=
  path (face J) hinv route10r13147 (by decide +kernel)

/-- Row (2,10), `t = 13168 + 19683z`: buyer `7767191314 + 11609505792z`. -/
def route10r13168 : Chain :=
  ⟨⟨7767191314, 11609505792⟩, 16,
    [⟨⟨6553567666, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1616339764, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨681893362, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨2727573355, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r13168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7767191314 11609505792 :=
  path (face J) hinv route10r13168 (by decide +kernel)

/-- Row (2,10), `t = 13205 + 19683z`: buyer `7789014802 + 11609505792z`. -/
def route10r13205 : Chain :=
  ⟨⟨7789014802, 11609505792⟩, 16,
    [⟨⟨6483524788, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨341904628, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1730892178, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7789014802 11609505792 :=
  path (face J) hinv route10r13205 (by decide +kernel)

/-- Row (2,10), `t = 13210 + 19683z`: buyer `7791963922 + 11609505792z`. -/
def route10r13210 : Chain :=
  ⟨⟨7791963922, 11609505792⟩, 16,
    [⟨⟨6574469554, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7296727060, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3242989810, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r13210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7791963922 11609505792 :=
  path (face J) hinv route10r13210 (by decide +kernel)

/-- Row (2,10), `t = 13322 + 19683z`: buyer `7858024210 + 11609505792z`. -/
def route10r13322 : Chain :=
  ⟨⟨7858024210, 11609505792⟩, 16,
    [⟨⟨3270483883, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1746227602, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7858024210 11609505792 :=
  path (face J) hinv route10r13322 (by decide +kernel)

/-- Row (2,10), `t = 13331 + 19683z`: buyer `7863332626 + 11609505792z`. -/
def route10r13331 : Chain :=
  ⟨⟨7863332626, 11609505792⟩, 16,
    [⟨⟨7363559764, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨102271636, 150994944⟩, true, 24, 24⟩,
     ⟨⟨153407476, 226492416⟩, false, 23, 23⟩,
     ⟨⟨7679035, 11337408⟩, true, 6, 6⟩,
     ⟨⟨1747407250, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7863332626 11609505792 :=
  path (face J) hinv route10r13331 (by decide +kernel)

/-- Row (2,10), `t = 13453 + 19683z`: buyer `7935291154 + 11609505792z`. -/
def route10r13453 : Chain :=
  ⟨⟨7935291154, 11609505792⟩, 16,
    [⟨⟨6695401906, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3715472395, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨174162763, 254803968⟩, false, 20, 20⟩,
     ⟨⟨6605284267, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7935291154 11609505792 :=
  path (face J) hinv route10r13453 (by decide +kernel)

/-- Row (2,10), `t = 13458 + 19683z`: buyer `7938240274 + 11609505792z`. -/
def route10r13458 : Chain :=
  ⟨⟨7938240274, 11609505792⟩, 16,
    [⟨⟨6697890226, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2352071188, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨825967378, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨696909970, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨2787639931, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r13458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7938240274 11609505792 :=
  path (face J) hinv route10r13458 (by decide +kernel)

/-- Row (2,10), `t = 13601 + 19683z`: buyer `8022585106 + 11609505792z`. -/
def route10r13601 : Chain :=
  ⟨⟨8022585106, 11609505792⟩, 16,
    [⟨⟨6769056178, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3338973586, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2817259156, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨49522123, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1782796690, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8022585106 11609505792 :=
  path (face J) hinv route10r13601 (by decide +kernel)

/-- Row (2,10), `t = 13606 + 19683z`: buyer `8025534226 + 11609505792z`. -/
def route10r13606 : Chain :=
  ⟨⟨8025534226, 11609505792⟩, 16,
    [⟨⟨6680402011, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3170581426, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2113720948, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r13606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8025534226 11609505792 :=
  path (face J) hinv route10r13606 (by decide +kernel)

/-- Row (2,10), `t = 13651 + 19683z`: buyer `8052076306 + 11609505792z`. -/
def route10r13651 : Chain :=
  ⟨⟨8052076306, 11609505792⟩, 16,
    [⟨⟨6793939378, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1413807634, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1256717899, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨3351247732, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6362134363, 9172942848⟩, true, 22, 22⟩], 16⟩

theorem row10r13651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8052076306 11609505792 :=
  path (face J) hinv route10r13651 (by decide +kernel)

/-- Row (2,10), `t = 13695 + 19683z`: buyer `8078028562 + 11609505792z`. -/
def route10r13695 : Chain :=
  ⟨⟨8078028562, 11609505792⟩, 16,
    [⟨⟨6815836594, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨840512242, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2836728820, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨6724097947, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r13695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8078028562 11609505792 :=
  path (face J) hinv route10r13695 (by decide +kernel)

/-- Row (2,10), `t = 13697 + 19683z`: buyer `8079208210 + 11609505792z`. -/
def route10r13697 : Chain :=
  ⟨⟨8079208210, 11609505792⟩, 16,
    [⟨⟨7181518411, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨210158740, 301989888⟩, true, 25, 25⟩,
     ⟨⟨6725079892, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4255714612, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r13697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8079208210 11609505792 :=
  path (face J) hinv route10r13697 (by decide +kernel)

/-- Row (2,10), `t = 13718 + 19683z`: buyer `8091594514 + 11609505792z`. -/
def route10r13718 : Chain :=
  ⟨⟨8091594514, 11609505792⟩, 16,
    [⟨⟨1683847540, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨44398324, 63700992⟩, false, 18, 18⟩,
     ⟨⟨4262239090, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1798132114, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r13718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8091594514 11609505792 :=
  path (face J) hinv route10r13718 (by decide +kernel)

/-- Row (2,10), `t = 13813 + 19683z`: buyer `8147627794 + 11609505792z`. -/
def route10r13813 : Chain :=
  ⟨⟨8147627794, 11609505792⟩, 16,
    [⟨⟨6874560946, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6782031883, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2291520340, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨2145877300, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨6782031892, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8147627794 11609505792 :=
  path (face J) hinv route10r13813 (by decide +kernel)

/-- Row (2,10), `t = 13869 + 19683z`: buyer `8180657938 + 11609505792z`. -/
def route10r13869 : Chain :=
  ⟨⟨8180657938, 11609505792⟩, 16,
    [⟨⟨6902430130, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨957589588, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨8416315, 11943936⟩, false, 14, 14⟩,
     ⟨⟨1702381492, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r13869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8180657938 11609505792 :=
  path (face J) hinv route10r13869 (by decide +kernel)

/-- Row (2,10), `t = 13908 + 19683z`: buyer `8203661074 + 11609505792z`. -/
def route10r13908 : Chain :=
  ⟨⟨8203661074, 11609505792⟩, 16,
    [⟨⟨6828673627, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8203661074 11609505792 :=
  path (face J) hinv route10r13908 (by decide +kernel)

/-- Row (2,10), `t = 14141 + 19683z`: buyer `8341090066 + 11609505792z`. -/
def route10r14141 : Chain :=
  ⟨⟨8341090066, 11609505792⟩, 16,
    [⟨⟨5207301460, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨54242731, 75497472⟩, true, 23, 23⟩,
     ⟨⟨411905620, 573308928⟩, false, 18, 18⟩,
     ⟨⟨162728146, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1853575570, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8341090066 11609505792 :=
  path (face J) hinv route10r14141 (by decide +kernel)

/-- Row (2,10), `t = 14168 + 19683z`: buyer `8357015314 + 11609505792z`. -/
def route10r14168 : Chain :=
  ⟨⟨8357015314, 11609505792⟩, 16,
    [⟨⟨7051231666, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7825865266, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1739081170, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1857114514, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8357015314 11609505792 :=
  path (face J) hinv route10r14168 (by decide +kernel)

/-- Row (2,10), `t = 14183 + 19683z`: buyer `8365862674 + 11609505792z`. -/
def route10r14183 : Chain :=
  ⟨⟨8365862674, 11609505792⟩, 16,
    [⟨⟨7436322379, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1468903186, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1305691723, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨108807643, 150994944⟩, false, 24, 24⟩,
     ⟨⟨4406709556, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r14183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8365862674 11609505792 :=
  path (face J) hinv route10r14183 (by decide +kernel)

/-- Row (2,10), `t = 14551 + 19683z`: buyer `8582917906 + 11609505792z`. -/
def route10r14551 : Chain :=
  ⟨⟨8582917906, 11609505792⟩, 16,
    [⟨⟨4073533300, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨2260521586, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨565130386, 764411904⟩, false, 20, 20⟩,
     ⟨⟨446522779, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1786091131, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r14551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8582917906 11609505792 :=
  path (face J) hinv route10r14551 (by decide +kernel)

/-- Row (2,10), `t = 14658 + 19683z`: buyer `8646029074 + 11609505792z`. -/
def route10r14658 : Chain :=
  ⟨⟨8646029074, 11609505792⟩, 16,
    [⟨⟨3598448923, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r14658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8646029074 11609505792 :=
  path (face J) hinv route10r14658 (by decide +kernel)

/-- Row (2,10), `t = 14696 + 19683z`: buyer `8668442386 + 11609505792z`. -/
def route10r14696 : Chain :=
  ⟨⟨8668442386, 11609505792⟩, 16,
    [⟨⟨7705282123, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨7215554539, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r14696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8668442386 11609505792 :=
  path (face J) hinv route10r14696 (by decide +kernel)

/-- Row (2,10), `t = 14718 + 19683z`: buyer `8681418514 + 11609505792z`. -/
def route10r14718 : Chain :=
  ⟨⟨8681418514, 11609505792⟩, 16,
    [⟨⟨5419766836, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1806588946, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r14718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8681418514 11609505792 :=
  path (face J) hinv route10r14718 (by decide +kernel)

/-- Row (2,10), `t = 14725 + 19683z`: buyer `8685547282 + 11609505792z`. -/
def route10r14725 : Chain :=
  ⟨⟨8685547282, 11609505792⟩, 16,
    [⟨⟨6100137460, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨571887883, 764411904⟩, false, 20, 20⟩,
     ⟨⟨7229792404, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3614896180, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2287551547, 3057647616⟩, false, 22, 22⟩], 16⟩

theorem row10r14725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8685547282 11609505792 :=
  path (face J) hinv route10r14725 (by decide +kernel)

/-- Row (2,10), `t = 14748 + 19683z`: buyer `8699113234 + 11609505792z`. -/
def route10r14748 : Chain :=
  ⟨⟨8699113234, 11609505792⟩, 16,
    [⟨⟨7339876786, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨8146220338, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3054832660, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1810271188, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r14748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8699113234 11609505792 :=
  path (face J) hinv route10r14748 (by decide +kernel)

/-- Row (2,10), `t = 14816 + 19683z`: buyer `8739221266 + 11609505792z`. -/
def route10r14816 : Chain :=
  ⟨⟨8739221266, 11609505792⟩, 16,
    [⟨⟨7274470411, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨340990795, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1942049170, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8739221266 11609505792 :=
  path (face J) hinv route10r14816 (by decide +kernel)

/-- Row (2,10), `t = 14843 + 19683z`: buyer `8755146514 + 11609505792z`. -/
def route10r14843 : Chain :=
  ⟨⟨8755146514, 11609505792⟩, 16,
    [⟨⟨7287726484, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨576470548, 764411904⟩, false, 20, 20⟩,
     ⟨⟨576470539, 764411904⟩, true, 20, 20⟩,
     ⟨⟨1945588114, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8755146514 11609505792 :=
  path (face J) hinv route10r14843 (by decide +kernel)

/-- Row (2,10), `t = 14861 + 19683z`: buyer `8765763346 + 11609505792z`. -/
def route10r14861 : Chain :=
  ⟨⟨8765763346, 11609505792⟩, 16,
    [⟨⟨7396112818, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4104317170, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨243493426, 322486272⟩, true, 14, 14⟩,
     ⟨⟨228017620, 301989888⟩, true, 25, 25⟩,
     ⟨⟨342026452, 452984832⟩, false, 24, 24⟩,
     ⟨⟨216438571, 286654464⟩, false, 17, 17⟩,
     ⟨⟨2597262859, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨577169524, 764411904⟩, true, 20, 20⟩,
     ⟨⟨1947947410, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8765763346 11609505792 :=
  path (face J) hinv route10r14861 (by decide +kernel)

/-- Row (2,10), `t = 14879 + 19683z`: buyer `8776380178 + 11609505792z`. -/
def route10r14879 : Chain :=
  ⟨⟨8776380178, 11609505792⟩, 16,
    [⟨⟨3652700626, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨243788338, 322486272⟩, false, 14, 14⟩,
     ⟨⟨3467211922, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1950306706, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r14879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8776380178 11609505792 :=
  path (face J) hinv route10r14879 (by decide +kernel)

/-- Row (2,10), `t = 14905 + 19683z`: buyer `8791715602 + 11609505792z`. -/
def route10r14905 : Chain :=
  ⟨⟨8791715602, 11609505792⟩, 16,
    [⟨⟨7418010034, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7318166347, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨434158795, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1543675762, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7318166356, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r14905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8791715602 11609505792 :=
  path (face J) hinv route10r14905 (by decide +kernel)

/-- Row (2,10), `t = 15022 + 19683z`: buyer `8860725010 + 11609505792z`. -/
def route10r15022 : Chain :=
  ⟨⟨8860725010, 11609505792⟩, 16,
    [⟨⟨4667377780, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1037195083, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨2563867, 3359232⟩, false, 9, 9⟩,
     ⟨⟨3687804667, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r15022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8860725010 11609505792 :=
  path (face J) hinv route10r15022 (by decide +kernel)

/-- Row (2,10), `t = 15065 + 19683z`: buyer `8886087442 + 11609505792z`. -/
def route10r15065 : Chain :=
  ⟨⟨8886087442, 11609505792⟩, 16,
    [⟨⟨7898744395, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2773770004, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨57786868, 75497472⟩, false, 23, 23⟩,
     ⟨⟨27426196, 35831808⟩, false, 14, 14⟩,
     ⟨⟨8321310964, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r15065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8886087442 11609505792 :=
  path (face J) hinv route10r15065 (by decide +kernel)

/-- Row (2,10), `t = 15122 + 19683z`: buyer `8919707410 + 11609505792z`. -/
def route10r15122 : Chain :=
  ⟨⟨8919707410, 11609505792⟩, 16,
    [⟨⟨7424705899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1982157202, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8919707410 11609505792 :=
  path (face J) hinv route10r15122 (by decide +kernel)

/-- Row (2,10), `t = 15151 + 19683z`: buyer `8936812306 + 11609505792z`. -/
def route10r15151 : Chain :=
  ⟨⟨8936812306, 11609505792⟩, 16,
    [⟨⟨7540435378, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨929867986, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2353728331, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨3138304402, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7438943899, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r15151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8936812306 11609505792 :=
  path (face J) hinv route10r15151 (by decide +kernel)

/-- Row (2,10), `t = 15473 + 19683z`: buyer `9126735634 + 11609505792z`. -/
def route10r15473 : Chain :=
  ⟨⟨9126735634, 11609505792⟩, 16,
    [⟨⟨7700683186, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1899258706, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2028163474, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9126735634 11609505792 :=
  path (face J) hinv route10r15473 (by decide +kernel)

/-- Row (2,10), `t = 15482 + 19683z`: buyer `9132044050 + 11609505792z`. -/
def route10r15482 : Chain :=
  ⟨⟨9132044050, 11609505792⟩, 16,
    [⟨⟨7601453524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨267238603, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1900363186, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2029343122, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9132044050 11609505792 :=
  path (face J) hinv route10r15482 (by decide +kernel)

/-- Row (2,10), `t = 15509 + 19683z`: buyer `9147969298 + 11609505792z`. -/
def route10r15509 : Chain :=
  ⟨⟨9147969298, 11609505792⟩, 16,
    [⟨⟨4341711988, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨7614709588, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨237959668, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2032882066, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9147969298 11609505792 :=
  path (face J) hinv route10r15509 (by decide +kernel)

/-- Row (2,10), `t = 15515 + 19683z`: buyer `9151508242 + 11609505792z`. -/
def route10r15515 : Chain :=
  ⟨⟨9151508242, 11609505792⟩, 16,
    [⟨⟨8134673995, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨7617655387, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r15515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9151508242 11609505792 :=
  path (face J) hinv route10r15515 (by decide +kernel)

/-- Row (2,10), `t = 15518 + 19683z`: buyer `9153277714 + 11609505792z`. -/
def route10r15518 : Chain :=
  ⟨⟨9153277714, 11609505792⟩, 16,
    [⟨⟨8571519316, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3809564308, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1428586516, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2034061714, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9153277714 11609505792 :=
  path (face J) hinv route10r15518 (by decide +kernel)

/-- Row (2,10), `t = 15599 + 19683z`: buyer `9201053458 + 11609505792z`. -/
def route10r15599 : Chain :=
  ⟨⟨9201053458, 11609505792⟩, 16,
    [⟨⟨3829448251, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1615548475, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨718021531, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2044678546, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9201053458 11609505792 :=
  path (face J) hinv route10r15599 (by decide +kernel)

/-- Row (2,10), `t = 15606 + 19683z`: buyer `9205182226 + 11609505792z`. -/
def route10r15606 : Chain :=
  ⟨⟨9205182226, 11609505792⟩, 16,
    [⟨⟨7766872498, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2155031227, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨8182384084, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨5454922699, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨538757803, 679477248⟩, true, 23, 23⟩,
     ⟨⟨7662333259, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r15606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9205182226 11609505792 :=
  path (face J) hinv route10r15606 (by decide +kernel)

/-- Row (2,10), `t = 15641 + 19683z`: buyer `9225826066 + 11609505792z`. -/
def route10r15641 : Chain :=
  ⟨⟨9225826066, 11609505792⟩, 16,
    [⟨⟨8200734283, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1619898130, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7679517067, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4859694388, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r15641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9225826066 11609505792 :=
  path (face J) hinv route10r15641 (by decide +kernel)

/-- Row (2,10), `t = 15645 + 19683z`: buyer `9228185362 + 11609505792z`. -/
def route10r15645 : Chain :=
  ⟨⟨9228185362, 11609505792⟩, 16,
    [⟨⟨7786281394, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2734277140, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2880555355, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨7681480948, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨480092491, 603979776⟩, false, 26, 26⟩,
     ⟨⟨3240624763, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r15645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9228185362 11609505792 :=
  path (face J) hinv route10r15645 (by decide +kernel)

/-- Row (2,10), `t = 15761 + 19683z`: buyer `9296604946 + 11609505792z`. -/
def route10r15761 : Chain :=
  ⟨⟨9296604946, 11609505792⟩, 16,
    [⟨⟨967304116, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7738433236, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨45342379, 56623104⟩, false, 21, 21⟩,
     ⟨⟨2065912210, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9296604946 11609505792 :=
  path (face J) hinv route10r15761 (by decide +kernel)

/-- Row (2,10), `t = 15986 + 19683z`: buyer `9429315346 + 11609505792z`. -/
def route10r15986 : Chain :=
  ⟨⟨9429315346, 11609505792⟩, 16,
    [⟨⟨3924450100, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨137968948, 169869312⟩, false, 21, 21⟩,
     ⟨⟨490556251, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2095403410, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r15986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9429315346 11609505792 :=
  path (face J) hinv route10r15986 (by decide +kernel)

/-- Row (2,10), `t = 16211 + 19683z`: buyer `9562025746 + 11609505792z`. -/
def route10r16211 : Chain :=
  ⟨⟨9562025746, 11609505792⟩, 16,
    [⟨⟨3979683730, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1492381396, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨14756212, 17915904⟩, false, 13, 13⟩,
     ⟨⟨839464498, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨2124894610, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9562025746 11609505792 :=
  path (face J) hinv route10r16211 (by decide +kernel)

/-- Row (2,10), `t = 16274 + 19683z`: buyer `9599184658 + 11609505792z`. -/
def route10r16274 : Chain :=
  ⟨⟨9599184658, 11609505792⟩, 16,
    [⟨⟨8099312050, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7990298290, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4389202, 5308416⟩, true, 16, 16⟩,
     ⟨⟨13167604, 15925248⟩, false, 16, 16⟩,
     ⟨⟨59254219, 71663616⟩, true, 15, 15⟩,
     ⟨⟨2133152146, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9599184658 11609505792 :=
  path (face J) hinv route10r16274 (by decide +kernel)

/-- Row (2,10), `t = 16355 + 19683z`: buyer `9646960402 + 11609505792z`. -/
def route10r16355 : Chain :=
  ⟨⟨9646960402, 11609505792⟩, 16,
    [⟨⟨8139622834, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9033824818, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨267971122, 322486272⟩, true, 14, 14⟩,
     ⟨⟨2007516619, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨26466283, 31850496⟩, false, 17, 17⟩,
     ⟨⟨2143768978, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9646960402 11609505792 :=
  path (face J) hinv route10r16355 (by decide +kernel)

/-- Row (2,10), `t = 16361 + 19683z`: buyer `9650499346 + 11609505792z`. -/
def route10r16361 : Chain :=
  ⟨⟨9650499346, 11609505792⟩, 16,
    [⟨⟨8578221643, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9424315, 11337408⟩, false, 6, 6⟩,
     ⟨⟨2259284500, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨8033012308, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r16361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9650499346 11609505792 :=
  path (face J) hinv route10r16361 (by decide +kernel)

/-- Row (2,10), `t = 16454 + 19683z`: buyer `9705352978 + 11609505792z`. -/
def route10r16454 : Chain :=
  ⟨⟨9705352978, 11609505792⟩, 16,
    [⟨⟨8078672107, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2156745106, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9705352978 11609505792 :=
  path (face J) hinv route10r16454 (by decide +kernel)

/-- Row (2,10), `t = 16516 + 19683z`: buyer `9741922066 + 11609505792z`. -/
def route10r16516 : Chain :=
  ⟨⟨9741922066, 11609505792⟩, 16,
    [⟨⟨8109111988, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨285085963, 339738624⟩, false, 22, 22⟩,
     ⟨⟨8109111979, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r16516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9741922066 11609505792 :=
  path (face J) hinv route10r16516 (by decide +kernel)

/-- Row (2,10), `t = 16635 + 19683z`: buyer `9812111122 + 11609505792z`. -/
def route10r16635 : Chain :=
  ⟨⟨9812111122, 11609505792⟩, 16,
    [⟨⟨8278968754, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6125652658, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6891359275, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1531413172, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1020942091, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6125652667, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r16635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9812111122 11609505792 :=
  path (face J) hinv route10r16635 (by decide +kernel)

/-- Row (2,10), `t = 16741 + 19683z`: buyer `9874632466 + 11609505792z`. -/
def route10r16741 : Chain :=
  ⟨⟨9874632466, 11609505792⟩, 16,
    [⟨⟨4686593140, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨4109789620, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6164684434, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r16741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9874632466 11609505792 :=
  path (face J) hinv route10r16741 (by decide +kernel)

/-- Row (2,10), `t = 16814 + 19683z`: buyer `9917689618 + 11609505792z`. -/
def route10r16814 : Chain :=
  ⟨⟨9917689618, 11609505792⟩, 16,
    [⟨⟨8255419732, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20406772, 23887872⟩, false, 15, 15⟩,
     ⟨⟨2063854891, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2203931026, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9917689618 11609505792 :=
  path (face J) hinv route10r16814 (by decide +kernel)

/-- Row (2,10), `t = 16922 + 19683z`: buyer `9981390610 + 11609505792z`. -/
def route10r16922 : Chain :=
  ⟨⟨9981390610, 11609505792⟩, 16,
    [⟨⟨8421798322, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3505124818, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3943265419, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨831782548, 967458816⟩, false, 14, 14⟩,
     ⟨⟨8308443988, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨438140692, 509607936⟩, true, 21, 21⟩,
     ⟨⟨519277780, 603979776⟩, false, 26, 26⟩,
     ⟨⟨61613515, 71663616⟩, true, 15, 15⟩,
     ⟨⟨2218086802, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9981390610 11609505792 :=
  path (face J) hinv route10r16922 (by decide +kernel)

/-- Row (2,10), `t = 16931 + 19683z`: buyer `9986699026 + 11609505792z`. -/
def route10r16931 : Chain :=
  ⟨⟨9986699026, 11609505792⟩, 16,
    [⟨⟨4156431355, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2219266450, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r16931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9986699026 11609505792 :=
  path (face J) hinv route10r16931 (by decide +kernel)

/-- Row (2,10), `t = 17048 + 19683z`: buyer `10055708434 + 11609505792z`. -/
def route10r17048 : Chain :=
  ⟨⟨10055708434, 11609505792⟩, 16,
    [⟨⟨8484503986, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4708296946, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨279325234, 322486272⟩, true, 14, 14⟩,
     ⟨⟨837975700, 967458816⟩, false, 14, 14⟩,
     ⟨⟨2092576411, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨8370305524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2234601874, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10055708434 11609505792 :=
  path (face J) hinv route10r17048 (by decide +kernel)

/-- Row (2,10), `t = 17053 + 19683z`: buyer `10058657554 + 11609505792z`. -/
def route10r17053 : Chain :=
  ⟨⟨10058657554, 11609505792⟩, 16,
    [⟨⟨6279570388, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3139785172, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨186271435, 214990848⟩, true, 15, 15⟩,
     ⟨⟨2093190130, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r17053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10058657554 11609505792 :=
  path (face J) hinv route10r17053 (by decide +kernel)

/-- Row (2,10), `t = 17062 + 19683z`: buyer `10063965970 + 11609505792z`. -/
def route10r17062 : Chain :=
  ⟨⟨10063965970, 11609505792⟩, 16,
    [⟨⟨4776452596, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨6282884404, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8377179211, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10063965970 11609505792 :=
  path (face J) hinv route10r17062 (by decide +kernel)

/-- Row (2,10), `t = 17099 + 19683z`: buyer `10085789458 + 11609505792z`. -/
def route10r17099 : Chain :=
  ⟨⟨10085789458, 11609505792⟩, 16,
    [⟨⟨8965146187, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1770893074, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2098836235, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5312679220, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r17099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10085789458 11609505792 :=
  path (face J) hinv route10r17099 (by decide +kernel)

/-- Row (2,10), `t = 17107 + 19683z`: buyer `10090508050 + 11609505792z`. -/
def route10r17107 : Chain :=
  ⟨⟨10090508050, 11609505792⟩, 16,
    [⟨⟨4789049716, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨3986373547, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2099818162, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9449181748, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r17107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10090508050 11609505792 :=
  path (face J) hinv route10r17107 (by decide +kernel)

/-- Row (2,10), `t = 17120 + 19683z`: buyer `10098175762 + 11609505792z`. -/
def route10r17120 : Chain :=
  ⟨⟨10098175762, 11609505792⟩, 16,
    [⟨⟨4792688884, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨8405655211, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨280504882, 322486272⟩, true, 14, 14⟩,
     ⟨⟨5319203698, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2244039058, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10098175762 11609505792 :=
  path (face J) hinv route10r17120 (by decide +kernel)

/-- Row (2,10), `t = 17237 + 19683z`: buyer `10167185170 + 11609505792z`. -/
def route10r17237 : Chain :=
  ⟨⟨10167185170, 11609505792⟩, 16,
    [⟨⟨8578562482, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9520985458, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4231549099, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2259374482, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10167185170 11609505792 :=
  path (face J) hinv route10r17237 (by decide +kernel)

/-- Row (2,10), `t = 17244 + 19683z`: buyer `10171313938 + 11609505792z`. -/
def route10r17244 : Chain :=
  ⟨⟨10171313938, 11609505792⟩, 16,
    [⟨⟨3571819435, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨8466534964, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8466534955, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10171313938 11609505792 :=
  path (face J) hinv route10r17244 (by decide +kernel)

/-- Row (2,10), `t = 17291 + 19683z`: buyer `10199035666 + 11609505792z`. -/
def route10r17291 : Chain :=
  ⟨⟨10199035666, 11609505792⟩, 16,
    [⟨⟨4244805172, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2387703259, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5902219, 6718464⟩, false, 10, 10⟩,
     ⟨⟨895388491, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨2266452370, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10199035666 11609505792 :=
  path (face J) hinv route10r17291 (by decide +kernel)

/-- Row (2,10), `t = 17552 + 19683z`: buyer `10352979730 + 11609505792z`. -/
def route10r17552 : Chain :=
  ⟨⟨10352979730, 11609505792⟩, 16,
    [⟨⟨8617752370, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨287582770, 322486272⟩, false, 14, 14⟩,
     ⟨⟨4090066066, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2300662162, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10352979730 11609505792 :=
  path (face J) hinv route10r17552 (by decide +kernel)

/-- Row (2,10), `t = 17608 + 19683z`: buyer `10386009874 + 11609505792z`. -/
def route10r17608 : Chain :=
  ⟨⟨10386009874, 11609505792⟩, 16,
    [⟨⟨8645246443, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10386009874 11609505792 :=
  path (face J) hinv route10r17608 (by decide +kernel)

/-- Row (2,10), `t = 17687 + 19683z`: buyer `10432605970 + 11609505792z`. -/
def route10r17687 : Chain :=
  ⟨⟨10432605970, 11609505792⟩, 16,
    [⟨⟨8802511282, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2171008180, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨915894100, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨2318356882, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10432605970 11609505792 :=
  path (face J) hinv route10r17687 (by decide +kernel)

/-- Row (2,10), `t = 17721 + 19683z`: buyer `10452659986 + 11609505792z`. -/
def route10r17721 : Chain :=
  ⟨⟨10452659986, 11609505792⟩, 16,
    [⟨⟨4350362779, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r17721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10452659986 11609505792 :=
  path (face J) hinv route10r17721 (by decide +kernel)

/-- Row (2,10), `t = 17729 + 19683z`: buyer `10457378578 + 11609505792z`. -/
def route10r17729 : Chain :=
  ⟨⟨10457378578, 11609505792⟩, 16,
    [⟨⟨9295447627, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2176163092, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨272020411, 301989888⟩, true, 25, 25⟩,
     ⟨⟨4352326642, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r17729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10457378578 11609505792 :=
  path (face J) hinv route10r17729 (by decide +kernel)

/-- Row (2,10), `t = 17781 + 19683z`: buyer `10488049426 + 11609505792z`. -/
def route10r17781 : Chain :=
  ⟨⟨10488049426, 11609505792⟩, 16,
    [⟨⟨6547637620, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2455364116, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2182545874, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r17781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10488049426 11609505792 :=
  path (face J) hinv route10r17781 (by decide +kernel)

/-- Row (2,10), `t = 17907 + 19683z`: buyer `10562367250 + 11609505792z`. -/
def route10r17907 : Chain :=
  ⟨⟨10562367250, 11609505792⟩, 16,
    [⟨⟨8911997362, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4396022578, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1099005643, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨7418288107, 8153726976⟩, true, 25, 25⟩], 16⟩

theorem row10r17907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10562367250 11609505792 :=
  path (face J) hinv route10r17907 (by decide +kernel)

/-- Row (2,10), `t = 17912 + 19683z`: buyer `10565316370 + 11609505792z`. -/
def route10r17912 : Chain :=
  ⟨⟨10565316370, 11609505792⟩, 16,
    [⟨⟨8794499995, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2347848082, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10565316370 11609505792 :=
  path (face J) hinv route10r17912 (by decide +kernel)

/-- Row (2,10), `t = 17930 + 19683z`: buyer `10575933202 + 11609505792z`. -/
def route10r17930 : Chain :=
  ⟨⟨10575933202, 11609505792⟩, 16,
    [⟨⟨8923443634, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4401668683, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1856953972, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1650625723, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2350207378, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10575933202 11609505792 :=
  path (face J) hinv route10r17930 (by decide +kernel)

/-- Row (2,10), `t = 17972 + 19683z`: buyer `10600705810 + 11609505792z`. -/
def route10r17972 : Chain :=
  ⟨⟨10600705810, 11609505792⟩, 16,
    [⟨⟨8823957931, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r17972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10600705810 11609505792 :=
  path (face J) hinv route10r17972 (by decide +kernel)

/-- Row (2,10), `t = 17984 + 19683z`: buyer `10607783698 + 11609505792z`. -/
def route10r17984 : Chain :=
  ⟨⟨10607783698, 11609505792⟩, 16,
    [⟨⟨5034553588, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨4414924756, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨551865547, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2357285266, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r17984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10607783698 11609505792 :=
  path (face J) hinv route10r17984 (by decide +kernel)

/-- Row (2,10), `t = 17989 + 19683z`: buyer `10610732818 + 11609505792z`. -/
def route10r17989 : Chain :=
  ⟨⟨10610732818, 11609505792⟩, 16,
    [⟨⟨8952805810, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9936342379, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2208076075, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3312114130, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r17989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10610732818 11609505792 :=
  path (face J) hinv route10r17989 (by decide +kernel)

/-- Row (2,10), `t = 18063 + 19683z`: buyer `10654379794 + 11609505792z`. -/
def route10r18063 : Chain :=
  ⟨⟨10654379794, 11609505792⟩, 16,
    [⟨⟨8868635803, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r18063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10654379794 11609505792 :=
  path (face J) hinv route10r18063 (by decide +kernel)

/-- Row (2,10), `t = 18071 + 19683z`: buyer `10659098386 + 11609505792z`. -/
def route10r18071 : Chain :=
  ⟨⟨10659098386, 11609505792⟩, 16,
    [⟨⟨9474754123, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4436281675, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1579125682, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨5614669108, 6115295232⟩, false, 23, 23⟩], 16⟩

theorem row10r18071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10659098386 11609505792 :=
  path (face J) hinv route10r18071 (by decide +kernel)

/-- Row (2,10), `t = 18267 + 19683z`: buyer `10774703890 + 11609505792z`. -/
def route10r18267 : Chain :=
  ⟨⟨10774703890, 11609505792⟩, 16,
    [⟨⟨10089891892, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2128336660, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨6568939, 7077888⟩, false, 18, 18⟩,
     ⟨⟨4484396395, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r18267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10774703890 11609505792 :=
  path (face J) hinv route10r18267 (by decide +kernel)

/-- Row (2,10), `t = 18271 + 19683z`: buyer `10777063186 + 11609505792z`. -/
def route10r18271 : Chain :=
  ⟨⟨10777063186, 11609505792⟩, 16,
    [⟨⟨9093147058, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4485378322, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3784537963, 4076863488⟩, false, 24, 24⟩], 16⟩

theorem row10r18271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10777063186 11609505792 :=
  path (face J) hinv route10r18271 (by decide +kernel)

/-- Row (2,10), `t = 18279 + 19683z`: buyer `10781781778 + 11609505792z`. -/
def route10r18279 : Chain :=
  ⟨⟨10781781778, 11609505792⟩, 16,
    [⟨⟨9097128370, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨10096519915, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨10096519924, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1121835547, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r18279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10781781778 11609505792 :=
  path (face J) hinv route10r18279 (by decide +kernel)

/-- Row (2,10), `t = 18321 + 19683z`: buyer `10806554386 + 11609505792z`. -/
def route10r18321 : Chain :=
  ⟨⟨10806554386, 11609505792⟩, 16,
    [⟨⟨4497652468, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨88942834, 95551488⟩, false, 17, 17⟩,
     ⟨⟨2248826203, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1686619675, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r18321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10806554386 11609505792 :=
  path (face J) hinv route10r18321 (by decide +kernel)

/-- Row (2,10), `t = 18363 + 19683z`: buyer `10831326994 + 11609505792z`. -/
def route10r18363 : Chain :=
  ⟨⟨10831326994, 11609505792⟩, 16,
    [⟨⟨9015925492, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2253981106, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3380972059, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r18363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10831326994 11609505792 :=
  path (face J) hinv route10r18363 (by decide +kernel)

/-- Row (2,10), `t = 18425 + 19683z`: buyer `10867896082 + 11609505792z`. -/
def route10r18425 : Chain :=
  ⟨⟨10867896082, 11609505792⟩, 16,
    [⟨⟨9046365364, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3816435412, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨5433948082, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2415088018, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r18425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10867896082 11609505792 :=
  path (face J) hinv route10r18425 (by decide +kernel)

/-- Row (2,10), `t = 18457 + 19683z`: buyer `10886770450 + 11609505792z`. -/
def route10r18457 : Chain :=
  ⟨⟨10886770450, 11609505792⟩, 16,
    [⟨⟨9185712562, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1132759531, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1274354452, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨2548708948, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r18457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10886770450 11609505792 :=
  path (face J) hinv route10r18457 (by decide +kernel)

/-- Row (2,10), `t = 18569 + 19683z`: buyer `10952830738 + 11609505792z`. -/
def route10r18569 : Chain :=
  ⟨⟨10952830738, 11609505792⟩, 16,
    [⟨⟨4558532203, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2433962386, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r18569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10952830738 11609505792 :=
  path (face J) hinv route10r18569 (by decide +kernel)

/-- Row (2,10), `t = 18605 + 19683z`: buyer `10974064402 + 11609505792z`. -/
def route10r18605 : Chain :=
  ⟨⟨10974064402, 11609505792⟩, 16,
    [⟨⟨9259366834, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9134739163, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1712763595, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2438680978, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r18605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10974064402 11609505792 :=
  path (face J) hinv route10r18605 (by decide +kernel)

/-- Row (2,10), `t = 18696 + 19683z`: buyer `11027738386 + 11609505792z`. -/
def route10r18696 : Chain :=
  ⟨⟨11027738386, 11609505792⟩, 16,
    [⟨⟨9304654258, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3267478036, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨272289835, 286654464⟩, false, 17, 17⟩,
     ⟨⟨6884562763, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9179417044, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r18696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11027738386 11609505792 :=
  path (face J) hinv route10r18696 (by decide +kernel)

/-- Row (2,10), `t = 18756 + 19683z`: buyer `11063127826 + 11609505792z`. -/
def route10r18756 : Chain :=
  ⟨⟨11063127826, 11609505792⟩, 16,
    [⟨⟨9334514098, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9208874971, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1726664059, 1811939328⟩, false, 26, 26⟩], 16⟩

theorem row10r18756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11063127826 11609505792 :=
  path (face J) hinv route10r18756 (by decide +kernel)

/-- Row (2,10), `t = 18758 + 19683z`: buyer `11064307474 + 11609505792z`. -/
def route10r18758 : Chain :=
  ⟨⟨11064307474, 11609505792⟩, 16,
    [⟨⟨9209856907, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨307341874, 322486272⟩, true, 14, 14⟩,
     ⟨⟨5180544532, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2302464178, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2458734994, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r18758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11064307474 11609505792 :=
  path (face J) hinv route10r18758 (by decide +kernel)

/-- Row (2,10), `t = 18836 + 19683z`: buyer `11110313746 + 11609505792z`. -/
def route10r18836 : Chain :=
  ⟨⟨11110313746, 11609505792⟩, 16,
    [⟨⟨9875834443, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨867014164, 905969664⟩, false, 25, 25⟩,
     ⟨⟨289004491, 301989888⟩, false, 25, 25⟩,
     ⟨⟨216753364, 226492416⟩, true, 23, 23⟩,
     ⟨⟨4624076116, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r18836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11110313746 11609505792 :=
  path (face J) hinv route10r18836 (by decide +kernel)

/-- Row (2,10), `t = 19091 + 19683z`: buyer `11260718866 + 11609505792z`. -/
def route10r19091 : Chain :=
  ⟨⟨11260718866, 11609505792⟩, 16,
    [⟨⟨9373348468, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨312797746, 322486272⟩, false, 14, 14⟩,
     ⟨⟨4448679058, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2502381970, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r19091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11260718866 11609505792 :=
  path (face J) hinv route10r19091 (by decide +kernel)

/-- Row (2,10), `t = 19118 + 19683z`: buyer `11276644114 + 11609505792z`. -/
def route10r19118 : Chain :=
  ⟨⟨11276644114, 11609505792⟩, 16,
    [⟨⟨5352001012, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨9386604532, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2505920914, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r19118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11276644114 11609505792 :=
  path (face J) hinv route10r19118 (by decide +kernel)

/-- Row (2,10), `t = 19177 + 19683z`: buyer `11311443730 + 11609505792z`. -/
def route10r19177 : Chain :=
  ⟨⟨11311443730, 11609505792⟩, 16,
    [⟨⟨4707785755, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r19177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11311443730 11609505792 :=
  path (face J) hinv route10r19177 (by decide +kernel)

/-- Row (2,10), `t = 19199 + 19683z`: buyer `11324419858 + 11609505792z`. -/
def route10r19199 : Chain :=
  ⟨⟨11324419858, 11609505792⟩, 16,
    [⟨⟨9554979250, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3534889780, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨589148299, 603979776⟩, true, 26, 26⟩,
     ⟨⟨294574123, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2516537746, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r19199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11324419858 11609505792 :=
  path (face J) hinv route10r19199 (by decide +kernel)

/-- Row (2,10), `t = 19235 + 19683z`: buyer `11345653522 + 11609505792z`. -/
def route10r19235 : Chain :=
  ⟨⟨11345653522, 11609505792⟩, 16,
    [⟨⟨9572895154, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5312276722, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨315157042, 322486272⟩, true, 14, 14⟩,
     ⟨⟨9444047572, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4722023899, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5976311572, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨590252914, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2521256338, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r19235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11345653522 11609505792 :=
  path (face J) hinv route10r19235 (by decide +kernel)

/-- Row (2,10), `t = 19267 + 19683z`: buyer `11364527890 + 11609505792z`. -/
def route10r19267 : Chain :=
  ⟨⟨11364527890, 11609505792⟩, 16,
    [⟨⟨9588820402, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2660557051, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1182469780, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨665139403, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1773704980, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2364939604, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r19267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11364527890 11609505792 :=
  path (face J) hinv route10r19267 (by decide +kernel)

/-- Row (2,10), `t = 19550 + 19683z`: buyer `11531448082 + 11609505792z`. -/
def route10r19550 : Chain :=
  ⟨⟨11531448082, 11609505792⟩, 16,
    [⟨⟨9729659314, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2399675419, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨8098904539, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨8098904395, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2562544018, 2579890176⟩, false, 17, 17⟩], 16⟩

theorem row10r19550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11531448082 11609505792 :=
  path (face J) hinv route10r19550 (by decide +kernel)

/-- Row (2,10), `t = 19674 + 19683z`: buyer `11604586258 + 11609505792z`. -/
def route10r19674 : Chain :=
  ⟨⟨11604586258, 11609505792⟩, 16,
    [⟨⟨9169055803, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2414895355, 2415919104⟩, true, 28, 28⟩], 16⟩

theorem row10r19674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11604586258 11609505792 :=
  path (face J) hinv route10r19674 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Rows910
