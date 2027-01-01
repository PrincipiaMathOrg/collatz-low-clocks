import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,8): 477 new classes

Formalizes the 477 new exact face-price Bottom-helper paths of
n-eb26b92b12 on row (2,8) (t mod 177147 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 477 whole ternary progressions only (each 1/177147
of its row parameter, not lifts of the 830 mod-59049 classes,
whose 2490 lifts are excluded; parents 5920, 13000, 15719, 17505, 28286, 28771, 35442, 38462, 41431, 45688, 56806 mod 59049
have all three lifts paid by separate certificates without a mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row8
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,8), `t = 1159 + 177147z`: buyer `170921746 + 26121388032z`. -/
def route8r1159 : Chain :=
  ⟨⟨170921746, 26121388032⟩, 14,
    [⟨⟨94849426, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11856178, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨63232948, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r1159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170921746 26121388032 :=
  path (face J) hinv route8r1159 (by decide +kernel)

/-- Row (2,8), `t = 1194 + 177147z`: buyer `176082706 + 26121388032z`. -/
def route8r1194 : Chain :=
  ⟨⟨176082706, 26121388032⟩, 14,
    [⟨⟨130284523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1222795, 181398528⟩, false, 10, 10⟩,
     ⟨⟨2035675, 301989888⟩, false, 25, 25⟩,
     ⟨⟨97713172, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨65142100, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨61834699, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨9160651, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨130284811, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨41222836, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r1194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176082706 26121388032 :=
  path (face J) hinv route8r1194 (by decide +kernel)

/-- Row (2,8), `t = 2065 + 177147z`: buyer `304516882 + 26121388032z`. -/
def route8r2065 : Chain :=
  ⟨⟨304516882, 26121388032⟩, 14,
    [⟨⟨60151483, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨71290612, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨90227188, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨225313579, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨285162580, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r2065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304516882 26121388032 :=
  path (face J) hinv route8r2065 (by decide +kernel)

/-- Row (2,8), `t = 2197 + 177147z`: buyer `323981074 + 26121388032z`. -/
def route8r2197 : Chain :=
  ⟨⟨323981074, 26121388032⟩, 14,
    [⟨⟨239715307, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨227542258, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r2197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323981074 26121388032 :=
  path (face J) hinv route8r2197 (by decide +kernel)

/-- Row (2,8), `t = 2474 + 177147z`: buyer `364826386 + 26121388032z`. -/
def route8r2474 : Chain :=
  ⟨⟨364826386, 26121388032⟩, 14,
    [⟨⟨67484242, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨108096724, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨16870987, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨4003579, 286654464⟩, true, 17, 17⟩,
     ⟨⟨256229227, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r2474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364826386 26121388032 :=
  path (face J) hinv route8r2474 (by decide +kernel)

/-- Row (2,8), `t = 2921 + 177147z`: buyer `430739218 + 26121388032z`. -/
def route8r2921 : Chain :=
  ⟨⟨430739218, 26121388032⟩, 14,
    [⟨⟨318706219, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6302539, 382205952⟩, false, 19, 19⟩,
     ⟨⟨302521915, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r2921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 430739218 26121388032 :=
  path (face J) hinv route8r2921 (by decide +kernel)

/-- Row (2,8), `t = 3375 + 177147z`: buyer `497684242 + 26121388032z`. -/
def route8r3375 : Chain :=
  ⟨⟨497684242, 26121388032⟩, 14,
    [⟨⟨368239195, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨233026363, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r3375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 497684242 26121388032 :=
  path (face J) hinv route8r3375 (by decide +kernel)

/-- Row (2,8), `t = 4661 + 177147z`: buyer `687312658 + 26121388032z`. -/
def route8r4661 : Chain :=
  ⟨⟨687312658, 26121388032⟩, 14,
    [⟨⟨254273131, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨482721643, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r4661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 687312658 26121388032 :=
  path (face J) hinv route8r4661 (by decide +kernel)

/-- Row (2,8), `t = 5171 + 177147z`: buyer `762515218 + 26121388032z`. -/
def route8r5171 : Chain :=
  ⟨⟨762515218, 26121388032⟩, 14,
    [⟨⟨401654107, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨158678155, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨282094516, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r5171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762515218 26121388032 :=
  path (face J) hinv route8r5171 (by decide +kernel)

/-- Row (2,8), `t = 5191 + 177147z`: buyer `765464338 + 26121388032z`. -/
def route8r5191 : Chain :=
  ⟨⟨765464338, 26121388032⟩, 14,
    [⟨⟨268805035, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨566371099, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨604811323, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r5191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 765464338 26121388032 :=
  path (face J) hinv route8r5191 (by decide +kernel)

/-- Row (2,8), `t = 5920 + 177147z`: buyer `872959762 + 26121388032z`. -/
def route8r5920 : Chain :=
  ⟨⟨872959762, 26121388032⟩, 14,
    [⟨⟨306553771, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨80738452, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨322954228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨57478834, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨817476724, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨689745979, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r5920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 872959762 26121388032 :=
  path (face J) hinv route8r5920 (by decide +kernel)

/-- Row (2,8), `t = 6050 + 177147z`: buyer `892129042 + 26121388032z`. -/
def route8r6050 : Chain :=
  ⟨⟨892129042, 26121388032⟩, 14,
    [⟨⟨626570740, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨330045499, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨330045490, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r6050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 892129042 26121388032 :=
  path (face J) hinv route8r6050 (by decide +kernel)

/-- Row (2,8), `t = 6082 + 177147z`: buyer `896847634 + 26121388032z`. -/
def route8r6082 : Chain :=
  ⟨⟨896847634, 26121388032⟩, 14,
    [⟨⟨209961586, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨165895579, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨746530075, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨708620347, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r6082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 896847634 26121388032 :=
  path (face J) hinv route8r6082 (by decide +kernel)

/-- Row (2,8), `t = 6566 + 177147z`: buyer `968216338 + 26121388032z`. -/
def route8r6566 : Chain :=
  ⟨⟨968216338, 26121388032⟩, 14,
    [⟨⟨358194187, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨510007060, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨18889147, 509607936⟩, false, 21, 21⟩,
     ⟨⟨680009275, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r6566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 968216338 26121388032 :=
  path (face J) hinv route8r6566 (by decide +kernel)

/-- Row (2,8), `t = 7461 + 177147z`: buyer `1100189458 + 26121388032z`. -/
def route8r7461 : Chain :=
  ⟨⟨1100189458, 26121388032⟩, 14,
    [⟨⟨651964123, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨128783035, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨814035979, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r7461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1100189458 26121388032 :=
  path (face J) hinv route8r7461 (by decide +kernel)

/-- Row (2,8), `t = 8109 + 177147z`: buyer `1195740946 + 26121388032z`. -/
def route8r8109 : Chain :=
  ⟨⟨1195740946, 26121388032⟩, 14,
    [⟨⟨708587227, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨186623794, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨46655947, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨442367515, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r8109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1195740946 26121388032 :=
  path (face J) hinv route8r8109 (by decide +kernel)

/-- Row (2,8), `t = 8909 + 177147z`: buyer `1313705746 + 26121388032z`. -/
def route8r8909 : Chain :=
  ⟨⟨1313705746, 26121388032⟩, 14,
    [⟨⟨972017812, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨820140148, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨546759892, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨153776242, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨615105019, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r8909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1313705746 26121388032 :=
  path (face J) hinv route8r8909 (by decide +kernel)

/-- Row (2,8), `t = 11464 + 177147z`: buyer `1690455826 + 26121388032z`. -/
def route8r11464 : Chain :=
  ⟨⟨1690455826, 26121388032⟩, 14,
    [⟨⟨593630578, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨148407643, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1250777179, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1426322098, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r11464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1690455826 26121388032 :=
  path (face J) hinv route8r11464 (by decide +kernel)

/-- Row (2,8), `t = 12102 + 177147z`: buyer `1784532754 + 26121388032z`. -/
def route8r12102 : Chain :=
  ⟨⟨1784532754, 26121388032⟩, 14,
    [⟨⟨1320385204, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨123786100, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1320385195, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r12102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1784532754 26121388032 :=
  path (face J) hinv route8r12102 (by decide +kernel)

/-- Row (2,8), `t = 12168 + 177147z`: buyer `1794264850 + 26121388032z`. -/
def route8r12168 : Chain :=
  ⟨⟨1794264850, 26121388032⟩, 14,
    [⟨⟨995689522, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨663793012, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r12168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1794264850 26121388032 :=
  path (face J) hinv route8r12168 (by decide +kernel)

/-- Row (2,8), `t = 12372 + 177147z`: buyer `1824345874 + 26121388032z`. -/
def route8r12372 : Chain :=
  ⟨⟨1824345874, 26121388032⟩, 14,
    [⟨⟨569465074, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨50676274, 725594112⟩, false, 12, 12⟩,
     ⟨⟨1349843131, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r12372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1824345874 26121388032 :=
  path (face J) hinv route8r12372 (by decide +kernel)

/-- Row (2,8), `t = 12553 + 177147z`: buyer `1851035410 + 26121388032z`. -/
def route8r12553 : Chain :=
  ⟨⟨1851035410, 26121388032⟩, 14,
    [⟨⟨1369590868, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨96299380, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨182818324, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨975030994, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r12553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1851035410 26121388032 :=
  path (face J) hinv route8r12553 (by decide +kernel)

/-- Row (2,8), `t = 12770 + 177147z`: buyer `1883033362 + 26121388032z`. -/
def route8r12770 : Chain :=
  ⟨⟨1883033362, 26121388032⟩, 14,
    [⟨⟨1393266322, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨97964020, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨220419019, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨123985684, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨522474868, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r12770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1883033362 26121388032 :=
  path (face J) hinv route8r12770 (by decide +kernel)

/-- Row (2,8), `t = 12814 + 177147z`: buyer `1889521426 + 26121388032z`. -/
def route8r12814 : Chain :=
  ⟨⟨1889521426, 26121388032⟩, 14,
    [⟨⟨995303467, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1398066868, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r12814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1889521426 26121388032 :=
  path (face J) hinv route8r12814 (by decide +kernel)

/-- Row (2,8), `t = 12909 + 177147z`: buyer `1903529746 + 26121388032z`. -/
def route8r12909 : Chain :=
  ⟨⟨1903529746, 26121388032⟩, 14,
    [⟨⟨1692026443, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨24757588, 339738624⟩, true, 22, 22⟩,
     ⟨⟨1408431700, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1584485659, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r12909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1903529746 26121388032 :=
  path (face J) hinv route8r12909 (by decide +kernel)

/-- Row (2,8), `t = 13000 + 177147z`: buyer `1916948242 + 26121388032z`. -/
def route8r13000 : Chain :=
  ⟨⟨1916948242, 26121388032⟩, 14,
    [⟨⟨378656443, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨88647499, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1795112020, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r13000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1916948242 26121388032 :=
  path (face J) hinv route8r13000 (by decide +kernel)

/-- Row (2,8), `t = 13013 + 177147z`: buyer `1918865170 + 26121388032z`. -/
def route8r13013 : Chain :=
  ⟨⟨1918865170, 26121388032⟩, 14,
    [⟨⟨798625387, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1419778459, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r13013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1918865170 26121388032 :=
  path (face J) hinv route8r13013 (by decide +kernel)

/-- Row (2,8), `t = 13191 + 177147z`: buyer `1945112338 + 26121388032z`. -/
def route8r13191 : Chain :=
  ⟨⟨1945112338, 26121388032⟩, 14,
    [⟨⟨809549371, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨54030898, 725594112⟩, false, 12, 12⟩,
     ⟨⟨1439198875, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r13191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1945112338 26121388032 :=
  path (face J) hinv route8r13191 (by decide +kernel)

/-- Row (2,8), `t = 13260 + 177147z`: buyer `1955286802 + 26121388032z`. -/
def route8r13260 : Chain :=
  ⟨⟨1955286802, 26121388032⟩, 14,
    [⟨⟨1085045266, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨90420427, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨723363508, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r13260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1955286802 26121388032 :=
  path (face J) hinv route8r13260 (by decide +kernel)

/-- Row (2,8), `t = 13338 + 177147z`: buyer `1966788370 + 26121388032z`. -/
def route8r13338 : Chain :=
  ⟨⟨1966788370, 26121388032⟩, 14,
    [⟨⟨727618546, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1036003762, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1554005620, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r13338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1966788370 26121388032 :=
  path (face J) hinv route8r13338 (by decide +kernel)

/-- Row (2,8), `t = 13372 + 177147z`: buyer `1971801874 + 26121388032z`. -/
def route8r13372 : Chain :=
  ⟨⟨1971801874, 26121388032⟩, 14,
    [⟨⟨1458946612, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨820658098, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1458946603, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1557966907, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r13372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1971801874 26121388032 :=
  path (face J) hinv route8r13372 (by decide +kernel)

/-- Row (2,8), `t = 13450 + 177147z`: buyer `1983303442 + 26121388032z`. -/
def route8r13450 : Chain :=
  ⟨⟨1983303442, 26121388032⟩, 14,
    [⟨⟨261175762, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨293822740, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨10882324, 143327232⟩, true, 16, 16⟩,
     ⟨⟨733728340, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r13450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1983303442 26121388032 :=
  path (face J) hinv route8r13450 (by decide +kernel)

/-- Row (2,8), `t = 13572 + 177147z`: buyer `2001293074 + 26121388032z`. -/
def route8r13572 : Chain :=
  ⟨⟨2001293074, 26121388032⟩, 14,
    [⟨⟨370191826, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨702786043, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r13572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2001293074 26121388032 :=
  path (face J) hinv route8r13572 (by decide +kernel)

/-- Row (2,8), `t = 13856 + 177147z`: buyer `2043170578 + 26121388032z`. -/
def route8r13856 : Chain :=
  ⟨⟨2043170578, 26121388032⟩, 14,
    [⟨⟨377938171, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨358745995, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1434983995, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r13856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2043170578 26121388032 :=
  path (face J) hinv route8r13856 (by decide +kernel)

/-- Row (2,8), `t = 13907 + 177147z`: buyer `2050690834 + 26121388032z`. -/
def route8r13907 : Chain :=
  ⟨⟨2050690834, 26121388032⟩, 14,
    [⟨⟨758658484, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25317172, 322486272⟩, true, 14, 14⟩,
     ⟨⟨5000923, 63700992⟩, true, 18, 18⟩,
     ⟨⟨20003698, 254803968⟩, true, 20, 20⟩,
     ⟨⟨426745396, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r13907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2050690834 26121388032 :=
  path (face J) hinv route8r13907 (by decide +kernel)

/-- Row (2,8), `t = 14503 + 177147z`: buyer `2138574610 + 26121388032z`. -/
def route8r14503 : Chain :=
  ⟨⟨2138574610, 26121388032⟩, 14,
    [⟨⟨1267303474, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1780135282, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨111258388, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨31291444, 382205952⟩, false, 19, 19⟩,
     ⟨⟨395585659, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r14503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2138574610 26121388032 :=
  path (face J) hinv route8r14503 (by decide +kernel)

/-- Row (2,8), `t = 14632 + 177147z`: buyer `2157596434 + 26121388032z`. -/
def route8r14632 : Chain :=
  ⟨⟨2157596434, 26121388032⟩, 14,
    [⟨⟨199552123, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨399104146, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨49888018, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1795969108, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r14632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2157596434 26121388032 :=
  path (face J) hinv route8r14632 (by decide +kernel)

/-- Row (2,8), `t = 15719 + 177147z`: buyer `2317881106 + 26121388032z`. -/
def route8r15719 : Chain :=
  ⟨⟨2317881106, 26121388032⟩, 14,
    [⟨⟨160782418, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨857506267, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2170562644, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r15719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2317881106 26121388032 :=
  path (face J) hinv route8r15719 (by decide +kernel)

/-- Row (2,8), `t = 15802 + 177147z`: buyer `2330119954 + 26121388032z`. -/
def route8r15802 : Chain :=
  ⟨⟨2330119954, 26121388032⟩, 14,
    [⟨⟨431017012, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨646525396, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨215508466, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨727341202, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1841082427, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r15802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2330119954 26121388032 :=
  path (face J) hinv route8r15802 (by decide +kernel)

/-- Row (2,8), `t = 15990 + 177147z`: buyer `2357841682 + 26121388032z`. -/
def route8r15990 : Chain :=
  ⟨⟨2357841682, 26121388032⟩, 14,
    [⟨⟨551995858, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1241990578, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨327108628, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4312468, 47775744⟩, true, 16, 16⟩,
     ⟨⟨872289748, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r15990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2357841682 26121388032 :=
  path (face J) hinv route8r15990 (by decide +kernel)

/-- Row (2,8), `t = 16158 + 177147z`: buyer `2382614290 + 26121388032z`. -/
def route8r16158 : Chain :=
  ⟨⟨2382614290, 26121388032⟩, 14,
    [⟨⟨2117879371, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨7353748, 80621568⟩, true, 12, 12⟩,
     ⟨⟨440727220, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r16158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2382614290 26121388032 :=
  path (face J) hinv route8r16158 (by decide +kernel)

/-- Row (2,8), `t = 16179 + 177147z`: buyer `2385710866 + 26121388032z`. -/
def route8r16179 : Chain :=
  ⟨⟨2385710866, 26121388032⟩, 14,
    [⟨⟨2234081323, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨220650004, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7757227, 84934656⟩, false, 20, 20⟩,
     ⟨⟨1765200052, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r16179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2385710866 26121388032 :=
  path (face J) hinv route8r16179 (by decide +kernel)

/-- Row (2,8), `t = 17017 + 177147z`: buyer `2509278994 + 26121388032z`. -/
def route8r17017 : Chain :=
  ⟨⟨2509278994, 26121388032⟩, 14,
    [⟨⟨587448946, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1392471604, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨87029515, 905969664⟩, true, 25, 25⟩,
     ⟨⟨928314379, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1982640187, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r17017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2509278994 26121388032 :=
  path (face J) hinv route8r17017 (by decide +kernel)

/-- Row (2,8), `t = 17188 + 177147z`: buyer `2534493970 + 26121388032z`. -/
def route8r17188 : Chain :=
  ⟨⟨2534493970, 26121388032⟩, 14,
    [⟨⟨1335042091, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1054848043, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨937642708, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1875285460, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r17188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2534493970 26121388032 :=
  path (face J) hinv route8r17188 (by decide +kernel)

/-- Row (2,8), `t = 17203 + 177147z`: buyer `2536705810 + 26121388032z`. -/
def route8r17203 : Chain :=
  ⟨⟨2536705810, 26121388032⟩, 14,
    [⟨⟨1503233074, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1876922011, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r17203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2536705810 26121388032 :=
  path (face J) hinv route8r17203 (by decide +kernel)

/-- Row (2,8), `t = 17272 + 177147z`: buyer `2546880274 + 26121388032z`. -/
def route8r17272 : Chain :=
  ⟨⟨2546880274, 26121388032⟩, 14,
    [⟨⟨1788755419, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨74531476, 764411904⟩, true, 20, 20⟩,
     ⟨⟨942225076, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r17272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2546880274 26121388032 :=
  path (face J) hinv route8r17272 (by decide +kernel)

/-- Row (2,8), `t = 17505 + 177147z`: buyer `2581237522 + 26121388032z`. -/
def route8r17505 : Chain :=
  ⟨⟨2581237522, 26121388032⟩, 14,
    [⟨⟨1529622235, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1074302578, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨477467794, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨59683474, 603979776⟩, true, 26, 26⟩,
     ⟨⟨906442804, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r17505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2581237522 26121388032 :=
  path (face J) hinv route8r17505 (by decide +kernel)

/-- Row (2,8), `t = 17628 + 177147z`: buyer `2599374610 + 26121388032z`. -/
def route8r17628 : Chain :=
  ⟨⟨2599374610, 26121388032⟩, 14,
    [⟨⟨1442468242, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨120205675, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨270462763, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨961645492, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r17628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2599374610 26121388032 :=
  path (face J) hinv route8r17628 (by decide +kernel)

/-- Row (2,8), `t = 18174 + 177147z`: buyer `2679885586 + 26121388032z`. -/
def route8r18174 : Chain :=
  ⟨⟨2679885586, 26121388032⟩, 14,
    [⟨⟨2382120523, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨247857652, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2230720372, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨495715636, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨991430740, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r18174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2679885586 26121388032 :=
  path (face J) hinv route8r18174 (by decide +kernel)

/-- Row (2,8), `t = 18313 + 177147z`: buyer `2700381970 + 26121388032z`. -/
def route8r18313 : Chain :=
  ⟨⟨2700381970, 26121388032⟩, 14,
    [⟨⟨948282283, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨632188180, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1264376404, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨1998026866, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨499506715, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2133635131, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r18313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2700381970 26121388032 :=
  path (face J) hinv route8r18313 (by decide +kernel)

/-- Row (2,8), `t = 18363 + 177147z`: buyer `2707754770 + 26121388032z`. -/
def route8r18363 : Chain :=
  ⟨⟨2707754770, 26121388032⟩, 14,
    [⟨⟨2406893131, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨375652882, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2003482036, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r18363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2707754770 26121388032 :=
  path (face J) hinv route8r18363 (by decide +kernel)

/-- Row (2,8), `t = 18553 + 177147z`: buyer `2735771410 + 26121388032z`. -/
def route8r18553 : Chain :=
  ⟨⟨2735771410, 26121388032⟩, 14,
    [⟨⟨360266194, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨405299476, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨2024211700, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r18553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2735771410 26121388032 :=
  path (face J) hinv route8r18553 (by decide +kernel)

/-- Row (2,8), `t = 18631 + 177147z`: buyer `2747272978 + 26121388032z`. -/
def route8r18631 : Chain :=
  ⟨⟨2747272978, 26121388032⟩, 14,
    [⟨⟨1524541330, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1016360884, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r18631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2747272978 26121388032 :=
  path (face J) hinv route8r18631 (by decide +kernel)

/-- Row (2,8), `t = 19022 + 177147z`: buyer `2804928274 + 26121388032z`. -/
def route8r19022 : Chain :=
  ⟨⟨2804928274, 26121388032⟩, 14,
    [⟨⟨1477493083, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2075381227, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r19022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2804928274 26121388032 :=
  path (face J) hinv route8r19022 (by decide +kernel)

/-- Row (2,8), `t = 19227 + 177147z`: buyer `2835156754 + 26121388032z`. -/
def route8r19227 : Chain :=
  ⟨⟨2835156754, 26121388032⟩, 14,
    [⟨⟨2520139339, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨786655252, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨524436859, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r19227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2835156754 26121388032 :=
  path (face J) hinv route8r19227 (by decide +kernel)

/-- Row (2,8), `t = 19666 + 177147z`: buyer `2899889938 + 26121388032z`. -/
def route8r19666 : Chain :=
  ⟨⟨2899889938, 26121388032⟩, 14,
    [⟨⟨2145643867, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2291271058, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r19666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2899889938 26121388032 :=
  path (face J) hinv route8r19666 (by decide +kernel)

/-- Row (2,8), `t = 19812 + 177147z`: buyer `2921418514 + 26121388032z`. -/
def route8r19812 : Chain :=
  ⟨⟨2921418514, 26121388032⟩, 14,
    [⟨⟨2596816459, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1823827060, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨56994580, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1080786484, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r19812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2921418514 26121388032 :=
  path (face J) hinv route8r19812 (by decide +kernel)

/-- Row (2,8), `t = 20642 + 177147z`: buyer `3043806994 + 26121388032z`. -/
def route8r20642 : Chain :=
  ⟨⟨3043806994, 26121388032⟩, 14,
    [⟨⟨1425175291, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨89073451, 764411904⟩, true, 20, 20⟩,
     ⟨⟨422274187, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2252128852, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2533644955, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r20642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3043806994 26121388032 :=
  path (face J) hinv route8r20642 (by decide +kernel)

/-- Row (2,8), `t = 22375 + 177147z`: buyer `3299348242 + 26121388032z`. -/
def route8r22375 : Chain :=
  ⟨⟨3299348242, 26121388032⟩, 14,
    [⟨⟨2317237723, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨457725970, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2441205172, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r22375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3299348242 26121388032 :=
  path (face J) hinv route8r22375 (by decide +kernel)

/-- Row (2,8), `t = 23311 + 177147z`: buyer `3437367058 + 26121388032z`. -/
def route8r23311 : Chain :=
  ⟨⟨3437367058, 26121388032⟩, 14,
    [⟨⟨635831506, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2861241778, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2715944338, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r23311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3437367058 26121388032 :=
  path (face J) hinv route8r23311 (by decide +kernel)

/-- Row (2,8), `t = 23416 + 177147z`: buyer `3452849938 + 26121388032z`. -/
def route8r23416 : Chain :=
  ⟨⟨3452849938, 26121388032⟩, 14,
    [⟨⟨1212523435, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2554781554, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2664235, 20155392⟩, true, 10, 10⟩,
     ⟨⟨227348146, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨3233395828, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2728177723, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r23416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3452849938 26121388032 :=
  path (face J) hinv route8r23416 (by decide +kernel)

/-- Row (2,8), `t = 24915 + 177147z`: buyer `3673886482 + 26121388032z`. -/
def route8r24915 : Chain :=
  ⟨⟨3673886482, 26121388032⟩, 14,
    [⟨⟨3265676875, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨339790996, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2718327988, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r24915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3673886482 26121388032 :=
  path (face J) hinv route8r24915 (by decide +kernel)

/-- Row (2,8), `t = 25498 + 177147z`: buyer `3759853330 + 26121388032z`. -/
def route8r25498 : Chain :=
  ⟨⟨3759853330, 26121388032⟩, 14,
    [⟨⟨1390967659, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨55013851, 382205952⟩, false, 19, 19⟩,
     ⟨⟨220055410, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨2970748306, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r25498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3759853330 26121388032 :=
  path (face J) hinv route8r25498 (by decide +kernel)

/-- Row (2,8), `t = 25765 + 177147z`: buyer `3799224082 + 26121388032z`. -/
def route8r25765 : Chain :=
  ⟨⟨3799224082, 26121388032⟩, 14,
    [⟨⟨889438834, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1405532971, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2668316500, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨3001856059, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r25765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3799224082 26121388032 :=
  path (face J) hinv route8r25765 (by decide +kernel)

/-- Row (2,8), `t = 26005 + 177147z`: buyer `3834613522 + 26121388032z`. -/
def route8r26005 : Chain :=
  ⟨⟨3834613522, 26121388032⟩, 14,
    [⟨⟨2272363570, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨177328171, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3191907124, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r26005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3834613522 26121388032 :=
  path (face J) hinv route8r26005 (by decide +kernel)

/-- Row (2,8), `t = 26364 + 177147z`: buyer `3887550226 + 26121388032z`. -/
def route8r26364 : Chain :=
  ⟨⟨3887550226, 26121388032⟩, 14,
    [⟨⟨269664274, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1438209460, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r26364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3887550226 26121388032 :=
  path (face J) hinv route8r26364 (by decide +kernel)

/-- Row (2,8), `t = 26531 + 177147z`: buyer `3912175378 + 26121388032z`. -/
def route8r26531 : Chain :=
  ⟨⟨3912175378, 26121388032⟩, 14,
    [⟨⟨1447319602, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1159163092, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1221175828, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2747645803, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r26531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3912175378 26121388032 :=
  path (face J) hinv route8r26531 (by decide +kernel)

/-- Row (2,8), `t = 27041 + 177147z`: buyer `3987377938 + 26121388032z`. -/
def route8r27041 : Chain :=
  ⟨⟨3987377938, 26121388032⟩, 14,
    [⟨⟨2100347227, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1475140987, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r27041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3987377938 26121388032 :=
  path (face J) hinv route8r27041 (by decide +kernel)

/-- Row (2,8), `t = 27166 + 177147z`: buyer `4005809938 + 26121388032z`. -/
def route8r27166 : Chain :=
  ⟨⟨4005809938, 26121388032⟩, 14,
    [⟨⟨2373813298, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2500807474, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨593453332, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨1481959954, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r27166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4005809938 26121388032 :=
  path (face J) hinv route8r27166 (by decide +kernel)

/-- Row (2,8), `t = 27316 + 177147z`: buyer `4027928338 + 26121388032z`. -/
def route8r27316 : Chain :=
  ⟨⟨4027928338, 26121388032⟩, 14,
    [⟨⟨1060853554, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2980285426, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r27316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4027928338 26121388032 :=
  path (face J) hinv route8r27316 (by decide +kernel)

/-- Row (2,8), `t = 27372 + 177147z`: buyer `4036185874 + 26121388032z`. -/
def route8r27372 : Chain :=
  ⟨⟨4036185874, 26121388032⟩, 14,
    [⟨⟨3587720779, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1493197588, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2986395220, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r27372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4036185874 26121388032 :=
  path (face J) hinv route8r27372 (by decide +kernel)

/-- Row (2,8), `t = 28191 + 177147z`: buyer `4156952338 + 26121388032z`. -/
def route8r28191 : Chain :=
  ⟨⟨4156952338, 26121388032⟩, 14,
    [⟨⟨3695068747, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨205281586, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨144175762, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1153406098, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3075750964, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r28191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4156952338 26121388032 :=
  path (face J) hinv route8r28191 (by decide +kernel)

/-- Row (2,8), `t = 28286 + 177147z`: buyer `4170960658 + 26121388032z`. -/
def route8r28286 : Chain :=
  ⟨⟨4170960658, 26121388032⟩, 14,
    [⟨⟨3471880276, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1543057876, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1735940116, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3471880267, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r28286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4170960658 26121388032 :=
  path (face J) hinv route8r28286 (by decide +kernel)

/-- Row (2,8), `t = 28637 + 177147z`: buyer `4222717714 + 26121388032z`. -/
def route8r28637 : Chain :=
  ⟨⟨4222717714, 26121388032⟩, 14,
    [⟨⟨2343308338, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2224312210, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨61786450, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1562205556, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r28637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4222717714 26121388032 :=
  path (face J) hinv route8r28637 (by decide +kernel)

/-- Row (2,8), `t = 28771 + 177147z`: buyer `4242476818 + 26121388032z`. -/
def route8r28771 : Chain :=
  ⟨⟨4242476818, 26121388032⟩, 14,
    [⟨⟨2979627067, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1117360171, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨784757755, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨744906772, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2354273236, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r28771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4242476818 26121388032 :=
  path (face J) hinv route8r28771 (by decide +kernel)

/-- Row (2,8), `t = 29660 + 177147z`: buyer `4373565202 + 26121388032z`. -/
def route8r29660 : Chain :=
  ⟨⟨4373565202, 26121388032⟩, 14,
    [⟨⟨1820263483, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3236023963, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r29660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4373565202 26121388032 :=
  path (face J) hinv route8r29660 (by decide +kernel)

/-- Row (2,8), `t = 29729 + 177147z`: buyer `4383739666 + 26121388032z`. -/
def route8r29729 : Chain :=
  ⟨⟨4383739666, 26121388032⟩, 14,
    [⟨⟨2432664082, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨202722004, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨14253931, 84934656⟩, false, 20, 20⟩,
     ⟨⟨4008907, 23887872⟩, false, 15, 15⟩,
     ⟨⟨1621776052, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r29729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4383739666 26121388032 :=
  path (face J) hinv route8r29729 (by decide +kernel)

/-- Row (2,8), `t = 30139 + 177147z`: buyer `4444196626 + 26121388032z`. -/
def route8r30139 : Chain :=
  ⟨⟨4444196626, 26121388032⟩, 14,
    [⟨⟨1040433778, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1644142267, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1233106642, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨32513554, 191102976⟩, true, 18, 18⟩,
     ⟨⟨3121301332, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨3511463995, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r30139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4444196626 26121388032 :=
  path (face J) hinv route8r30139 (by decide +kernel)

/-- Row (2,8), `t = 30292 + 177147z`: buyer `4466757394 + 26121388032z`. -/
def route8r30292 : Chain :=
  ⟨⟨4466757394, 26121388032⟩, 14,
    [⟨⟨3304977364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1859049748, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1859049739, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2352859858, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r30292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4466757394 26121388032 :=
  path (face J) hinv route8r30292 (by decide +kernel)

/-- Row (2,8), `t = 30396 + 177147z`: buyer `4482092818 + 26121388032z`. -/
def route8r30396 : Chain :=
  ⟨⟨4482092818, 26121388032⟩, 14,
    [⟨⟨3984082507, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3316324123, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r30396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4482092818 26121388032 :=
  path (face J) hinv route8r30396 (by decide +kernel)

/-- Row (2,8), `t = 30672 + 177147z`: buyer `4522790674 + 26121388032z`. -/
def route8r30672 : Chain :=
  ⟨⟨4522790674, 26121388032⟩, 14,
    [⟨⟨3346436683, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨470592658, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3573562996, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r30672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4522790674 26121388032 :=
  path (face J) hinv route8r30672 (by decide +kernel)

/-- Row (2,8), `t = 31111 + 177147z`: buyer `4587523858 + 26121388032z`. -/
def route8r31111 : Chain :=
  ⟨⟨4587523858, 26121388032⟩, 14,
    [⟨⟨3394333108, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1909312372, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3624710203, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r31111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4587523858 26121388032 :=
  path (face J) hinv route8r31111 (by decide +kernel)

/-- Row (2,8), `t = 31746 + 177147z`: buyer `4681158418 + 26121388032z`. -/
def route8r31746 : Chain :=
  ⟨⟨4681158418, 26121388032⟩, 14,
    [⟨⟨4161029707, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨821931796, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3463613812, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r31746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4681158418 26121388032 :=
  path (face J) hinv route8r31746 (by decide +kernel)

/-- Row (2,8), `t = 31890 + 177147z`: buyer `4702392082 + 26121388032z`. -/
def route8r31890 : Chain :=
  ⟨⟨4702392082, 26121388032⟩, 14,
    [⟨⟨4179904075, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨25801876, 143327232⟩, true, 16, 16⟩,
     ⟨⟨1739662354, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r31890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4702392082 26121388032 :=
  path (face J) hinv route8r31890 (by decide +kernel)

/-- Row (2,8), `t = 32592 + 177147z`: buyer `4805906194 + 26121388032z`. -/
def route8r32592 : Chain :=
  ⟨⟨4805906194, 26121388032⟩, 14,
    [⟨⟨4271916619, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1777957588, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3375341524, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨4000404763, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r32592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4805906194 26121388032 :=
  path (face J) hinv route8r32592 (by decide +kernel)

/-- Row (2,8), `t = 32648 + 177147z`: buyer `4814163730 + 26121388032z`. -/
def route8r32648 : Chain :=
  ⟨⟨4814163730, 26121388032⟩, 14,
    [⟨⟨4508188075, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨105660658, 573308928⟩, true, 18, 18⟩,
     ⟨⟨3562025140, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r32648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4814163730 26121388032 :=
  path (face J) hinv route8r32648 (by decide +kernel)

/-- Row (2,8), `t = 33047 + 177147z`: buyer `4872998674 + 26121388032z`. -/
def route8r33047 : Chain :=
  ⟨⟨4872998674, 26121388032⟩, 14,
    [⟨⟨1802778715, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2566847035, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r33047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4872998674 26121388032 :=
  path (face J) hinv route8r33047 (by decide +kernel)

/-- Row (2,8), `t = 33117 + 177147z`: buyer `4883320594 + 26121388032z`. -/
def route8r33117 : Chain :=
  ⟨⟨4883320594, 26121388032⟩, 14,
    [⟨⟨2032422004, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨677474002, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨3048633010, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨135647794, 725594112⟩, false, 12, 12⟩,
     ⟨⟨3613194667, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r33117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4883320594 26121388032 :=
  path (face J) hinv route8r33117 (by decide +kernel)

/-- Row (2,8), `t = 33274 + 177147z`: buyer `4906471186 + 26121388032z`. -/
def route8r33274 : Chain :=
  ⟨⟨4906471186, 26121388032⟩, 14,
    [⟨⟨907580980, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨907581259, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4084114420, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3876717970, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r33274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4906471186 26121388032 :=
  path (face J) hinv route8r33274 (by decide +kernel)

/-- Row (2,8), `t = 33411 + 177147z`: buyer `4926672658 + 26121388032z`. -/
def route8r33411 : Chain :=
  ⟨⟨4926672658, 26121388032⟩, 14,
    [⟨⟨4379264587, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3645271090, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r33411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4926672658 26121388032 :=
  path (face J) hinv route8r33411 (by decide +kernel)

/-- Row (2,8), `t = 34230 + 177147z`: buyer `5047439122 + 26121388032z`. -/
def route8r34230 : Chain :=
  ⟨⟨5047439122, 26121388032⟩, 14,
    [⟨⟨4486612555, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3734626834, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r34230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5047439122 26121388032 :=
  path (face J) hinv route8r34230 (by decide +kernel)

/-- Row (2,8), `t = 34693 + 177147z`: buyer `5115711250 + 26121388032z`. -/
def route8r34693 : Chain :=
  ⟨⟨5115711250, 26121388032⟩, 14,
    [⟨⟨3785141746, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1064571058, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨946285435, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r34693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5115711250 26121388032 :=
  path (face J) hinv route8r34693 (by decide +kernel)

/-- Row (2,8), `t = 34856 + 177147z`: buyer `5139746578 + 26121388032z`. -/
def route8r34856 : Chain :=
  ⟨⟨5139746578, 26121388032⟩, 14,
    [⟨⟨3802925611, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1804904146, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r34856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5139746578 26121388032 :=
  path (face J) hinv route8r34856 (by decide +kernel)

/-- Row (2,8), `t = 35442 + 177147z`: buyer `5226155794 + 26121388032z`. -/
def route8r35442 : Chain :=
  ⟨⟨5226155794, 26121388032⟩, 14,
    [⟨⟨4350217780, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨30209842, 150994944⟩, false, 24, 24⟩,
     ⟨⟨305874667, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1223498674, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1835248123, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r35442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5226155794 26121388032 :=
  path (face J) hinv route8r35442 (by decide +kernel)

/-- Row (2,8), `t = 35666 + 177147z`: buyer `5259185938 + 26121388032z`. -/
def route8r35666 : Chain :=
  ⟨⟨5259185938, 26121388032⟩, 14,
    [⟨⟨1846847188, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3283283890, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨3891299419, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r35666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5259185938 26121388032 :=
  path (face J) hinv route8r35666 (by decide +kernel)

/-- Row (2,8), `t = 35778 + 177147z`: buyer `5275701010 + 26121388032z`. -/
def route8r35778 : Chain :=
  ⟨⟨5275701010, 26121388032⟩, 14,
    [⟨⟨4689512011, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2778970123, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1951759531, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨274466251, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3293594164, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r35778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5275701010 26121388032 :=
  path (face J) hinv route8r35778 (by decide +kernel)

/-- Row (2,8), `t = 36459 + 177147z`: buyer `5376118546 + 26121388032z`. -/
def route8r36459 : Chain :=
  ⟨⟨5376118546, 26121388032⟩, 14,
    [⟨⟨3185848027, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1988909236, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1887909940, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r36459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5376118546 26121388032 :=
  path (face J) hinv route8r36459 (by decide +kernel)

/-- Row (2,8), `t = 37188 + 177147z`: buyer `5483613970 + 26121388032z`. -/
def route8r37188 : Chain :=
  ⟨⟨5483613970, 26121388032⟩, 14,
    [⟨⟨3249549019, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨2282262130, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2028677428, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1925658676, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r37188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5483613970 26121388032 :=
  path (face J) hinv route8r37188 (by decide +kernel)

/-- Row (2,8), `t = 37231 + 177147z`: buyer `5489954578 + 26121388032z`. -/
def route8r37231 : Chain :=
  ⟨⟨5489954578, 26121388032⟩, 14,
    [⟨⟨2031023179, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨40164274, 191102976⟩, false, 18, 18⟩,
     ⟨⟨2284901074, 10871635968⟩, false, 27, 27⟩], 14⟩

theorem row8r37231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5489954578 26121388032 :=
  path (face J) hinv route8r37231 (by decide +kernel)

/-- Row (2,8), `t = 37393 + 177147z`: buyer `5513842450 + 26121388032z`. -/
def route8r37393 : Chain :=
  ⟨⟨5513842450, 26121388032⟩, 14,
    [⟨⟨2294843131, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4079721115, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r37393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5513842450 26121388032 :=
  path (face J) hinv route8r37393 (by decide +kernel)

/-- Row (2,8), `t = 37439 + 177147z`: buyer `5520625426 + 26121388032z`. -/
def route8r37439 : Chain :=
  ⟨⟨5520625426, 26121388032⟩, 14,
    [⟨⟨2907983764, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2042369938, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r37439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5520625426 26121388032 :=
  path (face J) hinv route8r37439 (by decide +kernel)

/-- Row (2,8), `t = 37574 + 177147z`: buyer `5540531986 + 26121388032z`. -/
def route8r37574 : Chain :=
  ⟨⟨5540531986, 26121388032⟩, 14,
    [⟨⟨4099468852, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨36030484, 169869312⟩, false, 21, 21⟩,
     ⟨⟨14428468, 68024448⟩, true, 7, 7⟩,
     ⟨⟨512433595, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1729463419, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r37574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5540531986 26121388032 :=
  path (face J) hinv route8r37574 (by decide +kernel)

/-- Row (2,8), `t = 37629 + 177147z`: buyer `5548642066 + 26121388032z`. -/
def route8r37629 : Chain :=
  ⟨⟨5548642066, 26121388032⟩, 14,
    [⟨⟨2052734770, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨513183691, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1948494331, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r37629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5548642066 26121388032 :=
  path (face J) hinv route8r37629 (by decide +kernel)

/-- Row (2,8), `t = 37860 + 177147z`: buyer `5582704402 + 26121388032z`. -/
def route8r37860 : Chain :=
  ⟨⟨5582704402, 26121388032⟩, 14,
    [⟨⟨1306970578, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2065336219, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r37860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5582704402 26121388032 :=
  path (face J) hinv route8r37860 (by decide +kernel)

/-- Row (2,8), `t = 38462 + 177147z`: buyer `5671472914 + 26121388032z`. -/
def route8r38462 : Chain :=
  ⟨⟨5671472914, 26121388032⟩, 14,
    [⟨⟨2987442523, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1049088187, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨590112244, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4720896820, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r38462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5671472914 26121388032 :=
  path (face J) hinv route8r38462 (by decide +kernel)

/-- Row (2,8), `t = 39142 + 177147z`: buyer `5771742994 + 26121388032z`. -/
def route8r39142 : Chain :=
  ⟨⟨5771742994, 26121388032⟩, 14,
    [⟨⟨4053679579, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2135271547, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r39142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5771742994 26121388032 :=
  path (face J) hinv route8r39142 (by decide +kernel)

/-- Row (2,8), `t = 40215 + 177147z`: buyer `5929963282 + 26121388032z`. -/
def route8r40215 : Chain :=
  ⟨⟨5929963282, 26121388032⟩, 14,
    [⟨⟨5271078475, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨439256539, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨4387611115, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r40215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5929963282 26121388032 :=
  path (face J) hinv route8r40215 (by decide +kernel)

/-- Row (2,8), `t = 40381 + 177147z`: buyer `5954440978 + 26121388032z`. -/
def route8r40381 : Chain :=
  ⟨⟨5954440978, 26121388032⟩, 14,
    [⟨⟨5575992283, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨232333012, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨4405722292, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r40381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5954440978 26121388032 :=
  path (face J) hinv route8r40381 (by decide +kernel)

/-- Row (2,8), `t = 40560 + 177147z`: buyer `5980835602 + 26121388032z`. -/
def route8r40560 : Chain :=
  ⟨⟨5980835602, 26121388032⟩, 14,
    [⟨⟨3318938866, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2212625908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨829734715, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r40560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5980835602 26121388032 :=
  path (face J) hinv route8r40560 (by decide +kernel)

/-- Row (2,8), `t = 41227 + 177147z`: buyer `6079188754 + 26121388032z`. -/
def route8r41227 : Chain :=
  ⟨⟨6079188754, 26121388032⟩, 14,
    [⟨⟨4498023835, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3202206418, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r41227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6079188754 26121388032 :=
  path (face J) hinv route8r41227 (by decide +kernel)

/-- Row (2,8), `t = 41431 + 177147z`: buyer `6109269778 + 26121388032z`. -/
def route8r41431 : Chain :=
  ⟨⟨6109269778, 26121388032⟩, 14,
    [⟨⟨1206769339, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1430245108, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1810153972, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨1130070196, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5720980564, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r41431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6109269778 26121388032 :=
  path (face J) hinv route8r41431 (by decide +kernel)

/-- Row (2,8), `t = 41541 + 177147z`: buyer `6125489938 + 26121388032z`. -/
def route8r41541 : Chain :=
  ⟨⟨6125489938, 26121388032⟩, 14,
    [⟨⟨5736169819, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨42538123, 181398528⟩, false, 10, 10⟩,
     ⟨⟨2549408212, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1244827, 5308416⟩, false, 16, 16⟩,
     ⟨⟨1133070580, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r41541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6125489938 26121388032 :=
  path (face J) hinv route8r41541 (by decide +kernel)

/-- Row (2,8), `t = 41714 + 177147z`: buyer `6150999826 + 26121388032z`. -/
def route8r41714 : Chain :=
  ⟨⟨6150999826, 26121388032⟩, 14,
    [⟨⟨1137789307, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2880029179, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r41714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6150999826 26121388032 :=
  path (face J) hinv route8r41714 (by decide +kernel)

/-- Row (2,8), `t = 41830 + 177147z`: buyer `6168104722 + 26121388032z`. -/
def route8r41830 : Chain :=
  ⟨⟨6168104722, 26121388032⟩, 14,
    [⟨⟨1925358706, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3422859922, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1140953140, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1140953131, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2281906612, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r41830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6168104722 26121388032 :=
  path (face J) hinv route8r41830 (by decide +kernel)

/-- Row (2,8), `t = 42853 + 177147z`: buyer `6318952210 + 26121388032z`. -/
def route8r42853 : Chain :=
  ⟨⟨6318952210, 26121388032⟩, 14,
    [⟨⟨3744564274, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨936141067, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨4675426075, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r42853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6318952210 26121388032 :=
  path (face J) hinv route8r42853 (by decide +kernel)

/-- Row (2,8), `t = 43369 + 177147z`: buyer `6395039506 + 26121388032z`. -/
def route8r43369 : Chain :=
  ⟨⟨6395039506, 26121388032⟩, 14,
    [⟨⟨5323188907, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨591465394, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨46785844, 191102976⟩, false, 18, 18⟩,
     ⟨⟨210536299, 859963392⟩, false, 17, 17⟩,
     ⟨⟨1182930868, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r43369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6395039506 26121388032 :=
  path (face J) hinv route8r43369 (by decide +kernel)

/-- Row (2,8), `t = 44203 + 177147z`: buyer `6518017810 + 26121388032z`. -/
def route8r44203 : Chain :=
  ⟨⟨6518017810, 26121388032⟩, 14,
    [⟨⟨3862529074, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨4069166482, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4822715764, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r44203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6518017810 26121388032 :=
  path (face J) hinv route8r44203 (by decide +kernel)

/-- Row (2,8), `t = 44521 + 177147z`: buyer `6564908818 + 26121388032z`. -/
def route8r44521 : Chain :=
  ⟨⟨6564908818, 26121388032⟩, 14,
    [⟨⟨1214352667, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4098440251, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r44521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6564908818 26121388032 :=
  path (face J) hinv route8r44521 (by decide +kernel)

/-- Row (2,8), `t = 45286 + 177147z`: buyer `6677712658 + 26121388032z`. -/
def route8r45286 : Chain :=
  ⟨⟨6677712658, 26121388032⟩, 14,
    [⟨⟨2344985515, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨617609332, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨16284619, 63700992⟩, false, 18, 18⟩,
     ⟨⟨439684786, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨6253294708, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨5276217403, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r45286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6677712658 26121388032 :=
  path (face J) hinv route8r45286 (by decide +kernel)

/-- Row (2,8), `t = 45688 + 177147z`: buyer `6736989970 + 26121388032z`. -/
def route8r45688 : Chain :=
  ⟨⟨6736989970, 26121388032⟩, 14,
    [⟨⟨3992290354, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2492367211, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨591450427, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨5607826228, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r45688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6736989970 26121388032 :=
  path (face J) hinv route8r45688 (by decide +kernel)

/-- Row (2,8), `t = 45752 + 177147z`: buyer `6746427154 + 26121388032z`. -/
def route8r45752 : Chain :=
  ⟨⟨6746427154, 26121388032⟩, 14,
    [⟨⟨3553673563, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨467973451, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨4991717044, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r45752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6746427154 26121388032 :=
  path (face J) hinv route8r45752 (by decide +kernel)

/-- Row (2,8), `t = 46470 + 177147z`: buyer `6852300562 + 26121388032z`. -/
def route8r46470 : Chain :=
  ⟨⟨6852300562, 26121388032⟩, 14,
    [⟨⟨6090933835, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1069464340, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2851904980, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2535026644, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5703810004, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r46470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6852300562 26121388032 :=
  path (face J) hinv route8r46470 (by decide +kernel)

/-- Row (2,8), `t = 46856 + 177147z`: buyer `6909218578 + 26121388032z`. -/
def route8r46856 : Chain :=
  ⟨⟨6909218578, 26121388032⟩, 14,
    [⟨⟨5112167284, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1917062731, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2156695570, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r46856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6909218578 26121388032 :=
  path (face J) hinv route8r46856 (by decide +kernel)

/-- Row (2,8), `t = 47141 + 177147z`: buyer `6951243538 + 26121388032z`. -/
def route8r47141 : Chain :=
  ⟨⟨6951243538, 26121388032⟩, 14,
    [⟨⟨5143261771, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3661560379, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r47141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6951243538 26121388032 :=
  path (face J) hinv route8r47141 (by decide +kernel)

/-- Row (2,8), `t = 47313 + 177147z`: buyer `6976605970 + 26121388032z`. -/
def route8r47313 : Chain :=
  ⟨⟨6976605970, 26121388032⟩, 14,
    [⟨⟨5162027572, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨645253435, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5162027563, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r47313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6976605970 26121388032 :=
  path (face J) hinv route8r47313 (by decide +kernel)

/-- Row (2,8), `t = 47356 + 177147z`: buyer `6982946578 + 26121388032z`. -/
def route8r47356 : Chain :=
  ⟨⟨6982946578, 26121388032⟩, 14,
    [⟨⟨1226086642, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2583359506, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r47356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6982946578 26121388032 :=
  path (face J) hinv route8r47356 (by decide +kernel)

/-- Row (2,8), `t = 47635 + 177147z`: buyer `7024086802 + 26121388032z`. -/
def route8r47635 : Chain :=
  ⟨⟨7024086802, 26121388032⟩, 14,
    [⟨⟨1644413554, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2598579442, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5549895739, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r47635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7024086802 26121388032 :=
  path (face J) hinv route8r47635 (by decide +kernel)

/-- Row (2,8), `t = 47886 + 177147z`: buyer `7061098258 + 26121388032z`. -/
def route8r47886 : Chain :=
  ⟨⟨7061098258, 26121388032⟩, 14,
    [⟨⟨5224543858, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1306135963, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r47886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7061098258 26121388032 :=
  path (face J) hinv route8r47886 (by decide +kernel)

/-- Row (2,8), `t = 49524 + 177147z`: buyer `7302631186 + 26121388032z`. -/
def route8r49524 : Chain :=
  ⟨⟨7302631186, 26121388032⟩, 14,
    [⟨⟨5403255346, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2279498347, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r49524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7302631186 26121388032 :=
  path (face J) hinv route8r49524 (by decide +kernel)

/-- Row (2,8), `t = 49581 + 177147z`: buyer `7311036178 + 26121388032z`. -/
def route8r49581 : Chain :=
  ⟨⟨7311036178, 26121388032⟩, 14,
    [⟨⟨4332465883, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨2704737115, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1711591444, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2567387188, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r49581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7311036178 26121388032 :=
  path (face J) hinv route8r49581 (by decide +kernel)

/-- Row (2,8), `t = 49589 + 177147z`: buyer `7312215826 + 26121388032z`. -/
def route8r49589 : Chain :=
  ⟨⟨7312215826, 26121388032⟩, 14,
    [⟨⟨3851702164, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨5410347067, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r49589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7312215826 26121388032 :=
  path (face J) hinv route8r49589 (by decide +kernel)

/-- Row (2,8), `t = 50310 + 177147z`: buyer `7418531602 + 26121388032z`. -/
def route8r50310 : Chain :=
  ⟨⟨7418531602, 26121388032⟩, 14,
    [⟨⟨4396166875, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨5489010667, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨514594747, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2605135924, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r50310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7418531602 26121388032 :=
  path (face J) hinv route8r50310 (by decide +kernel)

/-- Row (2,8), `t = 50598 + 177147z`: buyer `7460998930 + 26121388032z`. -/
def route8r50598 : Chain :=
  ⟨⟨7460998930, 26121388032⟩, 14,
    [⟨⟨5520432475, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5895110260, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r50598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7460998930 26121388032 :=
  path (face J) hinv route8r50598 (by decide +kernel)

/-- Row (2,8), `t = 51162 + 177147z`: buyer `7544164114 + 26121388032z`. -/
def route8r51162 : Chain :=
  ⟨⟨7544164114, 26121388032⟩, 14,
    [⟨⟨5581966834, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2093237524, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1395491707, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r51162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7544164114 26121388032 :=
  path (face J) hinv route8r51162 (by decide +kernel)

/-- Row (2,8), `t = 51201 + 177147z`: buyer `7549914898 + 26121388032z`. -/
def route8r51201 : Chain :=
  ⟨⟨7549914898, 26121388032⟩, 14,
    [⟨⟨4474023643, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨883757755, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨196390612, 679477248⟩, true, 23, 23⟩,
     ⟨⟨2793110932, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r51201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7549914898 26121388032 :=
  path (face J) hinv route8r51201 (by decide +kernel)

/-- Row (2,8), `t = 51420 + 177147z`: buyer `7582207762 + 26121388032z`. -/
def route8r51420 : Chain :=
  ⟨⟨7582207762, 26121388032⟩, 14,
    [⟨⟨1497720052, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨631850644, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨2805057748, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4207586644, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r51420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7582207762 26121388032 :=
  path (face J) hinv route8r51420 (by decide +kernel)

/-- Row (2,8), `t = 52009 + 177147z`: buyer `7669059346 + 26121388032z`. -/
def route8r52009 : Chain :=
  ⟨⟨7669059346, 26121388032⟩, 14,
    [⟨⟨1795408498, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2837188756, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5386225492, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6059503675, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r52009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7669059346 26121388032 :=
  path (face J) hinv route8r52009 (by decide +kernel)

/-- Row (2,8), `t = 52236 + 177147z`: buyer `7702531858 + 26121388032z`. -/
def route8r52236 : Chain :=
  ⟨⟨7702531858, 26121388032⟩, 14,
    [⟨⟨5699143963, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4808652715, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r52236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7702531858 26121388032 :=
  path (face J) hinv route8r52236 (by decide +kernel)

/-- Row (2,8), `t = 52254 + 177147z`: buyer `7705186066 + 26121388032z`. -/
def route8r52254 : Chain :=
  ⟨⟨7705186066, 26121388032⟩, 14,
    [⟨⟨1425276955, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r52254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7705186066 26121388032 :=
  path (face J) hinv route8r52254 (by decide +kernel)

/-- Row (2,8), `t = 52482 + 177147z`: buyer `7738806034 + 26121388032z`. -/
def route8r52482 : Chain :=
  ⟨⟨7738806034, 26121388032⟩, 14,
    [⟨⟨6878938699, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨715747924, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨715749076, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5725983412, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r52482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7738806034 26121388032 :=
  path (face J) hinv route8r52482 (by decide +kernel)

/-- Row (2,8), `t = 52800 + 177147z`: buyer `7785697042 + 26121388032z`. -/
def route8r52800 : Chain :=
  ⟨⟨7785697042, 26121388032⟩, 14,
    [⟨⟨3240381556, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5760678322, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1440169579, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r52800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7785697042 26121388032 :=
  path (face J) hinv route8r52800 (by decide +kernel)

/-- Row (2,8), `t = 52856 + 177147z`: buyer `7793954578 + 26121388032z`. -/
def route8r52856 : Chain :=
  ⟨⟨7793954578, 26121388032⟩, 14,
    [⟨⟨5766788116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨456162004, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨72166258, 241864704⟩, true, 12, 12⟩,
     ⟨⟨2432863666, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3649295602, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r52856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7793954578 26121388032 :=
  path (face J) hinv route8r52856 (by decide +kernel)

/-- Row (2,8), `t = 52973 + 177147z`: buyer `7811206930 + 26121388032z`. -/
def route8r52973 : Chain :=
  ⟨⟨7811206930, 26121388032⟩, 14,
    [⟨⟨1444888306, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4876498027, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r52973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7811206930 26121388032 :=
  path (face J) hinv route8r52973 (by decide +kernel)

/-- Row (2,8), `t = 53491 + 177147z`: buyer `7887589138 + 26121388032z`. -/
def route8r53491 : Chain :=
  ⟨⟨7887589138, 26121388032⟩, 14,
    [⟨⟨4674126898, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨5836068811, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5836068820, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r53491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7887589138 26121388032 :=
  path (face J) hinv route8r53491 (by decide +kernel)

/-- Row (2,8), `t = 53700 + 177147z`: buyer `7918407442 + 26121388032z`. -/
def route8r53700 : Chain :=
  ⟨⟨7918407442, 26121388032⟩, 14,
    [⟨⟨2929435723, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨77240980, 254803968⟩, false, 20, 20⟩,
     ⟨⟨5858871346, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3295615186, 10871635968⟩, false, 27, 27⟩], 14⟩

theorem row8r53700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7918407442 26121388032 :=
  path (face J) hinv route8r53700 (by decide +kernel)

/-- Row (2,8), `t = 54064 + 177147z`: buyer `7972081426 + 26121388032z`. -/
def route8r54064 : Chain :=
  ⟨⟨7972081426, 26121388032⟩, 14,
    [⟨⟨3149464267, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6635908018, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5898585106, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r54064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7972081426 26121388032 :=
  path (face J) hinv route8r54064 (by decide +kernel)

/-- Row (2,8), `t = 54243 + 177147z`: buyer `7998476050 + 26121388032z`. -/
def route8r54243 : Chain :=
  ⟨⟨7998476050, 26121388032⟩, 14,
    [⟨⟨1479528658, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6657878962, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨6319783540, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r54243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7998476050 26121388032 :=
  path (face J) hinv route8r54243 (by decide +kernel)

/-- Row (2,8), `t = 54558 + 177147z`: buyer `8044924690 + 26121388032z`. -/
def route8r54558 : Chain :=
  ⟨⟨8044924690, 26121388032⟩, 14,
    [⟨⟨3348271252, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨372030139, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1883402578, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r54558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8044924690 26121388032 :=
  path (face J) hinv route8r54558 (by decide +kernel)

/-- Row (2,8), `t = 54601 + 177147z`: buyer `8051265298 + 26121388032z`. -/
def route8r54601 : Chain :=
  ⟨⟨8051265298, 26121388032⟩, 14,
    [⟨⟨5957173675, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7539547924, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1413665236, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨6361493563, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r54601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8051265298 26121388032 :=
  path (face J) hinv route8r54601 (by decide +kernel)

/-- Row (2,8), `t = 55160 + 177147z`: buyer `8133693202 + 26121388032z`. -/
def route8r55160 : Chain :=
  ⟨⟨8133693202, 26121388032⟩, 14,
    [⟨⟨3009081259, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4284414523, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r55160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8133693202 26121388032 :=
  path (face J) hinv route8r55160 (by decide +kernel)

/-- Row (2,8), `t = 55402 + 177147z`: buyer `8169377554 + 26121388032z`. -/
def route8r55402 : Chain :=
  ⟨⟨8169377554, 26121388032⟩, 14,
    [⟨⟨2151605611, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨806852116, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨6044565556, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r55402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8169377554 26121388032 :=
  path (face J) hinv route8r55402 (by decide +kernel)

/-- Row (2,8), `t = 55948 + 177147z`: buyer `8249888530 + 26121388032z`. -/
def route8r55948 : Chain :=
  ⟨⟨8249888530, 26121388032⟩, 14,
    [⟨⟨4888822834, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨3433576564, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2575182484, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3052068139, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6104136052, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r55948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8249888530 26121388032 :=
  path (face J) hinv route8r55948 (by decide +kernel)

/-- Row (2,8), `t = 56132 + 177147z`: buyer `8277020434 + 26121388032z`. -/
def route8r56132 : Chain :=
  ⟨⟨8277020434, 26121388032⟩, 14,
    [⟨⟨6124211092, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1937738674, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨4359911995, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r56132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8277020434 26121388032 :=
  path (face J) hinv route8r56132 (by decide +kernel)

/-- Row (2,8), `t = 56169 + 177147z`: buyer `8282476306 + 26121388032z`. -/
def route8r56169 : Chain :=
  ⟨⟨8282476306, 26121388032⟩, 14,
    [⟨⟨4908134107, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3064123954, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨204505588, 644972544⟩, false, 15, 15⟩,
     ⟨⟨5170709179, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r56169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8282476306 26121388032 :=
  path (face J) hinv route8r56169 (by decide +kernel)

/-- Row (2,8), `t = 56494 + 177147z`: buyer `8330399506 + 26121388032z`. -/
def route8r56494 : Chain :=
  ⟨⟨8330399506, 26121388032⟩, 14,
    [⟨⟨3291022027, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2342924884, 7346640384⟩, false, 9, 9⟩,
     ⟨⟨4622779954, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1155694987, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6163706548, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r56494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8330399506 26121388032 :=
  path (face J) hinv route8r56494 (by decide +kernel)

/-- Row (2,8), `t = 56806 + 177147z`: buyer `8376405778 + 26121388032z`. -/
def route8r56806 : Chain :=
  ⟨⟨8376405778, 26121388032⟩, 14,
    [⟨⟨3486232594, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6197746834, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨774718354, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2324155060, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r56806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8376405778 26121388032 :=
  path (face J) hinv route8r56806 (by decide +kernel)

/-- Row (2,8), `t = 56850 + 177147z`: buyer `8382893842 + 26121388032z`. -/
def route8r56850 : Chain :=
  ⟨⟨8382893842, 26121388032⟩, 14,
    [⟨⟨7850099035, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨58214539, 181398528⟩, false, 10, 10⟩,
     ⟨⟨1550636587, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4651910578, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6202547380, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r56850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8382893842 26121388032 :=
  path (face J) hinv route8r56850 (by decide +kernel)

/-- Row (2,8), `t = 57307 + 177147z`: buyer `8450281234 + 26121388032z`. -/
def route8r57307 : Chain :=
  ⟨⟨8450281234, 26121388032⟩, 14,
    [⟨⟨1669191355, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1172326411, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨6252407668, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r57307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8450281234 26121388032 :=
  path (face J) hinv route8r57307 (by decide +kernel)

/-- Row (2,8), `t = 57429 + 177147z`: buyer `8468270866 + 26121388032z`. -/
def route8r57429 : Chain :=
  ⟨⟨8468270866, 26121388032⟩, 14,
    [⟨⟨2643349906, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨330418747, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨139395403, 429981696⟩, false, 16, 16⟩,
     ⟨⟨6265718290, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r57429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8468270866 26121388032 :=
  path (face J) hinv route8r57429 (by decide +kernel)

/-- Row (2,8), `t = 58215 + 177147z`: buyer `8584171282 + 26121388032z`. -/
def route8r58215 : Chain :=
  ⟨⟨8584171282, 26121388032⟩, 14,
    [⟨⟨7630374475, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2260851634, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨396967051, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨6351473620, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r58215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8584171282 26121388032 :=
  path (face J) hinv route8r58215 (by decide +kernel)

/-- Row (2,8), `t = 58299 + 177147z`: buyer `8596557586 + 26121388032z`. -/
def route8r58299 : Chain :=
  ⟨⟨8596557586, 26121388032⟩, 14,
    [⟨⟨2683394290, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨596309842, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨3180319156, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7253345458, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r58299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8596557586 26121388032 :=
  path (face J) hinv route8r58299 (by decide +kernel)

/-- Row (2,8), `t = 58329 + 177147z`: buyer `8600981266 + 26121388032z`. -/
def route8r58329 : Chain :=
  ⟨⟨8600981266, 26121388032⟩, 14,
    [⟨⟨5096877787, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3181955707, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3020372020, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r58329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8600981266 26121388032 :=
  path (face J) hinv route8r58329 (by decide +kernel)

/-- Row (2,8), `t = 58570 + 177147z`: buyer `8636518162 + 26121388032z`. -/
def route8r58570 : Chain :=
  ⟨⟨8636518162, 26121388032⟩, 14,
    [⟨⟨2021900914, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨399387835, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3594490516, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1198163476, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨6065702740, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6823915579, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r58570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8636518162 26121388032 :=
  path (face J) hinv route8r58570 (by decide +kernel)

/-- Row (2,8), `t = 58845 + 177147z`: buyer `8677068562 + 26121388032z`. -/
def route8r58845 : Chain :=
  ⟨⟨8677068562, 26121388032⟩, 14,
    [⟨⟨7712949835, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨142832404, 429981696⟩, true, 16, 16⟩,
     ⟨⟨3210104404, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r58845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8677068562 26121388032 :=
  path (face J) hinv route8r58845 (by decide +kernel)

/-- Row (2,8), `t = 58984 + 177147z`: buyer `8697564946 + 26121388032z`. -/
def route8r58984 : Chain :=
  ⟨⟨8697564946, 26121388032⟩, 14,
    [⟨⟨4581433387, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6435374194, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r58984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8697564946 26121388032 :=
  path (face J) hinv route8r58984 (by decide +kernel)

/-- Row (2,8), `t = 59058 + 177147z`: buyer `8708476690 + 26121388032z`. -/
def route8r59058 : Chain :=
  ⟨⟨8708476690, 26121388032⟩, 14,
    [⟨⟨6443447851, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨42473899, 127401984⟩, true, 19, 19⟩,
     ⟨⟨3058120756, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r59058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8708476690 26121388032 :=
  path (face J) hinv route8r59058 (by decide +kernel)

/-- Row (2,8), `t = 59251 + 177147z`: buyer `8736935698 + 26121388032z`. -/
def route8r59251 : Chain :=
  ⟨⟨8736935698, 26121388032⟩, 14,
    [⟨⟨1725814459, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨6464504818, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r59251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8736935698 26121388032 :=
  path (face J) hinv route8r59251 (by decide +kernel)

/-- Row (2,8), `t = 59898 + 177147z`: buyer `8832339730 + 26121388032z`. -/
def route8r59898 : Chain :=
  ⟨⟨8832339730, 26121388032⟩, 14,
    [⟨⟨7850968651, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1633773691, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r59898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8832339730 26121388032 :=
  path (face J) hinv route8r59898 (by decide +kernel)

/-- Row (2,8), `t = 60242 + 177147z`: buyer `8883064594 + 26121388032z`. -/
def route8r60242 : Chain :=
  ⟨⟨8883064594, 26121388032⟩, 14,
    [⟨⟨6572626363, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5545653490, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r60242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8883064594 26121388032 :=
  path (face J) hinv route8r60242 (by decide +kernel)

/-- Row (2,8), `t = 60349 + 177147z`: buyer `8898842386 + 26121388032z`. -/
def route8r60349 : Chain :=
  ⟨⟨8898842386, 26121388032⟩, 14,
    [⟨⟨1171864018, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨6584300434, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r60349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8898842386 26121388032 :=
  path (face J) hinv route8r60349 (by decide +kernel)

/-- Row (2,8), `t = 60483 + 177147z`: buyer `8918601490 + 26121388032z`. -/
def route8r60483 : Chain :=
  ⟨⟨8918601490, 26121388032⟩, 14,
    [⟨⟨7927645771, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨195744340, 573308928⟩, true, 18, 18⟩,
     ⟨⟨3299460148, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r60483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8918601490 26121388032 :=
  path (face J) hinv route8r60483 (by decide +kernel)

/-- Row (2,8), `t = 60512 + 177147z`: buyer `8922877714 + 26121388032z`. -/
def route8r60512 : Chain :=
  ⟨⟨8922877714, 26121388032⟩, 14,
    [⟨⟨6602084299, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3301042123, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6266822203, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r60512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8922877714 26121388032 :=
  path (face J) hinv route8r60512 (by decide +kernel)

/-- Row (2,8), `t = 60672 + 177147z`: buyer `8946470674 + 26121388032z`. -/
def route8r60672 : Chain :=
  ⟨⟨8946470674, 26121388032⟩, 14,
    [⟨⟨7952418379, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1241163892, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨6619540852, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r60672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8946470674 26121388032 :=
  path (face J) hinv route8r60672 (by decide +kernel)

/-- Row (2,8), `t = 60990 + 177147z`: buyer `8993361682 + 26121388032z`. -/
def route8r60990 : Chain :=
  ⟨⟨8993361682, 26121388032⟩, 14,
    [⟨⟨1663558939, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5614511419, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r60990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8993361682 26121388032 :=
  path (face J) hinv route8r60990 (by decide +kernel)

/-- Row (2,8), `t = 61414 + 177147z`: buyer `9055883026 + 26121388032z`. -/
def route8r61414 : Chain :=
  ⟨⟨9055883026, 26121388032⟩, 14,
    [⟨⟨4770177067, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6543451, 18874368⟩, false, 21, 21⟩,
     ⟨⟨6700495627, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5653543186, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r61414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9055883026 26121388032 :=
  path (face J) hinv route8r61414 (by decide +kernel)

/-- Row (2,8), `t = 62308 + 177147z`: buyer `9187708690 + 26121388032z`. -/
def route8r62308 : Chain :=
  ⟨⟨9187708690, 26121388032⟩, 14,
    [⟨⟨2419808050, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1699508530, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7647788404, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r62308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9187708690 26121388032 :=
  path (face J) hinv route8r62308 (by decide +kernel)

/-- Row (2,8), `t = 62598 + 177147z`: buyer `9230470930 + 26121388032z`. -/
def route8r62598 : Chain :=
  ⟨⟨9230470930, 26121388032⟩, 14,
    [⟨⟨1823302900, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨6829674139, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r62598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9230470930 26121388032 :=
  path (face J) hinv route8r62598 (by decide +kernel)

/-- Row (2,8), `t = 62782 + 177147z`: buyer `9257602834 + 26121388032z`. -/
def route8r62782 : Chain :=
  ⟨⟨9257602834, 26121388032⟩, 14,
    [⟨⟨3250955179, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨45152155, 127401984⟩, true, 19, 19⟩,
     ⟨⟨6849749170, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7314649147, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r62782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9257602834 26121388032 :=
  path (face J) hinv route8r62782 (by decide +kernel)

/-- Row (2,8), `t = 62936 + 177147z`: buyer `9280311058 + 26121388032z`. -/
def route8r62936 : Chain :=
  ⟨⟨9280311058, 26121388032⟩, 14,
    [⟨⟨1716637780, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨628651, 1769472⟩, false, 16, 16⟩,
     ⟨⟨1629464788, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4888394299, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r62936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9280311058 26121388032 :=
  path (face J) hinv route8r62936 (by decide +kernel)

/-- Row (2,8), `t = 63791 + 177147z`: buyer `9406385938 + 26121388032z`. -/
def route8r63791 : Chain :=
  ⟨⟨9406385938, 26121388032⟩, 14,
    [⟨⟨6959834587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4404270322, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r63791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9406385938 26121388032 :=
  path (face J) hinv route8r63791 (by decide +kernel)

/-- Row (2,8), `t = 63948 + 177147z`: buyer `9429536530 + 26121388032z`. -/
def route8r63948 : Chain :=
  ⟨⟨9429536530, 26121388032⟩, 14,
    [⟨⟨8381810251, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨155218708, 429981696⟩, true, 16, 16⟩,
     ⟨⟨6976963828, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r63948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9429536530 26121388032 :=
  path (face J) hinv route8r63948 (by decide +kernel)

/-- Row (2,8), `t = 64157 + 177147z`: buyer `9460354834 + 26121388032z`. -/
def route8r64157 : Chain :=
  ⟨⟨9460354834, 26121388032⟩, 14,
    [⟨⟨3499883227, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6644309563, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r64157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9460354834 26121388032 :=
  path (face J) hinv route8r64157 (by decide +kernel)

/-- Row (2,8), `t = 64206 + 177147z`: buyer `9467580178 + 26121388032z`. -/
def route8r64206 : Chain :=
  ⟨⟨9467580178, 26121388032⟩, 14,
    [⟨⟨1751278132, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨738820468, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨2662756948, 7346640384⟩, true, 9, 9⟩,
     ⟨⟨7480557172, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r64206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9467580178 26121388032 :=
  path (face J) hinv route8r64206 (by decide +kernel)

/-- Row (2,8), `t = 64969 + 177147z`: buyer `9580089106 + 26121388032z`. -/
def route8r64969 : Chain :=
  ⟨⟨9580089106, 26121388032⟩, 14,
    [⟨⟨3364201387, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3544179220, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7088358475, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7569453115, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r64969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9580089106 26121388032 :=
  path (face J) hinv route8r64969 (by decide +kernel)

/-- Row (2,8), `t = 65073 + 177147z`: buyer `9595424530 + 26121388032z`. -/
def route8r65073 : Chain :=
  ⟨⟨9595424530, 26121388032⟩, 14,
    [⟨⟨8529266251, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨631797499, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨887463154, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7099705234, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r65073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9595424530 26121388032 :=
  path (face J) hinv route8r65073 (by decide +kernel)

/-- Row (2,8), `t = 65131 + 177147z`: buyer `9603976978 + 26121388032z`. -/
def route8r65131 : Chain :=
  ⟨⟨9603976978, 26121388032⟩, 14,
    [⟨⟨2248393330, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨888254155, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨124910731, 339738624⟩, false, 22, 22⟩,
     ⟨⟨124910740, 339738624⟩, false, 22, 22⟩,
     ⟨⟨7994287387, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7588327483, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r65131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9603976978 26121388032 :=
  path (face J) hinv route8r65131 (by decide +kernel)

/-- Row (2,8), `t = 65586 + 177147z`: buyer `9671069458 + 26121388032z`. -/
def route8r65586 : Chain :=
  ⟨⟨9671069458, 26121388032⟩, 14,
    [⟨⟨8596506187, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨212259412, 573308928⟩, true, 18, 18⟩,
     ⟨⟨7155675316, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r65586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9671069458 26121388032 :=
  path (face J) hinv route8r65586 (by decide +kernel)

/-- Row (2,8), `t = 65598 + 177147z`: buyer `9672838930 + 26121388032z`. -/
def route8r65598 : Chain :=
  ⟨⟨9672838930, 26121388032⟩, 14,
    [⟨⟨9058058587, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨268689970, 725594112⟩, false, 12, 12⟩,
     ⟨⟨7156984555, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r65598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9672838930 26121388032 :=
  path (face J) hinv route8r65598 (by decide +kernel)

/-- Row (2,8), `t = 66684 + 177147z`: buyer `9832976146 + 26121388032z`. -/
def route8r66684 : Chain :=
  ⟨⟨9832976146, 26121388032⟩, 14,
    [⟨⟨8740423243, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3637735444, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨575501140, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨7275470932, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r66684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9832976146 26121388032 :=
  path (face J) hinv route8r66684 (by decide +kernel)

/-- Row (2,8), `t = 67067 + 177147z`: buyer `9889451794 + 26121388032z`. -/
def route8r67067 : Chain :=
  ⟨⟨9889451794, 26121388032⟩, 14,
    [⟨⟨7317257563, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5209258555, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r67067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9889451794 26121388032 :=
  path (face J) hinv route8r67067 (by decide +kernel)

/-- Row (2,8), `t = 67503 + 177147z`: buyer `9953742610 + 26121388032z`. -/
def route8r67503 : Chain :=
  ⟨⟨9953742610, 26121388032⟩, 14,
    [⟨⟨8847771211, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨230150827, 603979776⟩, false, 26, 26⟩,
     ⟨⟨9321110164, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨6214073266, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨7364826676, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r67503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9953742610 26121388032 :=
  path (face J) hinv route8r67503 (by decide +kernel)

/-- Row (2,8), `t = 68058 + 177147z`: buyer `10035580690 + 26121388032z`. -/
def route8r68058 : Chain :=
  ⟨⟨10035580690, 26121388032⟩, 14,
    [⟨⟨1762077268, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨587359090, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨7048309042, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨1982336923, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7425379099, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r68058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10035580690 26121388032 :=
  path (face J) hinv route8r68058 (by decide +kernel)

/-- Row (2,8), `t = 69432 + 177147z`: buyer `10238185234 + 26121388032z`. -/
def route8r69432 : Chain :=
  ⟨⟨10238185234, 26121388032⟩, 14,
    [⟨⟨7575287275, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨284394034, 725594112⟩, false, 12, 12⟩,
     ⟨⟨4793736475, 12230590464⟩, true, 24, 24⟩], 14⟩

theorem row8r69432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10238185234 26121388032 :=
  path (face J) hinv route8r69432 (by decide +kernel)

/-- Row (2,8), `t = 69534 + 177147z`: buyer `10253225746 + 26121388032z`. -/
def route8r69534 : Chain :=
  ⟨⟨10253225746, 26121388032⟩, 14,
    [⟨⟨6075985627, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3793207915, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨253166068, 644972544⟩, false, 15, 15⟩,
     ⟨⟨8534717803, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r69534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10253225746 26121388032 :=
  path (face J) hinv route8r69534 (by decide +kernel)

/-- Row (2,8), `t = 69642 + 177147z`: buyer `10269150994 + 26121388032z`. -/
def route8r69642 : Chain :=
  ⟨⟨10269150994, 26121388032⟩, 14,
    [⟨⟨6085422811, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1899549748, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨21129940, 53747712⟩, false, 13, 13⟩,
     ⟨⟨3205490203, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r69642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10269150994 26121388032 :=
  path (face J) hinv route8r69642 (by decide +kernel)

/-- Row (2,8), `t = 69993 + 177147z`: buyer `10320908050 + 26121388032z`. -/
def route8r69993 : Chain :=
  ⟨⟨10320908050, 26121388032⟩, 14,
    [⟨⟨6116093659, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1909123579, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3624351796, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r69993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10320908050 26121388032 :=
  path (face J) hinv route8r69993 (by decide +kernel)

/-- Row (2,8), `t = 70785 + 177147z`: buyer `10437693202 + 26121388032z`. -/
def route8r70785 : Chain :=
  ⟨⟨10437693202, 26121388032⟩, 14,
    [⟨⟨8688267307, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7722904276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2896089202, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8688267595, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3665362708, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7722904267, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r70785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10437693202 26121388032 :=
  path (face J) hinv route8r70785 (by decide +kernel)

/-- Row (2,8), `t = 71958 + 177147z`: buyer `10610659090 + 26121388032z`. -/
def route8r71958 : Chain :=
  ⟨⟨10610659090, 26121388032⟩, 14,
    [⟨⟨9431696971, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨61335019, 150994944⟩, true, 24, 24⟩,
     ⟨⟨7452205012, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨8832242971, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r71958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10610659090 26121388032 :=
  path (face J) hinv route8r71958 (by decide +kernel)

/-- Row (2,8), `t = 72049 + 177147z`: buyer `10624077586 + 26121388032z`. -/
def route8r72049 : Chain :=
  ⟨⟨10624077586, 26121388032⟩, 14,
    [⟨⟨2098583227, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨122825170, 301989888⟩, true, 25, 25⟩,
     ⟨⟨9948838996, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r72049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10624077586 26121388032 :=
  path (face J) hinv route8r72049 (by decide +kernel)

/-- Row (2,8), `t = 72073 + 177147z`: buyer `10627616530 + 26121388032z`. -/
def route8r72073 : Chain :=
  ⟨⟨10627616530, 26121388032⟩, 14,
    [⟨⟨7863429547, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8397129106, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r72073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10627616530 26121388032 :=
  path (face J) hinv route8r72073 (by decide +kernel)

/-- Row (2,8), `t = 72088 + 177147z`: buyer `10629828370 + 26121388032z`. -/
def route8r72088 : Chain :=
  ⟨⟨10629828370, 26121388032⟩, 14,
    [⟨⟨7865066098, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5599251154, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r72088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10629828370 26121388032 :=
  path (face J) hinv route8r72088 (by decide +kernel)

/-- Row (2,8), `t = 72561 + 177147z`: buyer `10699575058 + 26121388032z`. -/
def route8r72561 : Chain :=
  ⟨⟨10699575058, 26121388032⟩, 14,
    [⟨⟨2113496308, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3958336018, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r72561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10699575058 26121388032 :=
  path (face J) hinv route8r72561 (by decide +kernel)

/-- Row (2,8), `t = 73071 + 177147z`: buyer `10774777618 + 26121388032z`. -/
def route8r73071 : Chain :=
  ⟨⟨10774777618, 26121388032⟩, 14,
    [⟨⟨6385053403, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1261245115, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3986157403, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r73071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10774777618 26121388032 :=
  path (face J) hinv route8r73071 (by decide +kernel)

/-- Row (2,8), `t = 73142 + 177147z`: buyer `10785246994 + 26121388032z`. -/
def route8r73142 : Chain :=
  ⟨⟨10785246994, 26121388032⟩, 14,
    [⟨⟨3990030580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨157808827, 382205952⟩, false, 19, 19⟩,
     ⟨⟨5681117755, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r73142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10785246994 26121388032 :=
  path (face J) hinv route8r73142 (by decide +kernel)

/-- Row (2,8), `t = 73309 + 177147z`: buyer `10809872146 + 26121388032z`. -/
def route8r73309 : Chain :=
  ⟨⟨10809872146, 26121388032⟩, 14,
    [⟨⟨6405850162, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨7998281236, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1999570132, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3999140722, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8998066612, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r73309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10809872146 26121388032 :=
  path (face J) hinv route8r73309 (by decide +kernel)

/-- Row (2,8), `t = 73542 + 177147z`: buyer `10844229394 + 26121388032z`. -/
def route8r73542 : Chain :=
  ⟨⟨10844229394, 26121388032⟩, 14,
    [⟨⟨9639315019, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨423124939, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨357011668, 859963392⟩, false, 17, 17⟩,
     ⟨⟨8023702546, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r73542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10844229394 26121388032 :=
  path (face J) hinv route8r73542 (by decide +kernel)

/-- Row (2,8), `t = 73782 + 177147z`: buyer `10879618834 + 26121388032z`. -/
def route8r73782 : Chain :=
  ⟨⟨10879618834, 26121388032⟩, 14,
    [⟨⟨8049887380, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10188138763, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1208846539, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨7641104050, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨5094069355, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r73782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10879618834 26121388032 :=
  path (face J) hinv route8r73782 (by decide +kernel)

/-- Row (2,8), `t = 73898 + 177147z`: buyer `10896723730 + 26121388032z`. -/
def route8r73898 : Chain :=
  ⟨⟨10896723730, 26121388032⟩, 14,
    [⟨⟨3401385490, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8062543378, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r73898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10896723730 26121388032 :=
  path (face J) hinv route8r73898 (by decide +kernel)

/-- Row (2,8), `t = 74768 + 177147z`: buyer `11025010450 + 26121388032z`. -/
def route8r74768 : Chain :=
  ⟨⟨11025010450, 26121388032⟩, 14,
    [⟨⟨764762194, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2039365819, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨90740827, 214990848⟩, true, 15, 15⟩,
     ⟨⟨10324289620, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r74768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11025010450 26121388032 :=
  path (face J) hinv route8r74768 (by decide +kernel)

/-- Row (2,8), `t = 75592 + 177147z`: buyer `11146514194 + 26121388032z`. -/
def route8r75592 : Chain :=
  ⟨⟨11146514194, 26121388032⟩, 14,
    [⟨⟨7828553179, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4123682290, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨81547435, 191102976⟩, false, 18, 18⟩,
     ⟨⟨8247364660, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r75592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11146514194 26121388032 :=
  path (face J) hinv route8r75592 (by decide +kernel)

/-- Row (2,8), `t = 75961 + 177147z`: buyer `11200925458 + 26121388032z`. -/
def route8r75961 : Chain :=
  ⟨⟨11200925458, 26121388032⟩, 14,
    [⟨⟨4143811924, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1138132, 2654208⟩, false, 15, 15⟩,
     ⟨⟨655563988, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨8850113938, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r75961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11200925458 26121388032 :=
  path (face J) hinv route8r75961 (by decide +kernel)

/-- Row (2,8), `t = 76527 + 177147z`: buyer `11284385554 + 26121388032z`. -/
def route8r76527 : Chain :=
  ⟨⟨11284385554, 26121388032⟩, 14,
    [⟨⟨6687043291, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1043672050, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨61917067, 143327232⟩, false, 16, 16⟩,
     ⟨⟨5159755, 11943936⟩, true, 14, 14⟩,
     ⟨⟨3522393172, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r76527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11284385554 26121388032 :=
  path (face J) hinv route8r76527 (by decide +kernel)

/-- Row (2,8), `t = 76554 + 177147z`: buyer `11288366866 + 26121388032z`. -/
def route8r76554 : Chain :=
  ⟨⟨11288366866, 26121388032⟩, 14,
    [⟨⟨6689402587, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨4698181234, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4176161074, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3964090420, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r76554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11288366866 26121388032 :=
  path (face J) hinv route8r76554 (by decide +kernel)

/-- Row (2,8), `t = 76684 + 177147z`: buyer `11307536146 + 26121388032z`. -/
def route8r76684 : Chain :=
  ⟨⟨11307536146, 26121388032⟩, 14,
    [⟨⟨6700762162, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1323607348, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨8366505652, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r76684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11307536146 26121388032 :=
  path (face J) hinv route8r76684 (by decide +kernel)

/-- Row (2,8), `t = 77828 + 177147z`: buyer `11476225810 + 26121388032z`. -/
def route8r77828 : Chain :=
  ⟨⟨11476225810, 26121388032⟩, 14,
    [⟨⟨6045090139, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4245659956, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9552735028, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r77828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11476225810 26121388032 :=
  path (face J) hinv route8r77828 (by decide +kernel)

/-- Row (2,8), `t = 78423 + 177147z`: buyer `11563962130 + 26121388032z`. -/
def route8r78423 : Chain :=
  ⟨⟨11563962130, 26121388032⟩, 14,
    [⟨⟨8556236596, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1804831156, 4076863488⟩, false, 24, 24⟩], 14⟩

theorem row8r78423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11563962130 26121388032 :=
  path (face J) hinv route8r78423 (by decide +kernel)

/-- Row (2,8), `t = 79141 + 177147z`: buyer `11669835538 + 26121388032z`. -/
def route8r79141 : Chain :=
  ⟨⟨11669835538, 26121388032⟩, 14,
    [⟨⟨6915458098, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨8634572875, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨28458676, 63700992⟩, false, 18, 18⟩,
     ⟨⟨8634572884, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r79141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11669835538 26121388032 :=
  path (face J) hinv route8r79141 (by decide +kernel)

/-- Row (2,8), `t = 79521 + 177147z`: buyer `11725868818 + 26121388032z`. -/
def route8r79521 : Chain :=
  ⟨⟨11725868818, 26121388032⟩, 14,
    [⟨⟨9760536235, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8676032203, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r79521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11725868818 26121388032 :=
  path (face J) hinv route8r79521 (by decide +kernel)

/-- Row (2,8), `t = 79691 + 177147z`: buyer `11750936338 + 26121388032z`. -/
def route8r79691 : Chain :=
  ⟨⟨11750936338, 26121388032⟩, 14,
    [⟨⟨5502038779, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2173644946, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨271705618, 603979776⟩, false, 26, 26⟩,
     ⟨⟨9781402267, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r79691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11750936338 26121388032 :=
  path (face J) hinv route8r79691 (by decide +kernel)

/-- Row (2,8), `t = 80189 + 177147z`: buyer `11824369426 + 26121388032z`. -/
def route8r80189 : Chain :=
  ⟨⟨11824369426, 26121388032⟩, 14,
    [⟨⟨8748913330, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6228474427, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r80189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11824369426 26121388032 :=
  path (face J) hinv route8r80189 (by decide +kernel)

/-- Row (2,8), `t = 80539 + 177147z`: buyer `11875979026 + 26121388032z`. -/
def route8r80539 : Chain :=
  ⟨⟨11875979026, 26121388032⟩, 14,
    [⟨⟨3707057620, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨24436171, 53747712⟩, false, 13, 13⟩,
     ⟨⟨1098387442, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨8787099538, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r80539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11875979026 26121388032 :=
  path (face J) hinv route8r80539 (by decide +kernel)

/-- Row (2,8), `t = 80675 + 177147z`: buyer `11896033042 + 26121388032z`. -/
def route8r80675 : Chain :=
  ⟨⟨11896033042, 26121388032⟩, 14,
    [⟨⟨2200484404, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨68765131, 150994944⟩, true, 24, 24⟩,
     ⟨⟨1650363211, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨9902179540, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6266223163, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r80675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11896033042 26121388032 :=
  path (face J) hinv route8r80675 (by decide +kernel)

/-- Row (2,8), `t = 82263 + 177147z`: buyer `12130193170 + 26121388032z`. -/
def route8r82263 : Chain :=
  ⟨⟨12130193170, 26121388032⟩, 14,
    [⟨⟨10782393931, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨8975193931, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6731395444, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r82263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12130193170 26121388032 :=
  path (face J) hinv route8r82263 (by decide +kernel)

/-- Row (2,8), `t = 82797 + 177147z`: buyer `12208934674 + 26121388032z`. -/
def route8r82797 : Chain :=
  ⟨⟨12208934674, 26121388032⟩, 14,
    [⟨⟨10162637083, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨357280210, 764411904⟩, true, 20, 20⟩,
     ⟨⟨9033455179, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r82797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12208934674 26121388032 :=
  path (face J) hinv route8r82797 (by decide +kernel)

/-- Row (2,8), `t = 83699 + 177147z`: buyer `12341939986 + 26121388032z`. -/
def route8r83699 : Chain :=
  ⟨⟨12341939986, 26121388032⟩, 14,
    [⟨⟨9131866516, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1141483339, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3852506260, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2282966587, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4334069458, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r83699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12341939986 26121388032 :=
  path (face J) hinv route8r83699 (by decide +kernel)

/-- Row (2,8), `t = 84652 + 177147z`: buyer `12482465554 + 26121388032z`. -/
def route8r84652 : Chain :=
  ⟨⟨12482465554, 26121388032⟩, 14,
    [⟨⟨4383417259, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2308960459, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨821890738, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨11689112692, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9862688827, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r84652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12482465554 26121388032 :=
  path (face J) hinv route8r84652 (by decide +kernel)

/-- Row (2,8), `t = 84685 + 177147z`: buyer `12487331602 + 26121388032z`. -/
def route8r84685 : Chain :=
  ⟨⟨12487331602, 26121388032⟩, 14,
    [⟨⟨2466633403, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨162412075, 339738624⟩, true, 22, 22⟩,
     ⟨⟨4619721268, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r84685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12487331602 26121388032 :=
  path (face J) hinv route8r84685 (by decide +kernel)

/-- Row (2,8), `t = 84717 + 177147z`: buyer `12492050194 + 26121388032z`. -/
def route8r84717 : Chain :=
  ⟨⟨12492050194, 26121388032⟩, 14,
    [⟨⟨9242933851, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5849044075, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r84717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12492050194 26121388032 :=
  path (face J) hinv route8r84717 (by decide +kernel)

/-- Row (2,8), `t = 84735 + 177147z`: buyer `12494704402 + 26121388032z`. -/
def route8r84735 : Chain :=
  ⟨⟨12494704402, 26121388032⟩, 14,
    [⟨⟨5200254964, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9244897714, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2311224427, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r84735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12494704402 26121388032 :=
  path (face J) hinv route8r84735 (by decide +kernel)

/-- Row (2,8), `t = 85171 + 177147z`: buyer `12558995218 + 26121388032z`. -/
def route8r85171 : Chain :=
  ⟨⟨12558995218, 26121388032⟩, 14,
    [⟨⟨2480789179, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4646233396, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11760778324, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r85171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12558995218 26121388032 :=
  path (face J) hinv route8r85171 (by decide +kernel)

/-- Row (2,8), `t = 85281 + 177147z`: buyer `12575215378 + 26121388032z`. -/
def route8r85281 : Chain :=
  ⟨⟨12575215378, 26121388032⟩, 14,
    [⟨⟨11775967579, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2326117051, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r85281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12575215378 26121388032 :=
  path (face J) hinv route8r85281 (by decide +kernel)

/-- Row (2,8), `t = 85999 + 177147z`: buyer `12681088786 + 26121388032z`. -/
def route8r85999 : Chain :=
  ⟨⟨12681088786, 26121388032⟩, 14,
    [⟨⟨7514719282, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1979185330, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1878679828, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨9382804498, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r85999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12681088786 26121388032 :=
  path (face J) hinv route8r85999 (by decide +kernel)

/-- Row (2,8), `t = 86889 + 177147z`: buyer `12812324626 + 26121388032z`. -/
def route8r86889 : Chain :=
  ⟨⟨12812324626, 26121388032⟩, 14,
    [⟨⟨11388733003, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨9479906587, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r86889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12812324626 26121388032 :=
  path (face J) hinv route8r86889 (by decide +kernel)

/-- Row (2,8), `t = 87079 + 177147z`: buyer `12840341266 + 26121388032z`. -/
def route8r87079 : Chain :=
  ⟨⟨12840341266, 26121388032⟩, 14,
    [⟨⟨7609091122, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨9500636251, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r87079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12840341266 26121388032 :=
  path (face J) hinv route8r87079 (by decide +kernel)

/-- Row (2,8), `t = 87165 + 177147z`: buyer `12853022482 + 26121388032z`. -/
def route8r87165 : Chain :=
  ⟨⟨12853022482, 26121388032⟩, 14,
    [⟨⟨7616605915, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨7132514356, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨9510019147, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r87165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12853022482 26121388032 :=
  path (face J) hinv route8r87165 (by decide +kernel)

/-- Row (2,8), `t = 87254 + 177147z`: buyer `12866146066 + 26121388032z`. -/
def route8r87254 : Chain :=
  ⟨⟨12866146066, 26121388032⟩, 14,
    [⟨⟨6777229204, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨9519729355, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r87254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12866146066 26121388032 :=
  path (face J) hinv route8r87254 (by decide +kernel)

/-- Row (2,8), `t = 87335 + 177147z`: buyer `12878090002 + 26121388032z`. -/
def route8r87335 : Chain :=
  ⟨⟨12878090002, 26121388032⟩, 14,
    [⟨⟨10719637588, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4764283444, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨565293394, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨2543820274, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10719637579, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r87335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12878090002 26121388032 :=
  path (face J) hinv route8r87335 (by decide +kernel)

/-- Row (2,8), `t = 87641 + 177147z`: buyer `12923211538 + 26121388032z`. -/
def route8r87641 : Chain :=
  ⟨⟨12923211538, 26121388032⟩, 14,
    [⟨⟨4780976203, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2390488084, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1276366555, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨5105466226, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6050923003, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r87641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12923211538 26121388032 :=
  path (face J) hinv route8r87641 (by decide +kernel)

/-- Row (2,8), `t = 87820 + 177147z`: buyer `12949606162 + 26121388032z`. -/
def route8r87820 : Chain :=
  ⟨⟨12949606162, 26121388032⟩, 14,
    [⟨⟨9094922299, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨898263883, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1197685243, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7186111444, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r87820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12949606162 26121388032 :=
  path (face J) hinv route8r87820 (by decide +kernel)

/-- Row (2,8), `t = 88239 + 177147z`: buyer `13011390226 + 26121388032z`. -/
def route8r88239 : Chain :=
  ⟨⟨13011390226, 26121388032⟩, 14,
    [⟨⟨11565680203, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨4061473426, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3610198603, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9627196276, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r88239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13011390226 26121388032 :=
  path (face J) hinv route8r88239 (by decide +kernel)

/-- Row (2,8), `t = 88539 + 177147z`: buyer `13055627026 + 26121388032z`. -/
def route8r88539 : Chain :=
  ⟨⟨13055627026, 26121388032⟩, 14,
    [⟨⟨9659927323, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨362656306, 725594112⟩, true, 12, 12⟩,
     ⟨⟨8150563675, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r88539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13055627026 26121388032 :=
  path (face J) hinv route8r88539 (by decide +kernel)

/-- Row (2,8), `t = 88596 + 177147z`: buyer `13064032018 + 26121388032z`. -/
def route8r88596 : Chain :=
  ⟨⟨13064032018, 26121388032⟩, 14,
    [⟨⟨7741648603, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨5437207243, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨26880724, 53747712⟩, true, 13, 13⟩,
     ⟨⟨4833073108, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r88596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13064032018 26121388032 :=
  path (face J) hinv route8r88596 (by decide +kernel)

/-- Row (2,8), `t = 88674 + 177147z`: buyer `13075533586 + 26121388032z`. -/
def route8r88674 : Chain :=
  ⟨⟨13075533586, 26121388032⟩, 14,
    [⟨⟨4837328146, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4081495627, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3061121716, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r88674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13075533586 26121388032 :=
  path (face J) hinv route8r88674 (by decide +kernel)

/-- Row (2,8), `t = 89788 + 177147z`: buyer `13239799570 + 26121388032z`. -/
def route8r89788 : Chain :=
  ⟨⟨13239799570, 26121388032⟩, 14,
    [⟨⟨2615269051, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1224524692, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨290585458, 573308928⟩, false, 18, 18⟩,
     ⟨⟨9796197556, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r89788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13239799570 26121388032 :=
  path (face J) hinv route8r89788 (by decide +kernel)

/-- Row (2,8), `t = 90067 + 177147z`: buyer `13280939794 + 26121388032z`. -/
def route8r90067 : Chain :=
  ⟨⟨13280939794, 26121388032⟩, 14,
    [⟨⟨3109209499, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1748930347, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨9826637428, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r90067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13280939794 26121388032 :=
  path (face J) hinv route8r90067 (by decide +kernel)

/-- Row (2,8), `t = 90401 + 177147z`: buyer `13330190098 + 26121388032z`. -/
def route8r90401 : Chain :=
  ⟨⟨13330190098, 26121388032⟩, 14,
    [⟨⟨4931538994, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9362218555, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r90401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13330190098 26121388032 :=
  path (face J) hinv route8r90401 (by decide +kernel)

/-- Row (2,8), `t = 90886 + 177147z`: buyer `13401706258 + 26121388032z`. -/
def route8r90886 : Chain :=
  ⟨⟨13401706258, 26121388032⟩, 14,
    [⟨⟨7941751858, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨992718964, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨372269611, 725594112⟩, true, 12, 12⟩,
     ⟨⟨49023154, 95551488⟩, true, 17, 17⟩,
     ⟨⟨9915993172, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r90886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13401706258 26121388032 :=
  path (face J) hinv route8r90886 (by decide +kernel)

/-- Row (2,8), `t = 90901 + 177147z`: buyer `13403918098 + 26121388032z`. -/
def route8r90901 : Chain :=
  ⟨⟨13403918098, 26121388032⟩, 14,
    [⟨⟨9414000091, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9917629723, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r90901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13403918098 26121388032 :=
  path (face J) hinv route8r90901 (by decide +kernel)

/-- Row (2,8), `t = 91641 + 177147z`: buyer `13513035538 + 26121388032z`. -/
def route8r91641 : Chain :=
  ⟨⟨13513035538, 26121388032⟩, 14,
    [⟨⟨12011587147, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3163545586, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4999183147, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9490636756, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨11248162075, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r91641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13513035538 26121388032 :=
  path (face J) hinv route8r91641 (by decide +kernel)

/-- Row (2,8), `t = 91803 + 177147z`: buyer `13536923410 + 26121388032z`. -/
def route8r91803 : Chain :=
  ⟨⟨13536923410, 26121388032⟩, 14,
    [⟨⟨12032820811, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨891320059, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨10016041051, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r91803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13536923410 26121388032 :=
  path (face J) hinv route8r91803 (by decide +kernel)

/-- Row (2,8), `t = 91999 + 177147z`: buyer `13565824786 + 26121388032z`. -/
def route8r91999 : Chain :=
  ⟨⟨13565824786, 26121388032⟩, 14,
    [⟨⟨10037425339, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10718676370, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r91999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13565824786 26121388032 :=
  path (face J) hinv route8r91999 (by decide +kernel)

/-- Row (2,8), `t = 92418 + 177147z`: buyer `13627608850 + 26121388032z`. -/
def route8r92418 : Chain :=
  ⟨⟨13627608850, 26121388032⟩, 14,
    [⟨⟨8507649115, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨74774260, 143327232⟩, true, 16, 16⟩,
     ⟨⟨5041569844, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r92418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13627608850 26121388032 :=
  path (face J) hinv route8r92418 (by decide +kernel)

/-- Row (2,8), `t = 92987 + 177147z`: buyer `13711511314 + 26121388032z`. -/
def route8r92987 : Chain :=
  ⟨⟨13711511314, 26121388032⟩, 14,
    [⟨⟨3804457339, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨10145219563, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r92987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13711511314 26121388032 :=
  path (face J) hinv route8r92987 (by decide +kernel)

/-- Row (2,8), `t = 93103 + 177147z`: buyer `13728616210 + 26121388032z`. -/
def route8r93103 : Chain :=
  ⟨⟨13728616210, 26121388032⟩, 14,
    [⟨⟨6428030635, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨803503828, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1269734491, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨267834610, 509607936⟩, false, 21, 21⟩,
     ⟨⟨10157875570, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r93103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13728616210 26121388032 :=
  path (face J) hinv route8r93103 (by decide +kernel)

/-- Row (2,8), `t = 93510 + 177147z`: buyer `13788630802 + 26121388032z`. -/
def route8r93510 : Chain :=
  ⟨⟨13788630802, 26121388032⟩, 14,
    [⟨⟨8171040475, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3228065371, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨39852658, 75497472⟩, true, 23, 23⟩,
     ⟨⟨5101140340, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r93510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13788630802 26121388032 :=
  path (face J) hinv route8r93510 (by decide +kernel)

/-- Row (2,8), `t = 94046 + 177147z`: buyer `13867667218 + 26121388032z`. -/
def route8r94046 : Chain :=
  ⟨⟨13867667218, 26121388032⟩, 14,
    [⟨⟨2565190036, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1442919412, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1540851931, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨9739705915, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r94046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13867667218 26121388032 :=
  path (face J) hinv route8r94046 (by decide +kernel)

/-- Row (2,8), `t = 94491 + 177147z`: buyer `13933285138 + 26121388032z`. -/
def route8r94491 : Chain :=
  ⟨⟨13933285138, 26121388032⟩, 14,
    [⟨⟨11597975092, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5154655060, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3865991284, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨322165972, 603979776⟩, false, 26, 26⟩,
     ⟨⟨4892895739, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r94491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13933285138 26121388032 :=
  path (face J) hinv route8r94491 (by decide +kernel)

/-- Row (2,8), `t = 94602 + 177147z`: buyer `13949652754 + 26121388032z`. -/
def route8r94602 : Chain :=
  ⟨⟨13949652754, 26121388032⟩, 14,
    [⟨⟨12399691339, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨645088843, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1290177748, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4898643634, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨5160710836, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r94602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13949652754 26121388032 :=
  path (face J) hinv route8r94602 (by decide +kernel)

/-- Row (2,8), `t = 94634 + 177147z`: buyer `13954371346 + 26121388032z`. -/
def route8r94634 : Chain :=
  ⟨⟨13954371346, 26121388032⟩, 14,
    [⟨⟨10324912987, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4900300498, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r94634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13954371346 26121388032 :=
  path (face J) hinv route8r94634 (by decide +kernel)

/-- Row (2,8), `t = 94827 + 177147z`: buyer `13982830354 + 26121388032z`. -/
def route8r94827 : Chain :=
  ⟨⟨13982830354, 26121388032⟩, 14,
    [⟨⟨12429182539, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1293246226, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨727451083, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨8729412148, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r94827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13982830354 26121388032 :=
  path (face J) hinv route8r94827 (by decide +kernel)

/-- Row (2,8), `t = 95012 + 177147z`: buyer `14010109714 + 26121388032z`. -/
def route8r95012 : Chain :=
  ⟨⟨14010109714, 26121388032⟩, 14,
    [⟨⟨5183077051, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7379810875, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r95012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14010109714 26121388032 :=
  path (face J) hinv route8r95012 (by decide +kernel)

/-- Row (2,8), `t = 95287 + 177147z`: buyer `14050660114 + 26121388032z`. -/
def route8r95287 : Chain :=
  ⟨⟨14050660114, 26121388032⟩, 14,
    [⟨⟨8326317106, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨3289409227, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨10396157554, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r95287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14050660114 26121388032 :=
  path (face J) hinv route8r95287 (by decide +kernel)

/-- Row (2,8), `t = 95610 + 177147z`: buyer `14098288402 + 26121388032z`. -/
def route8r95610 : Chain :=
  ⟨⟨14098288402, 26121388032⟩, 14,
    [⟨⟨12531811915, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨5215698955, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨61121467, 113246208⟩, false, 22, 22⟩,
     ⟨⟨10431397972, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r95610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14098288402 26121388032 :=
  path (face J) hinv route8r95610 (by decide +kernel)

/-- Row (2,8), `t = 95717 + 177147z`: buyer `14114066194 + 26121388032z`. -/
def route8r95717 : Chain :=
  ⟨⟨14114066194, 26121388032⟩, 14,
    [⟨⟨9912759796, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨10443072052, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10443072043, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r95717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14114066194 26121388032 :=
  path (face J) hinv route8r95717 (by decide +kernel)

/-- Row (2,8), `t = 95760 + 177147z`: buyer `14120406802 + 26121388032z`. -/
def route8r95760 : Chain :=
  ⟨⟨14120406802, 26121388032⟩, 14,
    [⟨⟨2479303252, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨5223881746, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r95760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14120406802 26121388032 :=
  path (face J) hinv route8r95760 (by decide +kernel)

/-- Row (2,8), `t = 96237 + 177147z`: buyer `14190743314 + 26121388032z`. -/
def route8r96237 : Chain :=
  ⟨⟨14190743314, 26121388032⟩, 14,
    [⟨⟨8409329371, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨5906140786, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2624951467, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4983306292, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r96237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14190743314 26121388032 :=
  path (face J) hinv route8r96237 (by decide +kernel)

/-- Row (2,8), `t = 96429 + 177147z`: buyer `14219054866 + 26121388032z`. -/
def route8r96429 : Chain :=
  ⟨⟨14219054866, 26121388032⟩, 14,
    [⟨⟨12639159883, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨184935124, 339738624⟩, true, 22, 22⟩,
     ⟨⟨10520753716, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r96429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14219054866 26121388032 :=
  path (face J) hinv route8r96429 (by decide +kernel)

/-- Row (2,8), `t = 97008 + 177147z`: buyer `14304431890 + 26121388032z`. -/
def route8r97008 : Chain :=
  ⟨⟨14304431890, 26121388032⟩, 14,
    [⟨⟨4465093204, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1984485844, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2232546571, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨10583924626, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r97008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14304431890 26121388032 :=
  path (face J) hinv route8r97008 (by decide +kernel)

/-- Row (2,8), `t = 97511 + 177147z`: buyer `14378602258 + 26121388032z`. -/
def route8r97511 : Chain :=
  ⟨⟨14378602258, 26121388032⟩, 14,
    [⟨⟨7573913947, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1329850459, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5319401842, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1496081908, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨11968654132, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r97511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14378602258 26121388032 :=
  path (face J) hinv route8r97511 (by decide +kernel)

/-- Row (2,8), `t = 97744 + 177147z`: buyer `14412959506 + 26121388032z`. -/
def route8r97744 : Chain :=
  ⟨⟨14412959506, 26121388032⟩, 14,
    [⟨⟨8541013042, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨843556843, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨10664224786, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r97744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14412959506 26121388032 :=
  path (face J) hinv route8r97744 (by decide +kernel)

/-- Row (2,8), `t = 97928 + 177147z`: buyer `14440091410 + 26121388032z`. -/
def route8r97928 : Chain :=
  ⟨⟨14440091410, 26121388032⟩, 14,
    [⟨⟨10684299826, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7606303291, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r97928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14440091410 26121388032 :=
  path (face J) hinv route8r97928 (by decide +kernel)

/-- Row (2,8), `t = 98011 + 177147z`: buyer `14452330258 + 26121388032z`. -/
def route8r98011 : Chain :=
  ⟨⟨14452330258, 26121388032⟩, 14,
    [⟨⟨4511259316, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10693355410, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r98011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14452330258 26121388032 :=
  path (face J) hinv route8r98011 (by decide +kernel)

/-- Row (2,8), `t = 98279 + 177147z`: buyer `14491848466 + 26121388032z`. -/
def route8r98279 : Chain :=
  ⟨⟨14491848466, 26121388032⟩, 14,
    [⟨⟨2680648786, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5089044178, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r98279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14491848466 26121388032 :=
  path (face J) hinv route8r98279 (by decide +kernel)

/-- Row (2,8), `t = 98503 + 177147z`: buyer `14524878610 + 26121388032z`. -/
def route8r98503 : Chain :=
  ⟨⟨14524878610, 26121388032⟩, 14,
    [⟨⟨5100643243, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨12090413620, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2686758580, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11476447291, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r98503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14524878610 26121388032 :=
  path (face J) hinv route8r98503 (by decide +kernel)

/-- Row (2,8), `t = 98886 + 177147z`: buyer `14581354258 + 26121388032z`. -/
def route8r98886 : Chain :=
  ⟨⟨14581354258, 26121388032⟩, 14,
    [⟨⟨2880267508, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨6068711755, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨683500978, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨5394410452, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10788820948, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r98886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14581354258 26121388032 :=
  path (face J) hinv route8r98886 (by decide +kernel)

/-- Row (2,8), `t = 99103 + 177147z`: buyer `14613352210 + 26121388032z`. -/
def route8r99103 : Chain :=
  ⟨⟨14613352210, 26121388032⟩, 14,
    [⟨⟨2886588091, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10812496402, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r99103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14613352210 26121388032 :=
  path (face J) hinv route8r99103 (by decide +kernel)

/-- Row (2,8), `t = 99536 + 177147z`: buyer `14677200658 + 26121388032z`. -/
def route8r99536 : Chain :=
  ⟨⟨14677200658, 26121388032⟩, 14,
    [⟨⟨9162904114, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨10859738203, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r99536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14677200658 26121388032 :=
  path (face J) hinv route8r99536 (by decide +kernel)

/-- Row (2,8), `t = 99609 + 177147z`: buyer `14687964946 + 26121388032z`. -/
def route8r99609 : Chain :=
  ⟨⟨14687964946, 26121388032⟩, 14,
    [⟨⟨8150777074, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1358462827, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5433851467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12226165876, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2037694267, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r99609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14687964946 26121388032 :=
  path (face J) hinv route8r99609 (by decide +kernel)

/-- Row (2,8), `t = 99705 + 177147z`: buyer `14702120722 + 26121388032z`. -/
def route8r99705 : Chain :=
  ⟨⟨14702120722, 26121388032⟩, 14,
    [⟨⟨13068551755, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1147307698, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨10878176692, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r99705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14702120722 26121388032 :=
  path (face J) hinv route8r99705 (by decide +kernel)

/-- Row (2,8), `t = 99844 + 177147z`: buyer `14722617106 + 26121388032z`. -/
def route8r99844 : Chain :=
  ⟨⟨14722617106, 26121388032⟩, 14,
    [⟨⟨2585041138, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨11041962868, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨5446671058, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨85104235, 150994944⟩, true, 24, 24⟩,
     ⟨⟨287226802, 509607936⟩, true, 21, 21⟩,
     ⟨⟨765938098, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨8170006555, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r99844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14722617106 26121388032 :=
  path (face J) hinv route8r99844 (by decide +kernel)

/-- Row (2,8), `t = 99993 + 177147z`: buyer `14744588050 + 26121388032z`. -/
def route8r99993 : Chain :=
  ⟨⟨14744588050, 26121388032⟩, 14,
    [⟨⟨13106300491, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1092191707, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨10909598491, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r99993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14744588050 26121388032 :=
  path (face J) hinv route8r99993 (by decide +kernel)

/-- Row (2,8), `t = 100466 + 177147z`: buyer `14814334738 + 26121388032z`. -/
def route8r100466 : Chain :=
  ⟨⟨14814334738, 26121388032⟩, 14,
    [⟨⟨5480602219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨81285787, 143327232⟩, false, 16, 16⟩,
     ⟨⟨5202290386, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r100466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14814334738 26121388032 :=
  path (face J) hinv route8r100466 (by decide +kernel)

/-- Row (2,8), `t = 100480 + 177147z`: buyer `14816399122 + 26121388032z`. -/
def route8r100480 : Chain :=
  ⟨⟨14816399122, 26121388032⟩, 14,
    [⟨⟨2926696123, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4624902514, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2740682971, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨13874707540, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r100480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14816399122 26121388032 :=
  path (face J) hinv route8r100480 (by decide +kernel)

/-- Row (2,8), `t = 101343 + 177147z`: buyer `14943653650 + 26121388032z`. -/
def route8r101343 : Chain :=
  ⟨⟨14943653650, 26121388032⟩, 14,
    [⟨⟨13283247691, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨4146333076, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11056888180, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r101343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14943653650 26121388032 :=
  path (face J) hinv route8r101343 (by decide +kernel)

/-- Row (2,8), `t = 102148 + 177147z`: buyer `15062355730 + 26121388032z`. -/
def route8r102148 : Chain :=
  ⟨⟨15062355730, 26121388032⟩, 14,
    [⟨⟨5289386923, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5572358164, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨261204274, 452984832⟩, false, 24, 24⟩,
     ⟨⟨991760050, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨14105031796, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨11901120571, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r102148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15062355730 26121388032 :=
  path (face J) hinv route8r102148 (by decide +kernel)

/-- Row (2,8), `t = 102468 + 177147z`: buyer `15109541650 + 26121388032z`. -/
def route8r102468 : Chain :=
  ⟨⟨15109541650, 26121388032⟩, 14,
    [⟨⟨13430703691, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨5305957012, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨11179629586, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r102468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15109541650 26121388032 :=
  path (face J) hinv route8r102468 (by decide +kernel)

/-- Row (2,8), `t = 103005 + 177147z`: buyer `15188725522 + 26121388032z`. -/
def route8r103005 : Chain :=
  ⟨⟨15188725522, 26121388032⟩, 14,
    [⟨⟨11238218155, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12000968308, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r103005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15188725522 26121388032 :=
  path (face J) hinv route8r103005 (by decide +kernel)

/-- Row (2,8), `t = 103343 + 177147z`: buyer `15238565650 + 26121388032z`. -/
def route8r103343 : Chain :=
  ⟨⟨15238565650, 26121388032⟩, 14,
    [⟨⟨8026898779, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2818773748, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6342240916, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨5637547531, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11275095124, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r103343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15238565650 26121388032 :=
  path (face J) hinv route8r103343 (by decide +kernel)

/-- Row (2,8), `t = 104335 + 177147z`: buyer `15384842002 + 26121388032z`. -/
def route8r104335 : Chain :=
  ⟨⟨15384842002, 26121388032⟩, 14,
    [⟨⟨5402633131, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7692421042, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨2401170292, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨11383325812, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14407021684, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨12155924539, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r104335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15384842002 26121388032 :=
  path (face J) hinv route8r104335 (by decide +kernel)

/-- Row (2,8), `t = 104631 + 177147z`: buyer `15428488978 + 26121388032z`. -/
def route8r104631 : Chain :=
  ⟨⟨15428488978, 26121388032⟩, 14,
    [⟨⟨11415620404, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3210643252, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨7714244530, 13060694016⟩, true, 13, 13⟩,
     ⟨⟨7223947282, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r104631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15428488978 26121388032 :=
  path (face J) hinv route8r104631 (by decide +kernel)

/-- Row (2,8), `t = 104732 + 177147z`: buyer `15443382034 + 26121388032z`. -/
def route8r104732 : Chain :=
  ⟨⟨15443382034, 26121388032⟩, 14,
    [⟨⟨11426639851, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8134785595, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r104732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15443382034 26121388032 :=
  path (face J) hinv route8r104732 (by decide +kernel)

/-- Row (2,8), `t = 104737 + 177147z`: buyer `15444119314 + 26121388032z`. -/
def route8r104737 : Chain :=
  ⟨⟨15444119314, 26121388032⟩, 14,
    [⟨⟨9152070706, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10846898452, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨1071298612, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨714199060, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨12855583540, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r104737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15444119314 26121388032 :=
  path (face J) hinv route8r104737 (by decide +kernel)

/-- Row (2,8), `t = 104898 + 177147z`: buyer `15467859730 + 26121388032z`. -/
def route8r104898 : Chain :=
  ⟨⟨15467859730, 26121388032⟩, 14,
    [⟨⟨13749208651, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1430593867, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨11444751028, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r104898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15467859730 26121388032 :=
  path (face J) hinv route8r104898 (by decide +kernel)

/-- Row (2,8), `t = 105388 + 177147z`: buyer `15540113170 + 26121388032z`. -/
def route8r105388 : Chain :=
  ⟨⟨15540113170, 26121388032⟩, 14,
    [⟨⟨11498211730, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3233872306, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2874553003, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4311829396, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨12278607931, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r105388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15540113170 26121388032 :=
  path (face J) hinv route8r105388 (by decide +kernel)

/-- Row (2,8), `t = 105744 + 177147z`: buyer `15592607506 + 26121388032z`. -/
def route8r105744 : Chain :=
  ⟨⟨15592607506, 26121388032⟩, 14,
    [⟨⟨13860095563, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨11537052562, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r105744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15592607506 26121388032 :=
  path (face J) hinv route8r105744 (by decide +kernel)

/-- Row (2,8), `t = 106703 + 177147z`: buyer `15734017810 + 26121388032z`. -/
def route8r106703 : Chain :=
  ⟨⟨15734017810, 26121388032⟩, 14,
    [⟨⟨4911334930, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨258996178, 429981696⟩, true, 16, 16⟩,
     ⟨⟨5820841396, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r106703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15734017810 26121388032 :=
  path (face J) hinv route8r106703 (by decide +kernel)

/-- Row (2,8), `t = 106893 + 177147z`: buyer `15762034450 + 26121388032z`. -/
def route8r106893 : Chain :=
  ⟨⟨15762034450, 26121388032⟩, 14,
    [⟨⟨5831206228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16216084, 26873856⟩, false, 12, 12⟩,
     ⟨⟨8746809202, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨12453953140, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r106893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15762034450 26121388032 :=
  path (face J) hinv route8r106893 (by decide +kernel)

/-- Row (2,8), `t = 107180 + 177147z`: buyer `15804354322 + 26121388032z`. -/
def route8r107180 : Chain :=
  ⟨⟨15804354322, 26121388032⟩, 14,
    [⟨⟨8324927380, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8770293874, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11693725147, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r107180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15804354322 26121388032 :=
  path (face J) hinv route8r107180 (by decide +kernel)

/-- Row (2,8), `t = 107946 + 177147z`: buyer `15917305618 + 26121388032z`. -/
def route8r107946 : Chain :=
  ⟨⟨15917305618, 26121388032⟩, 14,
    [⟨⟨2944324603, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3312365131, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨12576636532, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r107946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15917305618 26121388032 :=
  path (face J) hinv route8r107946 (by decide +kernel)

/-- Row (2,8), `t = 109202 + 177147z`: buyer `16102510354 + 26121388032z`. -/
def route8r109202 : Chain :=
  ⟨⟨16102510354, 26121388032⟩, 14,
    [⟨⟨5957166187, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15079076875, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1256589739, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨13403623915, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r109202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16102510354 26121388032 :=
  path (face J) hinv route8r109202 (by decide +kernel)

/-- Row (2,8), `t = 109438 + 177147z`: buyer `16137309970 + 26121388032z`. -/
def route8r109438 : Chain :=
  ⟨⟨16137309970, 26121388032⟩, 14,
    [⟨⟨5666874283, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3187616779, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨708359284, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨11940080788, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12750467131, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r109438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16137309970 26121388032 :=
  path (face J) hinv route8r109438 (by decide +kernel)

/-- Row (2,8), `t = 110257 + 177147z`: buyer `16258076434 + 26121388032z`. -/
def route8r110257 : Chain :=
  ⟨⟨16258076434, 26121388032⟩, 14,
    [⟨⟨8563925035, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6766558066, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12029436532, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r110257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16258076434 26121388032 :=
  path (face J) hinv route8r110257 (by decide +kernel)

/-- Row (2,8), `t = 110469 + 177147z`: buyer `16289337106 + 26121388032z`. -/
def route8r110469 : Chain :=
  ⟨⟨16289337106, 26121388032⟩, 14,
    [⟨⟨3217646836, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15254029234, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨376642612, 603979776⟩, false, 26, 26⟩,
     ⟨⟨11770075, 18874368⟩, false, 21, 21⟩,
     ⟨⟨9039424852, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r110469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16289337106 26121388032 :=
  path (face J) hinv route8r110469 (by decide +kernel)

/-- Row (2,8), `t = 110825 + 177147z`: buyer `16341831442 + 26121388032z`. -/
def route8r110825 : Chain :=
  ⟨⟨16341831442, 26121388032⟩, 14,
    [⟨⟨8608042900, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3022851826, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r110825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16341831442 26121388032 :=
  path (face J) hinv route8r110825 (by decide +kernel)

/-- Row (2,8), `t = 111546 + 177147z`: buyer `16448147218 + 26121388032z`. -/
def route8r111546 : Chain :=
  ⟨⟨16448147218, 26121388032⟩, 14,
    [⟨⟨9747050203, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨6085035451, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1521258859, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5776029748, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r111546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16448147218 26121388032 :=
  path (face J) hinv route8r111546 (by decide +kernel)

/-- Row (2,8), `t = 111607 + 177147z`: buyer `16457142034 + 26121388032z`. -/
def route8r111607 : Chain :=
  ⟨⟨16457142034, 26121388032⟩, 14,
    [⟨⟨13698817003, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6088363156, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3044181556, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r111607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16457142034 26121388032 :=
  path (face J) hinv route8r111607 (by decide +kernel)

/-- Row (2,8), `t = 112094 + 177147z`: buyer `16528953106 + 26121388032z`. -/
def route8r112094 : Chain :=
  ⟨⟨16528953106, 26121388032⟩, 14,
    [⟨⟨10318944052, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1528732468, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨53744500, 84934656⟩, false, 20, 20⟩,
     ⟨⟨12229859611, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r112094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16528953106 26121388032 :=
  path (face J) hinv route8r112094 (by decide +kernel)

/-- Row (2,8), `t = 112751 + 177147z`: buyer `16625831698 + 26121388032z`. -/
def route8r112751 : Chain :=
  ⟨⟨16625831698, 26121388032⟩, 14,
    [⟨⟨6150770299, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨162178507, 254803968⟩, true, 20, 20⟩,
     ⟨⟨48052891, 75497472⟩, true, 23, 23⟩,
     ⟨⟨8757639739, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r112751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16625831698 26121388032 :=
  path (face J) hinv route8r112751 (by decide +kernel)

/-- Row (2,8), `t = 112923 + 177147z`: buyer `16651194130 + 26121388032z`. -/
def route8r112923 : Chain :=
  ⟨⟨16651194130, 26121388032⟩, 14,
    [⟨⟨9867374299, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨13860344692, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2598814612, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨6160153195, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r112923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16651194130 26121388032 :=
  path (face J) hinv route8r112923 (by decide +kernel)

/-- Row (2,8), `t = 113012 + 177147z`: buyer `16664317714 + 26121388032z`. -/
def route8r113012 : Chain :=
  ⟨⟨16664317714, 26121388032⟩, 14,
    [⟨⟨8777912212, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6165008299, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r113012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16664317714 26121388032 :=
  path (face J) hinv route8r113012 (by decide +kernel)

/-- Row (2,8), `t = 113459 + 177147z`: buyer `16730230546 + 26121388032z`. -/
def route8r113459 : Chain :=
  ⟨⟨16730230546, 26121388032⟩, 14,
    [⟨⟨15666900850, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨12378785851, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r113459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16730230546 26121388032 :=
  path (face J) hinv route8r113459 (by decide +kernel)

/-- Row (2,8), `t = 113812 + 177147z`: buyer `16782282514 + 26121388032z`. -/
def route8r113812 : Chain :=
  ⟨⟨16782282514, 26121388032⟩, 14,
    [⟨⟨5893366699, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6984730900, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12417299380, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13260075067, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r113812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16782282514 26121388032 :=
  path (face J) hinv route8r113812 (by decide +kernel)

/-- Row (2,8), `t = 114525 + 177147z`: buyer `16887418642 + 26121388032z`. -/
def route8r114525 : Chain :=
  ⟨⟨16887418642, 26121388032⟩, 14,
    [⟨⟨9371317618, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨10542732427, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6247545076, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r114525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16887418642 26121388032 :=
  path (face J) hinv route8r114525 (by decide +kernel)

/-- Row (2,8), `t = 114982 + 177147z`: buyer `16954806034 + 26121388032z`. -/
def route8r114982 : Chain :=
  ⟨⟨16954806034, 26121388032⟩, 14,
    [⟨⟨5953951090, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4704356404, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6272475220, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14305617586, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r114982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16954806034 26121388032 :=
  path (face J) hinv route8r114982 (by decide +kernel)

/-- Row (2,8), `t = 115380 + 177147z`: buyer `17013493522 + 26121388032z`. -/
def route8r115380 : Chain :=
  ⟨⟨17013493522, 26121388032⟩, 14,
    [⟨⟨10082070235, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3983040091, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨420086260, 644972544⟩, true, 15, 15⟩,
     ⟨⟨6294186811, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r115380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17013493522 26121388032 :=
  path (face J) hinv route8r115380 (by decide +kernel)

/-- Row (2,8), `t = 115855 + 177147z`: buyer `17083535122 + 26121388032z`. -/
def route8r115855 : Chain :=
  ⟨⟨17083535122, 26121388032⟩, 14,
    [⟨⟨7110111250, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6320098891, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4740074164, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r115855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17083535122 26121388032 :=
  path (face J) hinv route8r115855 (by decide +kernel)

/-- Row (2,8), `t = 115929 + 177147z`: buyer `17094446866 + 26121388032z`. -/
def route8r115929 : Chain :=
  ⟨⟨17094446866, 26121388032⟩, 14,
    [⟨⟨3162067858, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9486203572, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r115929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17094446866 26121388032 :=
  path (face J) hinv route8r115929 (by decide +kernel)

/-- Row (2,8), `t = 116198 + 177147z`: buyer `17134112530 + 26121388032z`. -/
def route8r116198 : Chain :=
  ⟨⟨17134112530, 26121388032⟩, 14,
    [⟨⟨12677620267, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨396175627, 603979776⟩, false, 26, 26⟩,
     ⟨⟨12033834859, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r116198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17134112530 26121388032 :=
  path (face J) hinv route8r116198 (by decide +kernel)

/-- Row (2,8), `t = 116472 + 177147z`: buyer `17174515474 + 26121388032z`. -/
def route8r116472 : Chain :=
  ⟨⟨17174515474, 26121388032⟩, 14,
    [⟨⟨15266235979, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨6353757307, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r116472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17174515474 26121388032 :=
  path (face J) hinv route8r116472 (by decide +kernel)

/-- Row (2,8), `t = 116726 + 177147z`: buyer `17211969298 + 26121388032z`. -/
def route8r116726 : Chain :=
  ⟨⟨17211969298, 26121388032⟩, 14,
    [⟨⟨12735226900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨335792116, 509607936⟩, false, 21, 21⟩,
     ⟨⟨8059010770, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r116726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17211969298 26121388032 :=
  path (face J) hinv route8r116726 (by decide +kernel)

/-- Row (2,8), `t = 116935 + 177147z`: buyer `17242787602 + 26121388032z`. -/
def route8r116935 : Chain :=
  ⟨⟨17242787602, 26121388032⟩, 14,
    [⟨⟨6379014763, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5382293707, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨14352783211, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r116935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17242787602 26121388032 :=
  path (face J) hinv route8r116935 (by decide +kernel)

/-- Row (2,8), `t = 118021 + 177147z`: buyer `17402924818 + 26121388032z`. -/
def route8r118021 : Chain :=
  ⟨⟨17402924818, 26121388032⟩, 14,
    [⟨⟨10312844338, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6438257947, 9663676416⟩, true, 30, 30⟩], 14⟩

theorem row8r118021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17402924818 26121388032 :=
  path (face J) hinv route8r118021 (by decide +kernel)

/-- Row (2,8), `t = 118103 + 177147z`: buyer `17415016210 + 26121388032z`. -/
def route8r118103 : Chain :=
  ⟨⟨17415016210, 26121388032⟩, 14,
    [⟨⟨12885462379, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3057780619, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨12231122491, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r118103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17415016210 26121388032 :=
  path (face J) hinv route8r118103 (by decide +kernel)

/-- Row (2,8), `t = 118548 + 177147z`: buyer `17480634130 + 26121388032z`. -/
def route8r118548 : Chain :=
  ⟨⟨17480634130, 26121388032⟩, 14,
    [⟨⟨4850255035, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨12934013428, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6138604027, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r118548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17480634130 26121388032 :=
  path (face J) hinv route8r118548 (by decide +kernel)

/-- Row (2,8), `t = 119489 + 177147z`: buyer `17619390226 + 26121388032z`. -/
def route8r119489 : Chain :=
  ⟨⟨17619390226, 26121388032⟩, 14,
    [⟨⟨6187330450, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13036679794, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r119489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17619390226 26121388032 :=
  path (face J) hinv route8r119489 (by decide +kernel)

/-- Row (2,8), `t = 120085 + 177147z`: buyer `17707274002 + 26121388032z`. -/
def route8r120085 : Chain :=
  ⟨⟨17707274002, 26121388032⟩, 14,
    [⟨⟨6218192242, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13101705460, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14940512434, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r120085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17707274002 26121388032 :=
  path (face J) hinv route8r120085 (by decide +kernel)

/-- Row (2,8), `t = 120163 + 177147z`: buyer `17718775570 + 26121388032z`. -/
def route8r120163 : Chain :=
  ⟨⟨17718775570, 26121388032⟩, 14,
    [⟨⟨3500005051, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨819388459, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨16592616532, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r120163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17718775570 26121388032 :=
  path (face J) hinv route8r120163 (by decide +kernel)

/-- Row (2,8), `t = 120373 + 177147z`: buyer `17749741330 + 26121388032z`. -/
def route8r120373 : Chain :=
  ⟨⟨17749741330, 26121388032⟩, 14,
    [⟨⟨6233105323, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13133127259, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14024486971, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r120373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17749741330 26121388032 :=
  path (face J) hinv route8r120373 (by decide +kernel)

/-- Row (2,8), `t = 120699 + 177147z`: buyer `17797811986 + 26121388032z`. -/
def route8r120699 : Chain :=
  ⟨⟨17797811986, 26121388032⟩, 14,
    [⟨⟨3124993051, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨617282578, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3292173748, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r120699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17797811986 26121388032 :=
  path (face J) hinv route8r120699 (by decide +kernel)

/-- Row (2,8), `t = 120721 + 177147z`: buyer `17801056018 + 26121388032z`. -/
def route8r120721 : Chain :=
  ⟨⟨17801056018, 26121388032⟩, 14,
    [⟨⟨10548773938, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2469580363, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨6585547636, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r120721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17801056018 26121388032 :=
  path (face J) hinv route8r120721 (by decide +kernel)

/-- Row (2,8), `t = 120788 + 177147z`: buyer `17810935570 + 26121388032z`. -/
def route8r120788 : Chain :=
  ⟨⟨17810935570, 26121388032⟩, 14,
    [⟨⟨9381891988, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2470950955, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨260608114, 382205952⟩, true, 19, 19⟩,
     ⟨⟨3294601300, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r120788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17810935570 26121388032 :=
  path (face J) hinv route8r120788 (by decide +kernel)

/-- Row (2,8), `t = 121192 + 177147z`: buyer `17870507794 + 26121388032z`. -/
def route8r121192 : Chain :=
  ⟨⟨17870507794, 26121388032⟩, 14,
    [⟨⟨9413271595, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2789117515, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2091838132, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨13222483003, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r121192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17870507794 26121388032 :=
  path (face J) hinv route8r121192 (by decide +kernel)

/-- Row (2,8), `t = 121748 + 177147z`: buyer `17952493330 + 26121388032z`. -/
def route8r121748 : Chain :=
  ⟨⟨17952493330, 26121388032⟩, 14,
    [⟨⟨6641572267, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12608609851, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r121748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17952493330 26121388032 :=
  path (face J) hinv route8r121748 (by decide +kernel)

/-- Row (2,8), `t = 121831 + 177147z`: buyer `17964732178 + 26121388032z`. -/
def route8r121831 : Chain :=
  ⟨⟨17964732178, 26121388032⟩, 14,
    [⟨⟨6308602795, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6646100059, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14194356283, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r121831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17964732178 26121388032 :=
  path (face J) hinv route8r121831 (by decide +kernel)

/-- Row (2,8), `t = 122336 + 177147z`: buyer `18039197458 + 26121388032z`. -/
def route8r122336 : Chain :=
  ⟨⟨18039197458, 26121388032⟩, 14,
    [⟨⟨6673648690, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6334752466, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r122336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18039197458 26121388032 :=
  path (face J) hinv route8r122336 (by decide +kernel)

/-- Row (2,8), `t = 122481 + 177147z`: buyer `18060578578 + 26121388032z`. -/
def route8r122481 : Chain :=
  ⟨⟨18060578578, 26121388032⟩, 14,
    [⟨⟨3340779346, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12684521620, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4228173883, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3340779220, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨939594187, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3758376763, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r122481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18060578578 26121388032 :=
  path (face J) hinv route8r122481 (by decide +kernel)

/-- Row (2,8), `t = 122931 + 177147z`: buyer `18126933778 + 26121388032z`. -/
def route8r122931 : Chain :=
  ⟨⟨18126933778, 26121388032⟩, 14,
    [⟨⟨13412213947, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14322515572, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r122931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18126933778 26121388032 :=
  path (face J) hinv route8r122931 (by decide +kernel)

/-- Row (2,8), `t = 123177 + 177147z`: buyer `18163207954 + 26121388032z`. -/
def route8r123177 : Chain :=
  ⟨⟨18163207954, 26121388032⟩, 14,
    [⟨⟨16145073739, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨398643796, 573308928⟩, true, 18, 18⟩,
     ⟨⟨13439053396, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r123177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18163207954 26121388032 :=
  path (face J) hinv route8r123177 (by decide +kernel)

/-- Row (2,8), `t = 123261 + 177147z`: buyer `18175594258 + 26121388032z`. -/
def route8r123261 : Chain :=
  ⟨⟨18175594258, 26121388032⟩, 14,
    [⟨⟨10086163570, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨88647922, 127401984⟩, true, 19, 19⟩,
     ⟨⟨1681027291, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6724109044, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r123261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18175594258 26121388032 :=
  path (face J) hinv route8r123261 (by decide +kernel)

/-- Row (2,8), `t = 123367 + 177147z`: buyer `18191224594 + 26121388032z`. -/
def route8r123367 : Chain :=
  ⟨⟨18191224594, 26121388032⟩, 14,
    [⟨⟨10779984946, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨946390996, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨13459783060, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r123367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18191224594 26121388032 :=
  path (face J) hinv route8r123367 (by decide +kernel)

/-- Row (2,8), `t = 123996 + 177147z`: buyer `18283974418 + 26121388032z`. -/
def route8r123996 : Chain :=
  ⟨⟨18283974418, 26121388032⟩, 14,
    [⟨⟨3611649268, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨356706100, 509607936⟩, true, 21, 21⟩,
     ⟨⟨13528409140, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r123996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18283974418 26121388032 :=
  path (face J) hinv route8r123996 (by decide +kernel)

/-- Row (2,8), `t = 124018 + 177147z`: buyer `18287218450 + 26121388032z`. -/
def route8r124018 : Chain :=
  ⟨⟨18287218450, 26121388032⟩, 14,
    [⟨⟨6421849003, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨15222160306, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3805540084, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨14110507, 20155392⟩, true, 10, 10⟩,
     ⟨⟨1204096690, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨3382702354, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14449160251, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r124018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18287218450 26121388032 :=
  path (face J) hinv route8r124018 (by decide +kernel)

/-- Row (2,8), `t = 124415 + 177147z`: buyer `18345758482 + 26121388032z`. -/
def route8r124415 : Chain :=
  ⟨⟨18345758482, 26121388032⟩, 14,
    [⟨⟨3393530875, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9663609403, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r124415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18345758482 26121388032 :=
  path (face J) hinv route8r124415 (by decide +kernel)

/-- Row (2,8), `t = 124668 + 177147z`: buyer `18383064850 + 26121388032z`. -/
def route8r124668 : Chain :=
  ⟨⟨18383064850, 26121388032⟩, 14,
    [⟨⟨6800863339, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5738228443, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨89659819, 127401984⟩, true, 19, 19⟩,
     ⟨⟨6455506996, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r124668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18383064850 26121388032 :=
  path (face J) hinv route8r124668 (by decide +kernel)

/-- Row (2,8), `t = 124999 + 177147z`: buyer `18431872786 + 26121388032z`. -/
def route8r124999 : Chain :=
  ⟨⟨18431872786, 26121388032⟩, 14,
    [⟨⟨12945293371, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2557094923, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨5114189908, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3409460011, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13637839924, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r124999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18431872786 26121388032 :=
  path (face J) hinv route8r124999 (by decide +kernel)

/-- Row (2,8), `t = 125445 + 177147z`: buyer `18497638162 + 26121388032z`. -/
def route8r125445 : Chain :=
  ⟨⟨18497638162, 26121388032⟩, 14,
    [⟨⟨16442345035, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2566218763, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1710812530, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨6843250036, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r125445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18497638162 26121388032 :=
  path (face J) hinv route8r125445 (by decide +kernel)

/-- Row (2,8), `t = 125824 + 177147z`: buyer `18553523986 + 26121388032z`. -/
def route8r125824 : Chain :=
  ⟨⟨18553523986, 26121388032⟩, 14,
    [⟨⟨10994680882, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2895718420, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨13727850292, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r125824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18553523986 26121388032 :=
  path (face J) hinv route8r125824 (by decide +kernel)

/-- Row (2,8), `t = 125907 + 177147z`: buyer `18565762834 + 26121388032z`. -/
def route8r125907 : Chain :=
  ⟨⟨18565762834, 26121388032⟩, 14,
    [⟨⟨6519664315, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2444874139, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨965876203, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3863504818, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨13736905876, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r125907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18565762834 26121388032 :=
  path (face J) hinv route8r125907 (by decide +kernel)

/-- Row (2,8), `t = 126537 + 177147z`: buyer `18658660114 + 26121388032z`. -/
def route8r126537 : Chain :=
  ⟨⟨18658660114, 26121388032⟩, 14,
    [⟨⟨10354230802, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨546023890, 764411904⟩, true, 20, 20⟩,
     ⟨⟨6902820532, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r126537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18658660114 26121388032 :=
  path (face J) hinv route8r126537 (by decide +kernel)

/-- Row (2,8), `t = 127024 + 177147z`: buyer `18730471186 + 26121388032z`. -/
def route8r127024 : Chain :=
  ⟨⟨18730471186, 26121388032⟩, 14,
    [⟨⟨9866256427, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨649630027, 905969664⟩, false, 25, 25⟩,
     ⟨⟨6929387227, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11693340946, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r127024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18730471186 26121388032 :=
  path (face J) hinv route8r127024 (by decide +kernel)

/-- Row (2,8), `t = 127106 + 177147z`: buyer `18742562578 + 26121388032z`. -/
def route8r127106 : Chain :=
  ⟨⟨18742562578, 26121388032⟩, 14,
    [⟨⟨9872625556, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨13867720939, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r127106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18742562578 26121388032 :=
  path (face J) hinv route8r127106 (by decide +kernel)

/-- Row (2,8), `t = 127133 + 177147z`: buyer `18746543890 + 26121388032z`. -/
def route8r127133 : Chain :=
  ⟨⟨18746543890, 26121388032⟩, 14,
    [⟨⟨13870666738, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13166296939, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r127133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18746543890 26121388032 :=
  path (face J) hinv route8r127133 (by decide +kernel)

/-- Row (2,8), `t = 127189 + 177147z`: buyer `18754801426 + 26121388032z`. -/
def route8r127189 : Chain :=
  ⟨⟨18754801426, 26121388032⟩, 14,
    [⟨⟨4939536178, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3902843314, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2601895627, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨13876776532, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r127189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18754801426 26121388032 :=
  path (face J) hinv route8r127189 (by decide +kernel)

/-- Row (2,8), `t = 127661 + 177147z`: buyer `18824400658 + 26121388032z`. -/
def route8r127661 : Chain :=
  ⟨⟨18824400658, 26121388032⟩, 14,
    [⟨⟨13928273371, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨137718523, 191102976⟩, false, 18, 18⟩,
     ⟨⟨8813985490, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r127661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18824400658 26121388032 :=
  path (face J) hinv route8r127661 (by decide +kernel)

/-- Row (2,8), `t = 129729 + 177147z`: buyer `19129339666 + 26121388032z`. -/
def route8r129729 : Chain :=
  ⟨⟨19129339666, 26121388032⟩, 14,
    [⟨⟨17003857483, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨995196043, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨82933012, 113246208⟩, true, 22, 22⟩,
     ⟨⟨14153899348, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r129729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19129339666 26121388032 :=
  path (face J) hinv route8r129729 (by decide +kernel)

/-- Row (2,8), `t = 129813 + 177147z`: buyer `19141725970 + 26121388032z`. -/
def route8r129813 : Chain :=
  ⟨⟨19141725970, 26121388032⟩, 14,
    [⟨⟨5975042644, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10622298034, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2987521300, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7081532020, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r129813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19141725970 26121388032 :=
  path (face J) hinv route8r129813 (by decide +kernel)

/-- Row (2,8), `t = 130548 + 177147z`: buyer `19250106130 + 26121388032z`. -/
def route8r130548 : Chain :=
  ⟨⟨19250106130, 26121388032⟩, 14,
    [⟨⟨17111205451, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨10682441236, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨250369714, 339738624⟩, true, 22, 22⟩,
     ⟨⟨3560813812, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14243255092, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r130548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19250106130 26121388032 :=
  path (face J) hinv route8r130548 (by decide +kernel)

/-- Row (2,8), `t = 131098 + 177147z`: buyer `19331206930 + 26121388032z`. -/
def route8r131098 : Chain :=
  ⟨⟨19331206930, 26121388032⟩, 14,
    [⟨⟨3818510011, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨4525641460, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5727764980, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨7151630923, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18102565972, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r131098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19331206930 26121388032 :=
  path (face J) hinv route8r131098 (by decide +kernel)

/-- Row (2,8), `t = 131184 + 177147z`: buyer `19343888146 + 26121388032z`. -/
def route8r131184 : Chain :=
  ⟨⟨19343888146, 26121388032⟩, 14,
    [⟨⟨7156322452, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3223981387, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨18114441355, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18114441202, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r131184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19343888146 26121388032 :=
  path (face J) hinv route8r131184 (by decide +kernel)

/-- Row (2,8), `t = 131208 + 177147z`: buyer `19347427090 + 26121388032z`. -/
def route8r131208 : Chain :=
  ⟨⟨19347427090, 26121388032⟩, 14,
    [⟨⟨18117755227, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7157631691, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r131208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19347427090 26121388032 :=
  path (face J) hinv route8r131208 (by decide +kernel)

/-- Row (2,8), `t = 132474 + 177147z`: buyer `19534106386 + 26121388032z`. -/
def route8r132474 : Chain :=
  ⟨⟨19534106386, 26121388032⟩, 14,
    [⟨⟨12195046450, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨14453388379, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r132474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19534106386 26121388032 :=
  path (face J) hinv route8r132474 (by decide +kernel)

/-- Row (2,8), `t = 133139 + 177147z`: buyer `19632164626 + 26121388032z`. -/
def route8r133139 : Chain :=
  ⟨⟨19632164626, 26121388032⟩, 14,
    [⟨⟨8170842484, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14525942194, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3631485547, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r133139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19632164626 26121388032 :=
  path (face J) hinv route8r133139 (by decide +kernel)

/-- Row (2,8), `t = 133404 + 177147z`: buyer `19671240466 + 26121388032z`. -/
def route8r133404 : Chain :=
  ⟨⟨19671240466, 26121388032⟩, 14,
    [⟨⟨7277427307, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16374211435, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r133404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19671240466 26121388032 :=
  path (face J) hinv route8r133404 (by decide +kernel)

/-- Row (2,8), `t = 133817 + 177147z`: buyer `19732139794 + 26121388032z`. -/
def route8r133817 : Chain :=
  ⟨⟨19732139794, 26121388032⟩, 14,
    [⟨⟨1368741970, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨18478016434, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1824989275, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨162404443, 214990848⟩, true, 15, 15⟩,
     ⟨⟨18478016596, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r133817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19732139794 26121388032 :=
  path (face J) hinv route8r133817 (by decide +kernel)

/-- Row (2,8), `t = 133824 + 177147z`: buyer `19733171986 + 26121388032z`. -/
def route8r133824 : Chain :=
  ⟨⟨19733171986, 26121388032⟩, 14,
    [⟨⟨17540597323, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨4619745739, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨456271156, 603979776⟩, true, 26, 26⟩,
     ⟨⟨14600678068, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16649863858, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r133824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19733171986 26121388032 :=
  path (face J) hinv route8r133824 (by decide +kernel)

/-- Row (2,8), `t = 133914 + 177147z`: buyer `19746443026 + 26121388032z`. -/
def route8r133914 : Chain :=
  ⟨⟨19746443026, 26121388032⟩, 14,
    [⟨⟨17552393803, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2311426315, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2739468043, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨7305248692, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r133914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19746443026 26121388032 :=
  path (face J) hinv route8r133914 (by decide +kernel)

/-- Row (2,8), `t = 134193 + 177147z`: buyer `19787583250 + 26121388032z`. -/
def route8r134193 : Chain :=
  ⟨⟨19787583250, 26121388032⟩, 14,
    [⟨⟨17588962891, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨7320468619, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12353290804, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r134193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19787583250 26121388032 :=
  path (face J) hinv route8r134193 (by decide +kernel)

/-- Row (2,8), `t = 134566 + 177147z`: buyer `19842584338 + 26121388032z`. -/
def route8r134566 : Chain :=
  ⟨⟨19842584338, 26121388032⟩, 14,
    [⟨⟨16516836955, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨344100763, 452984832⟩, false, 24, 24⟩,
     ⟨⟨193556683, 254803968⟩, true, 20, 20⟩,
     ⟨⟨14681632843, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r134566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19842584338 26121388032 :=
  path (face J) hinv route8r134566 (by decide +kernel)

/-- Row (2,8), `t = 134793 + 177147z`: buyer `19876056850 + 26121388032z`. -/
def route8r134793 : Chain :=
  ⟨⟨19876056850, 26121388032⟩, 14,
    [⟨⟨11778404059, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1551065554, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7353199666, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r134793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19876056850 26121388032 :=
  path (face J) hinv route8r134793 (by decide +kernel)

/-- Row (2,8), `t = 135603 + 177147z`: buyer `19995496210 + 26121388032z`. -/
def route8r135603 : Chain :=
  ⟨⟨19995496210, 26121388032⟩, 14,
    [⟨⟨11849182939, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨8322059890, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14794772914, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14794773076, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7021738036, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r135603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19995496210 26121388032 :=
  path (face J) hinv route8r135603 (by decide +kernel)

/-- Row (2,8), `t = 136281 + 177147z`: buyer `20095471378 + 26121388032z`. -/
def route8r136281 : Chain :=
  ⟨⟨20095471378, 26121388032⟩, 14,
    [⟨⟨17862641227, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨7434372628, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14868745300, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r136281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20095471378 26121388032 :=
  path (face J) hinv route8r136281 (by decide +kernel)

/-- Row (2,8), `t = 136842 + 177147z`: buyer `20178194194 + 26121388032z`. -/
def route8r136842 : Chain :=
  ⟨⟨20178194194, 26121388032⟩, 14,
    [⟨⟨7085895355, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨14929952347, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r136842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20178194194 26121388032 :=
  path (face J) hinv route8r136842 (by decide +kernel)

/-- Row (2,8), `t = 136877 + 177147z`: buyer `20183355154 + 26121388032z`. -/
def route8r136877 : Chain :=
  ⟨⟨20183355154, 26121388032⟩, 14,
    [⟨⟨10631561563, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨14933770930, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3733442731, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16800492340, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r136877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20183355154 26121388032 :=
  path (face J) hinv route8r136877 (by decide +kernel)

/-- Row (2,8), `t = 137023 + 177147z`: buyer `20204883730 + 26121388032z`. -/
def route8r137023 : Chain :=
  ⟨⟨20204883730, 26121388032⟩, 14,
    [⟨⟨3547633906, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨5606137531, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨14949700075, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r137023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20204883730 26121388032 :=
  path (face J) hinv route8r137023 (by decide +kernel)

/-- Row (2,8), `t = 137100 + 177147z`: buyer `20216237842 + 26121388032z`. -/
def route8r137100 : Chain :=
  ⟨⟨20216237842, 26121388032⟩, 14,
    [⟨⟨17969989195, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨467440651, 603979776⟩, true, 26, 26⟩,
     ⟨⟨14958101044, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r137100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20216237842 26121388032 :=
  path (face J) hinv route8r137100 (by decide +kernel)

/-- Row (2,8), `t = 137786 + 177147z`: buyer `20317392658 + 26121388032z`. -/
def route8r137786 : Chain :=
  ⟨⟨20317392658, 26121388032⟩, 14,
    [⟨⟨3758236507, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨14269554235, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r137786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20317392658 26121388032 :=
  path (face J) hinv route8r137786 (by decide +kernel)

/-- Row (2,8), `t = 139017 + 177147z`: buyer `20498910994 + 26121388032z`. -/
def route8r139017 : Chain :=
  ⟨⟨20498910994, 26121388032⟩, 14,
    [⟨⟨18221254219, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨8531579476, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15167252404, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r139017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20498910994 26121388032 :=
  path (face J) hinv route8r139017 (by decide +kernel)

/-- Row (2,8), `t = 139184 + 177147z`: buyer `20523536146 + 26121388032z`. -/
def route8r139184 : Chain :=
  ⟨⟨20523536146, 26121388032⟩, 14,
    [⟨⟨7207167700, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5694552244, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨133466068, 169869312⟩, true, 21, 21⟩,
     ⟨⟨7592736340, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r139184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20523536146 26121388032 :=
  path (face J) hinv route8r139184 (by decide +kernel)

/-- Row (2,8), `t = 140376 + 177147z`: buyer `20699303698 + 26121388032z`. -/
def route8r140376 : Chain :=
  ⟨⟨20699303698, 26121388032⟩, 14,
    [⟨⟨18399381067, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2871660754, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨15315524020, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r140376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20699303698 26121388032 :=
  path (face J) hinv route8r140376 (by decide +kernel)

/-- Row (2,8), `t = 140487 + 177147z`: buyer `20715671314 + 26121388032z`. -/
def route8r140487 : Chain :=
  ⟨⟨20715671314, 26121388032⟩, 14,
    [⟨⟨7274639035, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3831908626, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r140487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20715671314 26121388032 :=
  path (face J) hinv route8r140487 (by decide +kernel)

/-- Row (2,8), `t = 140682 + 177147z`: buyer `20744425234 + 26121388032z`. -/
def route8r140682 : Chain :=
  ⟨⟨20744425234, 26121388032⟩, 14,
    [⟨⟨4097664244, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15348909682, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r140682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20744425234 26121388032 :=
  path (face J) hinv route8r140682 (by decide +kernel)

/-- Row (2,8), `t = 140911 + 177147z`: buyer `20778192658 + 26121388032z`. -/
def route8r140911 : Chain :=
  ⟨⟨20778192658, 26121388032⟩, 14,
    [⟨⟨11530420786, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2882605195, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨3242930644, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1621465300, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7686947188, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r140911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20778192658 26121388032 :=
  path (face J) hinv route8r140911 (by decide +kernel)

/-- Row (2,8), `t = 141312 + 177147z`: buyer `20837322514 + 26121388032z`. -/
def route8r141312 : Chain :=
  ⟨⟨20837322514, 26121388032⟩, 14,
    [⟨⟨18522064459, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨3854411218, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3854411227, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11563233652, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r141312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20837322514 26121388032 :=
  path (face J) hinv route8r141312 (by decide +kernel)

/-- Row (2,8), `t = 141514 + 177147z`: buyer `20867108626 + 26121388032z`. -/
def route8r141514 : Chain :=
  ⟨⟨20867108626, 26121388032⟩, 14,
    [⟨⟨7327818667, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3859920946, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1373966002, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨19540849780, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨16487591995, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r141514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20867108626 26121388032 :=
  path (face J) hinv route8r141514 (by decide +kernel)

/-- Row (2,8), `t = 142243 + 177147z`: buyer `20974604050 + 26121388032z`. -/
def route8r142243 : Chain :=
  ⟨⟨20974604050, 26121388032⟩, 14,
    [⟨⟨7365567403, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨15519220210, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3879805051, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16572526651, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r142243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20974604050 26121388032 :=
  path (face J) hinv route8r142243 (by decide +kernel)

/-- Row (2,8), `t = 142650 + 177147z`: buyer `21034618642 + 26121388032z`. -/
def route8r142650 : Chain :=
  ⟨⟨21034618642, 26121388032⟩, 14,
    [⟨⟨7781812660, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4377269620, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r142650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21034618642 26121388032 :=
  path (face J) hinv route8r142650 (by decide +kernel)

/-- Row (2,8), `t = 142674 + 177147z`: buyer `21038157586 + 26121388032z`. -/
def route8r142674 : Chain :=
  ⟨⟨21038157586, 26121388032⟩, 14,
    [⟨⟨7387885243, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7783121899, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r142674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21038157586 26121388032 :=
  path (face J) hinv route8r142674 (by decide +kernel)

/-- Row (2,8), `t = 143139 + 177147z`: buyer `21106724626 + 26121388032z`. -/
def route8r143139 : Chain :=
  ⟨⟨21106724626, 26121388032⟩, 14,
    [⟨⟨18761533003, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨15616976914, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r143139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21106724626 26121388032 :=
  path (face J) hinv route8r143139 (by decide +kernel)

/-- Row (2,8), `t = 143196 + 177147z`: buyer `21115129618 + 26121388032z`. -/
def route8r143196 : Chain :=
  ⟨⟨21115129618, 26121388032⟩, 14,
    [⟨⟨7811597908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨51492466, 63700992⟩, false, 18, 18⟩,
     ⟨⟨586531378, 725594112⟩, false, 12, 12⟩,
     ⟨⟨8788047643, 10871635968⟩, true, 27, 27⟩], 14⟩

theorem row8r143196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21115129618 26121388032 :=
  path (face J) hinv route8r143196 (by decide +kernel)

/-- Row (2,8), `t = 144075 + 177147z`: buyer `21244743442 + 26121388032z`. -/
def route8r144075 : Chain :=
  ⟨⟨21244743442, 26121388032⟩, 14,
    [⟨⟨18884216395, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨8841992500, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7859548882, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r144075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21244743442 26121388032 :=
  path (face J) hinv route8r144075 (by decide +kernel)

/-- Row (2,8), `t = 144103 + 177147z`: buyer `21248872210 + 26121388032z`. -/
def route8r144103 : Chain :=
  ⟨⟨21248872210, 26121388032⟩, 14,
    [⟨⟨12591924274, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨3930538132, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨38863963, 47775744⟩, false, 16, 16⟩,
     ⟨⟨17687421748, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r144103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21248872210 26121388032 :=
  path (face J) hinv route8r144103 (by decide +kernel)

/-- Row (2,8), `t = 144220 + 177147z`: buyer `21266124562 + 26121388032z`. -/
def route8r144220 : Chain :=
  ⟨⟨21266124562, 26121388032⟩, 14,
    [⟨⟨4200715963, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨491716180, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1475148628, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨19914505300, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r144220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21266124562 26121388032 :=
  path (face J) hinv route8r144220 (by decide +kernel)

/-- Row (2,8), `t = 144287 + 177147z`: buyer `21276004114 + 26121388032z`. -/
def route8r144287 : Chain :=
  ⟨⟨21276004114, 26121388032⟩, 14,
    [⟨⟨7471408852, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3320626132, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨3735704395, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨15742227700, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r144287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21276004114 26121388032 :=
  path (face J) hinv route8r144287 (by decide +kernel)

/-- Row (2,8), `t = 145412 + 177147z`: buyer `21441892114 + 26121388032z`. -/
def route8r145412 : Chain :=
  ⟨⟨21441892114, 26121388032⟩, 14,
    [⟨⟨6693033844, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨495780283, 603979776⟩, false, 26, 26⟩,
     ⟨⟨15864969106, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r145412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21441892114 26121388032 :=
  path (face J) hinv route8r145412 (by decide +kernel)

/-- Row (2,8), `t = 146371 + 177147z`: buyer `21583302418 + 26121388032z`. -/
def route8r146371 : Chain :=
  ⟨⟨21583302418, 26121388032⟩, 14,
    [⟨⟨2842245586, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3197526292, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨7984799668, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r146371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21583302418 26121388032 :=
  path (face J) hinv route8r146371 (by decide +kernel)

/-- Row (2,8), `t = 146384 + 177147z`: buyer `21585219346 + 26121388032z`. -/
def route8r146384 : Chain :=
  ⟨⟨21585219346, 26121388032⟩, 14,
    [⟨⟨17967394900, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11103508, 13436928⟩, false, 11, 11⟩,
     ⟨⟨1996377202, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨17967394891, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r146384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21585219346 26121388032 :=
  path (face J) hinv route8r146384 (by decide +kernel)

/-- Row (2,8), `t = 146869 + 177147z`: buyer `21656735506 + 26121388032z`. -/
def route8r146869 : Chain :=
  ⟨⟨21656735506, 26121388032⟩, 14,
    [⟨⟨15210217531, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9013462228, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16023933172, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12017949652, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r146869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21656735506 26121388032 :=
  path (face J) hinv route8r146869 (by decide +kernel)

/-- Row (2,8), `t = 147569 + 177147z`: buyer `21759954706 + 26121388032z`. -/
def route8r147569 : Chain :=
  ⟨⟨21759954706, 26121388032⟩, 14,
    [⟨⟨11462033755, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨566026354, 679477248⟩, true, 23, 23⟩,
     ⟨⟨16100305300, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r147569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21759954706 26121388032 :=
  path (face J) hinv route8r147569 (by decide +kernel)

/-- Row (2,8), `t = 147759 + 177147z`: buyer `21787971346 + 26121388032z`. -/
def route8r147759 : Chain :=
  ⟨⟨21787971346, 26121388032⟩, 14,
    [⟨⟨18136164331, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨16121034955, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r147759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21787971346 26121388032 :=
  path (face J) hinv route8r147759 (by decide +kernel)

/-- Row (2,8), `t = 147910 + 177147z`: buyer `21810237202 + 26121388032z`. -/
def route8r147910 : Chain :=
  ⟨⟨21810237202, 26121388032⟩, 14,
    [⟨⟨18154698283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨319125556, 382205952⟩, true, 19, 19⟩,
     ⟨⟨4034377396, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r147910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21810237202 26121388032 :=
  path (face J) hinv route8r147910 (by decide +kernel)

/-- Row (2,8), `t = 148041 + 177147z`: buyer `21829553938 + 26121388032z`. -/
def route8r148041 : Chain :=
  ⟨⟨21829553938, 26121388032⟩, 14,
    [⟨⟨16151802139, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13628083051, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r148041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21829553938 26121388032 :=
  path (face J) hinv route8r148041 (by decide +kernel)

/-- Row (2,8), `t = 148059 + 177147z`: buyer `21832208146 + 26121388032z`. -/
def route8r148059 : Chain :=
  ⟨⟨21832208146, 26121388032⟩, 14,
    [⟨⟨16153766002, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1514415538, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨4038441499, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r148059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21832208146 26121388032 :=
  path (face J) hinv route8r148059 (by decide +kernel)

/-- Row (2,8), `t = 148237 + 177147z`: buyer `21858455314 + 26121388032z`. -/
def route8r148237 : Chain :=
  ⟨⟨21858455314, 26121388032⟩, 14,
    [⟨⟨5117297266, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨16173186418, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4043296603, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨17270878267, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r148237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21858455314 26121388032 :=
  path (face J) hinv route8r148237 (by decide +kernel)

/-- Row (2,8), `t = 151035 + 177147z`: buyer `22271037202 + 26121388032z`. -/
def route8r151035 : Chain :=
  ⟨⟨22271037202, 26121388032⟩, 14,
    [⟨⟨18538265179, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1544855419, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨16478457931, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r151035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22271037202 26121388032 :=
  path (face J) hinv route8r151035 (by decide +kernel)

/-- Row (2,8), `t = 151118 + 177147z`: buyer `22283276050 + 26121388032z`. -/
def route8r151118 : Chain :=
  ⟨⟨22283276050, 26121388032⟩, 14,
    [⟨⟨13911339538, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3091408786, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨16487513524, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r151118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22283276050 26121388032 :=
  path (face J) hinv route8r151118 (by decide +kernel)

/-- Row (2,8), `t = 151474 + 177147z`: buyer `22335770386 + 26121388032z`. -/
def route8r151474 : Chain :=
  ⟨⟨22335770386, 26121388032⟩, 14,
    [⟨⟨2941336018, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3309003028, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨16526354356, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r151474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22335770386 26121388032 :=
  path (face J) hinv route8r151474 (by decide +kernel)

/-- Row (2,8), `t = 152127 + 177147z`: buyer `22432059154 + 26121388032z`. -/
def route8r152127 : Chain :=
  ⟨⟨22432059154, 26121388032⟩, 14,
    [⟨⟨13293072091, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨12448199188, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨16597598923, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r152127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22432059154 26121388032 :=
  path (face J) hinv route8r152127 (by decide +kernel)

/-- Row (2,8), `t = 152366 + 177147z`: buyer `22467301138 + 26121388032z`. -/
def route8r152366 : Chain :=
  ⟨⟨22467301138, 26121388032⟩, 14,
    [⟨⟨1038979666, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3116938996, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1168852123, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨15779503675, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r152366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22467301138 26121388032 :=
  path (face J) hinv route8r152366 (by decide +kernel)

/-- Row (2,8), `t = 152370 + 177147z`: buyer `22467890962 + 26121388032z`. -/
def route8r152370 : Chain :=
  ⟨⟨22467890962, 26121388032⟩, 14,
    [⟨⟨13314305755, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨16624111060, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7889958964, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r152370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22467890962 26121388032 :=
  path (face J) hinv route8r152370 (by decide +kernel)

/-- Row (2,8), `t = 152634 + 177147z`: buyer `22506819346 + 26121388032z`. -/
def route8r152634 : Chain :=
  ⟨⟨22506819346, 26121388032⟩, 14,
    [⟨⟨20006061643, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨439090516, 509607936⟩, true, 21, 21⟩,
     ⟨⟨4163228596, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r152634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22506819346 26121388032 :=
  path (face J) hinv route8r152634 (by decide +kernel)

/-- Row (2,8), `t = 152864 + 177147z`: buyer `22540734226 + 26121388032z`. -/
def route8r152864 : Chain :=
  ⟨⟨22540734226, 26121388032⟩, 14,
    [⟨⟨11873308564, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8339004091, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r152864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22540734226 26121388032 :=
  path (face J) hinv route8r152864 (by decide +kernel)

/-- Row (2,8), `t = 152973 + 177147z`: buyer `22556806930 + 26121388032z`. -/
def route8r152973 : Chain :=
  ⟨⟨22556806930, 26121388032⟩, 14,
    [⟨⟨9388069012, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16689900466, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5280788818, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r152973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22556806930 26121388032 :=
  path (face J) hinv route8r152973 (by decide +kernel)

/-- Row (2,8), `t = 153054 + 177147z`: buyer `22568750866 + 26121388032z`. -/
def route8r153054 : Chain :=
  ⟨⟨22568750866, 26121388032⟩, 14,
    [⟨⟨8349368923, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21134340082, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r153054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22568750866 26121388032 :=
  path (face J) hinv route8r153054 (by decide +kernel)

/-- Row (2,8), `t = 153178 + 177147z`: buyer `22587035410 + 26121388032z`. -/
def route8r153178 : Chain :=
  ⟨⟨22587035410, 26121388032⟩, 14,
    [⟨⟨7931798443, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨9400650004, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨8356133332, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17846546491, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r153178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22587035410 26121388032 :=
  path (face J) hinv route8r153178 (by decide +kernel)

/-- Row (2,8), `t = 153268 + 177147z`: buyer `22600306450 + 26121388032z`. -/
def route8r153268 : Chain :=
  ⟨⟨22600306450, 26121388032⟩, 14,
    [⟨⟨11904688171, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨15872917618, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9406173403, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8361042994, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14109260050, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r153268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22600306450 26121388032 :=
  path (face J) hinv route8r153268 (by decide +kernel)

/-- Row (2,8), `t = 153540 + 177147z`: buyer `22640414482 + 26121388032z`. -/
def route8r153540 : Chain :=
  ⟨⟨22640414482, 26121388032⟩, 14,
    [⟨⟨18845732404, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8375880916, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1591904116, 1836660096⟩, true, 7, 7⟩,
     ⟨⟨2981453716, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨7950543355, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r153540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22640414482 26121388032 :=
  path (face J) hinv route8r153540 (by decide +kernel)

/-- Row (2,8), `t = 153575 + 177147z`: buyer `22645575442 + 26121388032z`. -/
def route8r153575 : Chain :=
  ⟨⟨22645575442, 26121388032⟩, 14,
    [⟨⟨16755580756, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨523611892, 603979776⟩, false, 26, 26⟩,
     ⟨⟨196354459, 226492416⟩, true, 23, 23⟩,
     ⟨⟨11928533563, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r153575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22645575442 26121388032 :=
  path (face J) hinv route8r153575 (by decide +kernel)

/-- Row (2,8), `t = 155222 + 177147z`: buyer `22888435474 + 26121388032z`. -/
def route8r155222 : Chain :=
  ⟨⟨22888435474, 26121388032⟩, 14,
    [⟨⟨8037639892, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5358426580, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨423859915, 483729408⟩, true, 13, 13⟩,
     ⟨⟨16935274171, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r155222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22888435474 26121388032 :=
  path (face J) hinv route8r155222 (by decide +kernel)

/-- Row (2,8), `t = 156560 + 177147z`: buyer `23085731602 + 26121388032z`. -/
def route8r156560 : Chain :=
  ⟨⟨23085731602, 26121388032⟩, 14,
    [⟨⟨12160385371, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8540627275, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨19216411444, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r156560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23085731602 26121388032 :=
  path (face J) hinv route8r156560 (by decide +kernel)

/-- Row (2,8), `t = 156734 + 177147z`: buyer `23111388946 + 26121388032z`. -/
def route8r156734 : Chain :=
  ⟨⟨23111388946, 26121388032⟩, 14,
    [⟨⟨8550119314, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12173900347, 13759414272⟩, false, 21, 21⟩], 14⟩

theorem row8r156734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23111388946 26121388032 :=
  path (face J) hinv route8r156734 (by decide +kernel)

/-- Row (2,8), `t = 156795 + 177147z`: buyer `23120383762 + 26121388032z`. -/
def route8r156795 : Chain :=
  ⟨⟨23120383762, 26121388032⟩, 14,
    [⟨⟨17106893938, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨642232882, 725594112⟩, false, 12, 12⟩,
     ⟨⟨4276723483, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r156795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23120383762 26121388032 :=
  path (face J) hinv route8r156795 (by decide +kernel)

/-- Row (2,8), `t = 156912 + 177147z`: buyer `23137636114 + 26121388032z`. -/
def route8r156912 : Chain :=
  ⟨⟨23137636114, 26121388032⟩, 14,
    [⟨⟨8559829522, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨642712114, 725594112⟩, false, 12, 12⟩,
     ⟨⟨10833534235, 12230590464⟩, true, 24, 24⟩], 14⟩

theorem row8r156912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23137636114 26121388032 :=
  path (face J) hinv route8r156912 (by decide +kernel)

/-- Row (2,8), `t = 156934 + 177147z`: buyer `23140880146 + 26121388032z`. -/
def route8r156934 : Chain :=
  ⟨⟨23140880146, 26121388032⟩, 14,
    [⟨⟨9142076107, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3210386068, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6420772306, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4280514868, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17122059316, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨19525117618, 22039921152⟩, true, 9, 9⟩], 14⟩

theorem row8r156934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23140880146 26121388032 :=
  path (face J) hinv route8r156934 (by decide +kernel)

/-- Row (2,8), `t = 156985 + 177147z`: buyer `23148400402 + 26121388032z`. -/
def route8r156985 : Chain :=
  ⟨⟨23148400402, 26121388032⟩, 14,
    [⟨⟨5419287154, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4281905899, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16257861460, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨18290094139, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r156985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23148400402 26121388032 :=
  path (face J) hinv route8r156985 (by decide +kernel)

/-- Row (2,8), `t = 157380 + 177147z`: buyer `23206645522 + 26121388032z`. -/
def route8r157380 : Chain :=
  ⟨⟨23206645522, 26121388032⟩, 14,
    [⟨⟨12878039602, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1609754932, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2146339954, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨8585359732, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r157380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23206645522 26121388032 :=
  path (face J) hinv route8r157380 (by decide +kernel)

/-- Row (2,8), `t = 158116 + 177147z`: buyer `23315173138 + 26121388032z`. -/
def route8r158116 : Chain :=
  ⟨⟨23315173138, 26121388032⟩, 14,
    [⟨⟨13816398898, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1617283090, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨8625509812, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r158116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23315173138 26121388032 :=
  path (face J) hinv route8r158116 (by decide +kernel)

/-- Row (2,8), `t = 158383 + 177147z`: buyer `23354543890 + 26121388032z`. -/
def route8r158383 : Chain :=
  ⟨⟨23354543890, 26121388032⟩, 14,
    [⟨⟨12960112690, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3645031636, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨8640075124, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r158383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23354543890 26121388032 :=
  path (face J) hinv route8r158383 (by decide +kernel)

/-- Row (2,8), `t = 158893 + 177147z`: buyer `23429746450 + 26121388032z`. -/
def route8r158893 : Chain :=
  ⟨⟨23429746450, 26121388032⟩, 14,
    [⟨⟨4113864946, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨17335793044, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨541743499, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1028466226, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨13001844763, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r158893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23429746450 26121388032 :=
  path (face J) hinv route8r158893 (by decide +kernel)

/-- Row (2,8), `t = 159415 + 177147z`: buyer `23506718482 + 26121388032z`. -/
def route8r159415 : Chain :=
  ⟨⟨23506718482, 26121388032⟩, 14,
    [⟨⟨17392745035, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13044558772, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨18573209659, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r159415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23506718482 26121388032 :=
  path (face J) hinv route8r159415 (by decide +kernel)

/-- Row (2,8), `t = 159529 + 177147z`: buyer `23523528466 + 26121388032z`. -/
def route8r159529 : Chain :=
  ⟨⟨23523528466, 26121388032⟩, 14,
    [⟨⟨4646622907, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8702591410, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22028434516, 24461180928⟩, false, 25, 25⟩], 14⟩

theorem row8r159529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23523528466 26121388032 :=
  path (face J) hinv route8r159529 (by decide +kernel)

/-- Row (2,8), `t = 159553 + 177147z`: buyer `23527067410 + 26121388032z`. -/
def route8r159553 : Chain :=
  ⟨⟨23527067410, 26121388032⟩, 14,
    [⟨⟨8703900658, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14687832178, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨13055850802, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨18589287826, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r159553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23527067410 26121388032 :=
  path (face J) hinv route8r159553 (by decide +kernel)

/-- Row (2,8), `t = 160071 + 177147z`: buyer `23603449618 + 26121388032z`. -/
def route8r160071 : Chain :=
  ⟨⟨23603449618, 26121388032⟩, 14,
    [⟨⟨17464316914, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4366079227, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r160071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23603449618 26121388032 :=
  path (face J) hinv route8r160071 (by decide +kernel)

/-- Row (2,8), `t = 160483 + 177147z`: buyer `23664201490 + 26121388032z`. -/
def route8r160483 : Chain :=
  ⟨⟨23664201490, 26121388032⟩, 14,
    [⟨⟨5540041684, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4155031252, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨8754633748, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17509267540, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r160483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23664201490 26121388032 :=
  path (face J) hinv route8r160483 (by decide +kernel)

/-- Row (2,8), `t = 161054 + 177147z`: buyer `23748398866 + 26121388032z`. -/
def route8r161054 : Chain :=
  ⟨⟨23748398866, 26121388032⟩, 14,
    [⟨⟨8339629780, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨9884005588, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8785782811, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r161054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23748398866 26121388032 :=
  path (face J) hinv route8r161054 (by decide +kernel)

/-- Row (2,8), `t = 161114 + 177147z`: buyer `23757246226 + 26121388032z`. -/
def route8r161114 : Chain :=
  ⟨⟨23757246226, 26121388032⟩, 14,
    [⟨⟨2197263979, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨16685473339, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r161114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23757246226 26121388032 :=
  path (face J) hinv route8r161114 (by decide +kernel)

/-- Row (2,8), `t = 161302 + 177147z`: buyer `23784967954 + 26121388032z`. -/
def route8r161302 : Chain :=
  ⟨⟨23784967954, 26121388032⟩, 14,
    [⟨⟨14094795826, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6599483668, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨17598623284, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r161302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23784967954 26121388032 :=
  path (face J) hinv route8r161302 (by decide +kernel)

/-- Row (2,8), `t = 161748 + 177147z`: buyer `23850733330 + 26121388032z`. -/
def route8r161748 : Chain :=
  ⟨⟨23850733330, 26121388032⟩, 14,
    [⟨⟨7444947700, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8823641716, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r161748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23850733330 26121388032 :=
  path (face J) hinv route8r161748 (by decide +kernel)

/-- Row (2,8), `t = 161926 + 177147z`: buyer `23876980498 + 26121388032z`. -/
def route8r161926 : Chain :=
  ⟨⟨23876980498, 26121388032⟩, 14,
    [⟨⟨8384783275, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18865762516, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨8833351924, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18865762363, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r161926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23876980498 26121388032 :=
  path (face J) hinv route8r161926 (by decide +kernel)

/-- Row (2,8), `t = 162149 + 177147z`: buyer `23909863186 + 26121388032z`. -/
def route8r162149 : Chain :=
  ⟨⟨23909863186, 26121388032⟩, 14,
    [⟨⟨12594495835, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4422758482, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r162149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23909863186 26121388032 :=
  path (face J) hinv route8r162149 (by decide +kernel)

/-- Row (2,8), `t = 162667 + 177147z`: buyer `23986245394 + 26121388032z`. -/
def route8r162667 : Chain :=
  ⟨⟨23986245394, 26121388032⟩, 14,
    [⟨⟨6317365042, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨4436887348, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4991498452, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨17747549524, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r162667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23986245394 26121388032 :=
  path (face J) hinv route8r162667 (by decide +kernel)

/-- Row (2,8), `t = 163060 + 177147z`: buyer `24044195602 + 26121388032z`. -/
def route8r163060 : Chain :=
  ⟨⟨24044195602, 26121388032⟩, 14,
    [⟨⟨8895213595, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18997882939, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r163060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24044195602 26121388032 :=
  path (face J) hinv route8r163060 (by decide +kernel)

/-- Row (2,8), `t = 163219 + 177147z`: buyer `24067641106 + 26121388032z`. -/
def route8r163219 : Chain :=
  ⟨⟨24067641106, 26121388032⟩, 14,
    [⟨⟨14262305842, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10016873236, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨17807774644, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r163219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24067641106 26121388032 :=
  path (face J) hinv route8r163219 (by decide +kernel)

/-- Row (2,8), `t = 163416 + 177147z`: buyer `24096689938 + 26121388032z`. -/
def route8r163416 : Chain :=
  ⟨⟨24096689938, 26121388032⟩, 14,
    [⟨⟨21419279947, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨8914634011, 9663676416⟩, true, 30, 30⟩], 14⟩

theorem row8r163416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24096689938 26121388032 :=
  path (face J) hinv route8r163416 (by decide +kernel)

/-- Row (2,8), `t = 163786 + 177147z`: buyer `24151248658 + 26121388032z`. -/
def route8r163786 : Chain :=
  ⟨⟨24151248658, 26121388032⟩, 14,
    [⟨⟨14311851058, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨8934818068, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨279213067, 301989888⟩, false, 25, 25⟩,
     ⟨⟨20103340852, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r163786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24151248658 26121388032 :=
  path (face J) hinv route8r163786 (by decide +kernel)

/-- Row (2,8), `t = 164336 + 177147z`: buyer `24232349458 + 26121388032z`. -/
def route8r164336 : Chain :=
  ⟨⟨24232349458, 26121388032⟩, 14,
    [⟨⟨12764365147, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8964821611, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r164336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24232349458 26121388032 :=
  path (face J) hinv route8r164336 (by decide +kernel)

/-- Row (2,8), `t = 164409 + 177147z`: buyer `24243113746 + 26121388032z`. -/
def route8r164409 : Chain :=
  ⟨⟨24243113746, 26121388032⟩, 14,
    [⟨⟨15134856562, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17937607771, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r164409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24243113746 26121388032 :=
  path (face J) hinv route8r164409 (by decide +kernel)

/-- Row (2,8), `t = 164439 + 177147z`: buyer `24247537426 + 26121388032z`. -/
def route8r164439 : Chain :=
  ⟨⟨24247537426, 26121388032⟩, 14,
    [⟨⟨4257455131, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4485220219, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r164439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24247537426 26121388032 :=
  path (face J) hinv route8r164439 (by decide +kernel)

/-- Row (2,8), `t = 164501 + 177147z`: buyer `24256679698 + 26121388032z`. -/
def route8r164501 : Chain :=
  ⟨⟨24256679698, 26121388032⟩, 14,
    [⟨⟨17947645300, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6730366987, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨17947645291, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r164501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24256679698 26121388032 :=
  path (face J) hinv route8r164501 (by decide +kernel)

/-- Row (2,8), `t = 164528 + 177147z`: buyer `24260661010 + 26121388032z`. -/
def route8r164528 : Chain :=
  ⟨⟨24260661010, 26121388032⟩, 14,
    [⟨⟨12779278228, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4487647771, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r164528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24260661010 26121388032 :=
  path (face J) hinv route8r164528 (by decide +kernel)

/-- Row (2,8), `t = 164568 + 177147z`: buyer `24266559250 + 26121388032z`. -/
def route8r164568 : Chain :=
  ⟨⟨24266559250, 26121388032⟩, 14,
    [⟨⟨21570274891, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨2244369403, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2396697211, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨8977477618, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20199324628, 21743271936⟩, false, 28, 28⟩], 14⟩

theorem row8r164568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24266559250 26121388032 :=
  path (face J) hinv route8r164568 (by decide +kernel)

/-- Row (2,8), `t = 165041 + 177147z`: buyer `24336305938 + 26121388032z`. -/
def route8r165041 : Chain :=
  ⟨⟨24336305938, 26121388032⟩, 14,
    [⟨⟨18006561172, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9614343115, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨12168153010, 13060694016⟩, true, 13, 13⟩,
     ⟨⟨17092165483, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r165041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24336305938 26121388032 :=
  path (face J) hinv route8r165041 (by decide +kernel)

/-- Row (2,8), `t = 165163 + 177147z`: buyer `24354295570 + 26121388032z`. -/
def route8r165163 : Chain :=
  ⟨⟨24354295570, 26121388032⟩, 14,
    [⟨⟨14432175154, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨9009935803, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1900533268, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨3608043796, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨18019871794, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r165163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24354295570 26121388032 :=
  path (face J) hinv route8r165163 (by decide +kernel)

/-- Row (2,8), `t = 165733 + 177147z`: buyer `24438345490 + 26121388032z`. -/
def route8r165733 : Chain :=
  ⟨⟨24438345490, 26121388032⟩, 14,
    [⟨⟨5721277042, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨18082060786, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3814184692, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨19309310011, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r165733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24438345490 26121388032 :=
  path (face J) hinv route8r165733 (by decide +kernel)

/-- Row (2,8), `t = 166116 + 177147z`: buyer `24494821138 + 26121388032z`. -/
def route8r166116 : Chain :=
  ⟨⟨24494821138, 26121388032⟩, 14,
    [⟨⟨4838483188, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3398221387, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨9061923700, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r166116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24494821138 26121388032 :=
  path (face J) hinv route8r166116 (by decide +kernel)

/-- Row (2,8), `t = 168241 + 177147z`: buyer `24808165138 + 26121388032z`. -/
def route8r168241 : Chain :=
  ⟨⟨24808165138, 26121388032⟩, 14,
    [⟨⟨14701134898, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨9177846139, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r168241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24808165138 26121388032 :=
  path (face J) hinv route8r168241 (by decide +kernel)

/-- Row (2,8), `t = 168762 + 177147z`: buyer `24884989714 + 26121388032z`. -/
def route8r168762 : Chain :=
  ⟨⟨24884989714, 26121388032⟩, 14,
    [⟨⟨22119990859, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨1294631380, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨18412535188, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r168762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24884989714 26121388032 :=
  path (face J) hinv route8r168762 (by decide +kernel)

/-- Row (2,8), `t = 169216 + 177147z`: buyer `24951934738 + 26121388032z`. -/
def route8r169216 : Chain :=
  ⟨⟨24951934738, 26121388032⟩, 14,
    [⟨⟨8762270635, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18462068155, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨19715108923, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r169216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24951934738 26121388032 :=
  path (face J) hinv route8r169216 (by decide +kernel)

/-- Row (2,8), `t = 169581 + 177147z`: buyer `25005756178 + 26121388032z`. -/
def route8r169581 : Chain :=
  ⟨⟨25005756178, 26121388032⟩, 14,
    [⟨⟨22227338827, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨6938209099, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨18501890932, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r169581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25005756178 26121388032 :=
  path (face J) hinv route8r169581 (by decide +kernel)

/-- Row (2,8), `t = 169887 + 177147z`: buyer `25050877714 + 26121388032z`. -/
def route8r169887 : Chain :=
  ⟨⟨25050877714, 26121388032⟩, 14,
    [⟨⟨22267446859, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨4633819147, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨18535276594, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r169887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25050877714 26121388032 :=
  path (face J) hinv route8r169887 (by decide +kernel)

/-- Row (2,8), `t = 170373 + 177147z`: buyer `25122541330 + 26121388032z`. -/
def route8r170373 : Chain :=
  ⟨⟨25122541330, 26121388032⟩, 14,
    [⟨⟨22331147851, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨326747476, 339738624⟩, true, 22, 22⟩,
     ⟨⟨4647075220, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨20911838491, 21743271936⟩, true, 28, 28⟩], 14⟩

theorem row8r170373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25122541330 26121388032 :=
  path (face J) hinv route8r170373 (by decide +kernel)

/-- Row (2,8), `t = 170400 + 177147z`: buyer `25126522642 + 26121388032z`. -/
def route8r170400 : Chain :=
  ⟨⟨25126522642, 26121388032⟩, 14,
    [⟨⟨22334686795, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨4647811627, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨18591246676, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r170400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25126522642 26121388032 :=
  path (face J) hinv route8r170400 (by decide +kernel)

/-- Row (2,8), `t = 170811 + 177147z`: buyer `25187127058 + 26121388032z`. -/
def route8r170811 : Chain :=
  ⟨⟨25187127058, 26121388032⟩, 14,
    [⟨⟨14925704923, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨7862099707, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨4659022036, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6988533076, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r170811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25187127058 26121388032 :=
  path (face J) hinv route8r170811 (by decide +kernel)

/-- Row (2,8), `t = 171042 + 177147z`: buyer `25221189394 + 26121388032z`. -/
def route8r171042 : Chain :=
  ⟨⟨25221189394, 26121388032⟩, 14,
    [⟨⟨9330645556, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6997984084, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7872732082, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨15745464370, 16307453952⟩, false, 26, 26⟩], 14⟩

theorem row8r171042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25221189394 26121388032 :=
  path (face J) hinv route8r171042 (by decide +kernel)

/-- Row (2,8), `t = 171219 + 177147z`: buyer `25247289106 + 26121388032z`. -/
def route8r171219 : Chain :=
  ⟨⟨25247289106, 26121388032⟩, 14,
    [⟨⟨4987118836, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨437826619, 452984832⟩, true, 24, 24⟩,
     ⟨⟨18680602420, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r171219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25247289106 26121388032 :=
  path (face J) hinv route8r171219 (by decide +kernel)

/-- Row (2,8), `t = 171525 + 177147z`: buyer `25292410642 + 26121388032z`. -/
def route8r171525 : Chain :=
  ⟨⟨25292410642, 26121388032⟩, 14,
    [⟨⟨22482142795, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨18713988082, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r171525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25292410642 26121388032 :=
  path (face J) hinv route8r171525 (by decide +kernel)

/-- Row (2,8), `t = 171576 + 177147z`: buyer `25299930898 + 26121388032z`. -/
def route8r171576 : Chain :=
  ⟨⟨25299930898, 26121388032⟩, 14,
    [⟨⟨1754958034, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨9359776180, 9663676416⟩, false, 30, 30⟩], 14⟩

theorem row8r171576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25299930898 26121388032 :=
  path (face J) hinv route8r171576 (by decide +kernel)

/-- Row (2,8), `t = 171967 + 177147z`: buyer `25357586194 + 26121388032z`. -/
def route8r171967 : Chain :=
  ⟨⟨25357586194, 26121388032⟩, 14,
    [⟨⟨15026717746, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨18762211819, 19327352832⟩, true, 31, 31⟩], 14⟩

theorem row8r171967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25357586194 26121388032 :=
  path (face J) hinv route8r171967 (by decide +kernel)

/-- Row (2,8), `t = 172112 + 177147z`: buyer `25378967314 + 26121388032z`. -/
def route8r172112 : Chain :=
  ⟨⟨25378967314, 26121388032⟩, 14,
    [⟨⟨21125285803, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2819885275, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨11279541106, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨4694507956, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r172112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25378967314 26121388032 :=
  path (face J) hinv route8r172112 (by decide +kernel)

/-- Row (2,8), `t = 174904 + 177147z`: buyer `25790664466 + 26121388032z`. -/
def route8r174904 : Chain :=
  ⟨⟨25790664466, 26121388032⟩, 14,
    [⟨⟨10733989906, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨24151477339, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨20377809010, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨7253624404, 7346640384⟩, false, 9, 9⟩,
     ⟨⟨4770662194, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7155993268, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r174904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25790664466 26121388032 :=
  path (face J) hinv route8r174904 (by decide +kernel)

/-- Row (2,8), `t = 175048 + 177147z`: buyer `25811898130 + 26121388032z`. -/
def route8r175048 : Chain :=
  ⟨⟨25811898130, 26121388032⟩, 14,
    [⟨⟨9064260523, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨9549179803, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨20394586171, 20639121408⟩, false, 20, 20⟩], 14⟩

theorem row8r175048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25811898130 26121388032 :=
  path (face J) hinv route8r175048 (by decide +kernel)

/-- Row (2,8), `t = 175056 + 177147z`: buyer `25813077778 + 26121388032z`. -/
def route8r175056 : Chain :=
  ⟨⟨25813077778, 26121388032⟩, 14,
    [⟨⟨24172466068, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19099232443, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r175056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25813077778 26121388032 :=
  path (face J) hinv route8r175056 (by decide +kernel)

/-- Row (2,8), `t = 175121 + 177147z`: buyer `25822662418 + 26121388032z`. -/
def route8r175121 : Chain :=
  ⟨⟨25822662418, 26121388032⟩, 14,
    [⟨⟨4776581044, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨895608946, 905969664⟩, false, 25, 25⟩,
     ⟨⟨12090720763, 12230590464⟩, false, 24, 24⟩], 14⟩

theorem row8r175121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25822662418 26121388032 :=
  path (face J) hinv route8r175121 (by decide +kernel)

/-- Row (2,8), `t = 175599 + 177147z`: buyer `25893146386 + 26121388032z`. -/
def route8r175599 : Chain :=
  ⟨⟨25893146386, 26121388032⟩, 14,
    [⟨⟨19158475636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7184428363, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8082481906, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r175599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25893146386 26121388032 :=
  path (face J) hinv route8r175599 (by decide +kernel)

/-- Row (2,8), `t = 175694 + 177147z`: buyer `25907154706 + 26121388032z`. -/
def route8r175694 : Chain :=
  ⟨⟨25907154706, 26121388032⟩, 14,
    [⟨⟨19168840459, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨18195422779, 18345885696⟩, false, 23, 23⟩], 14⟩

theorem row8r175694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25907154706 26121388032 :=
  path (face J) hinv route8r175694 (by decide +kernel)

/-- Row (2,8), `t = 176139 + 177147z`: buyer `25972772626 + 26121388032z`. -/
def route8r176139 : Chain :=
  ⟨⟨25972772626, 26121388032⟩, 14,
    [⟨⟨19217391508, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1201086964, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨9120754171, 9172942848⟩, false, 22, 22⟩], 14⟩

theorem row8r176139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25972772626 26121388032 :=
  path (face J) hinv route8r176139 (by decide +kernel)

/-- Row (2,8), `t = 176679 + 177147z`: buyer `26052398866 + 26121388032z`. -/
def route8r176679 : Chain :=
  ⟨⟨26052398866, 26121388032⟩, 14,
    [⟨⟨4574358100, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨19276307380, 19327352832⟩, false, 31, 31⟩], 14⟩

theorem row8r176679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26052398866 26121388032 :=
  path (face J) hinv route8r176679 (by decide +kernel)

/-- Row (2,8), `t = 176887 + 177147z`: buyer `26083069714 + 26121388032z`. -/
def route8r176887 : Chain :=
  ⟨⟨26083069714, 26121388032⟩, 14,
    [⟨⟨19299000907, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14474250676, 14495514624⟩, false, 29, 29⟩], 14⟩

theorem row8r176887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26083069714 26121388032 :=
  path (face J) hinv route8r176887 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row8
