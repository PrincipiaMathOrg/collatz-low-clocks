import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,12) part A: 909 of 1818 new classes

Formalizes part A of the 1818 new exact face-price Bottom-helper
paths of n-1c839e3623 on row (2,12) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 909 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11944 mod-59049
classes, whose 35832 lifts are excluded; parents 12457, 14198, 17768, 20365, 22629, 32140, 51060, 51823 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row12A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 293 + 177147z`: buyer `691957522 + 417942208512z`. -/
def route12r293 : Chain :=
  ⟨⟨691957522, 417942208512⟩, 18,
    [⟨⟨68341483, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨511983019, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 691957522 417942208512 :=
  path (face J) hinv route12r293 (by decide +kernel)

/-- Row (2,12), `t = 410 + 177147z`: buyer `967995154 + 417942208512z`. -/
def route12r410 : Chain :=
  ⟨⟨967995154, 417942208512⟩, 18,
    [⟨⟨805752811, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨22382011, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15934123, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨147538, 63700992⟩, true, 18, 18⟩,
     ⟨⟨179056180, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 967995154 417942208512 :=
  path (face J) hinv route12r410 (by decide +kernel)

/-- Row (2,12), `t = 469 + 177147z`: buyer `1107193618 + 417942208512z`. -/
def route12r469 : Chain :=
  ⟨⟨1107193618, 417942208512⟩, 18,
    [⟨⟨921620683, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨153603442, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨819218395, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1107193618 417942208512 :=
  path (face J) hinv route12r469 (by decide +kernel)

/-- Row (2,12), `t = 490 + 177147z`: buyer `1156738834 + 417942208512z`. -/
def route12r490 : Chain :=
  ⟨⟨1156738834, 417942208512⟩, 18,
    [⟨⟨427938571, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨481430827, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨361073179, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1156738834 417942208512 :=
  path (face J) hinv route12r490 (by decide +kernel)

/-- Row (2,12), `t = 536 + 177147z`: buyer `1265266450 + 417942208512z`. -/
def route12r536 : Chain :=
  ⟨⟨1265266450, 417942208512⟩, 18,
    [⟨⟨131649931, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8228116, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨468088660, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1265266450 417942208512 :=
  path (face J) hinv route12r536 (by decide +kernel)

/-- Row (2,12), `t = 559 + 177147z`: buyer `1319530258 + 417942208512z`. -/
def route12r559 : Chain :=
  ⟨⟨1319530258, 417942208512⟩, 18,
    [⟨⟨488163700, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3813778, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨308916091, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1319530258 417942208512 :=
  path (face J) hinv route12r559 (by decide +kernel)

/-- Row (2,12), `t = 566 + 177147z`: buyer `1336045330 + 417942208512z`. -/
def route12r566 : Chain :=
  ⟨⟨1336045330, 417942208512⟩, 18,
    [⟨⟨263910187, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨988546987, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1336045330 417942208512 :=
  path (face J) hinv route12r566 (by decide +kernel)

/-- Row (2,12), `t = 747 + 177147z`: buyer `1763077906 + 417942208512z`. -/
def route12r747 : Chain :=
  ⟨⟨1763077906, 417942208512⟩, 18,
    [⟨⟨1487596978, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨619132978, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16324786, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨91723186, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1304510644, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1763077906 417942208512 :=
  path (face J) hinv route12r747 (by decide +kernel)

/-- Row (2,12), `t = 793 + 177147z`: buyer `1871605522 + 417942208512z`. -/
def route12r793 : Chain :=
  ⟨⟨1871605522, 417942208512⟩, 18,
    [⟨⟨219081394, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1384810795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1871605522 417942208512 :=
  path (face J) hinv route12r793 (by decide +kernel)

/-- Row (2,12), `t = 809 + 177147z`: buyer `1909354258 + 417942208512z`. -/
def route12r809 : Chain :=
  ⟨⟨1909354258, 417942208512⟩, 18,
    [⟨⟨377156395, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨297999892, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1164052, 254803968⟩, true, 20, 20⟩,
     ⟨⟨706370644, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1909354258 417942208512 :=
  path (face J) hinv route12r809 (by decide +kernel)

/-- Row (2,12), `t = 1020 + 177147z`: buyer `2407165714 + 417942208512z`. -/
def route12r1020 : Chain :=
  ⟨⟨2407165714, 417942208512⟩, 18,
    [⟨⟨2139702859, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨211328587, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨222634027, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1781074612, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r1020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2407165714 417942208512 :=
  path (face J) hinv route12r1020 (by decide +kernel)

/-- Row (2,12), `t = 1145 + 177147z`: buyer `2702077714 + 417942208512z`. -/
def route12r1145 : Chain :=
  ⟨⟨2702077714, 417942208512⟩, 18,
    [⟨⟨2279878066, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨711658324, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨140574484, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1999281556, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r1145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2702077714 417942208512 :=
  path (face J) hinv route12r1145 (by decide +kernel)

/-- Row (2,12), `t = 1598 + 177147z`: buyer `3770838802 + 417942208512z`. -/
def route12r1598 : Chain :=
  ⟨⟨3770838802, 417942208512⟩, 18,
    [⟨⟨882793531, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨3351856690, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨837964171, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨186214258, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1395031762, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r1598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3770838802 417942208512 :=
  path (face J) hinv route12r1598 (by decide +kernel)

/-- Row (2,12), `t = 1607 + 177147z`: buyer `3792072466 + 417942208512z`. -/
def route12r1607 : Chain :=
  ⟨⟨3792072466, 417942208512⟩, 18,
    [⟨⟨2805774427, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨263041291, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨887764564, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r1607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3792072466 417942208512 :=
  path (face J) hinv route12r1607 (by decide +kernel)

/-- Row (2,12), `t = 1651 + 177147z`: buyer `3895881490 + 417942208512z`. -/
def route12r1651 : Chain :=
  ⟨⟨3895881490, 417942208512⟩, 18,
    [⟨⟨1441291627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨57004210, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1368101044, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r1651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3895881490 417942208512 :=
  path (face J) hinv route12r1651 (by decide +kernel)

/-- Row (2,12), `t = 1729 + 177147z`: buyer `4079906578 + 417942208512z`. -/
def route12r1729 : Chain :=
  ⟨⟨4079906578, 417942208512⟩, 18,
    [⟨⟨424510930, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨268635826, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2547065899, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨754686100, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r1729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4079906578 417942208512 :=
  path (face J) hinv route12r1729 (by decide +kernel)

/-- Row (2,12), `t = 1789 + 177147z`: buyer `4221464338 + 417942208512z`. -/
def route12r1789 : Chain :=
  ⟨⟨4221464338, 417942208512⟩, 18,
    [⟨⟨741217330, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨54904987, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1561741867, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r1789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4221464338 417942208512 :=
  path (face J) hinv route12r1789 (by decide +kernel)

/-- Row (2,12), `t = 1901 + 177147z`: buyer `4485705490 + 417942208512z`. -/
def route12r1901 : Chain :=
  ⟨⟨4485705490, 417942208512⟩, 18,
    [⟨⟨1866935899, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4861810, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1659498580, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r1901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4485705490 417942208512 :=
  path (face J) hinv route12r1901 (by decide +kernel)

/-- Row (2,12), `t = 2107 + 177147z`: buyer `4971720466 + 417942208512z`. -/
def route12r2107 : Chain :=
  ⟨⟨4971720466, 417942208512⟩, 18,
    [⟨⟨4655730907, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨20459755, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3678602203, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r2107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4971720466 417942208512 :=
  path (face J) hinv route12r2107 (by decide +kernel)

/-- Row (2,12), `t = 2168 + 177147z`: buyer `5115637522 + 417942208512z`. -/
def route12r2168 : Chain :=
  ⟨⟨5115637522, 417942208512⟩, 18,
    [⟨⟨3785087179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1010496340, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨4258223092, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r2168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5115637522 417942208512 :=
  path (face J) hinv route12r2168 (by decide +kernel)

/-- Row (2,12), `t = 2210 + 177147z`: buyer `5214727954 + 417942208512z`. -/
def route12r2210 : Chain :=
  ⟨⟨5214727954, 417942208512⟩, 18,
    [⟨⟨343356571, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨1929202354, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1929202363, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r2210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5214727954 417942208512 :=
  path (face J) hinv route12r2210 (by decide +kernel)

/-- Row (2,12), `t = 2307 + 177147z`: buyer `5443579666 + 417942208512z`. -/
def route12r2307 : Chain :=
  ⟨⟨5443579666, 417942208512⟩, 18,
    [⟨⟨4838737483, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨477899947, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨2265600043, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1132799986, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨430595659, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨1006933330, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1132799995, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r2307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5443579666 417942208512 :=
  path (face J) hinv route12r2307 (by decide +kernel)

/-- Row (2,12), `t = 2347 + 177147z`: buyer `5537951506 + 417942208512z`. -/
def route12r2347 : Chain :=
  ⟨⟨5537951506, 417942208512⟩, 18,
    [⟨⟨2187832690, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨2304876907, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨51277330, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨2592986932, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨4097559538, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r2347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5537951506 417942208512 :=
  path (face J) hinv route12r2347 (by decide +kernel)

/-- Row (2,12), `t = 2441 + 177147z`: buyer `5759725330 + 417942208512z`. -/
def route12r2441 : Chain :=
  ⟨⟨5759725330, 417942208512⟩, 18,
    [⟨⟨4261651147, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨449471035, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨4794357556, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r2441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5759725330 417942208512 :=
  path (face J) hinv route12r2441 (by decide +kernel)

/-- Row (2,12), `t = 2532 + 177147z`: buyer `5974421266 + 417942208512z`. -/
def route12r2532 : Chain :=
  ⟨⟨5974421266, 417942208512⟩, 18,
    [⟨⟨552563227, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4973069044, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r2532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5974421266 417942208512 :=
  path (face J) hinv route12r2532 (by decide +kernel)

/-- Row (2,12), `t = 2579 + 177147z`: buyer `6085308178 + 417942208512z`. -/
def route12r2579 : Chain :=
  ⟨⟨6085308178, 417942208512⟩, 18,
    [⟨⟨5698541908, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨949756978, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨2251275796, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4502551627, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r2579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6085308178 417942208512 :=
  path (face J) hinv route12r2579 (by decide +kernel)

/-- Row (2,12), `t = 2939 + 177147z`: buyer `6934654738 + 417942208512z`. -/
def route12r2939 : Chain :=
  ⟨⟨6934654738, 417942208512⟩, 18,
    [⟨⟨5851114930, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨4329270802, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨1282746907, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r2939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6934654738 417942208512 :=
  path (face J) hinv route12r2939 (by decide +kernel)

/-- Row (2,12), `t = 3347 + 177147z`: buyer `7897247506 + 417942208512z`. -/
def route12r3347 : Chain :=
  ⟨⟨7897247506, 417942208512⟩, 18,
    [⟨⟨1460803771, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2079933499, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r3347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7897247506 417942208512 :=
  path (face J) hinv route12r3347 (by decide +kernel)

/-- Row (2,12), `t = 3403 + 177147z`: buyer `8029368082 + 417942208512z`. -/
def route12r3403 : Chain :=
  ⟨⟨8029368082, 417942208512⟩, 18,
    [⟨⟨5940971803, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨556966027, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5012694964, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r3403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8029368082 417942208512 :=
  path (face J) hinv route12r3403 (by decide +kernel)

/-- Row (2,12), `t = 3722 + 177147z`: buyer `8781983506 + 417942208512z`. -/
def route12r3722 : Chain :=
  ⟨⟨8781983506, 417942208512⟩, 18,
    [⟨⟨6497835922, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6497835931, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r3722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8781983506 417942208512 :=
  path (face J) hinv route12r3722 (by decide +kernel)

/-- Row (2,12), `t = 3736 + 177147z`: buyer `8815013650 + 417942208512z`. -/
def route12r3736 : Chain :=
  ⟨⟨8815013650, 417942208512⟩, 18,
    [⟨⟨407642194, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3095532955, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨96735403, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3261137554, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r3736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8815013650 417942208512 :=
  path (face J) hinv route12r3736 (by decide +kernel)

/-- Row (2,12), `t = 3927 + 177147z`: buyer `9265639186 + 417942208512z`. -/
def route12r3927 : Chain :=
  ⟨⟨9265639186, 417942208512⟩, 18,
    [⟨⟨8236123723, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨3427847659, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r3927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9265639186 417942208512 :=
  path (face J) hinv route12r3927 (by decide +kernel)

/-- Row (2,12), `t = 3967 + 177147z`: buyer `9360011026 + 417942208512z`. -/
def route12r3967 : Chain :=
  ⟨⟨9360011026, 417942208512⟩, 18,
    [⟨⟨3697782130, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨432845083, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6925521556, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨8765113204, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r3967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9360011026 417942208512 :=
  path (face J) hinv route12r3967 (by decide +kernel)

/-- Row (2,12), `t = 3995 + 177147z`: buyer `9426071314 + 417942208512z`. -/
def route12r3995 : Chain :=
  ⟨⟨9426071314, 417942208512⟩, 18,
    [⟨⟨4965173362, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨6974399899, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r3995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9426071314 417942208512 :=
  path (face J) hinv route12r3995 (by decide +kernel)

/-- Row (2,12), `t = 4109 + 177147z`: buyer `9695031058 + 417942208512z`. -/
def route12r4109 : Chain :=
  ⟨⟨9695031058, 417942208512⟩, 18,
    [⟨⟨9078840235, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨1702282546, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨896675572, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8070080212, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r4109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9695031058 417942208512 :=
  path (face J) hinv route12r4109 (by decide +kernel)

/-- Row (2,12), `t = 4302 + 177147z`: buyer `10150375186 + 417942208512z`. -/
def route12r4302 : Chain :=
  ⟨⟨10150375186, 417942208512⟩, 18,
    [⟨⟨3755158075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨594077716, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨7128932914, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r4302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10150375186 417942208512 :=
  path (face J) hinv route12r4302 (by decide +kernel)

/-- Row (2,12), `t = 4672 + 177147z`: buyer `11023314706 + 417942208512z`. -/
def route12r4672 : Chain :=
  ⟨⟨11023314706, 417942208512⟩, 18,
    [⟨⟨6117156532, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨2039052178, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11023314706 417942208512 :=
  path (face J) hinv route12r4672 (by decide +kernel)

/-- Row (2,12), `t = 4867 + 177147z`: buyer `11483377426 + 417942208512z`. -/
def route12r4867 : Chain :=
  ⟨⟨11483377426, 417942208512⟩, 18,
    [⟨⟨9689099698, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨2124152884, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨265519090, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3584507995, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r4867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11483377426 417942208512 :=
  path (face J) hinv route12r4867 (by decide +kernel)

/-- Row (2,12), `t = 4945 + 177147z`: buyer `11667402514 + 417942208512z`. -/
def route12r4945 : Chain :=
  ⟨⟨11667402514, 417942208512⟩, 18,
    [⟨⟨6474579499, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨682865803, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2158193170, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11667402514 417942208512 :=
  path (face J) hinv route12r4945 (by decide +kernel)

/-- Row (2,12), `t = 5023 + 177147z`: buyer `11851427602 + 417942208512z`. -/
def route12r5023 : Chain :=
  ⟨⟨11851427602, 417942208512⟩, 18,
    [⟨⟨1054649746, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨8768933812, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1644175090, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r5023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11851427602 417942208512 :=
  path (face J) hinv route12r5023 (by decide +kernel)

/-- Row (2,12), `t = 5140 + 177147z`: buyer `12127465234 + 417942208512z`. -/
def route12r5140 : Chain :=
  ⟨⟨12127465234, 417942208512⟩, 18,
    [⟨⟨10232548786, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨2243293876, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3364940818, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r5140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12127465234 417942208512 :=
  path (face J) hinv route12r5140 (by decide +kernel)

/-- Row (2,12), `t = 5171 + 177147z`: buyer `12200603410 + 417942208512z`. -/
def route12r5171 : Chain :=
  ⟨⟨12200603410, 417942208512⟩, 18,
    [⟨⟨1269462772, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9027290836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r5171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12200603410 417942208512 :=
  path (face J) hinv route12r5171 (by decide +kernel)

/-- Row (2,12), `t = 5302 + 177147z`: buyer `12509671186 + 417942208512z`. -/
def route12r5302 : Chain :=
  ⟨⟨12509671186, 417942208512⟩, 18,
    [⟨⟨4627985851, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3904863067, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r5302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12509671186 417942208512 :=
  path (face J) hinv route12r5302 (by decide +kernel)

/-- Row (2,12), `t = 5304 + 177147z`: buyer `12514389778 + 417942208512z`. -/
def route12r5304 : Chain :=
  ⟨⟨12514389778, 417942208512⟩, 18,
    [⟨⟨5859503947, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨488291995, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9259463026, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r5304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12514389778 417942208512 :=
  path (face J) hinv route12r5304 (by decide +kernel)

/-- Row (2,12), `t = 5610 + 177147z`: buyer `13236334354 + 417942208512z`. -/
def route12r5610 : Chain :=
  ⟨⟨13236334354, 417942208512⟩, 18,
    [⟨⟨9793633627, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r5610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13236334354 417942208512 :=
  path (face J) hinv route12r5610 (by decide +kernel)

/-- Row (2,12), `t = 5812 + 177147z`: buyer `13712912146 + 417942208512z`. -/
def route12r5812 : Chain :=
  ⟨⟨13712912146, 417942208512⟩, 18,
    [⟨⟨11570269618, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨5073128020, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5073127732, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12841355314, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r5812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13712912146 417942208512 :=
  path (face J) hinv route12r5812 (by decide +kernel)

/-- Row (2,12), `t = 5815 + 177147z`: buyer `13719990034 + 417942208512z`. -/
def route12r5815 : Chain :=
  ⟨⟨13719990034, 417942208512⟩, 18,
    [⟨⟨11576241586, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨3211995835, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨79308532, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨713776852, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5075746507, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r5815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13719990034 417942208512 :=
  path (face J) hinv route12r5815 (by decide +kernel)

/-- Row (2,12), `t = 5920 + 177147z`: buyer `13967716114 + 417942208512z`. -/
def route12r5920 : Chain :=
  ⟨⟨13967716114, 417942208512⟩, 18,
    [⟨⟨8719976395, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨645924178, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r5920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13967716114 417942208512 :=
  path (face J) hinv route12r5920 (by decide +kernel)

/-- Row (2,12), `t = 5963 + 177147z`: buyer `14069165842 + 417942208512z`. -/
def route12r5963 : Chain :=
  ⟨⟨14069165842, 417942208512⟩, 18,
    [⟨⟨1389547243, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5204925019, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r5963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14069165842 417942208512 :=
  path (face J) hinv route12r5963 (by decide +kernel)

/-- Row (2,12), `t = 6008 + 177147z`: buyer `14175334162 + 417942208512z`. -/
def route12r6008 : Chain :=
  ⟨⟨14175334162, 417942208512⟩, 18,
    [⟨⟨10488404530, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨233338834, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨10488404539, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14175334162 417942208512 :=
  path (face J) hinv route12r6008 (by decide +kernel)

/-- Row (2,12), `t = 6100 + 177147z`: buyer `14392389394 + 417942208512z`. -/
def route12r6100 : Chain :=
  ⟨⟨14392389394, 417942208512⟩, 18,
    [⟨⟨2842941115, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2662251211, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10649004850, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14392389394 417942208512 :=
  path (face J) hinv route12r6100 (by decide +kernel)

/-- Row (2,12), `t = 6232 + 177147z`: buyer `14703816466 + 417942208512z`. -/
def route12r6232 : Chain :=
  ⟨⟨14703816466, 417942208512⟩, 18,
    [⟨⟨2719857844, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨143430004, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨12239360308, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r6232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14703816466 417942208512 :=
  path (face J) hinv route12r6232 (by decide +kernel)

/-- Row (2,12), `t = 6236 + 177147z`: buyer `14713253650 + 417942208512z`. -/
def route12r6236 : Chain :=
  ⟨⟨14713253650, 417942208512⟩, 18,
    [⟨⟨2906321707, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5443207003, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r6236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14713253650 417942208512 :=
  path (face J) hinv route12r6236 (by decide +kernel)

/-- Row (2,12), `t = 6259 + 177147z`: buyer `14767517458 + 417942208512z`. -/
def route12r6259 : Chain :=
  ⟨⟨14767517458, 417942208512⟩, 18,
    [⟨⟨3457233163, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5463282043, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r6259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14767517458 417942208512 :=
  path (face J) hinv route12r6259 (by decide +kernel)

/-- Row (2,12), `t = 6281 + 177147z`: buyer `14819421970 + 417942208512z`. -/
def route12r6281 : Chain :=
  ⟨⟨14819421970, 417942208512⟩, 18,
    [⟨⟨1301019211, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1156461499, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5204076850, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨10964968507, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14819421970 417942208512 :=
  path (face J) hinv route12r6281 (by decide +kernel)

/-- Row (2,12), `t = 6442 + 177147z`: buyer `15199268626 + 417942208512z`. -/
def route12r6442 : Chain :=
  ⟨⟨15199268626, 417942208512⟩, 18,
    [⟨⟨9006974002, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨5863915, 161243136⟩, true, 13, 13⟩,
     ⟨⟨2251743508, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨2811504763, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r6442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15199268626 417942208512 :=
  path (face J) hinv route12r6442 (by decide +kernel)

/-- Row (2,12), `t = 6485 + 177147z`: buyer `15300718354 + 417942208512z`. -/
def route12r6485 : Chain :=
  ⟨⟨15300718354, 417942208512⟩, 18,
    [⟨⟨2830270555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7164122356, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r6485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15300718354 417942208512 :=
  path (face J) hinv route12r6485 (by decide +kernel)

/-- Row (2,12), `t = 6508 + 177147z`: buyer `15354982162 + 417942208512z`. -/
def route12r6508 : Chain :=
  ⟨⟨15354982162, 417942208512⟩, 18,
    [⟨⟨11361232315, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r6508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15354982162 417942208512 :=
  path (face J) hinv route12r6508 (by decide +kernel)

/-- Row (2,12), `t = 6535 + 177147z`: buyer `15418683154 + 417942208512z`. -/
def route12r6535 : Chain :=
  ⟨⟨15418683154, 417942208512⟩, 18,
    [⟨⟨13009513906, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨12834410635, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨802150642, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1426045627, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15418683154 417942208512 :=
  path (face J) hinv route12r6535 (by decide +kernel)

/-- Row (2,12), `t = 6661 + 177147z`: buyer `15715954450 + 417942208512z`. -/
def route12r6661 : Chain :=
  ⟨⟨15715954450, 417942208512⟩, 18,
    [⟨⟨11628317611, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨11628317620, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15715954450 417942208512 :=
  path (face J) hinv route12r6661 (by decide +kernel)

/-- Row (2,12), `t = 6832 + 177147z`: buyer `16119394066 + 417942208512z`. -/
def route12r6832 : Chain :=
  ⟨⟨16119394066, 417942208512⟩, 18,
    [⟨⟨2515814587, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6708838411, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨5031629362, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨11926824715, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r6832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16119394066 417942208512 :=
  path (face J) hinv route12r6832 (by decide +kernel)

/-- Row (2,12), `t = 6934 + 177147z`: buyer `16360042258 + 417942208512z`. -/
def route12r6934 : Chain :=
  ⟨⟨16360042258, 417942208512⟩, 18,
    [⟨⟨11490180571, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2269665298, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨12104881588, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16360042258 417942208512 :=
  path (face J) hinv route12r6934 (by decide +kernel)

/-- Row (2,12), `t = 6952 + 177147z`: buyer `16402509586 + 417942208512z`. -/
def route12r6952 : Chain :=
  ⟨⟨16402509586, 417942208512⟩, 18,
    [⟨⟨12136303387, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r6952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16402509586 417942208512 :=
  path (face J) hinv route12r6952 (by decide +kernel)

/-- Row (2,12), `t = 6965 + 177147z`: buyer `16433180434 + 417942208512z`. -/
def route12r6965 : Chain :=
  ⟨⟨16433180434, 417942208512⟩, 18,
    [⟨⟨3246060331, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2564788411, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3039749227, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r6965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16433180434 417942208512 :=
  path (face J) hinv route12r6965 (by decide +kernel)

/-- Row (2,12), `t = 6989 + 177147z`: buyer `16489803538 + 417942208512z`. -/
def route12r6989 : Chain :=
  ⟨⟨16489803538, 417942208512⟩, 18,
    [⟨⟨13913271730, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨1525111579, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r6989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16489803538 417942208512 :=
  path (face J) hinv route12r6989 (by decide +kernel)

/-- Row (2,12), `t = 7054 + 177147z`: buyer `16643157778 + 417942208512z`. -/
def route12r7054 : Chain :=
  ⟨⟨16643157778, 417942208512⟩, 18,
    [⟨⟨6926827636, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨12314360116, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨195037003, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨2922255307, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨12314360251, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r7054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16643157778 417942208512 :=
  path (face J) hinv route12r7054 (by decide +kernel)

/-- Row (2,12), `t = 7059 + 177147z`: buyer `16654954258 + 417942208512z`. -/
def route12r7059 : Chain :=
  ⟨⟨16654954258, 417942208512⟩, 18,
    [⟨⟨14804403787, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨10397605780, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨2310579028, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1299700747, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨12323088532, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r7059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16654954258 417942208512 :=
  path (face J) hinv route12r7059 (by decide +kernel)

/-- Row (2,12), `t = 7351 + 177147z`: buyer `17343868690 + 417942208512z`. -/
def route12r7351 : Chain :=
  ⟨⟨17343868690, 417942208512⟩, 18,
    [⟨⟨6416409970, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3425949460, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1804615291, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨16241537755, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r7351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17343868690 417942208512 :=
  path (face J) hinv route12r7351 (by decide +kernel)

/-- Row (2,12), `t = 7354 + 177147z`: buyer `17350946578 + 417942208512z`. -/
def route12r7354 : Chain :=
  ⟨⟨17350946578, 417942208512⟩, 18,
    [⟨⟨9139593259, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨4814271154, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨12838057003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1604757115, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17350946578 417942208512 :=
  path (face J) hinv route12r7354 (by decide +kernel)

/-- Row (2,12), `t = 7378 + 177147z`: buyer `17407569682 + 417942208512z`. -/
def route12r7378 : Chain :=
  ⟨⟨17407569682, 417942208512⟩, 18,
    [⟨⟨12225892555, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨7244972875, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨7244973586, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨53727067, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨12879952651, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r7378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17407569682 417942208512 :=
  path (face J) hinv route12r7378 (by decide +kernel)

/-- Row (2,12), `t = 7402 + 177147z`: buyer `17464192786 + 417942208512z`. -/
def route12r7402 : Chain :=
  ⟨⟨17464192786, 417942208512⟩, 18,
    [⟨⟨2044276795, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2044276786, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨511069195, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3230462098, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9691386292, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r7402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17464192786 417942208512 :=
  path (face J) hinv route12r7402 (by decide +kernel)

/-- Row (2,12), `t = 7459 + 177147z`: buyer `17598672658 + 417942208512z`. -/
def route12r7459 : Chain :=
  ⟨⟨17598672658, 417942208512⟩, 18,
    [⟨⟨5214421522, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨3255337684, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨813834388, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3662254900, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r7459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17598672658 417942208512 :=
  path (face J) hinv route12r7459 (by decide +kernel)

/-- Row (2,12), `t = 7590 + 177147z`: buyer `17907740434 + 417942208512z`. -/
def route12r7590 : Chain :=
  ⟨⟨17907740434, 417942208512⟩, 18,
    [⟨⟨3537331444, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13250031634, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r7590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17907740434 417942208512 :=
  path (face J) hinv route12r7590 (by decide +kernel)

/-- Row (2,12), `t = 7664 + 177147z`: buyer `18082328338 + 417942208512z`. -/
def route12r7664 : Chain :=
  ⟨⟨18082328338, 417942208512⟩, 18,
    [⟨⟨1785908971, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨17658523, 408146688⟩, false, 8, 8⟩,
     ⟨⟨313575220, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1672401268, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18082328338 417942208512 :=
  path (face J) hinv route12r7664 (by decide +kernel)

/-- Row (2,12), `t = 7730 + 177147z`: buyer `18238041874 + 417942208512z`. -/
def route12r7730 : Chain :=
  ⟨⟨18238041874, 417942208512⟩, 18,
    [⟨⟨15388347826, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨13494423403, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6747211531, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨13494423412, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r7730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18238041874 417942208512 :=
  path (face J) hinv route12r7730 (by decide +kernel)

/-- Row (2,12), `t = 7937 + 177147z`: buyer `18726416146 + 417942208512z`. -/
def route12r7937 : Chain :=
  ⟨⟨18726416146, 417942208512⟩, 18,
    [⟨⟨3699045163, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨730675531, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨162372340, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1731971764, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18726416146 417942208512 :=
  path (face J) hinv route12r7937 (by decide +kernel)

/-- Row (2,12), `t = 7966 + 177147z`: buyer `18794835730 + 417942208512z`. -/
def route12r7966 : Chain :=
  ⟨⟨18794835730, 417942208512⟩, 18,
    [⟨⟨15858142642, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨6953199058, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r7966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18794835730 417942208512 :=
  path (face J) hinv route12r7966 (by decide +kernel)

/-- Row (2,12), `t = 8003 + 177147z`: buyer `18882129682 + 417942208512z`. -/
def route12r8003 : Chain :=
  ⟨⟨18882129682, 417942208512⟩, 18,
    [⟨⟨15931796914, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨13970987371, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13970987380, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18882129682 417942208512 :=
  path (face J) hinv route12r8003 (by decide +kernel)

/-- Row (2,12), `t = 8072 + 177147z`: buyer `19044921106 + 417942208512z`. -/
def route12r8072 : Chain :=
  ⟨⟨19044921106, 417942208512⟩, 18,
    [⟨⟨14091437611, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5510683, 120932352⟩, false, 11, 11⟩,
     ⟨⟨5944825243, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r8072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19044921106 417942208512 :=
  path (face J) hinv route12r8072 (by decide +kernel)

/-- Row (2,12), `t = 8249 + 177147z`: buyer `19462516498 + 417942208512z`. -/
def route12r8249 : Chain :=
  ⟨⟨19462516498, 417942208512⟩, 18,
    [⟨⟨16200470962, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨7200209323, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r8249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19462516498 417942208512 :=
  path (face J) hinv route12r8249 (by decide +kernel)

/-- Row (2,12), `t = 8276 + 177147z`: buyer `19526217490 + 417942208512z`. -/
def route12r8276 : Chain :=
  ⟨⟨19526217490, 417942208512⟩, 18,
    [⟨⟨4063373812, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14447551348, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19526217490 417942208512 :=
  path (face J) hinv route12r8276 (by decide +kernel)

/-- Row (2,12), `t = 8338 + 177147z`: buyer `19672493842 + 417942208512z`. -/
def route12r8338 : Chain :=
  ⟨⟨19672493842, 417942208512⟩, 18,
    [⟨⟨2302770196, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7277890996, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r8338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19672493842 417942208512 :=
  path (face J) hinv route12r8338 (by decide +kernel)

/-- Row (2,12), `t = 8447 + 177147z`: buyer `19929657106 + 417942208512z`. -/
def route12r8447 : Chain :=
  ⟨⟨19929657106, 417942208512⟩, 18,
    [⟨⟨14746058443, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r8447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19929657106 417942208512 :=
  path (face J) hinv route12r8447 (by decide +kernel)

/-- Row (2,12), `t = 8611 + 177147z`: buyer `20316581650 + 417942208512z`. -/
def route12r8611 : Chain :=
  ⟨⟨20316581650, 417942208512⟩, 18,
    [⟨⟨4013151931, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨668858635, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨188116498, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨7516172980, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r8611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20316581650 417942208512 :=
  path (face J) hinv route12r8611 (by decide +kernel)

/-- Row (2,12), `t = 8674 + 177147z`: buyer `20465217298 + 417942208512z`. -/
def route12r8674 : Chain :=
  ⟨⟨20465217298, 417942208512⟩, 18,
    [⟨⟨15142322251, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨15142322260, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20465217298 417942208512 :=
  path (face J) hinv route12r8674 (by decide +kernel)

/-- Row (2,12), `t = 8692 + 177147z`: buyer `20507684626 + 417942208512z`. -/
def route12r8692 : Chain :=
  ⟨⟨20507684626, 417942208512⟩, 18,
    [⟨⟨3793436011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15173744059, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20507684626 417942208512 :=
  path (face J) hinv route12r8692 (by decide +kernel)

/-- Row (2,12), `t = 8884 + 177147z`: buyer `20960669458 + 417942208512z`. -/
def route12r8884 : Chain :=
  ⟨⟨20960669458, 417942208512⟩, 18,
    [⟨⟨4361880916, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨181745074, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨690063211, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨7754454964, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨14922195346, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r8884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20960669458 417942208512 :=
  path (face J) hinv route12r8884 (by decide +kernel)

/-- Row (2,12), `t = 8920 + 177147z`: buyer `21045604114 + 417942208512z`. -/
def route12r8920 : Chain :=
  ⟨⟨21045604114, 417942208512⟩, 18,
    [⟨⟨7785876763, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r8920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21045604114 417942208512 :=
  path (face J) hinv route12r8920 (by decide +kernel)

/-- Row (2,12), `t = 8947 + 177147z`: buyer `21109305106 + 417942208512z`. -/
def route12r8947 : Chain :=
  ⟨⟨21109305106, 417942208512⟩, 18,
    [⟨⟨2196405874, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨308869579, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨15618886228, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21109305106 417942208512 :=
  path (face J) hinv route12r8947 (by decide +kernel)

/-- Row (2,12), `t = 8965 + 177147z`: buyer `21151772434 + 417942208512z`. -/
def route12r8965 : Chain :=
  ⟨⟨21151772434, 417942208512⟩, 18,
    [⟨⟨9903710548, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨15650308027, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r8965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21151772434 417942208512 :=
  path (face J) hinv route12r8965 (by decide +kernel)

/-- Row (2,12), `t = 9238 + 177147z`: buyer `21795860242 + 417942208512z`. -/
def route12r9238 : Chain :=
  ⟨⟨21795860242, 417942208512⟩, 18,
    [⟨⟨13607048242, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨956745586, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12095154226, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨16126871995, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r9238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21795860242 417942208512 :=
  path (face J) hinv route12r9238 (by decide +kernel)

/-- Row (2,12), `t = 9289 + 177147z`: buyer `21916184338 + 417942208512z`. -/
def route12r9289 : Chain :=
  ⟨⟨21916184338, 417942208512⟩, 18,
    [⟨⟨18491780530, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨5130812242, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6841083124, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16215900427, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r9289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21916184338 417942208512 :=
  path (face J) hinv route12r9289 (by decide +kernel)

/-- Row (2,12), `t = 9307 + 177147z`: buyer `21958651666 + 417942208512z`. -/
def route12r9307 : Chain :=
  ⟨⟨21958651666, 417942208512⟩, 18,
    [⟨⟨18527612338, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨4061830555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5140754299, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r9307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21958651666 417942208512 :=
  path (face J) hinv route12r9307 (by decide +kernel)

/-- Row (2,12), `t = 9363 + 177147z`: buyer `22090772242 + 417942208512z`. -/
def route12r9363 : Chain :=
  ⟨⟨22090772242, 417942208512⟩, 18,
    [⟨⟨19636241995, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨16345078939, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r9363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22090772242 417942208512 :=
  path (face J) hinv route12r9363 (by decide +kernel)

/-- Row (2,12), `t = 9430 + 177147z`: buyer `22248845074 + 417942208512z`. -/
def route12r9430 : Chain :=
  ⟨⟨22248845074, 417942208512⟩, 18,
    [⟨⟨5859778123, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨10417383316, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨1028877364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8231018932, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r9430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22248845074 417942208512 :=
  path (face J) hinv route12r9430 (by decide +kernel)

/-- Row (2,12), `t = 9466 + 177147z`: buyer `22333779730 + 417942208512z`. -/
def route12r9466 : Chain :=
  ⟨⟨22333779730, 417942208512⟩, 18,
    [⟨⟨8262440731, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r9466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22333779730 417942208512 :=
  path (face J) hinv route12r9466 (by decide +kernel)

/-- Row (2,12), `t = 9670 + 177147z`: buyer `22815076114 + 417942208512z`. -/
def route12r9670 : Chain :=
  ⟨⟨22815076114, 417942208512⟩, 18,
    [⟨⟨8440497595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨111276091, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8011878580, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r9670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22815076114 417942208512 :=
  path (face J) hinv route12r9670 (by decide +kernel)

/-- Row (2,12), `t = 9743 + 177147z`: buyer `22987304722 + 417942208512z`. -/
def route12r9743 : Chain :=
  ⟨⟨22987304722, 417942208512⟩, 18,
    [⟨⟨10763145874, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨106422706, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨17008428052, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r9743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22987304722 417942208512 :=
  path (face J) hinv route12r9743 (by decide +kernel)

/-- Row (2,12), `t = 9937 + 177147z`: buyer `23445008146 + 417942208512z`. -/
def route12r9937 : Chain :=
  ⟨⟨23445008146, 417942208512⟩, 18,
    [⟨⟨17347085227, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r9937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23445008146 417942208512 :=
  path (face J) hinv route12r9937 (by decide +kernel)

/-- Row (2,12), `t = 10159 + 177147z`: buyer `23968771858 + 417942208512z`. -/
def route12r10159 : Chain :=
  ⟨⟨23968771858, 417942208512⟩, 18,
    [⟨⟨6312762955, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨17734620763, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r10159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23968771858 417942208512 :=
  path (face J) hinv route12r10159 (by decide +kernel)

/-- Row (2,12), `t = 10235 + 177147z`: buyer `24148078354 + 417942208512z`. -/
def route12r10235 : Chain :=
  ⟨⟨24148078354, 417942208512⟩, 18,
    [⟨⟨20374941106, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨4466822644, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20100701908, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨2119995892, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨22613289652, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r10235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24148078354 417942208512 :=
  path (face J) hinv route12r10235 (by decide +kernel)

/-- Row (2,12), `t = 10238 + 177147z`: buyer `24155156242 + 417942208512z`. -/
def route12r10238 : Chain :=
  ⟨⟨24155156242, 417942208512⟩, 18,
    [⟨⟨4468131883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7539972562, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r10238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24155156242 417942208512 :=
  path (face J) hinv route12r10238 (by decide +kernel)

/-- Row (2,12), `t = 10243 + 177147z`: buyer `24166952722 + 417942208512z`. -/
def route12r10243 : Chain :=
  ⟨⟨24166952722, 417942208512⟩, 18,
    [⟨⟨17881255828, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨7543654804, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r10243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24166952722 417942208512 :=
  path (face J) hinv route12r10243 (by decide +kernel)

/-- Row (2,12), `t = 10270 + 177147z`: buyer `24230653714 + 417942208512z`. -/
def route12r10270 : Chain :=
  ⟨⟨24230653714, 417942208512⟩, 18,
    [⟨⟨12763471915, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨840393163, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10084718539, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨1120524283, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r10270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24230653714 417942208512 :=
  path (face J) hinv route12r10270 (by decide +kernel)

/-- Row (2,12), `t = 10274 + 177147z`: buyer `24240090898 + 417942208512z`. -/
def route12r10274 : Chain :=
  ⟨⟨24240090898, 417942208512⟩, 18,
    [⟨⟨12768442939, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨3362882059, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨17935371154, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r10274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24240090898 417942208512 :=
  path (face J) hinv route12r10274 (by decide +kernel)

/-- Row (2,12), `t = 10420 + 177147z`: buyer `24584548114 + 417942208512z`. -/
def route12r10420 : Chain :=
  ⟨⟨24584548114, 417942208512⟩, 18,
    [⟨⟨20743212466, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨9095118427, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4547559124, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23022018091, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨7674006034, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨4316628475, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r10420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24584548114 417942208512 :=
  path (face J) hinv route12r10420 (by decide +kernel)

/-- Row (2,12), `t = 10637 + 177147z`: buyer `25096515346 + 417942208512z`. -/
def route12r10637 : Chain :=
  ⟨⟨25096515346, 417942208512⟩, 18,
    [⟨⟨9284522059, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5222543563, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨6609781819, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r10637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25096515346 417942208512 :=
  path (face J) hinv route12r10637 (by decide +kernel)

/-- Row (2,12), `t = 10672 + 177147z`: buyer `25179090706 + 417942208512z`. -/
def route12r10672 : Chain :=
  ⟨⟨25179090706, 417942208512⟩, 18,
    [⟨⟨4657535515, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7859591227, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨13972606066, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨4421020114, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18630142066, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r10672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25179090706 417942208512 :=
  path (face J) hinv route12r10672 (by decide +kernel)

/-- Row (2,12), `t = 10687 + 177147z`: buyer `25214480146 + 417942208512z`. -/
def route12r10687 : Chain :=
  ⟨⟨25214480146, 417942208512⟩, 18,
    [⟨⟨21274717618, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨7870637908, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨69175531, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨5247091954, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨18656326900, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r10687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25214480146 417942208512 :=
  path (face J) hinv route12r10687 (by decide +kernel)

/-- Row (2,12), `t = 10705 + 177147z`: buyer `25256947474 + 417942208512z`. -/
def route12r10705 : Chain :=
  ⟨⟨25256947474, 417942208512⟩, 18,
    [⟨⟨18687748699, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r10705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25256947474 417942208512 :=
  path (face J) hinv route12r10705 (by decide +kernel)

/-- Row (2,12), `t = 10742 + 177147z`: buyer `25344241426 + 417942208512z`. -/
def route12r10742 : Chain :=
  ⟨⟨25344241426, 417942208512⟩, 18,
    [⟨⟨2503134955, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21096380404, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨9376168978, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r10742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25344241426 417942208512 :=
  path (face J) hinv route12r10742 (by decide +kernel)

/-- Row (2,12), `t = 10945 + 177147z`: buyer `25823178514 + 417942208512z`. -/
def route12r10945 : Chain :=
  ⟨⟨25823178514, 417942208512⟩, 18,
    [⟨⟨2267055451, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4776676507, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r10945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25823178514 417942208512 :=
  path (face J) hinv route12r10945 (by decide +kernel)

/-- Row (2,12), `t = 10978 + 177147z`: buyer `25901035282 + 417942208512z`. -/
def route12r10978 : Chain :=
  ⟨⟨25901035282, 417942208512⟩, 18,
    [⟨⟨3410835922, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4042472203, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨19164312667, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r10978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25901035282 417942208512 :=
  path (face J) hinv route12r10978 (by decide +kernel)

/-- Row (2,12), `t = 11177 + 177147z`: buyer `26370535186 + 417942208512z`. -/
def route12r11177 : Chain :=
  ⟨⟨26370535186, 417942208512⟩, 18,
    [⟨⟨5208994603, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1543405771, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨5860118962, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨19511698123, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r11177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26370535186 417942208512 :=
  path (face J) hinv route12r11177 (by decide +kernel)

/-- Row (2,12), `t = 11206 + 177147z`: buyer `26438954770 + 417942208512z`. -/
def route12r11206 : Chain :=
  ⟨⟨26438954770, 417942208512⟩, 18,
    [⟨⟨9781161067, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8252854651, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r11206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26438954770 417942208512 :=
  path (face J) hinv route12r11206 (by decide +kernel)

/-- Row (2,12), `t = 11233 + 177147z`: buyer `26502655762 + 417942208512z`. -/
def route12r11233 : Chain :=
  ⟨⟨26502655762, 417942208512⟩, 18,
    [⟨⟨22361615794, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨19609454827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨218128843, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨581677012, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨19609454836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r11233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26502655762 417942208512 :=
  path (face J) hinv route12r11233 (by decide +kernel)

/-- Row (2,12), `t = 11428 + 177147z`: buyer `26962718482 + 417942208512z`. -/
def route12r11428 : Chain :=
  ⟨⟨26962718482, 417942208512⟩, 18,
    [⟨⟨7988953618, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨14962393234, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨4987464427, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5610897172, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8416346203, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r11428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26962718482 417942208512 :=
  path (face J) hinv route12r11428 (by decide +kernel)

/-- Row (2,12), `t = 11491 + 177147z`: buyer `27111354130 + 417942208512z`. -/
def route12r11491 : Chain :=
  ⟨⟨27111354130, 417942208512⟩, 18,
    [⟨⟨16065987634, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨6347056843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨20059833970, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r11491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27111354130 417942208512 :=
  path (face J) hinv route12r11491 (by decide +kernel)

/-- Row (2,12), `t = 11568 + 177147z`: buyer `27293019922 + 417942208512z`. -/
def route12r11568 : Chain :=
  ⟨⟨27293019922, 417942208512⟩, 18,
    [⟨⟨24260462155, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨26653339, 408146688⟩, false, 8, 8⟩,
     ⟨⟨5048562187, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10097124724, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r11568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27293019922 417942208512 :=
  path (face J) hinv route12r11568 (by decide +kernel)

/-- Row (2,12), `t = 11614 + 177147z`: buyer `27401547538 + 417942208512z`. -/
def route12r11614 : Chain :=
  ⟨⟨27401547538, 417942208512⟩, 18,
    [⟨⟨10137274795, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2138331403, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5702217076, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r11614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27401547538 417942208512 :=
  path (face J) hinv route12r11614 (by decide +kernel)

/-- Row (2,12), `t = 11631 + 177147z`: buyer `27441655570 + 417942208512z`. -/
def route12r11631 : Chain :=
  ⟨⟨27441655570, 417942208512⟩, 18,
    [⟨⟨24392582731, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨5076056404, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20304225748, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r11631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27441655570 417942208512 :=
  path (face J) hinv route12r11631 (by decide +kernel)

/-- Row (2,12), `t = 11694 + 177147z`: buyer `27590291218 + 417942208512z`. -/
def route12r11694 : Chain :=
  ⟨⟨27590291218, 417942208512⟩, 18,
    [⟨⟨24524703307, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨318971890, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨179421652, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨85155220, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨25836724468, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r11694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27590291218 417942208512 :=
  path (face J) hinv route12r11694 (by decide +kernel)

/-- Row (2,12), `t = 11764 + 177147z`: buyer `27755441938 + 417942208512z`. -/
def route12r11764 : Chain :=
  ⟨⟨27755441938, 417942208512⟩, 18,
    [⟨⟨17327585755, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5134099483, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r11764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27755441938 417942208512 :=
  path (face J) hinv route12r11764 (by decide +kernel)

/-- Row (2,12), `t = 11992 + 177147z`: buyer `28293361426 + 417942208512z`. -/
def route12r11992 : Chain :=
  ⟨⟨28293361426, 417942208512⟩, 18,
    [⟨⟨10467203698, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3925201330, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨8831703124, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r11992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28293361426 417942208512 :=
  path (face J) hinv route12r11992 (by decide +kernel)

/-- Row (2,12), `t = 12121 + 177147z`: buyer `28597710610 + 417942208512z`. -/
def route12r12121 : Chain :=
  ⟨⟨28597710610, 417942208512⟩, 18,
    [⟨⟨24129318322, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨10042543090, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨21159596971, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28597710610 417942208512 :=
  path (face J) hinv route12r12121 (by decide +kernel)

/-- Row (2,12), `t = 12146 + 177147z`: buyer `28656693010 + 417942208512z`. -/
def route12r12146 : Chain :=
  ⟨⟨28656693010, 417942208512⟩, 18,
    [⟨⟨24179084722, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨5300809588, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23853643156, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r12146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28656693010 417942208512 :=
  path (face J) hinv route12r12146 (by decide +kernel)

/-- Row (2,12), `t = 12178 + 177147z`: buyer `28732190482 + 417942208512z`. -/
def route12r12178 : Chain :=
  ⟨⟨28732190482, 417942208512⟩, 18,
    [⟨⟨15944324500, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨5314774834, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28732190482 417942208512 :=
  path (face J) hinv route12r12178 (by decide +kernel)

/-- Row (2,12), `t = 12238 + 177147z`: buyer `28873748242 + 417942208512z`. -/
def route12r12238 : Chain :=
  ⟨⟨28873748242, 417942208512⟩, 18,
    [⟨⟨24362225074, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨13519304155, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3004289812, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5340959668, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28873748242 417942208512 :=
  path (face J) hinv route12r12238 (by decide +kernel)

/-- Row (2,12), `t = 12364 + 177147z`: buyer `29171019538 + 417942208512z`. -/
def route12r12364 : Chain :=
  ⟨⟨29171019538, 417942208512⟩, 18,
    [⟨⟨6829246450, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨20487739339, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨9105661963, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨10791895636, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r12364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29171019538 417942208512 :=
  path (face J) hinv route12r12364 (by decide +kernel)

/-- Row (2,12), `t = 12373 + 177147z`: buyer `29192253202 + 417942208512z`. -/
def route12r12373 : Chain :=
  ⟨⟨29192253202, 417942208512⟩, 18,
    [⟨⟨5399875540, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5399875378, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨27336869938, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r12373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29192253202 417942208512 :=
  path (face J) hinv route12r12373 (by decide +kernel)

/-- Row (2,12), `t = 12422 + 177147z`: buyer `29307858706 + 417942208512z`. -/
def route12r12422 : Chain :=
  ⟨⟨29307858706, 417942208512⟩, 18,
    [⟨⟨5421259819, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5653522, 80621568⟩, false, 12, 12⟩,
     ⟨⟨2572980724, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨27445127860, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r12422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29307858706 417942208512 :=
  path (face J) hinv route12r12422 (by decide +kernel)

/-- Row (2,12), `t = 12427 + 177147z`: buyer `29319655186 + 417942208512z`. -/
def route12r12427 : Chain :=
  ⟨⟨29319655186, 417942208512⟩, 18,
    [⟨⟨10296065467, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨5423441842, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21693767572, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29319655186 417942208512 :=
  path (face J) hinv route12r12427 (by decide +kernel)

/-- Row (2,12), `t = 12457 + 177147z`: buyer `29390434066 + 417942208512z`. -/
def route12r12457 : Chain :=
  ⟨⟨29390434066, 417942208512⟩, 18,
    [⟨⟨8154801460, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨21746137204, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨2293537906, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12232202194, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r12457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29390434066 417942208512 :=
  path (face J) hinv route12r12457 (by decide +kernel)

/-- Row (2,12), `t = 12511 + 177147z`: buyer `29517836050 + 417942208512z`. -/
def route12r12511 : Chain :=
  ⟨⟨29517836050, 417942208512⟩, 18,
    [⟨⟨7774244884, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨170628139, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5460100660, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29517836050 417942208512 :=
  path (face J) hinv route12r12511 (by decide +kernel)

/-- Row (2,12), `t = 12560 + 177147z`: buyer `29633441554 + 417942208512z`. -/
def route12r12560 : Chain :=
  ⟨⟨29633441554, 417942208512⟩, 18,
    [⟨⟨770833819, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨21925939762, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29633441554 417942208512 :=
  path (face J) hinv route12r12560 (by decide +kernel)

/-- Row (2,12), `t = 12575 + 177147z`: buyer `29668830994 + 417942208512z`. -/
def route12r12575 : Chain :=
  ⟨⟨29668830994, 417942208512⟩, 18,
    [⟨⟨25033076146, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨21952124587, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨21952124596, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29668830994 417942208512 :=
  path (face J) hinv route12r12575 (by decide +kernel)

/-- Row (2,12), `t = 12581 + 177147z`: buyer `29682986770 + 417942208512z`. -/
def route12r12581 : Chain :=
  ⟨⟨29682986770, 417942208512⟩, 18,
    [⟨⟨10981299259, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7817741371, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r12581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29682986770 417942208512 :=
  path (face J) hinv route12r12581 (by decide +kernel)

/-- Row (2,12), `t = 12586 + 177147z`: buyer `29694783250 + 417942208512z`. -/
def route12r12586 : Chain :=
  ⟨⟨29694783250, 417942208512⟩, 18,
    [⟨⟨5492831698, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6179435659, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨10427797684, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r12586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29694783250 417942208512 :=
  path (face J) hinv route12r12586 (by decide +kernel)

/-- Row (2,12), `t = 12607 + 177147z`: buyer `29744328466 + 417942208512z`. -/
def route12r12607 : Chain :=
  ⟨⟨29744328466, 417942208512⟩, 18,
    [⟨⟨11003992786, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12379491883, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨5222598139, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r12607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29744328466 417942208512 :=
  path (face J) hinv route12r12607 (by decide +kernel)

/-- Row (2,12), `t = 12646 + 177147z`: buyer `29836341010 + 417942208512z`. -/
def route12r12646 : Chain :=
  ⟨⟨29836341010, 417942208512⟩, 18,
    [⟨⟨5519016532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16557049684, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨3729542644, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨3492502651, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r12646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29836341010 417942208512 :=
  path (face J) hinv route12r12646 (by decide +kernel)

/-- Row (2,12), `t = 12667 + 177147z`: buyer `29885886226 + 417942208512z`. -/
def route12r12667 : Chain :=
  ⟨⟨29885886226, 417942208512⟩, 18,
    [⟨⟨13993208731, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨22112724907, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29885886226 417942208512 :=
  path (face J) hinv route12r12667 (by decide +kernel)

/-- Row (2,12), `t = 12724 + 177147z`: buyer `30020366098 + 417942208512z`. -/
def route12r12724 : Chain :=
  ⟨⟨30020366098, 417942208512⟩, 18,
    [⟨⟨1171347922, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5553056818, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30020366098 417942208512 :=
  path (face J) hinv route12r12724 (by decide +kernel)

/-- Row (2,12), `t = 12821 + 177147z`: buyer `30249217810 + 417942208512z`. -/
def route12r12821 : Chain :=
  ⟨⟨30249217810, 417942208512⟩, 18,
    [⟨⟨14163328306, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨14163328315, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨11190777931, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r12821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30249217810 417942208512 :=
  path (face J) hinv route12r12821 (by decide +kernel)

/-- Row (2,12), `t = 12910 + 177147z`: buyer `30459195154 + 417942208512z`. -/
def route12r12910 : Chain :=
  ⟨⟨30459195154, 417942208512⟩, 18,
    [⟨⟨12677017051, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨8451344692, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨704278747, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11268459604, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r12910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30459195154 417942208512 :=
  path (face J) hinv route12r12910 (by decide +kernel)

/-- Row (2,12), `t = 12973 + 177147z`: buyer `30607830802 + 417942208512z`. -/
def route12r12973 : Chain :=
  ⟨⟨30607830802, 417942208512⟩, 18,
    [⟨⟨8061321691, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨5661723691, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22646895508, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r12973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30607830802 417942208512 :=
  path (face J) hinv route12r12973 (by decide +kernel)

/-- Row (2,12), `t = 13226 + 177147z`: buyer `31204732690 + 417942208512z`. -/
def route12r13226 : Chain :=
  ⟨⟨31204732690, 417942208512⟩, 18,
    [⟨⟨11544273172, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨721517140, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨144466354, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨17316409771, 231928233984⟩, true, 33, 33⟩], 18⟩

theorem row12r13226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31204732690 417942208512 :=
  path (face J) hinv route12r13226 (by decide +kernel)

/-- Row (2,12), `t = 13246 + 177147z`: buyer `31251918610 + 417942208512z`. -/
def route12r13246 : Chain :=
  ⟨⟨31251918610, 417942208512⟩, 18,
    [⟨⟨18519655474, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨12057067, 161243136⟩, true, 13, 13⟩,
     ⟨⟨23123459476, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r13246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31251918610 417942208512 :=
  path (face J) hinv route12r13246 (by decide +kernel)

/-- Row (2,12), `t = 13366 + 177147z`: buyer `31535034130 + 417942208512z`. -/
def route12r13366 : Chain :=
  ⟨⟨31535034130, 417942208512⟩, 18,
    [⟨⟨2916617266, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19687166731, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨29530749835, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r13366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31535034130 417942208512 :=
  path (face J) hinv route12r13366 (by decide +kernel)

/-- Row (2,12), `t = 13426 + 177147z`: buyer `31676591890 + 417942208512z`. -/
def route12r13426 : Chain :=
  ⟨⟨31676591890, 417942208512⟩, 18,
    [⟨⟨11123741458, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨11718838891, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11718838738, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r13426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31676591890 417942208512 :=
  path (face J) hinv route12r13426 (by decide +kernel)

/-- Row (2,12), `t = 13469 + 177147z`: buyer `31778041618 + 417942208512z`. -/
def route12r13469 : Chain :=
  ⟨⟨31778041618, 417942208512⟩, 18,
    [⟨⟨14879156203, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨11756370331, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r13469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31778041618 417942208512 :=
  path (face J) hinv route12r13469 (by decide +kernel)

/-- Row (2,12), `t = 13514 + 177147z`: buyer `31884209938 + 417942208512z`. -/
def route12r13514 : Chain :=
  ⟨⟨31884209938, 417942208512⟩, 18,
    [⟨⟨29857732939, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨23591295163, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r13514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31884209938 417942208512 :=
  path (face J) hinv route12r13514 (by decide +kernel)

/-- Row (2,12), `t = 13742 + 177147z`: buyer `32422129426 + 417942208512z`. -/
def route12r13742 : Chain :=
  ⟨⟨32422129426, 417942208512⟩, 18,
    [⟨⟨27356171698, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨11385548875, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1499331538, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11994652315, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r13742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32422129426 417942208512 :=
  path (face J) hinv route12r13742 (by decide +kernel)

/-- Row (2,12), `t = 13861 + 177147z`: buyer `32702885650 + 417942208512z`. -/
def route12r13861 : Chain :=
  ⟨⟨32702885650, 417942208512⟩, 18,
    [⟨⟨11484140914, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨24197037643, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r13861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32702885650 417942208512 :=
  path (face J) hinv route12r13861 (by decide +kernel)

/-- Row (2,12), `t = 13917 + 177147z`: buyer `32835006226 + 417942208512z`. -/
def route12r13917 : Chain :=
  ⟨⟨32835006226, 417942208512⟩, 18,
    [⟨⟨29186672203, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨80073172, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨24294794356, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r13917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32835006226 417942208512 :=
  path (face J) hinv route12r13917 (by decide +kernel)

/-- Row (2,12), `t = 14009 + 177147z`: buyer `33052061458 + 417942208512z`. -/
def route12r14009 : Chain :=
  ⟨⟨33052061458, 417942208512⟩, 18,
    [⟨⟨6528802258, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨29379610162, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨7344902539, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨12227697298, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨153018802, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨24455394667, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33052061458 417942208512 :=
  path (face J) hinv route12r14009 (by decide +kernel)

/-- Row (2,12), `t = 14065 + 177147z`: buyer `33184182034 + 417942208512z`. -/
def route12r14065 : Chain :=
  ⟨⟨33184182034, 417942208512⟩, 18,
    [⟨⟨24553151371, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨5826577915, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r14065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33184182034 417942208512 :=
  path (face J) hinv route12r14065 (by decide +kernel)

/-- Row (2,12), `t = 14198 + 177147z`: buyer `33497968402 + 417942208512z`. -/
def route12r14198 : Chain :=
  ⟨⟨33497968402, 417942208512⟩, 18,
    [⟨⟨10456308370, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨24785323570, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨10456308379, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r14198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33497968402 417942208512 :=
  path (face J) hinv route12r14198 (by decide +kernel)

/-- Row (2,12), `t = 14252 + 177147z`: buyer `33625370386 + 417942208512z`. -/
def route12r14252 : Chain :=
  ⟨⟨33625370386, 417942208512⟩, 18,
    [⟨⟨12439794475, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11808086194, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨13994768827, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨155673010, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨12439794484, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r14252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33625370386 417942208512 :=
  path (face J) hinv route12r14252 (by decide +kernel)

/-- Row (2,12), `t = 14315 + 177147z`: buyer `33774006034 + 417942208512z`. -/
def route12r14315 : Chain :=
  ⟨⟨33774006034, 417942208512⟩, 18,
    [⟨⟨7028315227, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1667852146, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1482535243, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨24989565268, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33774006034 417942208512 :=
  path (face J) hinv route12r14315 (by decide +kernel)

/-- Row (2,12), `t = 14407 + 177147z`: buyer `33991061266 + 417942208512z`. -/
def route12r14407 : Chain :=
  ⟨⟨33991061266, 417942208512⟩, 18,
    [⟨⟨1119047284, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨25150165579, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33991061266 417942208512 :=
  path (face J) hinv route12r14407 (by decide +kernel)

/-- Row (2,12), `t = 14425 + 177147z`: buyer `34033528594 + 417942208512z`. -/
def route12r14425 : Chain :=
  ⟨⟨34033528594, 417942208512⟩, 18,
    [⟨⟨28715789746, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨15935223259, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6295396843, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r14425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34033528594 417942208512 :=
  path (face J) hinv route12r14425 (by decide +kernel)

/-- Row (2,12), `t = 14448 + 177147z`: buyer `34087792402 + 417942208512z`. -/
def route12r14448 : Chain :=
  ⟨⟨34087792402, 417942208512⟩, 18,
    [⟨⟨30300259915, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨3990157714, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨12610868779, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨25221737458, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34087792402 417942208512 :=
  path (face J) hinv route12r14448 (by decide +kernel)

/-- Row (2,12), `t = 14560 + 177147z`: buyer `34352033554 + 417942208512z`. -/
def route12r14560 : Chain :=
  ⟨⟨34352033554, 417942208512⟩, 18,
    [⟨⟨25417250875, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8042177035, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨32168708146, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r14560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34352033554 417942208512 :=
  path (face J) hinv route12r14560 (by decide +kernel)

/-- Row (2,12), `t = 14680 + 177147z`: buyer `34635149074 + 417942208512z`. -/
def route12r14680 : Chain :=
  ⟨⟨34635149074, 417942208512⟩, 18,
    [⟨⟨24325372180, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨25626729547, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34635149074 417942208512 :=
  path (face J) hinv route12r14680 (by decide +kernel)

/-- Row (2,12), `t = 14902 + 177147z`: buyer `35158912786 + 417942208512z`. -/
def route12r14902 : Chain :=
  ⟨⟨35158912786, 417942208512⟩, 18,
    [⟨⟨13889940850, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨12346614091, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6503566267, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32924304244, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r14902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35158912786 417942208512 :=
  path (face J) hinv route12r14902 (by decide +kernel)

/-- Row (2,12), `t = 14986 + 177147z`: buyer `35357093650 + 417942208512z`. -/
def route12r14986 : Chain :=
  ⟨⟨35357093650, 417942208512⟩, 18,
    [⟨⟨29832547762, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨26160900139, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1552026034, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨26160900148, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r14986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35357093650 417942208512 :=
  path (face J) hinv route12r14986 (by decide +kernel)

/-- Row (2,12), `t = 15152 + 177147z`: buyer `35748736786 + 417942208512z`. -/
def route12r15152 : Chain :=
  ⟨⟨35748736786, 417942208512⟩, 18,
    [⟨⟨26450678971, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r15152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35748736786 417942208512 :=
  path (face J) hinv route12r15152 (by decide +kernel)

/-- Row (2,12), `t = 15259 + 177147z`: buyer `36001181458 + 417942208512z`. -/
def route12r15259 : Chain :=
  ⟨⟨36001181458, 417942208512⟩, 18,
    [⟨⟨26637464107, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3745893682, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨26637464116, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r15259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36001181458 417942208512 :=
  path (face J) hinv route12r15259 (by decide +kernel)

/-- Row (2,12), `t = 15403 + 177147z`: buyer `36340920082 + 417942208512z`. -/
def route12r15403 : Chain :=
  ⟨⟨36340920082, 417942208512⟩, 18,
    [⟨⟨9571271131, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13444419259, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8507796562, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r15403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36340920082 417942208512 :=
  path (face J) hinv route12r15403 (by decide +kernel)

/-- Row (2,12), `t = 15472 + 177147z`: buyer `36503711506 + 417942208512z`. -/
def route12r15472 : Chain :=
  ⟨⟨36503711506, 417942208512⟩, 18,
    [⟨⟨30800006578, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨13504644370, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6752322235, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11394543691, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r15472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36503711506 417942208512 :=
  path (face J) hinv route12r15472 (by decide +kernel)

/-- Row (2,12), `t = 15502 + 177147z`: buyer `36574490386 + 417942208512z`. -/
def route12r15502 : Chain :=
  ⟨⟨36574490386, 417942208512⟩, 18,
    [⟨⟨13530829204, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12843716788, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r15502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36574490386 417942208512 :=
  path (face J) hinv route12r15502 (by decide +kernel)

/-- Row (2,12), `t = 15532 + 177147z`: buyer `36645269266 + 417942208512z`. -/
def route12r15532 : Chain :=
  ⟨⟨36645269266, 417942208512⟩, 18,
    [⟨⟨10857857554, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨17158095883, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨27114028075, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27114028084, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r15532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36645269266 417942208512 :=
  path (face J) hinv route12r15532 (by decide +kernel)

/-- Row (2,12), `t = 15550 + 177147z`: buyer `36687736594 + 417942208512z`. -/
def route12r15550 : Chain :=
  ⟨⟨36687736594, 417942208512⟩, 18,
    [⟨⟨14493920626, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨8588989972, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨27145449883, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r15550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36687736594 417942208512 :=
  path (face J) hinv route12r15550 (by decide +kernel)

/-- Row (2,12), `t = 15607 + 177147z`: buyer `36822216466 + 417942208512z`. -/
def route12r15607 : Chain :=
  ⟨⟨36822216466, 417942208512⟩, 18,
    [⟨⟨13622476123, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r15607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36822216466 417942208512 :=
  path (face J) hinv route12r15607 (by decide +kernel)

/-- Row (2,12), `t = 15790 + 177147z`: buyer `37253967634 + 417942208512z`. -/
def route12r15790 : Chain :=
  ⟨⟨37253967634, 417942208512⟩, 18,
    [⟨⟨17681082292, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨6891101803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨27564407218, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨15504979060, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r15790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37253967634 417942208512 :=
  path (face J) hinv route12r15790 (by decide +kernel)

/-- Row (2,12), `t = 15805 + 177147z`: buyer `37289357074 + 417942208512z`. -/
def route12r15805 : Chain :=
  ⟨⟨37289357074, 417942208512⟩, 18,
    [⟨⟨31462895026, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨27590592043, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27590592052, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨26546817682, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r15805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37289357074 417942208512 :=
  path (face J) hinv route12r15805 (by decide +kernel)

/-- Row (2,12), `t = 16096 + 177147z`: buyer `37975912210 + 417942208512z`. -/
def route12r16096 : Chain :=
  ⟨⟨37975912210, 417942208512⟩, 18,
    [⟨⟨28098577810, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨15805449748, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨28098577819, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r16096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37975912210 417942208512 :=
  path (face J) hinv route12r16096 (by decide +kernel)

/-- Row (2,12), `t = 16255 + 177147z`: buyer `38351040274 + 417942208512z`. -/
def route12r16255 : Chain :=
  ⟨⟨38351040274, 417942208512⟩, 18,
    [⟨⟨14188068523, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r16255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38351040274 417942208512 :=
  path (face J) hinv route12r16255 (by decide +kernel)

/-- Row (2,12), `t = 16351 + 177147z`: buyer `38577532690 + 417942208512z`. -/
def route12r16351 : Chain :=
  ⟨⟨38577532690, 417942208512⟩, 18,
    [⟨⟨1003490155, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨28543719988, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r16351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38577532690 417942208512 :=
  path (face J) hinv route12r16351 (by decide +kernel)

/-- Row (2,12), `t = 16453 + 177147z`: buyer `38818180882 + 417942208512z`. -/
def route12r16453 : Chain :=
  ⟨⟨38818180882, 417942208512⟩, 18,
    [⟨⟨32752840114, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨10223718418, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨21541331890, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨31554676, 339738624⟩, true, 22, 22⟩,
     ⟨⟨28721776852, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r16453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38818180882 417942208512 :=
  path (face J) hinv route12r16453 (by decide +kernel)

/-- Row (2,12), `t = 16632 + 177147z`: buyer `39240494866 + 417942208512z`. -/
def route12r16632 : Chain :=
  ⟨⟨39240494866, 417942208512⟩, 18,
    [⟨⟨33109167538, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨9186617908, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨170122546, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨10887843115, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7258562299, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13779926866, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r16632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39240494866 417942208512 :=
  path (face J) hinv route12r16632 (by decide +kernel)

/-- Row (2,12), `t = 16693 + 177147z`: buyer `39384411922 + 417942208512z`. -/
def route12r16693 : Chain :=
  ⟨⟨39384411922, 417942208512⟩, 18,
    [⟨⟨29140734187, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r16693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39384411922 417942208512 :=
  path (face J) hinv route12r16693 (by decide +kernel)

/-- Row (2,12), `t = 16695 + 177147z`: buyer `39389130514 + 417942208512z`. -/
def route12r16695 : Chain :=
  ⟨⟨39389130514, 417942208512⟩, 18,
    [⟨⟨7286056372, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1366135570, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨27664245298, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r16695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39389130514 417942208512 :=
  path (face J) hinv route12r16695 (by decide +kernel)

/-- Row (2,12), `t = 16880 + 177147z`: buyer `39825600274 + 417942208512z`. -/
def route12r16880 : Chain :=
  ⟨⟨39825600274, 417942208512⟩, 18,
    [⟨⟨14733585883, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨983348155, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨24862926187, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r16880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39825600274 417942208512 :=
  path (face J) hinv route12r16880 (by decide +kernel)

/-- Row (2,12), `t = 16936 + 177147z`: buyer `39957720850 + 417942208512z`. -/
def route12r16936 : Chain :=
  ⟨⟨39957720850, 417942208512⟩, 18,
    [⟨⟨11839324690, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨33260544523, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5543424091, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨9354527956, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨14782464244, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r16936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39957720850 417942208512 :=
  path (face J) hinv route12r16936 (by decide +kernel)

/-- Row (2,12), `t = 17005 + 177147z`: buyer `40120512274 + 417942208512z`. -/
def route12r17005 : Chain :=
  ⟨⟨40120512274, 417942208512⟩, 18,
    [⟨⟨33851682226, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨14842689355, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11132017012, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨11132017003, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨16698025531, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r17005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40120512274 417942208512 :=
  path (face J) hinv route12r17005 (by decide +kernel)

/-- Row (2,12), `t = 17089 + 177147z`: buyer `40318693138 + 417942208512z`. -/
def route12r17089 : Chain :=
  ⟨⟨40318693138, 417942208512⟩, 18,
    [⟨⟨33561015499, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨7458003442, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37756142452, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r17089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40318693138 417942208512 :=
  path (face J) hinv route12r17089 (by decide +kernel)

/-- Row (2,12), `t = 17179 + 177147z`: buyer `40531029778 + 417942208512z`. -/
def route12r17179 : Chain :=
  ⟨⟨40531029778, 417942208512⟩, 18,
    [⟨⟨33737763124, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1186093234, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨5337419563, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14994561394, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r17179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40531029778 417942208512 :=
  path (face J) hinv route12r17179 (by decide +kernel)

/-- Row (2,12), `t = 17272 + 177147z`: buyer `40750444306 + 417942208512z`. -/
def route12r17272 : Chain :=
  ⟨⟨40750444306, 417942208512⟩, 18,
    [⟨⟨4240050292, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨30151468756, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r17272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40750444306 417942208512 :=
  path (face J) hinv route12r17272 (by decide +kernel)

/-- Row (2,12), `t = 17452 + 177147z`: buyer `41175117586 + 417942208512z`. -/
def route12r17452 : Chain :=
  ⟨⟨41175117586, 417942208512⟩, 18,
    [⟨⟨12852711595, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1606588948, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15232843378, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r17452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41175117586 417942208512 :=
  path (face J) hinv route12r17452 (by decide +kernel)

/-- Row (2,12), `t = 17556 + 177147z`: buyer `41420484370 + 417942208512z`. -/
def route12r17556 : Chain :=
  ⟨⟨41420484370, 417942208512⟩, 18,
    [⟨⟨1150569010, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨15323617522, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5746356532, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9204552082, 92876046336⟩, false, 19, 19⟩], 18⟩

theorem row12r17556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41420484370 417942208512 :=
  path (face J) hinv route12r17556 (by decide +kernel)

/-- Row (2,12), `t = 17590 + 177147z`: buyer `41500700434 + 417942208512z`. -/
def route12r17590 : Chain :=
  ⟨⟨41500700434, 417942208512⟩, 18,
    [⟨⟨10930225627, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨30706586452, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3838323403, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9715756114, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r17590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41500700434 417942208512 :=
  path (face J) hinv route12r17590 (by decide +kernel)

/-- Row (2,12), `t = 17632 + 177147z`: buyer `41599790866 + 417942208512z`. -/
def route12r17632 : Chain :=
  ⟨⟨41599790866, 417942208512⟩, 18,
    [⟨⟨35099823538, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨7694976187, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r17632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41599790866 417942208512 :=
  path (face J) hinv route12r17632 (by decide +kernel)

/-- Row (2,12), `t = 17762 + 177147z`: buyer `41906499346 + 417942208512z`. -/
def route12r17762 : Chain :=
  ⟨⟨41906499346, 417942208512⟩, 18,
    [⟨⟨2759275675, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨7358068468, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨31006839979, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r17762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41906499346 417942208512 :=
  path (face J) hinv route12r17762 (by decide +kernel)

/-- Row (2,12), `t = 17768 + 177147z`: buyer `41920655122 + 417942208512z`. -/
def route12r17768 : Chain :=
  ⟨⟨41920655122, 417942208512⟩, 18,
    [⟨⟨15508656955, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨39256287922, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r17768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41920655122 417942208512 :=
  path (face J) hinv route12r17768 (by decide +kernel)

/-- Row (2,12), `t = 17791 + 177147z`: buyer `41974918930 + 417942208512z`. -/
def route12r17791 : Chain :=
  ⟨⟨41974918930, 417942208512⟩, 18,
    [⟨⟨22110245362, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨15528731995, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r17791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41974918930 417942208512 :=
  path (face J) hinv route12r17791 (by decide +kernel)

/-- Row (2,12), `t = 17836 + 177147z`: buyer `42081087250 + 417942208512z`. -/
def route12r17836 : Chain :=
  ⟨⟨42081087250, 417942208512⟩, 18,
    [⟨⟨6234235147, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨30406267, 301989888⟩, true, 25, 25⟩,
     ⟨⟨7784004628, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨31136018491, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r17836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42081087250 417942208512 :=
  path (face J) hinv route12r17836 (by decide +kernel)

/-- Row (2,12), `t = 18005 + 177147z`: buyer `42479808274 + 417942208512z`. -/
def route12r18005 : Chain :=
  ⟨⟨42479808274, 417942208512⟩, 18,
    [⟨⟨2797024411, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨15715517131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨621560980, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15715517140, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r18005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42479808274 417942208512 :=
  path (face J) hinv route12r18005 (by decide +kernel)

/-- Row (2,12), `t = 18035 + 177147z`: buyer `42550587154 + 417942208512z`. -/
def route12r18035 : Chain :=
  ⟨⟨42550587154, 417942208512⟩, 18,
    [⟨⟨3935425492, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨983856340, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨31483403947, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r18035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42550587154 417942208512 :=
  path (face J) hinv route12r18035 (by decide +kernel)

/-- Row (2,12), `t = 18064 + 177147z`: buyer `42619006738 + 417942208512z`. -/
def route12r18064 : Chain :=
  ⟨⟨42619006738, 417942208512⟩, 18,
    [⟨⟨39910254130, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨15767013979, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r18064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42619006738 417942208512 :=
  path (face J) hinv route12r18064 (by decide +kernel)

/-- Row (2,12), `t = 18109 + 177147z`: buyer `42725175058 + 417942208512z`. -/
def route12r18109 : Chain :=
  ⟨⟨42725175058, 417942208512⟩, 18,
    [⟨⟨7501814002, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨31612582459, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r18109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42725175058 417942208512 :=
  path (face J) hinv route12r18109 (by decide +kernel)

/-- Row (2,12), `t = 18184 + 177147z`: buyer `42902122258 + 417942208512z`. -/
def route12r18184 : Chain :=
  ⟨⟨42902122258, 417942208512⟩, 18,
    [⟨⟨3347947963, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨23807629972, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨7935876658, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13391791858, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r18184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42902122258 417942208512 :=
  path (face J) hinv route12r18184 (by decide +kernel)

/-- Row (2,12), `t = 18234 + 177147z`: buyer `43020087058 + 417942208512z`. -/
def route12r18234 : Chain :=
  ⟨⟨43020087058, 417942208512⟩, 18,
    [⟨⟨26857228555, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨31830789403, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r18234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43020087058 417942208512 :=
  path (face J) hinv route12r18234 (by decide +kernel)

/-- Row (2,12), `t = 18317 + 177147z`: buyer `43215908626 + 417942208512z`. -/
def route12r18317 : Chain :=
  ⟨⟨43215908626, 417942208512⟩, 18,
    [⟨⟨3996959851, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30351913876, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r18317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43215908626 417942208512 :=
  path (face J) hinv route12r18317 (by decide +kernel)

/-- Row (2,12), `t = 18337 + 177147z`: buyer `43263094546 + 417942208512z`. -/
def route12r18337 : Chain :=
  ⟨⟨43263094546, 417942208512⟩, 18,
    [⟨⟨5064175675, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨30385054027, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨12003971986, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨375124114, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨16005295963, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r18337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43263094546 417942208512 :=
  path (face J) hinv route12r18337 (by decide +kernel)

/-- Row (2,12), `t = 18382 + 177147z`: buyer `43369262866 + 417942208512z`. -/
def route12r18382 : Chain :=
  ⟨⟨43369262866, 417942208512⟩, 18,
    [⟨⟨32089146418, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨267711499, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨32089146427, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r18382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43369262866 417942208512 :=
  path (face J) hinv route12r18382 (by decide +kernel)

/-- Row (2,12), `t = 18413 + 177147z`: buyer `43442401042 + 417942208512z`. -/
def route12r18413 : Chain :=
  ⟨⟨43442401042, 417942208512⟩, 18,
    [⟨⟨16071630868, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4520146123, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨11441620027, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r18413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43442401042 417942208512 :=
  path (face J) hinv route12r18413 (by decide +kernel)

/-- Row (2,12), `t = 18475 + 177147z`: buyer `43588677394 + 417942208512z`. -/
def route12r18475 : Chain :=
  ⟨⟨43588677394, 417942208512⟩, 18,
    [⟨⟨16125746194, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7653430324, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r18475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43588677394 417942208512 :=
  path (face J) hinv route12r18475 (by decide +kernel)

/-- Row (2,12), `t = 18489 + 177147z`: buyer `43621707538 + 417942208512z`. -/
def route12r18489 : Chain :=
  ⟨⟨43621707538, 417942208512⟩, 18,
    [⟨⟨38774851147, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨18155211508, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨32275931572, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r18489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43621707538 417942208512 :=
  path (face J) hinv route12r18489 (by decide +kernel)

/-- Row (2,12), `t = 18507 + 177147z`: buyer `43664174866 + 417942208512z`. -/
def route12r18507 : Chain :=
  ⟨⟨43664174866, 417942208512⟩, 18,
    [⟨⟨38812599883, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨32307353371, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r18507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43664174866 417942208512 :=
  path (face J) hinv route12r18507 (by decide +kernel)

/-- Row (2,12), `t = 18520 + 177147z`: buyer `43694845714 + 417942208512z`. -/
def route12r18520 : Chain :=
  ⟨⟨43694845714, 417942208512⟩, 18,
    [⟨⟨23016215026, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨16165022932, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32330046898, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨8082511723, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43694845714 417942208512 :=
  path (face J) hinv route12r18520 (by decide +kernel)

/-- Row (2,12), `t = 18553 + 177147z`: buyer `43772702482 + 417942208512z`. -/
def route12r18553 : Chain :=
  ⟨⟨43772702482, 417942208512⟩, 18,
    [⟨⟨4048456690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13663541332, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r18553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43772702482 417942208512 :=
  path (face J) hinv route12r18553 (by decide +kernel)

/-- Row (2,12), `t = 18656 + 177147z`: buyer `44015709970 + 417942208512z`. -/
def route12r18656 : Chain :=
  ⟨⟨44015709970, 417942208512⟩, 18,
    [⟨⟨16283728018, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11592614971, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r18656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44015709970 417942208512 :=
  path (face J) hinv route12r18656 (by decide +kernel)

/-- Row (2,12), `t = 18739 + 177147z`: buyer `44211531538 + 417942208512z`. -/
def route12r18739 : Chain :=
  ⟨⟨44211531538, 417942208512⟩, 18,
    [⟨⟨37303479730, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨32712345451, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13800520468, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨12267129556, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨12267129547, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r18739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44211531538 417942208512 :=
  path (face J) hinv route12r18739 (by decide +kernel)

/-- Row (2,12), `t = 19053 + 177147z`: buyer `44952350482 + 417942208512z`. -/
def route12r19053 : Chain :=
  ⟨⟨44952350482, 417942208512⟩, 18,
    [⟨⟨33260481307, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r19053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44952350482 417942208512 :=
  path (face J) hinv route12r19053 (by decide +kernel)

/-- Row (2,12), `t = 19090 + 177147z`: buyer `45039644434 + 417942208512z`. -/
def route12r19090 : Chain :=
  ⟨⟨45039644434, 417942208512⟩, 18,
    [⟨⟨38002199986, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨4165633819, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r19090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45039644434 417942208512 :=
  path (face J) hinv route12r19090 (by decide +kernel)

/-- Row (2,12), `t = 19184 + 177147z`: buyer `45261418258 + 417942208512z`. -/
def route12r19184 : Chain :=
  ⟨⟨45261418258, 417942208512⟩, 18,
    [⟨⟨25116871627, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨21192360436, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨8372290546, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45261418258 417942208512 :=
  path (face J) hinv route12r19184 (by decide +kernel)

/-- Row (2,12), `t = 19276 + 177147z`: buyer `45478473490 + 417942208512z`. -/
def route12r19276 : Chain :=
  ⟨⟨45478473490, 417942208512⟩, 18,
    [⟨⟨14195993554, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨8412440626, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3154665259, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2103110155, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨42587980660, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r19276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45478473490 417942208512 :=
  path (face J) hinv route12r19276 (by decide +kernel)

/-- Row (2,12), `t = 19301 + 177147z`: buyer `45537455890 + 417942208512z`. -/
def route12r19301 : Chain :=
  ⟨⟨45537455890, 417942208512⟩, 18,
    [⟨⟨16846701931, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10119434635, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨1998900667, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨25270052914, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r19301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45537455890 417942208512 :=
  path (face J) hinv route12r19301 (by decide +kernel)

/-- Row (2,12), `t = 19418 + 177147z`: buyer `45813493522 + 417942208512z`. -/
def route12r19418 : Chain :=
  ⟨⟨45813493522, 417942208512⟩, 18,
    [⟨⟨42901707691, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨8044070194, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨33897645586, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r19418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45813493522 417942208512 :=
  path (face J) hinv route12r19418 (by decide +kernel)

/-- Row (2,12), `t = 19492 + 177147z`: buyer `45988081426 + 417942208512z`. -/
def route12r19492 : Chain :=
  ⟨⟨45988081426, 417942208512⟩, 18,
    [⟨⟨24224174578, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨6380029387, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4253353012, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45988081426 417942208512 :=
  path (face J) hinv route12r19492 (by decide +kernel)

/-- Row (2,12), `t = 19548 + 177147z`: buyer `46120202002 + 417942208512z`. -/
def route12r19548 : Chain :=
  ⟨⟨46120202002, 417942208512⟩, 18,
    [⟨⟨28792615051, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨28792615060, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨34124580811, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨16195845970, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r19548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46120202002 417942208512 :=
  path (face J) hinv route12r19548 (by decide +kernel)

/-- Row (2,12), `t = 19679 + 177147z`: buyer `46429269778 + 417942208512z`. -/
def route12r19679 : Chain :=
  ⟨⟨46429269778, 417942208512⟩, 18,
    [⟨⟨17176630834, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨382133908, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨17176630843, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r19679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46429269778 417942208512 :=
  path (face J) hinv route12r19679 (by decide +kernel)

/-- Row (2,12), `t = 19691 + 177147z`: buyer `46457581330 + 417942208512z`. -/
def route12r19691 : Chain :=
  ⟨⟨46457581330, 417942208512⟩, 18,
    [⟨⟨12235741579, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨34374209554, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r19691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46457581330 417942208512 :=
  path (face J) hinv route12r19691 (by decide +kernel)

/-- Row (2,12), `t = 19765 + 177147z`: buyer `46632169234 + 417942208512z`. -/
def route12r19765 : Chain :=
  ⟨⟨46632169234, 417942208512⟩, 18,
    [⟨⟨32751262891, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨45539227, 408146688⟩, false, 8, 8⟩,
     ⟨⟨808673140, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4312923508, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46632169234 417942208512 :=
  path (face J) hinv route12r19765 (by decide +kernel)

/-- Row (2,12), `t = 19831 + 177147z`: buyer `46787882770 + 417942208512z`. -/
def route12r19831 : Chain :=
  ⟨⟨46787882770, 417942208512⟩, 18,
    [⟨⟨34618601323, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12981975499, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨34618601332, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r19831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46787882770 417942208512 :=
  path (face J) hinv route12r19831 (by decide +kernel)

/-- Row (2,12), `t = 19900 + 177147z`: buyer `46950674194 + 417942208512z`. -/
def route12r19900 : Chain :=
  ⟨⟨46950674194, 417942208512⟩, 18,
    [⟨⟨21983306068, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨34739051563, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r19900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46950674194 417942208512 :=
  path (face J) hinv route12r19900 (by decide +kernel)

/-- Row (2,12), `t = 20017 + 177147z`: buyer `47226711826 + 417942208512z`. -/
def route12r20017 : Chain :=
  ⟨⟨47226711826, 417942208512⟩, 18,
    [⟨⟨39847538098, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨39311204914, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨19655601940, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨8735823316, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r20017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47226711826 417942208512 :=
  path (face J) hinv route12r20017 (by decide +kernel)

/-- Row (2,12), `t = 20038 + 177147z`: buyer `47276257042 + 417942208512z`. -/
def route12r20038 : Chain :=
  ⟨⟨47276257042, 417942208512⟩, 18,
    [⟨⟨44271501787, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨3279370420, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1383484555, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4372494004, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r20038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47276257042 417942208512 :=
  path (face J) hinv route12r20038 (by decide +kernel)

/-- Row (2,12), `t = 20143 + 177147z`: buyer `47523983122 + 417942208512z`. -/
def route12r20143 : Chain :=
  ⟨⟨47523983122, 417942208512⟩, 18,
    [⟨⟨40098360754, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨5562935380, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6593108626, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨17581622932, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r20143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47523983122 417942208512 :=
  path (face J) hinv route12r20143 (by decide +kernel)

/-- Row (2,12), `t = 20179 + 177147z`: buyer `47608917778 + 417942208512z`. -/
def route12r20179 : Chain :=
  ⟨⟨47608917778, 417942208512⟩, 18,
    [⟨⟨17613044731, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r20179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47608917778 417942208512 :=
  path (face J) hinv route12r20179 (by decide +kernel)

/-- Row (2,12), `t = 20365 + 177147z`: buyer `48047746834 + 417942208512z`. -/
def route12r20365 : Chain :=
  ⟨⟨48047746834, 417942208512⟩, 18,
    [⟨⟨12654550603, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨8887695346, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7498992907, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨39994629076, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r20365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48047746834 417942208512 :=
  path (face J) hinv route12r20365 (by decide +kernel)

/-- Row (2,12), `t = 20439 + 177147z`: buyer `48222334738 + 417942208512z`. -/
def route12r20439 : Chain :=
  ⟨⟨48222334738, 417942208512⟩, 18,
    [⟨⟨10034988724, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17839979956, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r20439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48222334738 417942208512 :=
  path (face J) hinv route12r20439 (by decide +kernel)

/-- Row (2,12), `t = 20446 + 177147z`: buyer `48238849810 + 417942208512z`. -/
def route12r20446 : Chain :=
  ⟨⟨48238849810, 417942208512⟩, 18,
    [⟨⟨16939843003, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨35692179499, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r20446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48238849810 417942208512 :=
  path (face J) hinv route12r20446 (by decide +kernel)

/-- Row (2,12), `t = 20502 + 177147z`: buyer `48370970386 + 417942208512z`. -/
def route12r20502 : Chain :=
  ⟨⟨48370970386, 417942208512⟩, 18,
    [⟨⟨40813006258, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨35789936203, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨117959995, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨35789936212, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r20502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48370970386 417942208512 :=
  path (face J) hinv route12r20502 (by decide +kernel)

/-- Row (2,12), `t = 20548 + 177147z`: buyer `48479498002 + 417942208512z`. -/
def route12r20548 : Chain :=
  ⟨⟨48479498002, 417942208512⟩, 18,
    [⟨⟨35870236363, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r20548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48479498002 417942208512 :=
  path (face J) hinv route12r20548 (by decide +kernel)

/-- Row (2,12), `t = 20689 + 177147z`: buyer `48812158738 + 417942208512z`. -/
def route12r20689 : Chain :=
  ⟨⟨48812158738, 417942208512⟩, 18,
    [⟨⟨10157730130, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨357107698, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨18058186900, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r20689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48812158738 417942208512 :=
  path (face J) hinv route12r20689 (by decide +kernel)

/-- Row (2,12), `t = 20719 + 177147z`: buyer `48882937618 + 417942208512z`. -/
def route12r20719 : Chain :=
  ⟨⟨48882937618, 417942208512⟩, 18,
    [⟨⟨25749037099, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨953668018, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1271557387, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨36168743467, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r20719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48882937618 417942208512 :=
  path (face J) hinv route12r20719 (by decide +kernel)

/-- Row (2,12), `t = 20775 + 177147z`: buyer `49015058194 + 417942208512z`. -/
def route12r20775 : Chain :=
  ⟨⟨49015058194, 417942208512⟩, 18,
    [⟨⟨41356455346, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨36266500171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2868736852, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨36266500180, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r20775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49015058194 417942208512 :=
  path (face J) hinv route12r20775 (by decide +kernel)

/-- Row (2,12), `t = 20836 + 177147z`: buyer `49158975250 + 417942208512z`. -/
def route12r20836 : Chain :=
  ⟨⟨49158975250, 417942208512⟩, 18,
    [⟨⟨41477885362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨40919608306, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨2557475506, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨18186481684, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9093246292, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r20836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49158975250 417942208512 :=
  path (face J) hinv route12r20836 (by decide +kernel)

/-- Row (2,12), `t = 20885 + 177147z`: buyer `49274580754 + 417942208512z`. -/
def route12r20885 : Chain :=
  ⟨⟨49274580754, 417942208512⟩, 18,
    [⟨⟨9114630571, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8651778283, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨1922617396, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨36458522290, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r20885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49274580754 417942208512 :=
  path (face J) hinv route12r20885 (by decide +kernel)

/-- Row (2,12), `t = 20962 + 177147z`: buyer `49456246546 + 417942208512z`. -/
def route12r20962 : Chain :=
  ⟨⟨49456246546, 417942208512⟩, 18,
    [⟨⟨26051026987, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨3430587826, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18296468884, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r20962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49456246546 417942208512 :=
  path (face J) hinv route12r20962 (by decide +kernel)

/-- Row (2,12), `t = 20998 + 177147z`: buyer `49541181202 + 417942208512z`. -/
def route12r20998 : Chain :=
  ⟨⟨49541181202, 417942208512⟩, 18,
    [⟨⟨41800371634, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨6523941556, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨27491835412, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨18327890683, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r20998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49541181202 417942208512 :=
  path (face J) hinv route12r20998 (by decide +kernel)

/-- Row (2,12), `t = 21160 + 177147z`: buyer `49923387154 + 417942208512z`. -/
def route12r21160 : Chain :=
  ⟨⟨49923387154, 417942208512⟩, 18,
    [⟨⟨36938577556, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨730474795, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨20777949883, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r21160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49923387154 417942208512 :=
  path (face J) hinv route12r21160 (by decide +kernel)

/-- Row (2,12), `t = 21173 + 177147z`: buyer `49954058002 + 417942208512z`. -/
def route12r21173 : Chain :=
  ⟨⟨49954058002, 417942208512⟩, 18,
    [⟨⟨10395357490, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20790715051, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨36961271092, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r21173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49954058002 417942208512 :=
  path (face J) hinv route12r21173 (by decide +kernel)

/-- Row (2,12), `t = 21284 + 177147z`: buyer `50215939858 + 417942208512z`. -/
def route12r21284 : Chain :=
  ⟨⟨50215939858, 417942208512⟩, 18,
    [⟨⟨39676791988, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨17634129778, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨18577519435, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨13933139572, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r21284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50215939858 417942208512 :=
  path (face J) hinv route12r21284 (by decide +kernel)

/-- Row (2,12), `t = 21515 + 177147z`: buyer `50760937234 + 417942208512z`. -/
def route12r21515 : Chain :=
  ⟨⟨50760937234, 417942208512⟩, 18,
    [⟨⟨5013425899, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨37558285291, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r21515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50760937234 417942208512 :=
  path (face J) hinv route12r21515 (by decide +kernel)

/-- Row (2,12), `t = 21548 + 177147z`: buyer `50838794002 + 417942208512z`. -/
def route12r21548 : Chain :=
  ⟨⟨50838794002, 417942208512⟩, 18,
    [⟨⟨37615891924, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18807945940, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23803806610, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r21548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50838794002 417942208512 :=
  path (face J) hinv route12r21548 (by decide +kernel)

/-- Row (2,12), `t = 21556 + 177147z`: buyer `50857668370 + 417942208512z`. -/
def route12r21556 : Chain :=
  ⟨⟨50857668370, 417942208512⟩, 18,
    [⟨⟨42911157682, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨13394612242, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨11906321842, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨37629857170, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r21556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50857668370 417942208512 :=
  path (face J) hinv route12r21556 (by decide +kernel)

/-- Row (2,12), `t = 21701 + 177147z`: buyer `51199766290 + 417942208512z`. -/
def route12r21701 : Chain :=
  ⟨⟨51199766290, 417942208512⟩, 18,
    [⟨⟨9470744299, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3551529106, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨31963762036, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r21701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51199766290 417942208512 :=
  path (face J) hinv route12r21701 (by decide +kernel)

/-- Row (2,12), `t = 21788 + 177147z`: buyer `51405025042 + 417942208512z`. -/
def route12r21788 : Chain :=
  ⟨⟨51405025042, 417942208512⟩, 18,
    [⟨⟨38034849259, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r21788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51405025042 417942208512 :=
  path (face J) hinv route12r21788 (by decide +kernel)

/-- Row (2,12), `t = 21823 + 177147z`: buyer `51487600402 + 417942208512z`. -/
def route12r21823 : Chain :=
  ⟨⟨51487600402, 417942208512⟩, 18,
    [⟨⟨13560520267, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨16071727771, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16071727762, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨2380996756, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨28571960404, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r21823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51487600402 417942208512 :=
  path (face J) hinv route12r21823 (by decide +kernel)

/-- Row (2,12), `t = 21827 + 177147z`: buyer `51497037586 + 417942208512z`. -/
def route12r21827 : Chain :=
  ⟨⟨51497037586, 417942208512⟩, 18,
    [⟨⟨19051464907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4521001906, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨38102929867, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨48224020564, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r21827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51497037586 417942208512 :=
  path (face J) hinv route12r21827 (by decide +kernel)

/-- Row (2,12), `t = 21844 + 177147z`: buyer `51537145618 + 417942208512z`. -/
def route12r21844 : Chain :=
  ⟨⟨51537145618, 417942208512⟩, 18,
    [⟨⟨43484466610, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨38132605963, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨38132605972, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r21844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51537145618 417942208512 :=
  path (face J) hinv route12r21844 (by decide +kernel)

/-- Row (2,12), `t = 22024 + 177147z`: buyer `51961818898 + 417942208512z`. -/
def route12r22024 : Chain :=
  ⟨⟨51961818898, 417942208512⟩, 18,
    [⟨⟨27370834642, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨112637179, 905969664⟩, true, 25, 25⟩,
     ⟨⟨427669291, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨19223411986, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r22024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51961818898 417942208512 :=
  path (face J) hinv route12r22024 (by decide +kernel)

/-- Row (2,12), `t = 22102 + 177147z`: buyer `52145843986 + 417942208512z`. -/
def route12r22102 : Chain :=
  ⟨⟨52145843986, 417942208512⟩, 18,
    [⟨⟨30901240882, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨2712866068, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨84777067, 679477248⟩, false, 23, 23⟩,
     ⟨⟨38582985106, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r22102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52145843986 417942208512 :=
  path (face J) hinv route12r22102 (by decide +kernel)

/-- Row (2,12), `t = 22258 + 177147z`: buyer `52513894162 + 417942208512z`. -/
def route12r22258 : Chain :=
  ⟨⟨52513894162, 417942208512⟩, 18,
    [⟨⟨19427653684, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9220546324, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨151778539, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨32784165595, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r22258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52513894162 417942208512 :=
  path (face J) hinv route12r22258 (by decide +kernel)

/-- Row (2,12), `t = 22546 + 177147z`: buyer `53193371410 + 417942208512z`. -/
def route12r22546 : Chain :=
  ⟨⟨53193371410, 417942208512⟩, 18,
    [⟨⟨44881907122, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨37359404875, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨8302089979, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨9839514043, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53193371410 417942208512 :=
  path (face J) hinv route12r22546 (by decide +kernel)

/-- Row (2,12), `t = 22607 + 177147z`: buyer `53337288466 + 417942208512z`. -/
def route12r22607 : Chain :=
  ⟨⟨53337288466, 417942208512⟩, 18,
    [⟨⟨12486827476, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨520284466, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨39464541163, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r22607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53337288466 417942208512 :=
  path (face J) hinv route12r22607 (by decide +kernel)

/-- Row (2,12), `t = 22629 + 177147z`: buyer `53389192978 + 417942208512z`. -/
def route12r22629 : Chain :=
  ⟨⟨53389192978, 417942208512⟩, 18,
    [⟨⟨47457060427, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨7909510132, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨19751472946, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨164781460, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨49995915508, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r22629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53389192978 417942208512 :=
  path (face J) hinv route12r22629 (by decide +kernel)

/-- Row (2,12), `t = 22732 + 177147z`: buyer `53632200466 + 417942208512z`. -/
def route12r22732 : Chain :=
  ⟨⟨53632200466, 417942208512⟩, 18,
    [⟨⟨25111739026, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨3138967378, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨44643091627, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨39682748107, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r22732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53632200466 417942208512 :=
  path (face J) hinv route12r22732 (by decide +kernel)

/-- Row (2,12), `t = 22850 + 177147z`: buyer `53910597394 + 417942208512z`. -/
def route12r22850 : Chain :=
  ⟨⟨53910597394, 417942208512⟩, 18,
    [⟨⟨14198675851, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨29916551602, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨19944367732, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r22850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53910597394 417942208512 :=
  path (face J) hinv route12r22850 (by decide +kernel)

/-- Row (2,12), `t = 22909 + 177147z`: buyer `54049795858 + 417942208512z`. -/
def route12r22909 : Chain :=
  ⟨⟨54049795858, 417942208512⟩, 18,
    [⟨⟨5338251442, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19995864571, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r22909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54049795858 417942208512 :=
  path (face J) hinv route12r22909 (by decide +kernel)

/-- Row (2,12), `t = 23005 + 177147z`: buyer `54276288274 + 417942208512z`. -/
def route12r23005 : Chain :=
  ⟨⟨54276288274, 417942208512⟩, 18,
    [⟨⟨45795618226, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨16942209778, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨19059986098, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨223359211, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨40159312075, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r23005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54276288274 417942208512 :=
  path (face J) hinv route12r23005 (by decide +kernel)

/-- Row (2,12), `t = 23123 + 177147z`: buyer `54554685202 + 417942208512z`. -/
def route12r23123 : Chain :=
  ⟨⟨54554685202, 417942208512⟩, 18,
    [⟨⟨9578874763, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨1596479131, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨28736624404, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨20182649716, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r23123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54554685202 417942208512 :=
  path (face J) hinv route12r23123 (by decide +kernel)

/-- Row (2,12), `t = 23278 + 177147z`: buyer `54920376082 + 417942208512z`. -/
def route12r23278 : Chain :=
  ⟨⟨54920376082, 417942208512⟩, 18,
    [⟨⟨30476907028, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨40635876043, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r23278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54920376082 417942208512 :=
  path (face J) hinv route12r23278 (by decide +kernel)

/-- Row (2,12), `t = 23431 + 177147z`: buyer `55281348370 + 417942208512z`. -/
def route12r23431 : Chain :=
  ⟨⟨55281348370, 417942208512⟩, 18,
    [⟨⟨40902961339, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8627968306, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨51767810452, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r23431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55281348370 417942208512 :=
  path (face J) hinv route12r23431 (by decide +kernel)

/-- Row (2,12), `t = 23432 + 177147z`: buyer `55283707666 + 417942208512z`. -/
def route12r23432 : Chain :=
  ⟨⟨55283707666, 417942208512⟩, 18,
    [⟨⟨46645628338, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨12942504946, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨11504448820, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20452353499, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r23432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55283707666 417942208512 :=
  path (face J) hinv route12r23432 (by decide +kernel)

/-- Row (2,12), `t = 23441 + 177147z`: buyer `55304941330 + 417942208512z`. -/
def route12r23441 : Chain :=
  ⟨⟨55304941330, 417942208512⟩, 18,
    [⟨⟨40920417883, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1365554107, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨34526602603, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r23441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55304941330 417942208512 :=
  path (face J) hinv route12r23441 (by decide +kernel)

/-- Row (2,12), `t = 23459 + 177147z`: buyer `55347408658 + 417942208512z`. -/
def route12r23459 : Chain :=
  ⟨⟨55347408658, 417942208512⟩, 18,
    [⟨⟨12957418027, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2559489940, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14577095314, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨40951839700, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r23459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55347408658 417942208512 :=
  path (face J) hinv route12r23459 (by decide +kernel)

/-- Row (2,12), `t = 23639 + 177147z`: buyer `55772081938 + 417942208512z`. -/
def route12r23639 : Chain :=
  ⟨⟨55772081938, 417942208512⟩, 18,
    [⟨⟨29377886779, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨644782123, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨9792628948, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨20633028850, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r23639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55772081938 417942208512 :=
  path (face J) hinv route12r23639 (by decide +kernel)

/-- Row (2,12), `t = 24130 + 177147z`: buyer `56930496274 + 417942208512z`. -/
def route12r24130 : Chain :=
  ⟨⟨56930496274, 417942208512⟩, 18,
    [⟨⟨48035106226, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨42123174571, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨42123174580, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r24130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56930496274 417942208512 :=
  path (face J) hinv route12r24130 (by decide +kernel)

/-- Row (2,12), `t = 24161 + 177147z`: buyer `57003634450 + 417942208512z`. -/
def route12r24161 : Chain :=
  ⟨⟨57003634450, 417942208512⟩, 18,
    [⟨⟨23724725554, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨30026605771, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨6672579058, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨10544322475, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r24161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57003634450 417942208512 :=
  path (face J) hinv route12r24161 (by decide +kernel)

/-- Row (2,12), `t = 24247 + 177147z`: buyer `57206533906 + 417942208512z`. -/
def route12r24247 : Chain :=
  ⟨⟨57206533906, 417942208512⟩, 18,
    [⟨⟨48268012978, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨10581854068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31745563570, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨47618343316, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r24247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57206533906 417942208512 :=
  path (face J) hinv route12r24247 (by decide +kernel)

/-- Row (2,12), `t = 24250 + 177147z`: buyer `57213611794 + 417942208512z`. -/
def route12r24250 : Chain :=
  ⟨⟨57213611794, 417942208512⟩, 18,
    [⟨⟨42332653243, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2232386011, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨20091474100, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r24250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57213611794 417942208512 :=
  path (face J) hinv route12r24250 (by decide +kernel)

/-- Row (2,12), `t = 24339 + 177147z`: buyer `57423589138 + 417942208512z`. -/
def route12r24339 : Chain :=
  ⟨⟨57423589138, 417942208512⟩, 18,
    [⟨⟨47799018667, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5974877332, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10622004148, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r24339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57423589138 417942208512 :=
  path (face J) hinv route12r24339 (by decide +kernel)

/-- Row (2,12), `t = 24388 + 177147z`: buyer `57539194642 + 417942208512z`. -/
def route12r24388 : Chain :=
  ⟨⟨57539194642, 417942208512⟩, 18,
    [⟨⟨10102903858, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨177590107, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨42573553714, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r24388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57539194642 417942208512 :=
  path (face J) hinv route12r24388 (by decide +kernel)

/-- Row (2,12), `t = 24403 + 177147z`: buyer `57574584082 + 417942208512z`. -/
def route12r24403 : Chain :=
  ⟨⟨57574584082, 417942208512⟩, 18,
    [⟨⟨48578555314, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨20218235284, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨31949803954, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨42599738548, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r24403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57574584082 417942208512 :=
  path (face J) hinv route12r24403 (by decide +kernel)

/-- Row (2,12), `t = 24661 + 177147z`: buyer `58183282450 + 417942208512z`. -/
def route12r24661 : Chain :=
  ⟨⟨58183282450, 417942208512⟩, 18,
    [⟨⟨15323992084, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1513480699, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨43050117682, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r24661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58183282450 417942208512 :=
  path (face J) hinv route12r24661 (by decide +kernel)

/-- Row (2,12), `t = 24676 + 177147z`: buyer `58218671890 + 417942208512z`. -/
def route12r24676 : Chain :=
  ⟨⟨58218671890, 417942208512⟩, 18,
    [⟨⟨5384537812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5615227, 40310784⟩, true, 11, 11⟩,
     ⟨⟨43076302516, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨41446691218, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r24676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58218671890 417942208512 :=
  path (face J) hinv route12r24676 (by decide +kernel)

/-- Row (2,12), `t = 25000 + 177147z`: buyer `58983083794 + 417942208512z`. -/
def route12r25000 : Chain :=
  ⟨⟨58983083794, 417942208512⟩, 18,
    [⟨⟨10910473723, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6904284148, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨12274282900, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨10356426235, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r25000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58983083794 417942208512 :=
  path (face J) hinv route12r25000 (by decide +kernel)

/-- Row (2,12), `t = 25133 + 177147z`: buyer `59296870162 + 417942208512z`. -/
def route12r25133 : Chain :=
  ⟨⟨59296870162, 417942208512⟩, 18,
    [⟨⟨6169790683, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨48201490, 339738624⟩, true, 22, 22⟩,
     ⟨⟨5484258388, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r25133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59296870162 417942208512 :=
  path (face J) hinv route12r25133 (by decide +kernel)

/-- Row (2,12), `t = 25527 + 177147z`: buyer `60226432786 + 417942208512z`. -/
def route12r25527 : Chain :=
  ⟨⟨60226432786, 417942208512⟩, 18,
    [⟨⟨53534606923, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨25066043659, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨21149474347, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨22280927698, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r25527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60226432786 417942208512 :=
  path (face J) hinv route12r25527 (by decide +kernel)

/-- Row (2,12), `t = 25597 + 177147z`: buyer `60391583506 + 417942208512z`. -/
def route12r25597 : Chain :=
  ⟨⟨60391583506, 417942208512⟩, 18,
    [⟨⟨42414939307, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨1396376596, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨44684051284, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r25597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60391583506 417942208512 :=
  path (face J) hinv route12r25597 (by decide +kernel)

/-- Row (2,12), `t = 25615 + 177147z`: buyer `60434050834 + 417942208512z`. -/
def route12r25615 : Chain :=
  ⟨⟨60434050834, 417942208512⟩, 18,
    [⟨⟨56593020619, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨44715473083, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r25615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60434050834 417942208512 :=
  path (face J) hinv route12r25615 (by decide +kernel)

/-- Row (2,12), `t = 25730 + 177147z`: buyer `60705369874 + 417942208512z`. -/
def route12r25730 : Chain :=
  ⟨⟨60705369874, 417942208512⟩, 18,
    [⟨⟨11229055867, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17565211, 120932352⟩, true, 11, 11⟩,
     ⟨⟨44916223474, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r25730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60705369874 417942208512 :=
  path (face J) hinv route12r25730 (by decide +kernel)

/-- Row (2,12), `t = 25768 + 177147z`: buyer `60795023122 + 417942208512z`. -/
def route12r25768 : Chain :=
  ⟨⟨60795023122, 417942208512⟩, 18,
    [⟨⟨44982558379, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨7116381307, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r25768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60795023122 417942208512 :=
  path (face J) hinv route12r25768 (by decide +kernel)

/-- Row (2,12), `t = 26080 + 177147z`: buyer `61531123474 + 417942208512z`. -/
def route12r26080 : Chain :=
  ⟨⟨61531123474, 417942208512⟩, 18,
    [⟨⟨24308591986, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨17072701003, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1600565716, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨22763601460, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r26080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61531123474 417942208512 :=
  path (face J) hinv route12r26080 (by decide +kernel)

/-- Row (2,12), `t = 26143 + 177147z`: buyer `61679759122 + 417942208512z`. -/
def route12r26143 : Chain :=
  ⟨⟨61679759122, 417942208512⟩, 18,
    [⟨⟨45637179211, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨34227884530, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1426161844, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨45637179220, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r26143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61679759122 417942208512 :=
  path (face J) hinv route12r26143 (by decide +kernel)

/-- Row (2,12), `t = 26172 + 177147z`: buyer `61748178706 + 417942208512z`. -/
def route12r26172 : Chain :=
  ⟨⟨61748178706, 417942208512⟩, 18,
    [⟨⟨52100025778, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨22843901611, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨43367719474, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r26172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61748178706 417942208512 :=
  path (face J) hinv route12r26172 (by decide +kernel)

/-- Row (2,12), `t = 26279 + 177147z`: buyer `62000623378 + 417942208512z`. -/
def route12r26279 : Chain :=
  ⟨⟨62000623378, 417942208512⟩, 18,
    [⟨⟨11468647090, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨51608911924, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r26279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62000623378 417942208512 :=
  path (face J) hinv route12r26279 (by decide +kernel)

/-- Row (2,12), `t = 26353 + 177147z`: buyer `62175211282 + 417942208512z`. -/
def route12r26353 : Chain :=
  ⟨⟨62175211282, 417942208512⟩, 18,
    [⟨⟨10916909524, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨23001883579, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23001883444, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r26353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62175211282 417942208512 :=
  path (face J) hinv route12r26353 (by decide +kernel)

/-- Row (2,12), `t = 26393 + 177147z`: buyer `62269583122 + 417942208512z`. -/
def route12r26393 : Chain :=
  ⟨⟨62269583122, 417942208512⟩, 18,
    [⟨⟨52539960754, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨46073593099, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨4319399188, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨8638798708, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r26393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62269583122 417942208512 :=
  path (face J) hinv route12r26393 (by decide +kernel)

/-- Row (2,12), `t = 26416 + 177147z`: buyer `62323846930 + 417942208512z`. -/
def route12r26416 : Chain :=
  ⟨⟨62323846930, 417942208512⟩, 18,
    [⟨⟨52585745842, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨16414511122, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1441054459, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨46113743188, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r26416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62323846930 417942208512 :=
  path (face J) hinv route12r26416 (by decide +kernel)

/-- Row (2,12), `t = 26508 + 177147z`: buyer `62540902162 + 417942208512z`. -/
def route12r26508 : Chain :=
  ⟨⟨62540902162, 417942208512⟩, 18,
    [⟨⟨6507329554, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨46274343499, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r26508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62540902162 417942208512 :=
  path (face J) hinv route12r26508 (by decide +kernel)

/-- Row (2,12), `t = 27037 + 177147z`: buyer `63788969746 + 417942208512z`. -/
def route12r27037 : Chain :=
  ⟨⟨63788969746, 417942208512⟩, 18,
    [⟨⟨23598897643, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r27037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63788969746 417942208512 :=
  path (face J) hinv route12r27037 (by decide +kernel)

/-- Row (2,12), `t = 27082 + 177147z`: buyer `63895138066 + 417942208512z`. -/
def route12r27082 : Chain :=
  ⟨⟨63895138066, 417942208512⟩, 18,
    [⟨⟨11218899412, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨16828349140, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨31947569074, 208971104256⟩, true, 17, 17⟩,
     ⟨⟨47276349787, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r27082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63895138066 417942208512 :=
  path (face J) hinv route12r27082 (by decide +kernel)

/-- Row (2,12), `t = 27208 + 177147z`: buyer `64192409362 + 417942208512z`. -/
def route12r27208 : Chain :=
  ⟨⟨64192409362, 417942208512⟩, 18,
    [⟨⟨16906642795, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨23748151195, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r27208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64192409362 417942208512 :=
  path (face J) hinv route12r27208 (by decide +kernel)

/-- Row (2,12), `t = 27304 + 177147z`: buyer `64418901778 + 417942208512z`. -/
def route12r27304 : Chain :=
  ⟨⟨64418901778, 417942208512⟩, 18,
    [⟨⟨11310863410, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨17873957035, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2385885259, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨47663885323, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r27304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64418901778 417942208512 :=
  path (face J) hinv route12r27304 (by decide +kernel)

/-- Row (2,12), `t = 27406 + 177147z`: buyer `64659549970 + 417942208512z`. -/
def route12r27406 : Chain :=
  ⟨⟨64659549970, 417942208512⟩, 18,
    [⟨⟨47841942187, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r27406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64659549970 417942208512 :=
  path (face J) hinv route12r27406 (by decide +kernel)

/-- Row (2,12), `t = 27891 + 177147z`: buyer `65803808530 + 417942208512z`. -/
def route12r27891 : Chain :=
  ⟨⟨65803808530, 417942208512⟩, 18,
    [⟨⟨12172146283, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23108058964, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨18258219442, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨10270248436, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨27387329140, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r27891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65803808530 417942208512 :=
  path (face J) hinv route12r27891 (by decide +kernel)

/-- Row (2,12), `t = 28141 + 177147z`: buyer `66393632530 + 417942208512z`. -/
def route12r28141 : Chain :=
  ⟨⟨66393632530, 417942208512⟩, 18,
    [⟨⟨15543456724, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨49124999026, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r28141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66393632530 417942208512 :=
  path (face J) hinv route12r28141 (by decide +kernel)

/-- Row (2,12), `t = 28211 + 177147z`: buyer `66558783250 + 417942208512z`. -/
def route12r28211 : Chain :=
  ⟨⟨66558783250, 417942208512⟩, 18,
    [⟨⟨41552320690, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨24623597458, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r28211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66558783250 417942208512 :=
  path (face J) hinv route12r28211 (by decide +kernel)

/-- Row (2,12), `t = 28373 + 177147z`: buyer `66940989202 + 417942208512z`. -/
def route12r28373 : Chain :=
  ⟨⟨66940989202, 417942208512⟩, 18,
    [⟨⟨41790930004, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨49529991115, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r28373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66940989202 417942208512 :=
  path (face J) hinv route12r28373 (by decide +kernel)

/-- Row (2,12), `t = 28471 + 177147z`: buyer `67172200210 + 417942208512z`. -/
def route12r28471 : Chain :=
  ⟨⟨67172200210, 417942208512⟩, 18,
    [⟨⟨23588591563, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨18637899508, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24850532683, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨27956849266, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r28471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67172200210 417942208512 :=
  path (face J) hinv route12r28471 (by decide +kernel)

/-- Row (2,12), `t = 28523 + 177147z`: buyer `67294883602 + 417942208512z`. -/
def route12r28523 : Chain :=
  ⟨⟨67294883602, 417942208512⟩, 18,
    [⟨⟨56780058034, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨12447959860, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23077810, 143327232⟩, true, 16, 16⟩,
     ⟨⟨49791839572, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨47263347604, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r28523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67294883602 417942208512 :=
  path (face J) hinv route12r28523 (by decide +kernel)

/-- Row (2,12), `t = 28675 + 177147z`: buyer `67653496594 + 417942208512z`. -/
def route12r28675 : Chain :=
  ⟨⟨67653496594, 417942208512⟩, 18,
    [⟨⟨56314326484, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨659933515, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨42235744690, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨25028589547, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r28675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67653496594 417942208512 :=
  path (face J) hinv route12r28675 (by decide +kernel)

/-- Row (2,12), `t = 28794 + 177147z`: buyer `67934252818 + 417942208512z`. -/
def route12r28794 : Chain :=
  ⟨⟨67934252818, 417942208512⟩, 18,
    [⟨⟨50264912107, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r28794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67934252818 417942208512 :=
  path (face J) hinv route12r28794 (by decide +kernel)

/-- Row (2,12), `t = 28835 + 177147z`: buyer `68030983954 + 417942208512z`. -/
def route12r28835 : Chain :=
  ⟨⟨68030983954, 417942208512⟩, 18,
    [⟨⟨57401142706, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨7078568059, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6292060498, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r28835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68030983954 417942208512 :=
  path (face J) hinv route12r28835 (by decide +kernel)

/-- Row (2,12), `t = 28993 + 177147z`: buyer `68403752722 + 417942208512z`. -/
def route12r28993 : Chain :=
  ⟨⟨68403752722, 417942208512⟩, 18,
    [⟨⟨50612297563, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r28993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68403752722 417942208512 :=
  path (face J) hinv route12r28993 (by decide +kernel)

/-- Row (2,12), `t = 29037 + 177147z`: buyer `68507561746 + 417942208512z`. -/
def route12r29037 : Chain :=
  ⟨⟨68507561746, 417942208512⟩, 18,
    [⟨⟨60895610443, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨66901915, 408146688⟩, false, 8, 8⟩,
     ⟨⟨9504207316, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨25344553204, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r29037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68507561746 417942208512 :=
  path (face J) hinv route12r29037 (by decide +kernel)

/-- Row (2,12), `t = 29188 + 177147z`: buyer `68863815442 + 417942208512z`. -/
def route12r29188 : Chain :=
  ⟨⟨68863815442, 417942208512⟩, 18,
    [⟨⟨24182629291, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1194203899, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8060876443, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨25476350194, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r29188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68863815442 417942208512 :=
  path (face J) hinv route12r29188 (by decide +kernel)

/-- Row (2,12), `t = 29369 + 177147z`: buyer `69290848018 + 417942208512z`. -/
def route12r29369 : Chain :=
  ⟨⟨69290848018, 417942208512⟩, 18,
    [⟨⟨6408583003, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25634332027, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r29369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69290848018 417942208512 :=
  path (face J) hinv route12r29369 (by decide +kernel)

/-- Row (2,12), `t = 29442 + 177147z`: buyer `69463076626 + 417942208512z`. -/
def route12r29442 : Chain :=
  ⟨⟨69463076626, 417942208512⟩, 18,
    [⟨⟨61744957003, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨51396096907, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r29442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69463076626 417942208512 :=
  path (face J) hinv route12r29442 (by decide +kernel)

/-- Row (2,12), `t = 29552 + 177147z`: buyer `69722599186 + 417942208512z`. -/
def route12r29552 : Chain :=
  ⟨⟨69722599186, 417942208512⟩, 18,
    [⟨⟨58828443058, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨48968409844, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨4836386098, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12897029755, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r29552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69722599186 417942208512 :=
  path (face J) hinv route12r29552 (by decide +kernel)

/-- Row (2,12), `t = 29572 + 177147z`: buyer `69769785106 + 417942208512z`. -/
def route12r29572 : Chain :=
  ⟨⟨69769785106, 417942208512⟩, 18,
    [⟨⟨20672528914, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨51623032114, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨19358637067, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3629744434, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨14518977787, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r29572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69769785106 417942208512 :=
  path (face J) hinv route12r29572 (by decide +kernel)

/-- Row (2,12), `t = 29590 + 177147z`: buyer `69812252434 + 417942208512z`. -/
def route12r29590 : Chain :=
  ⟨⟨69812252434, 417942208512⟩, 18,
    [⟨⟨13790074555, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨51654453931, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r29590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69812252434 417942208512 :=
  path (face J) hinv route12r29590 (by decide +kernel)

/-- Row (2,12), `t = 29674 + 177147z`: buyer `70010433298 + 417942208512z`. -/
def route12r29674 : Chain :=
  ⟨⟨70010433298, 417942208512⟩, 18,
    [⟨⟨51801088987, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1365849019, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨4609740466, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨9712704187, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r29674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70010433298 417942208512 :=
  path (face J) hinv route12r29674 (by decide +kernel)

/-- Row (2,12), `t = 29707 + 177147z`: buyer `70088290066 + 417942208512z`. -/
def route12r29707 : Chain :=
  ⟨⟨70088290066, 417942208512⟩, 18,
    [⟨⟨43755774427, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨51858695764, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12964673908, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r29707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70088290066 417942208512 :=
  path (face J) hinv route12r29707 (by decide +kernel)

/-- Row (2,12), `t = 29734 + 177147z`: buyer `70151991058 + 417942208512z`. -/
def route12r29734 : Chain :=
  ⟨⟨70151991058, 417942208512⟩, 18,
    [⟨⟨25952914162, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r29734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70151991058 417942208512 :=
  path (face J) hinv route12r29734 (by decide +kernel)

/-- Row (2,12), `t = 29833 + 177147z`: buyer `70385561362 + 417942208512z`. -/
def route12r29833 : Chain :=
  ⟨⟨70385561362, 417942208512⟩, 18,
    [⟨⟨13903320763, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨9764746516, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨26039324116, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r29833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70385561362 417942208512 :=
  path (face J) hinv route12r29833 (by decide +kernel)

/-- Row (2,12), `t = 29896 + 177147z`: buyer `70534197010 + 417942208512z`. -/
def route12r29896 : Chain :=
  ⟨⟨70534197010, 417942208512⟩, 18,
    [⟨⟨7339025323, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨44034151924, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨26094312244, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52188624532, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r29896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70534197010 417942208512 :=
  path (face J) hinv route12r29896 (by decide +kernel)

/-- Row (2,12), `t = 30044 + 177147z`: buyer `70883372818 + 417942208512z`. -/
def route12r30044 : Chain :=
  ⟨⟨70883372818, 417942208512⟩, 18,
    [⟨⟨24891829138, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨9833809042, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨52446981556, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r30044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70883372818 417942208512 :=
  path (face J) hinv route12r30044 (by decide +kernel)

/-- Row (2,12), `t = 30062 + 177147z`: buyer `70925840146 + 417942208512z`. -/
def route12r30062 : Chain :=
  ⟨⟨70925840146, 417942208512⟩, 18,
    [⟨⟨59843677618, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨18680056660, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨6226685515, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨52478403355, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r30062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70925840146 417942208512 :=
  path (face J) hinv route12r30062 (by decide +kernel)

/-- Row (2,12), `t = 30077 + 177147z`: buyer `70961229586 + 417942208512z`. -/
def route12r30077 : Chain :=
  ⟨⟨70961229586, 417942208512⟩, 18,
    [⟨⟨59873537458, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨52504588180, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨461466100, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨18689377339, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r30077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70961229586 417942208512 :=
  path (face J) hinv route12r30077 (by decide +kernel)

/-- Row (2,12), `t = 30178 + 177147z`: buyer `71199518482 + 417942208512z`. -/
def route12r30178 : Chain :=
  ⟨⟨71199518482, 417942208512⟩, 18,
    [⟨⟨60074593714, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨3292556212, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1852062859, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4688034139, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨59266011826, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r30178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71199518482 417942208512 :=
  path (face J) hinv route12r30178 (by decide +kernel)

/-- Row (2,12), `t = 30379 + 177147z`: buyer `71673736978 + 417942208512z`. -/
def route12r30379 : Chain :=
  ⟨⟨71673736978, 417942208512⟩, 18,
    [⟨⟨26515888075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26515888084, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r30379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71673736978 417942208512 :=
  path (face J) hinv route12r30379 (by decide +kernel)

/-- Row (2,12), `t = 30451 + 177147z`: buyer `71843606290 + 417942208512z`. -/
def route12r30451 : Chain :=
  ⟨⟨71843606290, 417942208512⟩, 18,
    [⟨⟨3322341460, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2803225780, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨443479051, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨59802146290, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r30451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71843606290 417942208512 :=
  path (face J) hinv route12r30451 (by decide +kernel)

/-- Row (2,12), `t = 30466 + 177147z`: buyer `71878995730 + 417942208512z`. -/
def route12r30466 : Chain :=
  ⟨⟨71878995730, 417942208512⟩, 18,
    [⟨⟨34114445236, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨39887736148, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨14957902036, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨33655276756, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨9465546763, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨13295912050, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r30466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71878995730 417942208512 :=
  path (face J) hinv route12r30466 (by decide +kernel)

/-- Row (2,12), `t = 30590 + 177147z`: buyer `72171548434 + 417942208512z`. -/
def route12r30590 : Chain :=
  ⟨⟨72171548434, 417942208512⟩, 18,
    [⟨⟨30037561588, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨7509390418, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨53400109492, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨51379940242, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r30590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72171548434 417942208512 :=
  path (face J) hinv route12r30590 (by decide +kernel)

/-- Row (2,12), `t = 30608 + 177147z`: buyer `72214015762 + 417942208512z`. -/
def route12r30608 : Chain :=
  ⟨⟨72214015762, 417942208512⟩, 18,
    [⟨⟨53431531291, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r30608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72214015762 417942208512 :=
  path (face J) hinv route12r30608 (by decide +kernel)

/-- Row (2,12), `t = 30794 + 177147z`: buyer `72652844818 + 417942208512z`. -/
def route12r30794 : Chain :=
  ⟨⟨72652844818, 417942208512⟩, 18,
    [⟨⟨53756223211, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3587794804, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨2519822962, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨68035220020, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r30794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72652844818 417942208512 :=
  path (face J) hinv route12r30794 (by decide +kernel)

/-- Row (2,12), `t = 31010 + 177147z`: buyer `73162452754 + 417942208512z`. -/
def route12r31010 : Chain :=
  ⟨⟨73162452754, 417942208512⟩, 18,
    [⟨⟨68512438603, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨7612493131, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨34256219284, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨5419440946, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6766660603, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r31010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73162452754 417942208512 :=
  path (face J) hinv route12r31010 (by decide +kernel)

/-- Row (2,12), `t = 31136 + 177147z`: buyer `73459724050 + 417942208512z`. -/
def route12r31136 : Chain :=
  ⟨⟨73459724050, 417942208512⟩, 18,
    [⟨⟨30573696052, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨54353237428, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r31136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73459724050 417942208512 :=
  path (face J) hinv route12r31136 (by decide +kernel)

/-- Row (2,12), `t = 31177 + 177147z`: buyer `73556455186 + 417942208512z`. -/
def route12r31177 : Chain :=
  ⟨⟨73556455186, 417942208512⟩, 18,
    [⟨⟨54424809307, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨68881399282, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨15306977611, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨51661049266, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨17220349819, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r31177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73556455186 417942208512 :=
  path (face J) hinv route12r31177 (by decide +kernel)

/-- Row (2,12), `t = 31246 + 177147z`: buyer `73719246610 + 417942208512z`. -/
def route12r31246 : Chain :=
  ⟨⟨73719246610, 417942208512⟩, 18,
    [⟨⟨25887691531, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨29123653042, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨27272629819, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨54545259538, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r31246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73719246610 417942208512 :=
  path (face J) hinv route12r31246 (by decide +kernel)

/-- Row (2,12), `t = 31330 + 177147z`: buyer `73917427474 + 417942208512z`. -/
def route12r31330 : Chain :=
  ⟨⟨73917427474, 417942208512⟩, 18,
    [⟨⟨62367829426, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨41018920948, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨54691894603, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r31330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73917427474 417942208512 :=
  path (face J) hinv route12r31330 (by decide +kernel)

/-- Row (2,12), `t = 31377 + 177147z`: buyer `74028314386 + 417942208512z`. -/
def route12r31377 : Chain :=
  ⟨⟨74028314386, 417942208512⟩, 18,
    [⟨⟨65802946123, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨54773939476, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨3249528148, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨228482452, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨69323268340, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r31377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74028314386 417942208512 :=
  path (face J) hinv route12r31377 (by decide +kernel)

/-- Row (2,12), `t = 31519 + 177147z`: buyer `74363334418 + 417942208512z`. -/
def route12r31519 : Chain :=
  ⟨⟨74363334418, 417942208512⟩, 18,
    [⟨⟨62744063410, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨19585404946, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨30949775668, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5158295956, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨55021823506, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r31519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74363334418 417942208512 :=
  path (face J) hinv route12r31519 (by decide +kernel)

/-- Row (2,12), `t = 31553 + 177147z`: buyer `74443550482 + 417942208512z`. -/
def route12r31553 : Chain :=
  ⟨⟨74443550482, 417942208512⟩, 18,
    [⟨⟨27540587890, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨229764043, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨69712113115, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r31553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74443550482 417942208512 :=
  path (face J) hinv route12r31553 (by decide +kernel)

/-- Row (2,12), `t = 31682 + 177147z`: buyer `74747899666 + 417942208512z`. -/
def route12r31682 : Chain :=
  ⟨⟨74747899666, 417942208512⟩, 18,
    [⟨⟨6913295668, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17499279691, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨31109830516, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r31682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74747899666 417942208512 :=
  path (face J) hinv route12r31682 (by decide +kernel)

/-- Row (2,12), `t = 31964 + 177147z`: buyer `75413221138 + 417942208512z`. -/
def route12r31964 : Chain :=
  ⟨⟨75413221138, 417942208512⟩, 18,
    [⟨⟨1655159860, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨27899320114, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r31964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75413221138 417942208512 :=
  path (face J) hinv route12r31964 (by decide +kernel)

/-- Row (2,12), `t = 32057 + 177147z`: buyer `75632635666 + 417942208512z`. -/
def route12r32057 : Chain :=
  ⟨⟨75632635666, 417942208512⟩, 18,
    [⟨⟨7869513682, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16807252402, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨13279804363, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨55960986196, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r32057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75632635666 417942208512 :=
  path (face J) hinv route12r32057 (by decide +kernel)

/-- Row (2,12), `t = 32140 + 177147z`: buyer `75828457234 + 417942208512z`. -/
def route12r32140 : Chain :=
  ⟨⟨75828457234, 417942208512⟩, 18,
    [⟨⟨39942561835, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨109581787, 603979776⟩, true, 26, 26⟩,
     ⟨⟨82186354, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1314981460, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨31559555026, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r32140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75828457234 417942208512 :=
  path (face J) hinv route12r32140 (by decide +kernel)

/-- Row (2,12), `t = 32149 + 177147z`: buyer `75849690898 + 417942208512z`. -/
def route12r32149 : Chain :=
  ⟨⟨75849690898, 417942208512⟩, 18,
    [⟨⟨35514441460, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨56121586507, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r32149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75849690898 417942208512 :=
  path (face J) hinv route12r32149 (by decide +kernel)

/-- Row (2,12), `t = 32237 + 177147z`: buyer `76057308946 + 417942208512z`. -/
def route12r32237 : Chain :=
  ⟨⟨76057308946, 417942208512⟩, 18,
    [⟨⟨17805826324, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨28137602098, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r32237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76057308946 417942208512 :=
  path (face J) hinv route12r32237 (by decide +kernel)

/-- Row (2,12), `t = 32326 + 177147z`: buyer `76267286290 + 417942208512z`. -/
def route12r32326 : Chain :=
  ⟨⟨76267286290, 417942208512⟩, 18,
    [⟨⟨22597714450, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨28215283762, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨235392859, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨13391238196, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r32326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76267286290 417942208512 :=
  path (face J) hinv route12r32326 (by decide +kernel)

/-- Row (2,12), `t = 32330 + 177147z`: buyer `76276723474 + 417942208512z`. -/
def route12r32330 : Chain :=
  ⟨⟨76276723474, 417942208512⟩, 18,
    [⟨⟨64358485426, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨56437550155, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨35714387314, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨56437550164, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r32330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76276723474 417942208512 :=
  path (face J) hinv route12r32330 (by decide +kernel)

/-- Row (2,12), `t = 32473 + 177147z`: buyer `76614102802 + 417942208512z`. -/
def route12r32473 : Chain :=
  ⟨⟨76614102802, 417942208512⟩, 18,
    [⟨⟨56687178907, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r32473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76614102802 417942208512 :=
  path (face J) hinv route12r32473 (by decide +kernel)

/-- Row (2,12), `t = 32746 + 177147z`: buyer `77258190610 + 417942208512z`. -/
def route12r32746 : Chain :=
  ⟨⟨77258190610, 417942208512⟩, 18,
    [⟨⟨65186598322, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨32154605362, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨48231908020, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨21436403563, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨57163742875, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r32746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77258190610 417942208512 :=
  path (face J) hinv route12r32746 (by decide +kernel)

/-- Row (2,12), `t = 32941 + 177147z`: buyer `77718253330 + 417942208512z`. -/
def route12r32941 : Chain :=
  ⟨⟨77718253330, 417942208512⟩, 18,
    [⟨⟨3594009106, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨64692164116, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨16173040843, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨28752072850, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r32941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77718253330 417942208512 :=
  path (face J) hinv route12r32941 (by decide +kernel)

/-- Row (2,12), `t = 33001 + 177147z`: buyer `77859811090 + 417942208512z`. -/
def route12r33001 : Chain :=
  ⟨⟨77859811090, 417942208512⟩, 18,
    [⟨⟨4556952820, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6075937099, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2883696715, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨57608885044, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r33001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77859811090 417942208512 :=
  path (face J) hinv route12r33001 (by decide +kernel)

/-- Row (2,12), `t = 33076 + 177147z`: buyer `78036758290 + 417942208512z`. -/
def route12r33076 : Chain :=
  ⟨⟨78036758290, 417942208512⟩, 18,
    [⟨⟨12179491003, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨14434952050, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨24358982194, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨28869904603, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r33076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78036758290 417942208512 :=
  path (face J) hinv route12r33076 (by decide +kernel)

/-- Row (2,12), `t = 33565 + 177147z`: buyer `79190454034 + 417942208512z`. -/
def route12r33565 : Chain :=
  ⟨⟨79190454034, 417942208512⟩, 18,
    [⟨⟨58593434779, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r33565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79190454034 417942208512 :=
  path (face J) hinv route12r33565 (by decide +kernel)

/-- Row (2,12), `t = 33616 + 177147z`: buyer `79310778130 + 417942208512z`. -/
def route12r33616 : Chain :=
  ⟨⟨79310778130, 417942208512⟩, 18,
    [⟨⟨58682463211, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r33616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79310778130 417942208512 :=
  path (face J) hinv route12r33616 (by decide +kernel)

/-- Row (2,12), `t = 33622 + 177147z`: buyer `79324933906 + 417942208512z`. -/
def route12r33622 : Chain :=
  ⟨⟨79324933906, 417942208512⟩, 18,
    [⟨⟨33014777140, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨44019702964, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨29346468571, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r33622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79324933906 417942208512 :=
  path (face J) hinv route12r33622 (by decide +kernel)

/-- Row (2,12), `t = 33784 + 177147z`: buyer `79707139858 + 417942208512z`. -/
def route12r33784 : Chain :=
  ⟨⟨79707139858, 417942208512⟩, 18,
    [⟨⟨23616930322, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨58975733323, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨66347700427, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨13995217972, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r33784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79707139858 417942208512 :=
  path (face J) hinv route12r33784 (by decide +kernel)

/-- Row (2,12), `t = 34070 + 177147z`: buyer `80381898514 + 417942208512z`. -/
def route12r34070 : Chain :=
  ⟨⟨80381898514, 417942208512⟩, 18,
    [⟨⟨7938952939, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨31755811762, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨59474990836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80381898514 417942208512 :=
  path (face J) hinv route12r34070 (by decide +kernel)

/-- Row (2,12), `t = 34088 + 177147z`: buyer `80424365842 + 417942208512z`. -/
def route12r34088 : Chain :=
  ⟨⟨80424365842, 417942208512⟩, 18,
    [⟨⟨42363451963, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨59506412635, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r34088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80424365842 417942208512 :=
  path (face J) hinv route12r34088 (by decide +kernel)

/-- Row (2,12), `t = 34162 + 177147z`: buyer `80598953746 + 417942208512z`. -/
def route12r34162 : Chain :=
  ⟨⟨80598953746, 417942208512⟩, 18,
    [⟨⟨28303610635, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨59635591147, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80598953746 417942208512 :=
  path (face J) hinv route12r34162 (by decide +kernel)

/-- Row (2,12), `t = 34203 + 177147z`: buyer `80695684882 + 417942208512z`. -/
def route12r34203 : Chain :=
  ⟨⟨80695684882, 417942208512⟩, 18,
    [⟨⟨7463395378, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨59707163026, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80695684882 417942208512 :=
  path (face J) hinv route12r34203 (by decide +kernel)

/-- Row (2,12), `t = 34292 + 177147z`: buyer `80905662226 + 417942208512z`. -/
def route12r34292 : Chain :=
  ⟨⟨80905662226, 417942208512⟩, 18,
    [⟨⟨7482815794, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨374563252, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨12627251659, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨75763509940, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r34292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80905662226 417942208512 :=
  path (face J) hinv route12r34292 (by decide +kernel)

/-- Row (2,12), `t = 34316 + 177147z`: buyer `80962285330 + 417942208512z`. -/
def route12r34316 : Chain :=
  ⟨⟨80962285330, 417942208512⟩, 18,
    [⟨⟨29952211051, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨25272178075, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r34316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80962285330 417942208512 :=
  path (face J) hinv route12r34316 (by decide +kernel)

/-- Row (2,12), `t = 34343 + 177147z`: buyer `81025986322 + 417942208512z`. -/
def route12r34343 : Chain :=
  ⟨⟨81025986322, 417942208512⟩, 18,
    [⟨⟨16005133099, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨75876186772, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨28453569940, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨16861374802, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨59951554804, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81025986322 417942208512 :=
  path (face J) hinv route12r34343 (by decide +kernel)

/-- Row (2,12), `t = 34398 + 177147z`: buyer `81155747602 + 417942208512z`. -/
def route12r34398 : Chain :=
  ⟨⟨81155747602, 417942208512⟩, 18,
    [⟨⟨37998850267, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨12023073739, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨11258918578, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30023782930, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r34398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81155747602 417942208512 :=
  path (face J) hinv route12r34398 (by decide +kernel)

/-- Row (2,12), `t = 34405 + 177147z`: buyer `81172262674 + 417942208512z`. -/
def route12r34405 : Chain :=
  ⟨⟨81172262674, 417942208512⟩, 18,
    [⟨⟨25337721979, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨67567258603, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨11261209771, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30029892724, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r34405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81172262674 417942208512 :=
  path (face J) hinv route12r34405 (by decide +kernel)

/-- Row (2,12), `t = 34451 + 177147z`: buyer `81280790290 + 417942208512z`. -/
def route12r34451 : Chain :=
  ⟨⟨81280790290, 417942208512⟩, 18,
    [⟨⟨30070042795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨18062397874, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨25371598546, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨21407286331, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r34451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81280790290 417942208512 :=
  path (face J) hinv route12r34451 (by decide +kernel)

/-- Row (2,12), `t = 34601 + 177147z`: buyer `81634684690 + 417942208512z`. -/
def route12r34601 : Chain :=
  ⟨⟨81634684690, 417942208512⟩, 18,
    [⟨⟨28667324116, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨60401933938, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81634684690 417942208512 :=
  path (face J) hinv route12r34601 (by decide +kernel)

/-- Row (2,12), `t = 34691 + 177147z`: buyer `81847021330 + 417942208512z`. -/
def route12r34691 : Chain :=
  ⟨⟨81847021330, 417942208512⟩, 18,
    [⟨⟨30279521467, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r34691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81847021330 417942208512 :=
  path (face J) hinv route12r34691 (by decide +kernel)

/-- Row (2,12), `t = 34708 + 177147z`: buyer `81887129362 + 417942208512z`. -/
def route12r34708 : Chain :=
  ⟨⟨81887129362, 417942208512⟩, 18,
    [⟨⟨32350470859, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨60588719083, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81887129362 417942208512 :=
  path (face J) hinv route12r34708 (by decide +kernel)

/-- Row (2,12), `t = 34741 + 177147z`: buyer `81964986130 + 417942208512z`. -/
def route12r34741 : Chain :=
  ⟨⟨81964986130, 417942208512⟩, 18,
    [⟨⟨21587486059, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨45484743538, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨17056779211, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨60646325716, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81964986130 417942208512 :=
  path (face J) hinv route12r34741 (by decide +kernel)

/-- Row (2,12), `t = 34862 + 177147z`: buyer `82250460946 + 417942208512z`. -/
def route12r34862 : Chain :=
  ⟨⟨82250460946, 417942208512⟩, 18,
    [⟨⟨30428775019, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45643162546, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨68464743796, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r34862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82250460946 417942208512 :=
  path (face J) hinv route12r34862 (by decide +kernel)

/-- Row (2,12), `t = 34907 + 177147z`: buyer `82356629266 + 417942208512z`. -/
def route12r34907 : Chain :=
  ⟨⟨82356629266, 417942208512⟩, 18,
    [⟨⟨60936104539, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r34907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82356629266 417942208512 :=
  path (face J) hinv route12r34907 (by decide +kernel)

/-- Row (2,12), `t = 34921 + 177147z`: buyer `82389659410 + 417942208512z`. -/
def route12r34921 : Chain :=
  ⟨⟨82389659410, 417942208512⟩, 18,
    [⟨⟨7620067963, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30480271858, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r34921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82389659410 417942208512 :=
  path (face J) hinv route12r34921 (by decide +kernel)

/-- Row (2,12), `t = 34951 + 177147z`: buyer `82460438290 + 417942208512z`. -/
def route12r34951 : Chain :=
  ⟨⟨82460438290, 417942208512⟩, 18,
    [⟨⟨32576963275, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨25739822836, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨30506456692, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r34951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82460438290 417942208512 :=
  path (face J) hinv route12r34951 (by decide +kernel)

/-- Row (2,12), `t = 35014 + 177147z`: buyer `82609073938 + 417942208512z`. -/
def route12r35014 : Chain :=
  ⟨⟨82609073938, 417942208512⟩, 18,
    [⟨⟨77358657259, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨67151611, 339738624⟩, true, 22, 22⟩,
     ⟨⟨61122889684, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r35014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82609073938 417942208512 :=
  path (face J) hinv route12r35014 (by decide +kernel)

/-- Row (2,12), `t = 35135 + 177147z`: buyer `82894548754 + 417942208512z`. -/
def route12r35135 : Chain :=
  ⟨⟨82894548754, 417942208512⟩, 18,
    [⟨⟨65496927412, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨30667057003, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r35135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82894548754 417942208512 :=
  path (face J) hinv route12r35135 (by decide +kernel)

/-- Row (2,12), `t = 35147 + 177147z`: buyer `82922860306 + 417942208512z`. -/
def route12r35147 : Chain :=
  ⟨⟨82922860306, 417942208512⟩, 18,
    [⟨⟨29119687570, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨61355061874, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r35147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82922860306 417942208512 :=
  path (face J) hinv route12r35147 (by decide +kernel)

/-- Row (2,12), `t = 35180 + 177147z`: buyer `83000717074 + 417942208512z`. -/
def route12r35180 : Chain :=
  ⟨⟨83000717074, 417942208512⟩, 18,
    [⟨⟨61412668507, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨21860271163, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r35180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83000717074 417942208512 :=
  path (face J) hinv route12r35180 (by decide +kernel)

/-- Row (2,12), `t = 35185 + 177147z`: buyer `83012513554 + 417942208512z`. -/
def route12r35185 : Chain :=
  ⟨⟨83012513554, 417942208512⟩, 18,
    [⟨⟨61421396788, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29151170740, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r35185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83012513554 417942208512 :=
  path (face J) hinv route12r35185 (by decide +kernel)

/-- Row (2,12), `t = 35224 + 177147z`: buyer `83104526098 + 417942208512z`. -/
def route12r35224 : Chain :=
  ⟨⟨83104526098, 417942208512⟩, 18,
    [⟨⟨49247126578, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨480386539, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨23058554059, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨30744738676, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r35224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83104526098 417942208512 :=
  path (face J) hinv route12r35224 (by decide +kernel)

/-- Row (2,12), `t = 35380 + 177147z`: buyer `83472576274 + 417942208512z`. -/
def route12r35380 : Chain :=
  ⟨⟨83472576274, 417942208512⟩, 18,
    [⟨⟨70429986226, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨46321349707, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨61761799666, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨34741012402, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨52111518427, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r35380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83472576274 417942208512 :=
  path (face J) hinv route12r35380 (by decide +kernel)

/-- Row (2,12), `t = 35408 + 177147z`: buyer `83538636562 + 417942208512z`. -/
def route12r35408 : Chain :=
  ⟨⟨83538636562, 417942208512⟩, 18,
    [⟨⟨26076379771, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨30905338987, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r35408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83538636562 417942208512 :=
  path (face J) hinv route12r35408 (by decide +kernel)

/-- Row (2,12), `t = 35420 + 177147z`: buyer `83566948114 + 417942208512z`. -/
def route12r35420 : Chain :=
  ⟨⟨83566948114, 417942208512⟩, 18,
    [⟨⟨15457906459, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r35420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83566948114 417942208512 :=
  path (face J) hinv route12r35420 (by decide +kernel)

/-- Row (2,12), `t = 35435 + 177147z`: buyer `83602337554 + 417942208512z`. -/
def route12r35435 : Chain :=
  ⟨⟨83602337554, 417942208512⟩, 18,
    [⟨⟨69590036980, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨688085083, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨61857810676, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r35435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83602337554 417942208512 :=
  path (face J) hinv route12r35435 (by decide +kernel)

/-- Row (2,12), `t = 35467 + 177147z`: buyer `83677835026 + 417942208512z`. -/
def route12r35467 : Chain :=
  ⟨⟨83677835026, 417942208512⟩, 18,
    [⟨⟨49586865202, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨1934802226, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12396716308, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨30956835826, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r35467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83677835026 417942208512 :=
  path (face J) hinv route12r35467 (by decide +kernel)

/-- Row (2,12), `t = 35533 + 177147z`: buyer `83833548562 + 417942208512z`. -/
def route12r35533 : Chain :=
  ⟨⟨83833548562, 417942208512⟩, 18,
    [⟨⟨34891247764, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨31014442459, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r35533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83833548562 417942208512 :=
  path (face J) hinv route12r35533 (by decide +kernel)

/-- Row (2,12), `t = 35621 + 177147z`: buyer `84041166610 + 417942208512z`. -/
def route12r35621 : Chain :=
  ⟨⟨84041166610, 417942208512⟩, 18,
    [⟨⟨66402897076, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨3689049844, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨15545625652, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r35621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84041166610 417942208512 :=
  path (face J) hinv route12r35621 (by decide +kernel)

/-- Row (2,12), `t = 35894 + 177147z`: buyer `84685254418 + 417942208512z`. -/
def route12r35894 : Chain :=
  ⟨⟨84685254418, 417942208512⟩, 18,
    [⟨⟨70491449899, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨15664766644, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r35894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84685254418 417942208512 :=
  path (face J) hinv route12r35894 (by decide +kernel)

/-- Row (2,12), `t = 36050 + 177147z`: buyer `85053304594 + 417942208512z`. -/
def route12r36050 : Chain :=
  ⟨⟨85053304594, 417942208512⟩, 18,
    [⟨⟨62931388843, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r36050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85053304594 417942208512 :=
  path (face J) hinv route12r36050 (by decide +kernel)

/-- Row (2,12), `t = 36293 + 177147z`: buyer `85626613522 + 417942208512z`. -/
def route12r36293 : Chain :=
  ⟨⟨85626613522, 417942208512⟩, 18,
    [⟨⟨31677791563, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15838895764, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23758344532, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨31677791572, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r36293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85626613522 417942208512 :=
  path (face J) hinv route12r36293 (by decide +kernel)

/-- Row (2,12), `t = 36489 + 177147z`: buyer `86089035538 + 417942208512z`. -/
def route12r36489 : Chain :=
  ⟨⟨86089035538, 417942208512⟩, 18,
    [⟨⟨76523587147, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨7962216436, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12753931195, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨63697731634, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r36489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86089035538 417942208512 :=
  path (face J) hinv route12r36489 (by decide +kernel)

/-- Row (2,12), `t = 36902 + 177147z`: buyer `87063424786 + 417942208512z`. -/
def route12r36902 : Chain :=
  ⟨⟨87063424786, 417942208512⟩, 18,
    [⟨⟨45860569435, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨16104671803, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨64418687380, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r36902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87063424786 417942208512 :=
  path (face J) hinv route12r36902 (by decide +kernel)

/-- Row (2,12), `t = 37000 + 177147z`: buyer `87294635794 + 417942208512z`. -/
def route12r37000 : Chain :=
  ⟨⟨87294635794, 417942208512⟩, 18,
    [⟨⟨45982359595, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77595232267, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨30654906571, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨32294880811, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r37000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87294635794 417942208512 :=
  path (face J) hinv route12r37000 (by decide +kernel)

/-- Row (2,12), `t = 37045 + 177147z`: buyer `87400804114 + 417942208512z`. -/
def route12r37045 : Chain :=
  ⟨⟨87400804114, 417942208512⟩, 18,
    [⟨⟨72751855636, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨48501237259, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨64668316123, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r37045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87400804114 417942208512 :=
  path (face J) hinv route12r37045 (by decide +kernel)

/-- Row (2,12), `t = 37273 + 177147z`: buyer `87938723602 + 417942208512z`. -/
def route12r37273 : Chain :=
  ⟨⟨87938723602, 417942208512⟩, 18,
    [⟨⟨74198298034, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨26055918100, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨32533162795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨20587392082, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r37273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87938723602 417942208512 :=
  path (face J) hinv route12r37273 (by decide +kernel)

/-- Row (2,12), `t = 37300 + 177147z`: buyer `88002424594 + 417942208512z`. -/
def route12r37300 : Chain :=
  ⟨⟨88002424594, 417942208512⟩, 18,
    [⟨⟨34766389963, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨17383194955, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨24417546868, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨65113458292, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r37300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88002424594 417942208512 :=
  path (face J) hinv route12r37300 (by decide +kernel)

/-- Row (2,12), `t = 37421 + 177147z`: buyer `88287899410 + 417942208512z`. -/
def route12r37421 : Chain :=
  ⟨⟨88287899410, 417942208512⟩, 18,
    [⟨⟨17439585067, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5167284427, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨19619533234, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨32662341307, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r37421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88287899410 417942208512 :=
  path (face J) hinv route12r37421 (by decide +kernel)

/-- Row (2,12), `t = 37451 + 177147z`: buyer `88358678290 + 417942208512z`. -/
def route12r37451 : Chain :=
  ⟨⟨88358678290, 417942208512⟩, 18,
    [⟨⟨32688526123, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨20685707956, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨65377052308, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨82742831794, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r37451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88358678290 417942208512 :=
  path (face J) hinv route12r37451 (by decide +kernel)

/-- Row (2,12), `t = 37486 + 177147z`: buyer `88441253650 + 417942208512z`. -/
def route12r37486 : Chain :=
  ⟨⟨88441253650, 417942208512⟩, 18,
    [⟨⟨46586339371, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨15528779668, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨55213438834, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨16359537556, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r37486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88441253650 417942208512 :=
  path (face J) hinv route12r37486 (by decide +kernel)

/-- Row (2,12), `t = 37558 + 177147z`: buyer `88611122962 + 417942208512z`. -/
def route12r37558 : Chain :=
  ⟨⟨88611122962, 417942208512⟩, 18,
    [⟨⟨16390959355, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r37558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88611122962 417942208512 :=
  path (face J) hinv route12r37558 (by decide +kernel)

/-- Row (2,12), `t = 37591 + 177147z`: buyer `88688979730 + 417942208512z`. -/
def route12r37591 : Chain :=
  ⟨⟨88688979730, 417942208512⟩, 18,
    [⟨⟨10381517515, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨273731419, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨65621444059, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r37591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88688979730 417942208512 :=
  path (face J) hinv route12r37591 (by decide +kernel)

/-- Row (2,12), `t = 37831 + 177147z`: buyer `89255210770 + 417942208512z`. -/
def route12r37831 : Chain :=
  ⟨⟨89255210770, 417942208512⟩, 18,
    [⟨⟨41791191499, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨4127525083, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨66040401394, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r37831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89255210770 417942208512 :=
  path (face J) hinv route12r37831 (by decide +kernel)

/-- Row (2,12), `t = 38096 + 177147z`: buyer `89880424210 + 417942208512z`. -/
def route12r38096 : Chain :=
  ⟨⟨89880424210, 417942208512⟩, 18,
    [⟨⟨75836607922, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨66503000107, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨23672210491, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r38096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89880424210 417942208512 :=
  path (face J) hinv route12r38096 (by decide +kernel)

/-- Row (2,12), `t = 38114 + 177147z`: buyer `89922891538 + 417942208512z`. -/
def route12r38114 : Chain :=
  ⟨⟨89922891538, 417942208512⟩, 18,
    [⟨⟨66534421906, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6237602011, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨84207627739, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r38114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89922891538 417942208512 :=
  path (face J) hinv route12r38114 (by decide +kernel)

/-- Row (2,12), `t = 38158 + 177147z`: buyer `90026700562 + 417942208512z`. -/
def route12r38158 : Chain :=
  ⟨⟨90026700562, 417942208512⟩, 18,
    [⟨⟨26674577938, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨33305615371, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨33305615380, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r38158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90026700562 417942208512 :=
  path (face J) hinv route12r38158 (by decide +kernel)

/-- Row (2,12), `t = 38181 + 177147z`: buyer `90080964370 + 417942208512z`. -/
def route12r38181 : Chain :=
  ⟨⟨90080964370, 417942208512⟩, 18,
    [⟨⟨80071968331, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨24994267570, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨4165711282, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33325690420, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r38181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90080964370 417942208512 :=
  path (face J) hinv route12r38181 (by decide +kernel)

/-- Row (2,12), `t = 38244 + 177147z`: buyer `90229600018 + 417942208512z`. -/
def route12r38244 : Chain :=
  ⟨⟨90229600018, 417942208512⟩, 18,
    [⟨⟨80204088907, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨660115954, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨66761357140, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r38244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90229600018 417942208512 :=
  path (face J) hinv route12r38244 (by decide +kernel)

/-- Row (2,12), `t = 38339 + 177147z`: buyer `90453733138 + 417942208512z`. -/
def route12r38339 : Chain :=
  ⟨⟨90453733138, 417942208512⟩, 18,
    [⟨⟨76320337330, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨33463597204, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨31764273940, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16731798571, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23823205435, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r38339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90453733138 417942208512 :=
  path (face J) hinv route12r38339 (by decide +kernel)

/-- Row (2,12), `t = 38786 + 177147z`: buyer `91508338450 + 417942208512z`. -/
def route12r38786 : Chain :=
  ⟨⟨91508338450, 417942208512⟩, 18,
    [⟨⟨8463437803, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21423076948, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r38786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91508338450 417942208512 :=
  path (face J) hinv route12r38786 (by decide +kernel)

/-- Row (2,12), `t = 39405 + 177147z`: buyer `92968742674 + 417942208512z`. -/
def route12r39405 : Chain :=
  ⟨⟨92968742674, 417942208512⟩, 18,
    [⟨⟨82638882379, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨5441243284, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨68788063243, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r39405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92968742674 417942208512 :=
  path (face J) hinv route12r39405 (by decide +kernel)

/-- Row (2,12), `t = 39479 + 177147z`: buyer `93143330578 + 417942208512z`. -/
def route12r39479 : Chain :=
  ⟨⟨93143330578, 417942208512⟩, 18,
    [⟨⟨43611692050, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2299835323, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨68917241755, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r39479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93143330578 417942208512 :=
  path (face J) hinv route12r39479 (by decide +kernel)

/-- Row (2,12), `t = 39610 + 177147z`: buyer `93452398354 + 417942208512z`. -/
def route12r39610 : Chain :=
  ⟨⟨93452398354, 417942208512⟩, 18,
    [⟨⟨51859441963, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨12964860523, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17286480658, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r39610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93452398354 417942208512 :=
  path (face J) hinv route12r39610 (by decide +kernel)

/-- Row (2,12), `t = 39627 + 177147z`: buyer `93492506386 + 417942208512z`. -/
def route12r39627 : Chain :=
  ⟨⟨93492506386, 417942208512⟩, 18,
    [⟨⟨69175598779, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨43775183602, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r39627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93492506386 417942208512 :=
  path (face J) hinv route12r39627 (by decide +kernel)

/-- Row (2,12), `t = 40007 + 177147z`: buyer `94389038866 + 417942208512z`. -/
def route12r40007 : Chain :=
  ⟨⟨94389038866, 417942208512⟩, 18,
    [⟨⟨29463306139, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨88389918667, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨69838947892, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r40007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94389038866 417942208512 :=
  path (face J) hinv route12r40007 (by decide +kernel)

/-- Row (2,12), `t = 40309 + 177147z`: buyer `95101546258 + 417942208512z`. -/
def route12r40309 : Chain :=
  ⟨⟨95101546258, 417942208512⟩, 18,
    [⟨⟨35183067931, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨89057140948, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨8795766898, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨92872603, 408146688⟩, true, 8, 8⟩,
     ⟨⟨16698213883, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r40309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95101546258 417942208512 :=
  path (face J) hinv route12r40309 (by decide +kernel)

/-- Row (2,12), `t = 40390 + 177147z`: buyer `95292649234 + 417942208512z`. -/
def route12r40390 : Chain :=
  ⟨⟨95292649234, 417942208512⟩, 18,
    [⟨⟨50195304946, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨93059227, 408146688⟩, false, 8, 8⟩,
     ⟨⟨17626883284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8813441746, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r40390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95292649234 417942208512 :=
  path (face J) hinv route12r40390 (by decide +kernel)

/-- Row (2,12), `t = 40474 + 177147z`: buyer `95490830098 + 417942208512z`. -/
def route12r40474 : Chain :=
  ⟨⟨95490830098, 417942208512⟩, 18,
    [⟨⟨59614455124, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨70654169035, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r40474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95490830098 417942208512 :=
  path (face J) hinv route12r40474 (by decide +kernel)

/-- Row (2,12), `t = 40507 + 177147z`: buyer `95568686866 + 417942208512z`. -/
def route12r40507 : Chain :=
  ⟨⟨95568686866, 417942208512⟩, 18,
    [⟨⟨70711775668, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13258457938, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r40507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95568686866 417942208512 :=
  path (face J) hinv route12r40507 (by decide +kernel)

/-- Row (2,12), `t = 40651 + 177147z`: buyer `95908425490 + 417942208512z`. -/
def route12r40651 : Chain :=
  ⟨⟨95908425490, 417942208512⟩, 18,
    [⟨⟨3157479028, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨35481575035, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r40651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95908425490 417942208512 :=
  path (face J) hinv route12r40651 (by decide +kernel)

/-- Row (2,12), `t = 40834 + 177147z`: buyer `96340176658 + 417942208512z`. -/
def route12r40834 : Chain :=
  ⟨⟨96340176658, 417942208512⟩, 18,
    [⟨⟨33831392626, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨17820651259, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r40834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96340176658 417942208512 :=
  path (face J) hinv route12r40834 (by decide +kernel)

/-- Row (2,12), `t = 40928 + 177147z`: buyer `96561950482 + 417942208512z`. -/
def route12r40928 : Chain :=
  ⟨⟨96561950482, 417942208512⟩, 18,
    [⟨⟨81474145714, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨22606181362, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨111761515, 483729408⟩, false, 13, 13⟩,
     ⟨⟨6698127700, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨71446696660, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r40928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96561950482 417942208512 :=
  path (face J) hinv route12r40928 (by decide +kernel)

/-- Row (2,12), `t = 40936 + 177147z`: buyer `96580824850 + 417942208512z`. -/
def route12r40936 : Chain :=
  ⟨⟨96580824850, 417942208512⟩, 18,
    [⟨⟨26797748212, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8932582738, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r40936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96580824850 417942208512 :=
  path (face J) hinv route12r40936 (by decide +kernel)

/-- Row (2,12), `t = 41094 + 177147z`: buyer `96953593618 + 417942208512z`. -/
def route12r41094 : Chain :=
  ⟨⟨96953593618, 417942208512⟩, 18,
    [⟨⟨71736475483, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r41094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96953593618 417942208512 :=
  path (face J) hinv route12r41094 (by decide +kernel)

/-- Row (2,12), `t = 41197 + 177147z`: buyer `97196601106 + 417942208512z`. -/
def route12r41197 : Chain :=
  ⟨⟨97196601106, 417942208512⟩, 18,
    [⟨⟨68264279515, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨20226453067, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨35958138994, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨35958139003, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r41197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97196601106 417942208512 :=
  path (face J) hinv route12r41197 (by decide +kernel)

/-- Row (2,12), `t = 41380 + 177147z`: buyer `97628352274 + 417942208512z`. -/
def route12r41380 : Chain :=
  ⟨⟨97628352274, 417942208512⟩, 18,
    [⟨⟨18058933234, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25712817067, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18058933243, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r41380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97628352274 417942208512 :=
  path (face J) hinv route12r41380 (by decide +kernel)

/-- Row (2,12), `t = 41446 + 177147z`: buyer `97784065810 + 417942208512z`. -/
def route12r41446 : Chain :=
  ⟨⟨97784065810, 417942208512⟩, 18,
    [⟨⟨61046110891, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨72350946235, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r41446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97784065810 417942208512 :=
  path (face J) hinv route12r41446 (by decide +kernel)

/-- Row (2,12), `t = 41645 + 177147z`: buyer `98253565714 + 417942208512z`. -/
def route12r41645 : Chain :=
  ⟨⟨98253565714, 417942208512⟩, 18,
    [⟨⟨72698331691, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1437637906, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨11501103250, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨69006619540, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r41645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98253565714 417942208512 :=
  path (face J) hinv route12r41645 (by decide +kernel)

/-- Row (2,12), `t = 41653 + 177147z`: buyer `98272440082 + 417942208512z`. -/
def route12r41653 : Chain :=
  ⟨⟨98272440082, 417942208512⟩, 18,
    [⟨⟨82917371314, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨12941226676, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18178074235, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r41653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98272440082 417942208512 :=
  path (face J) hinv route12r41653 (by decide +kernel)

/-- Row (2,12), `t = 41716 + 177147z`: buyer `98421075730 + 417942208512z`. -/
def route12r41716 : Chain :=
  ⟨⟨98421075730, 417942208512⟩, 18,
    [⟨⟨83042782642, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨18205568308, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81925057396, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r41716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98421075730 417942208512 :=
  path (face J) hinv route12r41716 (by decide +kernel)

/-- Row (2,12), `t = 41808 + 177147z`: buyer `98638130962 + 417942208512z`. -/
def route12r41808 : Chain :=
  ⟨⟨98638130962, 417942208512⟩, 18,
    [⟨⟨87678338635, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨5131608283, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨18245718388, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r41808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98638130962 417942208512 :=
  path (face J) hinv route12r41808 (by decide +kernel)

/-- Row (2,12), `t = 41857 + 177147z`: buyer `98753736466 + 417942208512z`. -/
def route12r41857 : Chain :=
  ⟨⟨98753736466, 417942208512⟩, 18,
    [⟨⟨34678952722, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨9133551307, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨19506910996, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨73068410674, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r41857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98753736466 417942208512 :=
  path (face J) hinv route12r41857 (by decide +kernel)

/-- Row (2,12), `t = 41890 + 177147z`: buyer `98831593234 + 417942208512z`. -/
def route12r41890 : Chain :=
  ⟨⟨98831593234, 417942208512⟩, 18,
    [⟨⟨73126017307, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r41890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98831593234 417942208512 :=
  path (face J) hinv route12r41890 (by decide +kernel)

/-- Row (2,12), `t = 42112 + 177147z`: buyer `99355356946 + 417942208512z`. -/
def route12r42112 : Chain :=
  ⟨⟨99355356946, 417942208512⟩, 18,
    [⟨⟨62027060212, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨73513552843, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨23260147579, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r42112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99355356946 417942208512 :=
  path (face J) hinv route12r42112 (by decide +kernel)

/-- Row (2,12), `t = 42145 + 177147z`: buyer `99433213714 + 417942208512z`. -/
def route12r42145 : Chain :=
  ⟨⟨99433213714, 417942208512⟩, 18,
    [⟨⟨19641128635, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13794592276, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨73571159476, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r42145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99433213714 417942208512 :=
  path (face J) hinv route12r42145 (by decide +kernel)

/-- Row (2,12), `t = 42265 + 177147z`: buyer `99716329234 + 417942208512z`. -/
def route12r42265 : Chain :=
  ⟨⟨99716329234, 417942208512⟩, 18,
    [⟨⟨73780638139, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r42265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99716329234 417942208512 :=
  path (face J) hinv route12r42265 (by decide +kernel)

/-- Row (2,12), `t = 42292 + 177147z`: buyer `99780030226 + 417942208512z`. -/
def route12r42292 : Chain :=
  ⟨⟨99780030226, 417942208512⟩, 18,
    [⟨⟨35039352178, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨9228471355, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r42292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99780030226 417942208512 :=
  path (face J) hinv route12r42292 (by decide +kernel)

/-- Row (2,12), `t = 42413 + 177147z`: buyer `100065505042 + 417942208512z`. -/
def route12r42413 : Chain :=
  ⟨⟨100065505042, 417942208512⟩, 18,
    [⟨⟨9883012843, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨39532051378, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨74038995163, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r42413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100065505042 417942208512 :=
  path (face J) hinv route12r42413 (by decide +kernel)

/-- Row (2,12), `t = 42418 + 177147z`: buyer `100077301522 + 417942208512z`. -/
def route12r42418 : Chain :=
  ⟨⟨100077301522, 417942208512⟩, 18,
    [⟨⟨41651844436, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨9255965716, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨74047723444, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨71246438290, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r42418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100077301522 417942208512 :=
  path (face J) hinv route12r42418 (by decide +kernel)

/-- Row (2,12), `t = 42436 + 177147z`: buyer `100119768850 + 417942208512z`. -/
def route12r42436 : Chain :=
  ⟨⟨100119768850, 417942208512⟩, 18,
    [⟨⟨74079145243, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r42436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100119768850 417942208512 :=
  path (face J) hinv route12r42436 (by decide +kernel)

/-- Row (2,12), `t = 42470 + 177147z`: buyer `100199984914 + 417942208512z`. -/
def route12r42470 : Chain :=
  ⟨⟨100199984914, 417942208512⟩, 18,
    [⟨⟨37069248763, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28993051, 120932352⟩, false, 11, 11⟩,
     ⟨⟨26390119483, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r42470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100199984914 417942208512 :=
  path (face J) hinv route12r42470 (by decide +kernel)

/-- Row (2,12), `t = 42475 + 177147z`: buyer `100211781394 + 417942208512z`. -/
def route12r42475 : Chain :=
  ⟨⟨100211781394, 417942208512⟩, 18,
    [⟨⟨18536806450, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35190968500, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r42475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100211781394 417942208512 :=
  path (face J) hinv route12r42475 (by decide +kernel)

/-- Row (2,12), `t = 42686 + 177147z`: buyer `100709592850 + 417942208512z`. -/
def route12r42686 : Chain :=
  ⟨⟨100709592850, 417942208512⟩, 18,
    [⟨⟨19893252907, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10478750482, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20957501035, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨74515559131, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r42686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100709592850 417942208512 :=
  path (face J) hinv route12r42686 (by decide +kernel)

/-- Row (2,12), `t = 42913 + 177147z`: buyer `101245153042 + 417942208512z`. -/
def route12r42913 : Chain :=
  ⟨⟨101245153042, 417942208512⟩, 18,
    [⟨⟨48051898804, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨74911822939, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨23702568724, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨31603425355, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨63206850610, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r42913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101245153042 417942208512 :=
  path (face J) hinv route12r42913 (by decide +kernel)

/-- Row (2,12), `t = 43111 + 177147z`: buyer `101712293650 + 417942208512z`. -/
def route12r43111 : Chain :=
  ⟨⟨101712293650, 417942208512⟩, 18,
    [⟨⟨85819747762, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨84664645579, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨37628731378, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9407182843, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r43111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101712293650 417942208512 :=
  path (face J) hinv route12r43111 (by decide +kernel)

/-- Row (2,12), `t = 43347 + 177147z`: buyer `102269087506 + 417942208512z`. -/
def route12r43347 : Chain :=
  ⟨⟨102269087506, 417942208512⟩, 18,
    [⟨⟨90905855563, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨99872155, 408146688⟩, false, 8, 8⟩,
     ⟨⟨2244589012, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3366883540, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨75669437458, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r43347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102269087506 417942208512 :=
  path (face J) hinv route12r43347 (by decide +kernel)

/-- Row (2,12), `t = 43390 + 177147z`: buyer `102370537234 + 417942208512z`. -/
def route12r43390 : Chain :=
  ⟨⟨102370537234, 417942208512⟩, 18,
    [⟨⟨75744500635, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨42606281611, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r43390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102370537234 417942208512 :=
  path (face J) hinv route12r43390 (by decide +kernel)

/-- Row (2,12), `t = 43487 + 177147z`: buyer `102599388946 + 417942208512z`. -/
def route12r43487 : Chain :=
  ⟨⟨102599388946, 417942208512⟩, 18,
    [⟨⟨4003268338, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨75913829236, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r43487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102599388946 417942208512 :=
  path (face J) hinv route12r43487 (by decide +kernel)

/-- Row (2,12), `t = 43723 + 177147z`: buyer `103156182802 + 417942208512z`. -/
def route12r43723 : Chain :=
  ⟨⟨103156182802, 417942208512⟩, 18,
    [⟨⟨87038029234, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨38162901970, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r43723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103156182802 417942208512 :=
  path (face J) hinv route12r43723 (by decide +kernel)

/-- Row (2,12), `t = 43760 + 177147z`: buyer `103243476754 + 417942208512z`. -/
def route12r43760 : Chain :=
  ⟨⟨103243476754, 417942208512⟩, 18,
    [⟨⟨87111683506, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨76390393195, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨76390393204, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r43760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103243476754 417942208512 :=
  path (face J) hinv route12r43760 (by decide +kernel)

/-- Row (2,12), `t = 43768 + 177147z`: buyer `103262351122 + 417942208512z`. -/
def route12r43768 : Chain :=
  ⟨⟨103262351122, 417942208512⟩, 18,
    [⟨⟨21488725810, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨19101089611, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r43768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103262351122 417942208512 :=
  path (face J) hinv route12r43768 (by decide +kernel)

/-- Row (2,12), `t = 43792 + 177147z`: buyer `103318974226 + 417942208512z`. -/
def route12r43792 : Chain :=
  ⟨⟨103318974226, 417942208512⟩, 18,
    [⟨⟨36282108916, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨38223127090, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r43792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103318974226 417942208512 :=
  path (face J) hinv route12r43792 (by decide +kernel)

/-- Row (2,12), `t = 43822 + 177147z`: buyer `103389753106 + 417942208512z`. -/
def route12r43822 : Chain :=
  ⟨⟨103389753106, 417942208512⟩, 18,
    [⟨⟨9076741012, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨38249311924, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r43822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103389753106 417942208512 :=
  path (face J) hinv route12r43822 (by decide +kernel)

/-- Row (2,12), `t = 43858 + 177147z`: buyer `103474687762 + 417942208512z`. -/
def route12r43858 : Chain :=
  ⟨⟨103474687762, 417942208512⟩, 18,
    [⟨⟨27252592660, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18168395122, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨38280733723, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r43858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103474687762 417942208512 :=
  path (face J) hinv route12r43858 (by decide +kernel)

/-- Row (2,12), `t = 43903 + 177147z`: buyer `103580856082 + 417942208512z`. -/
def route12r43903 : Chain :=
  ⟨⟨103580856082, 417942208512⟩, 18,
    [⟨⟨87396347314, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨8083127314, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨28740008242, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨76640021947, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r43903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103580856082 417942208512 :=
  path (face J) hinv route12r43903 (by decide +kernel)

/-- Row (2,12), `t = 44006 + 177147z`: buyer `103823863570 + 417942208512z`. -/
def route12r44006 : Chain :=
  ⟨⟨103823863570, 417942208512⟩, 18,
    [⟨⟨21605575627, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨38409912235, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r44006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103823863570 417942208512 :=
  path (face J) hinv route12r44006 (by decide +kernel)

/-- Row (2,12), `t = 44095 + 177147z`: buyer `104033840914 + 417942208512z`. -/
def route12r44095 : Chain :=
  ⟨⟨104033840914, 417942208512⟩, 18,
    [⟨⟨97421722075, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨86597085106, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨2706158962, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨38487593908, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r44095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104033840914 417942208512 :=
  path (face J) hinv route12r44095 (by decide +kernel)

/-- Row (2,12), `t = 44158 + 177147z`: buyer `104182476562 + 417942208512z`. -/
def route12r44158 : Chain :=
  ⟨⟨104182476562, 417942208512⟩, 18,
    [⟨⟨48780455419, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨38542582162, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77085164116, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104182476562 417942208512 :=
  path (face J) hinv route12r44158 (by decide +kernel)

/-- Row (2,12), `t = 44299 + 177147z`: buyer `104515137298 + 417942208512z`. -/
def route12r44299 : Chain :=
  ⟨⟨104515137298, 417942208512⟩, 18,
    [⟨⟨38665650772, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨286735627, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨24468107131, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r44299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104515137298 417942208512 :=
  path (face J) hinv route12r44299 (by decide +kernel)

/-- Row (2,12), `t = 44314 + 177147z`: buyer `104550526738 + 417942208512z`. -/
def route12r44314 : Chain :=
  ⟨⟨104550526738, 417942208512⟩, 18,
    [⟨⟨24476392171, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨55071882388, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨14504528683, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨19339371595, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r44314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104550526738 417942208512 :=
  path (face J) hinv route12r44314 (by decide +kernel)

/-- Row (2,12), `t = 44338 + 177147z`: buyer `104607149842 + 417942208512z`. -/
def route12r44338 : Chain :=
  ⟨⟨104607149842, 417942208512⟩, 18,
    [⟨⟨8163216082, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨38699691058, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r44338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104607149842 417942208512 :=
  path (face J) hinv route12r44338 (by decide +kernel)

/-- Row (2,12), `t = 44375 + 177147z`: buyer `104694443794 + 417942208512z`. -/
def route12r44375 : Chain :=
  ⟨⟨104694443794, 417942208512⟩, 18,
    [⟨⟨32680112923, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨430841332, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨77463971371, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104694443794 417942208512 :=
  path (face J) hinv route12r44375 (by decide +kernel)

/-- Row (2,12), `t = 44431 + 177147z`: buyer `104826564370 + 417942208512z`. -/
def route12r44431 : Chain :=
  ⟨⟨104826564370, 417942208512⟩, 18,
    [⟨⟨88447413682, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨77561728075, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨77561728084, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104826564370 417942208512 :=
  path (face J) hinv route12r44431 (by decide +kernel)

/-- Row (2,12), `t = 44449 + 177147z`: buyer `104869031698 + 417942208512z`. -/
def route12r44449 : Chain :=
  ⟨⟨104869031698, 417942208512⟩, 18,
    [⟨⟨16367305051, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨77593149874, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨58194862642, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨77593149883, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104869031698 417942208512 :=
  path (face J) hinv route12r44449 (by decide +kernel)

/-- Row (2,12), `t = 44492 + 177147z`: buyer `104970481426 + 417942208512z`. -/
def route12r44492 : Chain :=
  ⟨⟨104970481426, 417942208512⟩, 18,
    [⟨⟨6911636635, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨23326773643, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨19417053259, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21844185202, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19417053268, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r44492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104970481426 417942208512 :=
  path (face J) hinv route12r44492 (by decide +kernel)

/-- Row (2,12), `t = 44677 + 177147z`: buyer `105406951186 + 417942208512z`. -/
def route12r44677 : Chain :=
  ⟨⟨105406951186, 417942208512⟩, 18,
    [⟨⟨38995579675, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r44677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105406951186 417942208512 :=
  path (face J) hinv route12r44677 (by decide +kernel)

/-- Row (2,12), `t = 44719 + 177147z`: buyer `105506041618 + 417942208512z`. -/
def route12r44719 : Chain :=
  ⟨⟨105506041618, 417942208512⟩, 18,
    [⟨⟨31261049362, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨78064476859, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨24700088395, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨18525066292, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r44719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105506041618 417942208512 :=
  path (face J) hinv route12r44719 (by decide +kernel)

/-- Row (2,12), `t = 44847 + 177147z`: buyer `105808031506 + 417942208512z`. -/
def route12r44847 : Chain :=
  ⟨⟨105808031506, 417942208512⟩, 18,
    [⟨⟨44036955442, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨78287920795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r44847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105808031506 417942208512 :=
  path (face J) hinv route12r44847 (by decide +kernel)

/-- Row (2,12), `t = 44950 + 177147z`: buyer `106051038994 + 417942208512z`. -/
def route12r44950 : Chain :=
  ⟨⟨106051038994, 417942208512⟩, 18,
    [⟨⟨37241517115, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨39233861650, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨654636043, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨258621643, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨39233861659, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r44950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106051038994 417942208512 :=
  path (face J) hinv route12r44950 (by decide +kernel)

/-- Row (2,12), `t = 44954 + 177147z`: buyer `106060476178 + 417942208512z`. -/
def route12r44954 : Chain :=
  ⟨⟨106060476178, 417942208512⟩, 18,
    [⟨⟨89488526770, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨78474705931, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨78474705940, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106060476178 417942208512 :=
  path (face J) hinv route12r44954 (by decide +kernel)

/-- Row (2,12), `t = 44977 + 177147z`: buyer `106114739986 + 417942208512z`. -/
def route12r44977 : Chain :=
  ⟨⟨106114739986, 417942208512⟩, 18,
    [⟨⟨89534311858, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨78514856011, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨78514856020, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r44977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106114739986 417942208512 :=
  path (face J) hinv route12r44977 (by decide +kernel)

/-- Row (2,12), `t = 45102 + 177147z`: buyer `106409651986 + 417942208512z`. -/
def route12r45102 : Chain :=
  ⟨⟨106409651986, 417942208512⟩, 18,
    [⟨⟨94586357323, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨29524898539, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨78733062964, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r45102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106409651986 417942208512 :=
  path (face J) hinv route12r45102 (by decide +kernel)

/-- Row (2,12), `t = 45370 + 177147z`: buyer `107041943314 + 417942208512z`. -/
def route12r45370 : Chain :=
  ⟨⟨107041943314, 417942208512⟩, 18,
    [⟨⟨90316639666, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨28192116754, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨79200898651, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r45370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107041943314 417942208512 :=
  path (face J) hinv route12r45370 (by decide +kernel)

/-- Row (2,12), `t = 45391 + 177147z`: buyer `107091488530 + 417942208512z`. -/
def route12r45391 : Chain :=
  ⟨⟨107091488530, 417942208512⟩, 18,
    [⟨⟨39618778708, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3714260500, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨37606887604, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r45391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107091488530 417942208512 :=
  path (face J) hinv route12r45391 (by decide +kernel)

/-- Row (2,12), `t = 45680 + 177147z`: buyer `107773325074 + 417942208512z`. -/
def route12r45680 : Chain :=
  ⟨⟨107773325074, 417942208512⟩, 18,
    [⟨⟨21288558034, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨95798511154, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨23949627787, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨59806538866, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨39871025938, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r45680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107773325074 417942208512 :=
  path (face J) hinv route12r45680 (by decide +kernel)

/-- Row (2,12), `t = 45883 + 177147z`: buyer `108252262162 + 417942208512z`. -/
def route12r45883 : Chain :=
  ⟨⟨108252262162, 417942208512⟩, 18,
    [⟨⟨91337846194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨67581354331, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨15018078763, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨80096419954, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r45883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108252262162 417942208512 :=
  path (face J) hinv route12r45883 (by decide +kernel)

/-- Row (2,12), `t = 45916 + 177147z`: buyer `108330118930 + 417942208512z`. -/
def route12r45916 : Chain :=
  ⟨⟨108330118930, 417942208512⟩, 18,
    [⟨⟨64195626034, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨80154026587, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r45916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108330118930 417942208512 :=
  path (face J) hinv route12r45916 (by decide +kernel)

/-- Row (2,12), `t = 46031 + 177147z`: buyer `108601437970 + 417942208512z`. -/
def route12r46031 : Chain :=
  ⟨⟨108601437970, 417942208512⟩, 18,
    [⟨⟨30133041355, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨57205695691, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨12712376818, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨80354776978, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r46031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108601437970 417942208512 :=
  path (face J) hinv route12r46031 (by decide +kernel)

/-- Row (2,12), `t = 46070 + 177147z`: buyer `108693450514 + 417942208512z`. -/
def route12r46070 : Chain :=
  ⟨⟨108693450514, 417942208512⟩, 18,
    [⟨⟨85881244852, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨21470311252, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨20105714386, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r46070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108693450514 417942208512 :=
  path (face J) hinv route12r46070 (by decide +kernel)

/-- Row (2,12), `t = 46144 + 177147z`: buyer `108868038418 + 417942208512z`. -/
def route12r46144 : Chain :=
  ⟨⟨108868038418, 417942208512⟩, 18,
    [⟨⟨40276018027, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨90621040564, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨77504687506, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r46144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108868038418 417942208512 :=
  path (face J) hinv route12r46144 (by decide +kernel)

/-- Row (2,12), `t = 46171 + 177147z`: buyer `108931739410 + 417942208512z`. -/
def route12r46171 : Chain :=
  ⟨⟨108931739410, 417942208512⟩, 18,
    [⟨⟨91911155122, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨80599168747, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨102008322955, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r46171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108931739410 417942208512 :=
  path (face J) hinv route12r46171 (by decide +kernel)

/-- Row (2,12), `t = 46189 + 177147z`: buyer `108974206738 + 417942208512z`. -/
def route12r46189 : Chain :=
  ⟨⟨108974206738, 417942208512⟩, 18,
    [⟨⟨90709414363, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨43051538548, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨80630590555, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r46189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108974206738 417942208512 :=
  path (face J) hinv route12r46189 (by decide +kernel)

/-- Row (2,12), `t = 46429 + 177147z`: buyer `109540437778 + 417942208512z`. -/
def route12r46429 : Chain :=
  ⟨⟨109540437778, 417942208512⟩, 18,
    [⟨⟨64912852018, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨45590370571, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨16228213012, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨81049547890, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r46429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109540437778 417942208512 :=
  path (face J) hinv route12r46429 (by decide +kernel)

/-- Row (2,12), `t = 46444 + 177147z`: buyer `109575827218 + 417942208512z`. -/
def route12r46444 : Chain :=
  ⟨⟨109575827218, 417942208512⟩, 18,
    [⟨⟨81075732715, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨30403399771, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨45605099467, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨81075732724, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r46444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109575827218 417942208512 :=
  path (face J) hinv route12r46444 (by decide +kernel)

/-- Row (2,12), `t = 46792 + 177147z`: buyer `110396862226 + 417942208512z`. -/
def route12r46792 : Chain :=
  ⟨⟨110396862226, 417942208512⟩, 18,
    [⟨⟨40841610427, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r46792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110396862226 417942208512 :=
  path (face J) hinv route12r46792 (by decide +kernel)

/-- Row (2,12), `t = 46825 + 177147z`: buyer `110474718994 + 417942208512z`. -/
def route12r46825 : Chain :=
  ⟨⟨110474718994, 417942208512⟩, 18,
    [⟨⟨40870413739, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨340971355, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨25863308722, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨22989607732, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r46825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110474718994 417942208512 :=
  path (face J) hinv route12r46825 (by decide +kernel)

/-- Row (2,12), `t = 46870 + 177147z`: buyer `110580887314 + 417942208512z`. -/
def route12r46870 : Chain :=
  ⟨⟨110580887314, 417942208512⟩, 18,
    [⟨⟨93302623666, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨81819381979, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨4314693970, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨19416122866, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨92046804724, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨19416122875, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r46870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110580887314 417942208512 :=
  path (face J) hinv route12r46870 (by decide +kernel)

/-- Row (2,12), `t = 47045 + 177147z`: buyer `110993764114 + 417942208512z`. -/
def route12r47045 : Chain :=
  ⟨⟨110993764114, 417942208512⟩, 18,
    [⟨⟨3248102836, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨609019282, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨41062435858, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r47045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110993764114 417942208512 :=
  path (face J) hinv route12r47045 (by decide +kernel)

/-- Row (2,12), `t = 47087 + 177147z`: buyer `111092854546 + 417942208512z`. -/
def route12r47087 : Chain :=
  ⟨⟨111092854546, 417942208512⟩, 18,
    [⟨⟨82198189234, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29259023419, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r47087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111092854546 417942208512 :=
  path (face J) hinv route12r47087 (by decide +kernel)

/-- Row (2,12), `t = 47116 + 177147z`: buyer `111161274130 + 417942208512z`. -/
def route12r47116 : Chain :=
  ⟨⟨111161274130, 417942208512⟩, 18,
    [⟨⟨61686609940, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨20562203314, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r47116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111161274130 417942208512 :=
  path (face J) hinv route12r47116 (by decide +kernel)

/-- Row (2,12), `t = 47176 + 177147z`: buyer `111302831890 + 417942208512z`. -/
def route12r47176 : Chain :=
  ⟨⟨111302831890, 417942208512⟩, 18,
    [⟨⟨19542884059, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨4342863124, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨20588388148, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r47176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111302831890 417942208512 :=
  path (face J) hinv route12r47176 (by decide +kernel)

/-- Row (2,12), `t = 47521 + 177147z`: buyer `112116789010 + 417942208512z`. -/
def route12r47521 : Chain :=
  ⟨⟨112116789010, 417942208512⟩, 18,
    [⟨⟨20738950939, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r47521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112116789010 417942208512 :=
  path (face J) hinv route12r47521 (by decide +kernel)

/-- Row (2,12), `t = 47568 + 177147z`: buyer `112227675922 + 417942208512z`. -/
def route12r47568 : Chain :=
  ⟨⟨112227675922, 417942208512⟩, 18,
    [⟨⟨93417580756, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨9852635476, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨23673025396, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨44336859634, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41518924786, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r47568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112227675922 417942208512 :=
  path (face J) hinv route12r47568 (by decide +kernel)

/-- Row (2,12), `t = 47638 + 177147z`: buyer `112392826642 + 417942208512z`. -/
def route12r47638 : Chain :=
  ⟨⟨112392826642, 417942208512⟩, 18,
    [⟨⟨94831447474, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨83160045451, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨35083144180, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨13156179067, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r47638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112392826642 417942208512 :=
  path (face J) hinv route12r47638 (by decide +kernel)

/-- Row (2,12), `t = 47722 + 177147z`: buyer `112591007506 + 417942208512z`. -/
def route12r47722 : Chain :=
  ⟨⟨112591007506, 417942208512⟩, 18,
    [⟨⟨94998662578, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨33360298516, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨1235566612, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨20826670132, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r47722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112591007506 417942208512 :=
  path (face J) hinv route12r47722 (by decide +kernel)

/-- Row (2,12), `t = 47756 + 177147z`: buyer `112671223570 + 417942208512z`. -/
def route12r47756 : Chain :=
  ⟨⟨112671223570, 417942208512⟩, 18,
    [⟨⟨95066344882, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨41683016404, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨46893393460, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r47756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112671223570 417942208512 :=
  path (face J) hinv route12r47756 (by decide +kernel)

/-- Row (2,12), `t = 47759 + 177147z`: buyer `112678301458 + 417942208512z`. -/
def route12r47759 : Chain :=
  ⟨⟨112678301458, 417942208512⟩, 18,
    [⟨⟨11724084811, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨41685634891, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r47759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112678301458 417942208512 :=
  path (face J) hinv route12r47759 (by decide +kernel)

/-- Row (2,12), `t = 47771 + 177147z`: buyer `112706613010 + 417942208512z`. -/
def route12r47771 : Chain :=
  ⟨⟨112706613010, 417942208512⟩, 18,
    [⟨⟨35181091819, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨15636040786, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨25045914034, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨83392217650, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r47771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112706613010 417942208512 :=
  path (face J) hinv route12r47771 (by decide +kernel)

/-- Row (2,12), `t = 47792 + 177147z`: buyer `112756158226 + 417942208512z`. -/
def route12r47792 : Chain :=
  ⟨⟨112756158226, 417942208512⟩, 18,
    [⟨⟨41714438203, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15642914347, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨52794835858, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r47792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112756158226 417942208512 :=
  path (face J) hinv route12r47792 (by decide +kernel)

/-- Row (2,12), `t = 47935 + 177147z`: buyer `113093537554 + 417942208512z`. -/
def route12r47935 : Chain :=
  ⟨⟨113093537554, 417942208512⟩, 18,
    [⟨⟨95422672306, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨35301869362, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨8825467339, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨20919626290, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r47935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113093537554 417942208512 :=
  path (face J) hinv route12r47935 (by decide +kernel)

/-- Row (2,12), `t = 47995 + 177147z`: buyer `113235095314 + 417942208512z`. -/
def route12r47995 : Chain :=
  ⟨⟨113235095314, 417942208512⟩, 18,
    [⟨⟨94256150059, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1656846388, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨20945811124, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r47995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113235095314 417942208512 :=
  path (face J) hinv route12r47995 (by decide +kernel)

/-- Row (2,12), `t = 48032 + 177147z`: buyer `113322389266 + 417942208512z`. -/
def route12r48032 : Chain :=
  ⟨⟨113322389266, 417942208512⟩, 18,
    [⟨⟨31442937652, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨41923916875, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r48032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113322389266 417942208512 :=
  path (face J) hinv route12r48032 (by decide +kernel)

/-- Row (2,12), `t = 48038 + 177147z`: buyer `113336545042 + 417942208512z`. -/
def route12r48038 : Chain :=
  ⟨⟨113336545042, 417942208512⟩, 18,
    [⟨⟨20964576916, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2948143627, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨53066585332, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r48038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113336545042 417942208512 :=
  path (face J) hinv route12r48038 (by decide +kernel)

/-- Row (2,12), `t = 48044 + 177147z`: buyer `113350700818 + 417942208512z`. -/
def route12r48044 : Chain :=
  ⟨⟨113350700818, 417942208512⟩, 18,
    [⟨⟨9951227506, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨83868781618, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r48044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113350700818 417942208512 :=
  path (face J) hinv route12r48044 (by decide +kernel)

/-- Row (2,12), `t = 48121 + 177147z`: buyer `113532366610 + 417942208512z`. -/
def route12r48121 : Chain :=
  ⟨⟨113532366610, 417942208512⟩, 18,
    [⟨⟨33639219730, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨42001598539, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨42001598548, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r48121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113532366610 417942208512 :=
  path (face J) hinv route12r48121 (by decide +kernel)

/-- Row (2,12), `t = 48184 + 177147z`: buyer `113681002258 + 417942208512z`. -/
def route12r48184 : Chain :=
  ⟨⟨113681002258, 417942208512⟩, 18,
    [⟨⟨3742584436, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨84113173396, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r48184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113681002258 417942208512 :=
  path (face J) hinv route12r48184 (by decide +kernel)

/-- Row (2,12), `t = 48457 + 177147z`: buyer `114325090066 + 417942208512z`. -/
def route12r48457 : Chain :=
  ⟨⟨114325090066, 417942208512⟩, 18,
    [⟨⟨96461794738, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨15055155892, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨84589737364, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r48457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114325090066 417942208512 :=
  path (face J) hinv route12r48457 (by decide +kernel)

/-- Row (2,12), `t = 48771 + 177147z`: buyer `115065909010 + 417942208512z`. -/
def route12r48771 : Chain :=
  ⟨⟨115065909010, 417942208512⟩, 18,
    [⟨⟨21284468299, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1262726002, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨31926701908, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨80814465586, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r48771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115065909010 417942208512 :=
  path (face J) hinv route12r48771 (by decide +kernel)

/-- Row (2,12), `t = 48910 + 177147z`: buyer `115393851154 + 417942208512z`. -/
def route12r48910 : Chain :=
  ⟨⟨115393851154, 417942208512⟩, 18,
    [⟨⟨11396923570, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨48026542123, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨42690259378, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨42690259666, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r48910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115393851154 417942208512 :=
  path (face J) hinv route12r48910 (by decide +kernel)

/-- Row (2,12), `t = 48935 + 177147z`: buyer `115452833554 + 417942208512z`. -/
def route12r48935 : Chain :=
  ⟨⟨115452833554, 417942208512⟩, 18,
    [⟨⟨97413328306, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨21356040178, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81086215060, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r48935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115452833554 417942208512 :=
  path (face J) hinv route12r48935 (by decide +kernel)

/-- Row (2,12), `t = 48976 + 177147z`: buyer `115549564690 + 417942208512z`. -/
def route12r48976 : Chain :=
  ⟨⟨115549564690, 417942208512⟩, 18,
    [⟨⟨42747866290, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨85495732651, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨57774782386, 208971104256⟩, true, 17, 17⟩,
     ⟨⟨42747866299, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r48976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115549564690 417942208512 :=
  path (face J) hinv route12r48976 (by decide +kernel)

/-- Row (2,12), `t = 48979 + 177147z`: buyer `115556642578 + 417942208512z`. -/
def route12r48979 : Chain :=
  ⟨⟨115556642578, 417942208512⟩, 18,
    [⟨⟨96188590747, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨91304013844, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨72141443083, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5343810580, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10687621195, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r48979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115556642578 417942208512 :=
  path (face J) hinv route12r48979 (by decide +kernel)

/-- Row (2,12), `t = 49031 + 177147z`: buyer `115679325970 + 417942208512z`. -/
def route12r49031 : Chain :=
  ⟨⟨115679325970, 417942208512⟩, 18,
    [⟨⟨85591743643, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨32096903851, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33472027, 120932352⟩, false, 11, 11⟩,
     ⟨⟨30466982971, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r49031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115679325970 417942208512 :=
  path (face J) hinv route12r49031 (by decide +kernel)

/-- Row (2,12), `t = 49249 + 177147z`: buyer `116193652498 + 417942208512z`. -/
def route12r49249 : Chain :=
  ⟨⟨116193652498, 417942208512⟩, 18,
    [⟨⟨98038394290, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨36269562610, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨32239611019, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24179708404, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨42986148283, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r49249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116193652498 417942208512 :=
  path (face J) hinv route12r49249 (by decide +kernel)

/-- Row (2,12), `t = 49255 + 177147z`: buyer `116207808274 + 417942208512z`. -/
def route12r49255 : Chain :=
  ⟨⟨116207808274, 417942208512⟩, 18,
    [⟨⟨64487077876, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨15303085867, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10747846315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6045663538, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨24182654203, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r49255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116207808274 417942208512 :=
  path (face J) hinv route12r49255 (by decide +kernel)

/-- Row (2,12), `t = 49401 + 177147z`: buyer `116552265490 + 417942208512z`. -/
def route12r49401 : Chain :=
  ⟨⟨116552265490, 417942208512⟩, 18,
    [⟨⟨98340974002, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨61393785931, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨86237636212, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r49401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116552265490 417942208512 :=
  path (face J) hinv route12r49401 (by decide +kernel)

/-- Row (2,12), `t = 49463 + 177147z`: buyer `116698541842 + 417942208512z`. -/
def route12r49463 : Chain :=
  ⟨⟨116698541842, 417942208512⟩, 18,
    [⟨⟨9106790644, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨405203275, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨4047462514, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨43172933428, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r49463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116698541842 417942208512 :=
  path (face J) hinv route12r49463 (by decide +kernel)

/-- Row (2,12), `t = 49493 + 177147z`: buyer `116769320722 + 417942208512z`. -/
def route12r49493 : Chain :=
  ⟨⟨116769320722, 417942208512⟩, 18,
    [⟨⟨98524114354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨24299504020, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5399889778, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨86398236523, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r49493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116769320722 417942208512 :=
  path (face J) hinv route12r49493 (by decide +kernel)

/-- Row (2,12), `t = 49552 + 177147z`: buyer `116908519186 + 417942208512z`. -/
def route12r49552 : Chain :=
  ⟨⟨116908519186, 417942208512⟩, 18,
    [⟨⟨34639561234, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨43250615092, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41054294548, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨114168475, 408146688⟩, true, 8, 8⟩,
     ⟨⟨109478119474, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r49552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116908519186 417942208512 :=
  path (face J) hinv route12r49552 (by decide +kernel)

/-- Row (2,12), `t = 49601 + 177147z`: buyer `117024124690 + 417942208512z`. -/
def route12r49601 : Chain :=
  ⟨⟨117024124690, 417942208512⟩, 18,
    [⟨⟨43293383659, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨21646691803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨109586377396, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r49601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117024124690 417942208512 :=
  path (face J) hinv route12r49601 (by decide +kernel)

/-- Row (2,12), `t = 49618 + 177147z`: buyer `117064232722 + 417942208512z`. -/
def route12r49618 : Chain :=
  ⟨⟨117064232722, 417942208512⟩, 18,
    [⟨⟨98772946354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨64962332596, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨86616443467, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r49618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117064232722 417942208512 :=
  path (face J) hinv route12r49618 (by decide +kernel)

/-- Row (2,12), `t = 49636 + 177147z`: buyer `117106700050 + 417942208512z`. -/
def route12r49636 : Chain :=
  ⟨⟨117106700050, 417942208512⟩, 18,
    [⟨⟨61685833771, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨21661966315, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r49636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117106700050 417942208512 :=
  path (face J) hinv route12r49636 (by decide +kernel)

/-- Row (2,12), `t = 49692 + 177147z`: buyer `117238820626 + 417942208512z`. -/
def route12r49692 : Chain :=
  ⟨⟨117238820626, 417942208512⟩, 18,
    [⟨⟨54893713906, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨97588824724, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨86745621979, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r49692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117238820626 417942208512 :=
  path (face J) hinv route12r49692 (by decide +kernel)

/-- Row (2,12), `t = 49705 + 177147z`: buyer `117269491474 + 417942208512z`. -/
def route12r49705 : Chain :=
  ⟨⟨117269491474, 417942208512⟩, 18,
    [⟨⟨73210766194, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨73210766356, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨1930361995, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨21692078875, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r49705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117269491474 417942208512 :=
  path (face J) hinv route12r49705 (by decide +kernel)

/-- Row (2,12), `t = 49736 + 177147z`: buyer `117342629650 + 417942208512z`. -/
def route12r49736 : Chain :=
  ⟨⟨117342629650, 417942208512⟩, 18,
    [⟨⟨43411215403, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨43411215412, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r49736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117342629650 417942208512 :=
  path (face J) hinv route12r49736 (by decide +kernel)

/-- Row (2,12), `t = 49891 + 177147z`: buyer `117708320530 + 417942208512z`. -/
def route12r49891 : Chain :=
  ⟨⟨117708320530, 417942208512⟩, 18,
    [⟨⟨110227087540, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨87093007435, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r49891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117708320530 417942208512 :=
  path (face J) hinv route12r49891 (by decide +kernel)

/-- Row (2,12), `t = 50003 + 177147z`: buyer `117972561682 + 417942208512z`. -/
def route12r50003 : Chain :=
  ⟨⟨117972561682, 417942208512⟩, 18,
    [⟨⟨87288520843, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨26216124850, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨1456451371, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨31070962747, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r50003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117972561682 417942208512 :=
  path (face J) hinv route12r50003 (by decide +kernel)

/-- Row (2,12), `t = 50072 + 177147z`: buyer `118135353106 + 417942208512z`. -/
def route12r50072 : Chain :=
  ⟨⟨118135353106, 417942208512⟩, 18,
    [⟨⟨24583773115, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3072971755, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨36875661076, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨87408971092, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r50072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118135353106 417942208512 :=
  path (face J) hinv route12r50072 (by decide +kernel)

/-- Row (2,12), `t = 50363 + 177147z`: buyer `118821908242 + 417942208512z`. -/
def route12r50363 : Chain :=
  ⟨⟨118821908242, 417942208512⟩, 18,
    [⟨⟨93883976884, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨26404868530, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨1738592155, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨87916956859, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r50363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118821908242 417942208512 :=
  path (face J) hinv route12r50363 (by decide +kernel)

/-- Row (2,12), `t = 50395 + 177147z`: buyer `118897405714 + 417942208512z`. -/
def route12r50395 : Chain :=
  ⟨⟨118897405714, 417942208512⟩, 18,
    [⟨⟨31314543067, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨98969419540, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5498301115, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27835149394, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r50395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118897405714 417942208512 :=
  path (face J) hinv route12r50395 (by decide +kernel)

/-- Row (2,12), `t = 50562 + 177147z`: buyer `119291408146 + 417942208512z`. -/
def route12r50562 : Chain :=
  ⟨⟨119291408146, 417942208512⟩, 18,
    [⟨⟨13963694779, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨94254940171, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨88264342315, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨55854779122, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r50562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119291408146 417942208512 :=
  path (face J) hinv route12r50562 (by decide +kernel)

/-- Row (2,12), `t = 50572 + 177147z`: buyer `119315001106 + 417942208512z`. -/
def route12r50572 : Chain :=
  ⟨⟨119315001106, 417942208512⟩, 18,
    [⟨⟨88281798859, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨37243883899, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r50572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119315001106 417942208512 :=
  path (face J) hinv route12r50572 (by decide +kernel)

/-- Row (2,12), `t = 50636 + 177147z`: buyer `119465996050 + 417942208512z`. -/
def route12r50636 : Chain :=
  ⟨⟨119465996050, 417942208512⟩, 18,
    [⟨⟨22098380203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18645508306, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨4143446290, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨88393520827, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r50636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119465996050 417942208512 :=
  path (face J) hinv route12r50636 (by decide +kernel)

/-- Row (2,12), `t = 50693 + 177147z`: buyer `119600475922 + 417942208512z`. -/
def route12r50693 : Chain :=
  ⟨⟨119600475922, 417942208512⟩, 18,
    [⟨⟨111998982475, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨44246511595, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r50693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119600475922 417942208512 :=
  path (face J) hinv route12r50693 (by decide +kernel)

/-- Row (2,12), `t = 50761 + 177147z`: buyer `119760908050 + 417942208512z`. -/
def route12r50761 : Chain :=
  ⟨⟨119760908050, 417942208512⟩, 18,
    [⟨⟨88611727771, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r50761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119760908050 417942208512 :=
  path (face J) hinv route12r50761 (by decide +kernel)

/-- Row (2,12), `t = 50860 + 177147z`: buyer `119994478354 + 417942208512z`. -/
def route12r50860 : Chain :=
  ⟨⟨119994478354, 417942208512⟩, 18,
    [⟨⟨101245341106, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨22196136916, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨329202955, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨28091985787, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r50860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119994478354 417942208512 :=
  path (face J) hinv route12r50860 (by decide +kernel)

/-- Row (2,12), `t = 50864 + 177147z`: buyer `120003915538 + 417942208512z`. -/
def route12r50864 : Chain :=
  ⟨⟨120003915538, 417942208512⟩, 18,
    [⟨⟨56188390258, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2341182898, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨44395765147, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r50864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120003915538 417942208512 :=
  path (face J) hinv route12r50864 (by decide +kernel)

/-- Row (2,12), `t = 50980 + 177147z`: buyer `120277593874 + 417942208512z`. -/
def route12r50980 : Chain :=
  ⟨⟨120277593874, 417942208512⟩, 18,
    [⟨⟨88994026324, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8343190162, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨25029569908, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r50980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120277593874 417942208512 :=
  path (face J) hinv route12r50980 (by decide +kernel)

/-- Row (2,12), `t = 50989 + 177147z`: buyer `120298827538 + 417942208512z`. -/
def route12r50989 : Chain :=
  ⟨⟨120298827538, 417942208512⟩, 18,
    [⟨⟨47525462731, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨44504868340, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨44504868619, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨37550982898, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r50989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120298827538 417942208512 :=
  path (face J) hinv route12r50989 (by decide +kernel)

/-- Row (2,12), `t = 51001 + 177147z`: buyer `120327139090 + 417942208512z`. -/
def route12r51001 : Chain :=
  ⟨⟨120327139090, 417942208512⟩, 18,
    [⟨⟨22257671275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨44515342324, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28169865172, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨63382196692, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨50079760372, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r51001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120327139090 417942208512 :=
  path (face J) hinv route12r51001 (by decide +kernel)

/-- Row (2,12), `t = 51016 + 177147z`: buyer `120362528530 + 417942208512z`. -/
def route12r51016 : Chain :=
  ⟨⟨120362528530, 417942208512⟩, 18,
    [⟨⟨11887657138, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨9392716747, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨495319051, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨89056869940, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r51016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120362528530 417942208512 :=
  path (face J) hinv route12r51016 (by decide +kernel)

/-- Row (2,12), `t = 51041 + 177147z`: buyer `120421510930 + 417942208512z`. -/
def route12r51041 : Chain :=
  ⟨⟨120421510930, 417942208512⟩, 18,
    [⟨⟨22275127828, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨220249675, 764411904⟩, false, 20, 20⟩,
     ⟨⟨3964494187, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨75178556434, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r51041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120421510930 417942208512 :=
  path (face J) hinv route12r51041 (by decide +kernel)

/-- Row (2,12), `t = 51060 + 177147z`: buyer `120466337554 + 417942208512z`. -/
def route12r51060 : Chain :=
  ⟨⟨120466337554, 417942208512⟩, 18,
    [⟨⟨107081188939, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨2089070578, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨89133681970, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨371809684, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨112809812212, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r51060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120466337554 417942208512 :=
  path (face J) hinv route12r51060 (by decide +kernel)

/-- Row (2,12), `t = 51215 + 177147z`: buyer `120832028434 + 417942208512z`. -/
def route12r51215 : Chain :=
  ⟨⟨120832028434, 417942208512⟩, 18,
    [⟨⟨11175531922, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨559407538, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨50289893659, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r51215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120832028434 417942208512 :=
  path (face J) hinv route12r51215 (by decide +kernel)

/-- Row (2,12), `t = 51328 + 177147z`: buyer `121098628882 + 417942208512z`. -/
def route12r51328 : Chain :=
  ⟨⟨121098628882, 417942208512⟩, 18,
    [⟨⟨16800283963, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨44800757236, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r51328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121098628882 417942208512 :=
  path (face J) hinv route12r51328 (by decide +kernel)

/-- Row (2,12), `t = 51364 + 177147z`: buyer `121183563538 + 417942208512z`. -/
def route12r51364 : Chain :=
  ⟨⟨121183563538, 417942208512⟩, 18,
    [⟨⟨44832179035, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r51364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121183563538 417942208512 :=
  path (face J) hinv route12r51364 (by decide +kernel)

/-- Row (2,12), `t = 51539 + 177147z`: buyer `121596440338 + 417942208512z`. -/
def route12r51539 : Chain :=
  ⟨⟨121596440338, 417942208512⟩, 18,
    [⟨⟨8006349979, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨27021431179, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨75912059026, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨9489007378, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨89969847796, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r51539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121596440338 417942208512 :=
  path (face J) hinv route12r51539 (by decide +kernel)

/-- Row (2,12), `t = 51739 + 177147z`: buyer `122068299538 + 417942208512z`. -/
def route12r51739 : Chain :=
  ⟨⟨122068299538, 417942208512⟩, 18,
    [⟨⟨45159489451, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨28577489419, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨114309957682, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r51739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122068299538 417942208512 :=
  path (face J) hinv route12r51739 (by decide +kernel)

/-- Row (2,12), `t = 51823 + 177147z`: buyer `122266480402 + 417942208512z`. -/
def route12r51823 : Chain :=
  ⟨⟨122266480402, 417942208512⟩, 18,
    [⟨⟨64403742763, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨22616403346, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨90465614002, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨50886907858, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r51823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122266480402 417942208512 :=
  path (face J) hinv route12r51823 (by decide +kernel)

/-- Row (2,12), `t = 51952 + 177147z`: buyer `122570829586 + 417942208512z`. -/
def route12r51952 : Chain :=
  ⟨⟨122570829586, 417942208512⟩, 18,
    [⟨⟨22672700884, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22672701172, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨43042705588, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r51952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122570829586 417942208512 :=
  path (face J) hinv route12r51952 (by decide +kernel)

/-- Row (2,12), `t = 51973 + 177147z`: buyer `122620374802 + 417942208512z`. -/
def route12r51973 : Chain :=
  ⟨⟨122620374802, 417942208512⟩, 18,
    [⟨⟨11340932788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34022798290, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨21530052091, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r51973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122620374802 417942208512 :=
  path (face J) hinv route12r51973 (by decide +kernel)

/-- Row (2,12), `t = 52070 + 177147z`: buyer `122849226514 + 417942208512z`. -/
def route12r52070 : Chain :=
  ⟨⟨122849226514, 417942208512⟩, 18,
    [⟨⟨64710703675, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨1065196747, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨90896790898, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r52070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122849226514 417942208512 :=
  path (face J) hinv route12r52070 (by decide +kernel)

/-- Row (2,12), `t = 52147 + 177147z`: buyer `123030892306 + 417942208512z`. -/
def route12r52147 : Chain :=
  ⟨⟨123030892306, 417942208512⟩, 18,
    [⟨⟨58391614900, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨86408527924, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨3200315851, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨45515603188, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r52147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123030892306 417942208512 :=
  path (face J) hinv route12r52147 (by decide +kernel)

/-- Row (2,12), `t = 52279 + 177147z`: buyer `123342319378 + 417942208512z`. -/
def route12r52279 : Chain :=
  ⟨⟨123342319378, 417942208512⟩, 18,
    [⟨⟨104070081970, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨19250500690, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨91261632907, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r52279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123342319378 417942208512 :=
  path (face J) hinv route12r52279 (by decide +kernel)

/-- Row (2,12), `t = 52376 + 177147z`: buyer `123571171090 + 417942208512z`. -/
def route12r52376 : Chain :=
  ⟨⟨123571171090, 417942208512⟩, 18,
    [⟨⟨12204560107, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨48818240434, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨91430961499, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r52376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123571171090 417942208512 :=
  path (face J) hinv route12r52376 (by decide +kernel)

/-- Row (2,12), `t = 52381 + 177147z`: buyer `123582967570 + 417942208512z`. -/
def route12r52381 : Chain :=
  ⟨⟨123582967570, 417942208512⟩, 18,
    [⟨⟨91439689771, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r52381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123582967570 417942208512 :=
  path (face J) hinv route12r52381 (by decide +kernel)

/-- Row (2,12), `t = 52649 + 177147z`: buyer `124215258898 + 417942208512z`. -/
def route12r52649 : Chain :=
  ⟨⟨124215258898, 417942208512⟩, 18,
    [⟨⟨24536347435, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨91907525467, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r52649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124215258898 417942208512 :=
  path (face J) hinv route12r52649 (by decide +kernel)

/-- Row (2,12), `t = 52664 + 177147z`: buyer `124250648338 + 417942208512z`. -/
def route12r52664 : Chain :=
  ⟨⟨124250648338, 417942208512⟩, 18,
    [⟨⟨91933710283, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨116353602100, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r52664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124250648338 417942208512 :=
  path (face J) hinv route12r52664 (by decide +kernel)

/-- Row (2,12), `t = 52752 + 177147z`: buyer `124458266386 + 417942208512z`. -/
def route12r52752 : Chain :=
  ⟨⟨124458266386, 417942208512⟩, 18,
    [⟨⟨38849341492, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨46043663995, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r52752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124458266386 417942208512 :=
  path (face J) hinv route12r52752 (by decide +kernel)

/-- Row (2,12), `t = 52978 + 177147z`: buyer `124991467282 + 417942208512z`. -/
def route12r52978 : Chain :=
  ⟨⟨124991467282, 417942208512⟩, 18,
    [⟨⟨92481846130, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2438486155, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨122061979, 408146688⟩, true, 8, 8⟩,
     ⟨⟨39015778843, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r52978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124991467282 417942208512 :=
  path (face J) hinv route12r52978 (by decide +kernel)

/-- Row (2,12), `t = 53047 + 177147z`: buyer `125154258706 + 417942208512z`. -/
def route12r53047 : Chain :=
  ⟨⟨125154258706, 417942208512⟩, 18,
    [⟨⟨92602296379, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29299945339, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r53047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125154258706 417942208512 :=
  path (face J) hinv route12r53047 (by decide +kernel)

/-- Row (2,12), `t = 53209 + 177147z`: buyer `125536464658 + 417942208512z`. -/
def route12r53209 : Chain :=
  ⟨⟨125536464658, 417942208512⟩, 18,
    [⟨⟨39185898427, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨12398663179, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨46442546290, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r53209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125536464658 417942208512 :=
  path (face J) hinv route12r53209 (by decide +kernel)

/-- Row (2,12), `t = 53410 + 177147z`: buyer `126010683154 + 417942208512z`. -/
def route12r53410 : Chain :=
  ⟨⟨126010683154, 417942208512⟩, 18,
    [⟨⟨46617984667, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5827248082, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26222616379, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r53410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126010683154 417942208512 :=
  path (face J) hinv route12r53410 (by decide +kernel)

/-- Row (2,12), `t = 53481 + 177147z`: buyer `126178193170 + 417942208512z`. -/
def route12r53481 : Chain :=
  ⟨⟨126178193170, 417942208512⟩, 18,
    [⟨⟨112158393931, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨39386212372, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨23339977723, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r53481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126178193170 417942208512 :=
  path (face J) hinv route12r53481 (by decide +kernel)

/-- Row (2,12), `t = 53548 + 177147z`: buyer `126336266002 + 417942208512z`. -/
def route12r53548 : Chain :=
  ⟨⟨126336266002, 417942208512⟩, 18,
    [⟨⟨22182499378, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨35053826194, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨14788332820, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨46738434907, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r53548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126336266002 417942208512 :=
  path (face J) hinv route12r53548 (by decide +kernel)

/-- Row (2,12), `t = 53677 + 177147z`: buyer `126640615186 + 417942208512z`. -/
def route12r53677 : Chain :=
  ⟨⟨126640615186, 417942208512⟩, 18,
    [⟨⟨11269654354, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨93702059380, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨93702059668, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨35138272267, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r53677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126640615186 417942208512 :=
  path (face J) hinv route12r53677 (by decide +kernel)

/-- Row (2,12), `t = 53731 + 177147z`: buyer `126768017170 + 417942208512z`. -/
def route12r53731 : Chain :=
  ⟨⟨126768017170, 417942208512⟩, 18,
    [⟨⟨52760432683, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨11724540562, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8346865330, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨23449081195, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r53731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126768017170 417942208512 :=
  path (face J) hinv route12r53731 (by decide +kernel)

/-- Row (2,12), `t = 53958 + 177147z`: buyer `127303577362 + 417942208512z`. -/
def route12r53958 : Chain :=
  ⟨⟨127303577362, 417942208512⟩, 18,
    [⟨⟨113158735435, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨124319899, 408146688⟩, false, 8, 8⟩,
     ⟨⟨19868749012, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨94192588594, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r53958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127303577362 417942208512 :=
  path (face J) hinv route12r53958 (by decide +kernel)

/-- Row (2,12), `t = 54241 + 177147z`: buyer `127971258130 + 417942208512z`. -/
def route12r54241 : Chain :=
  ⟨⟨127971258130, 417942208512⟩, 18,
    [⟨⟨67408728562, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨11835825940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17753739211, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨94686609115, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r54241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127971258130 417942208512 :=
  path (face J) hinv route12r54241 (by decide +kernel)

/-- Row (2,12), `t = 54277 + 177147z`: buyer `128056192786 + 417942208512z`. -/
def route12r54277 : Chain :=
  ⟨⟨128056192786, 417942208512⟩, 18,
    [⟨⟨22484489266, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨395235163, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨23687363179, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128056192786 417942208512 :=
  path (face J) hinv route12r54277 (by decide +kernel)

/-- Row (2,12), `t = 54514 + 177147z`: buyer `128615345938 + 417942208512z`. -/
def route12r54514 : Chain :=
  ⟨⟨128615345938, 417942208512⟩, 18,
    [⟨⟨40146963643, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨120440891179, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨53529284971, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨95163173083, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r54514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128615345938 417942208512 :=
  path (face J) hinv route12r54514 (by decide +kernel)

/-- Row (2,12), `t = 54902 + 177147z`: buyer `129530752786 + 417942208512z`. -/
def route12r54902 : Chain :=
  ⟨⟨129530752786, 417942208512⟩, 18,
    [⟨⟨90973587691, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨64765376434, 208971104256⟩, false, 17, 17⟩,
     ⟨⟨3198290194, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨47920243771, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨95840487442, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r54902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129530752786 417942208512 :=
  path (face J) hinv route12r54902 (by decide +kernel)

/-- Row (2,12), `t = 54941 + 177147z`: buyer `129622765330 + 417942208512z`. -/
def route12r54941 : Chain :=
  ⟨⟨129622765330, 417942208512⟩, 18,
    [⟨⟨8534832283, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨80922854251, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨107897139028, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨23977142002, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129622765330 417942208512 :=
  path (face J) hinv route12r54941 (by decide +kernel)

/-- Row (2,12), `t = 55042 + 177147z`: buyer `129861054226 + 417942208512z`. -/
def route12r55042 : Chain :=
  ⟨⟨129861054226, 417942208512⟩, 18,
    [⟨⟨27023872276, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨96084879220, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r55042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129861054226 417942208512 :=
  path (face J) hinv route12r55042 (by decide +kernel)

/-- Row (2,12), `t = 55063 + 177147z`: buyer `129910599442 + 417942208512z`. -/
def route12r55063 : Chain :=
  ⟨⟨129910599442, 417942208512⟩, 18,
    [⟨⟨18022788370, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1267227307, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨24030384562, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨54068365234, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨81102547675, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r55063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129910599442 417942208512 :=
  path (face J) hinv route12r55063 (by decide +kernel)

/-- Row (2,12), `t = 55249 + 177147z`: buyer `130349428498 + 417942208512z`. -/
def route12r55249 : Chain :=
  ⟨⟨130349428498, 417942208512⟩, 18,
    [⟨⟨38622052882, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨6781375540, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨12055778740, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r55249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130349428498 417942208512 :=
  path (face J) hinv route12r55249 (by decide +kernel)

/-- Row (2,12), `t = 55650 + 177147z`: buyer `131295506194 + 417942208512z`. -/
def route12r55650 : Chain :=
  ⟨⟨131295506194, 417942208512⟩, 18,
    [⟨⟨27322379380, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨48573118900, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r55650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131295506194 417942208512 :=
  path (face J) hinv route12r55650 (by decide +kernel)

/-- Row (2,12), `t = 55686 + 177147z`: buyer `131380440850 + 417942208512z`. -/
def route12r55686 : Chain :=
  ⟨⟨131380440850, 417942208512⟩, 18,
    [⟨⟨116782614091, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨48604540699, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r55686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131380440850 417942208512 :=
  path (face J) hinv route12r55686 (by decide +kernel)

/-- Row (2,12), `t = 55805 + 177147z`: buyer `131661197074 + 417942208512z`. -/
def route12r55805 : Chain :=
  ⟨⟨131661197074, 417942208512⟩, 18,
    [⟨⟨73062610795, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨29258043787, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨48708407188, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨97416814411, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r55805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131661197074 417942208512 :=
  path (face J) hinv route12r55805 (by decide +kernel)

/-- Row (2,12), `t = 55900 + 177147z`: buyer `131885330194 + 417942208512z`. -/
def route12r55900 : Chain :=
  ⟨⟨131885330194, 417942208512⟩, 18,
    [⟨⟨123503043547, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨762364459, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨48791325844, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r55900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131885330194 417942208512 :=
  path (face J) hinv route12r55900 (by decide +kernel)

/-- Row (2,12), `t = 56061 + 177147z`: buyer `132265176850 + 417942208512z`. -/
def route12r56061 : Chain :=
  ⟨⟨132265176850, 417942208512⟩, 18,
    [⟨⟨48931851115, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨764560171, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9174722068, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨92894061106, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r56061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132265176850 417942208512 :=
  path (face J) hinv route12r56061 (by decide +kernel)

/-- Row (2,12), `t = 56246 + 177147z`: buyer `132701646610 + 417942208512z`. -/
def route12r56246 : Chain :=
  ⟨⟨132701646610, 417942208512⟩, 18,
    [⟨⟨98186648491, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨29489254795, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨6220389682, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨41422492306, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨82844984683, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r56246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132701646610 417942208512 :=
  path (face J) hinv route12r56246 (by decide +kernel)

/-- Row (2,12), `t = 56347 + 177147z`: buyer `132939935506 + 417942208512z`. -/
def route12r56347 : Chain :=
  ⟨⟨132939935506, 417942208512⟩, 18,
    [⟨⟨12295369963, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23341991419, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r56347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132939935506 417942208512 :=
  path (face J) hinv route12r56347 (by decide +kernel)

/-- Row (2,12), `t = 56371 + 177147z`: buyer `132996558610 + 417942208512z`. -/
def route12r56371 : Chain :=
  ⟨⟨132996558610, 417942208512⟩, 18,
    [⟨⟨98404855444, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13838182795, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨55352731195, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r56371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132996558610 417942208512 :=
  path (face J) hinv route12r56371 (by decide +kernel)

/-- Row (2,12), `t = 56384 + 177147z`: buyer `133027229458 + 417942208512z`. -/
def route12r56384 : Chain :=
  ⟨⟨133027229458, 417942208512⟩, 18,
    [⟨⟨112241724850, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨124572366667, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨98427548980, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r56384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133027229458 417942208512 :=
  path (face J) hinv route12r56384 (by decide +kernel)

/-- Row (2,12), `t = 56402 + 177147z`: buyer `133069696786 + 417942208512z`. -/
def route12r56402 : Chain :=
  ⟨⟨133069696786, 417942208512⟩, 18,
    [⟨⟨55383171058, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1642835755, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨29571043762, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨98458970779, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r56402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133069696786 417942208512 :=
  path (face J) hinv route12r56402 (by decide +kernel)

/-- Row (2,12), `t = 56476 + 177147z`: buyer `133244284690 + 417942208512z`. -/
def route12r56476 : Chain :=
  ⟨⟨133244284690, 417942208512⟩, 18,
    [⟨⟨112424865202, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨17546572468, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨98588149291, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r56476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133244284690 417942208512 :=
  path (face J) hinv route12r56476 (by decide +kernel)

/-- Row (2,12), `t = 56657 + 177147z`: buyer `133671317266 + 417942208512z`. -/
def route12r56657 : Chain :=
  ⟨⟨133671317266, 417942208512⟩, 18,
    [⟨⟨23470409611, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨27816781771, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨98904112948, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r56657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133671317266 417942208512 :=
  path (face J) hinv route12r56657 (by decide +kernel)

/-- Row (2,12), `t = 56719 + 177147z`: buyer `133817593618 + 417942208512z`. -/
def route12r56719 : Chain :=
  ⟨⟨133817593618, 417942208512⟩, 18,
    [⟨⟨112908594610, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨17622069940, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨49506171796, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r56719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133817593618 417942208512 :=
  path (face J) hinv route12r56719 (by decide +kernel)

/-- Row (2,12), `t = 56782 + 177147z`: buyer `133966229266 + 417942208512z`. -/
def route12r56782 : Chain :=
  ⟨⟨133966229266, 417942208512⟩, 18,
    [⟨⟨113034005938, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨99122319883, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨111512609650, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨99122319892, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r56782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133966229266 417942208512 :=
  path (face J) hinv route12r56782 (by decide +kernel)

/-- Row (2,12), `t = 56804 + 177147z`: buyer `134018133778 + 417942208512z`. -/
def route12r56804 : Chain :=
  ⟨⟨134018133778, 417942208512⟩, 18,
    [⟨⟨27888953707, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨29781807499, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨17648478514, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12395090539, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r56804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134018133778 417942208512 :=
  path (face J) hinv route12r56804 (by decide +kernel)

/-- Row (2,12), `t = 57050 + 177147z`: buyer `134598520594 + 417942208512z`. -/
def route12r57050 : Chain :=
  ⟨⟨134598520594, 417942208512⟩, 18,
    [⟨⟨99590155570, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨35449816123, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r57050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134598520594 417942208512 :=
  path (face J) hinv route12r57050 (by decide +kernel)

/-- Row (2,12), `t = 57055 + 177147z`: buyer `134610317074 + 417942208512z`. -/
def route12r57055 : Chain :=
  ⟨⟨134610317074, 417942208512⟩, 18,
    [⟨⟨99598883851, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨47270564020, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r57055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134610317074 417942208512 :=
  path (face J) hinv route12r57055 (by decide +kernel)

/-- Row (2,12), `t = 57123 + 177147z`: buyer `134770749202 + 417942208512z`. -/
def route12r57123 : Chain :=
  ⟨⟨134770749202, 417942208512⟩, 18,
    [⟨⟨15775634107, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨112182286996, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨12464698555, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨63102536434, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r57123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134770749202 417942208512 :=
  path (face J) hinv route12r57123 (by decide +kernel)

/-- Row (2,12), `t = 57272 + 177147z`: buyer `135122284306 + 417942208512z`. -/
def route12r57272 : Chain :=
  ⟨⟨135122284306, 417942208512⟩, 18,
    [⟨⟨9372908539, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨112474902475, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1562151412, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7029681355, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨99977691115, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r57272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135122284306 417942208512 :=
  path (face J) hinv route12r57272 (by decide +kernel)

/-- Row (2,12), `t = 57313 + 177147z`: buyer `135219015442 + 417942208512z`. -/
def route12r57313 : Chain :=
  ⟨⟨135219015442, 417942208512⟩, 18,
    [⟨⟨114091044274, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨37518473620, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨185485618, 573308928⟩, false, 18, 18⟩,
     ⟨⟨100049262994, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r57313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135219015442 417942208512 :=
  path (face J) hinv route12r57313 (by decide +kernel)

/-- Row (2,12), `t = 57420 + 177147z`: buyer `135471460114 + 417942208512z`. -/
def route12r57420 : Chain :=
  ⟨⟨135471460114, 417942208512⟩, 18,
    [⟨⟨114304044466, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨71359452235, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨75177036082, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨100236048139, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨84574165618, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r57420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135471460114 417942208512 :=
  path (face J) hinv route12r57420 (by decide +kernel)

/-- Row (2,12), `t = 57494 + 177147z`: buyer `135646048018 + 417942208512z`. -/
def route12r57494 : Chain :=
  ⟨⟨135646048018, 417942208512⟩, 18,
    [⟨⟨100365226651, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r57494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135646048018 417942208512 :=
  path (face J) hinv route12r57494 (by decide +kernel)

/-- Row (2,12), `t = 57508 + 177147z`: buyer `135679078162 + 417942208512z`. -/
def route12r57508 : Chain :=
  ⟨⟨135679078162, 417942208512⟩, 18,
    [⟨⟨5293986283, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨21175945138, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨11911469140, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨50194832914, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r57508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135679078162 417942208512 :=
  path (face J) hinv route12r57508 (by decide +kernel)

/-- Row (2,12), `t = 57586 + 177147z`: buyer `135863103250 + 417942208512z`. -/
def route12r57586 : Chain :=
  ⟨⟨135863103250, 417942208512⟩, 18,
    [⟨⟨114634493362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨37697185108, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨75394371124, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨7951750075, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨100525826962, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r57586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135863103250 417942208512 :=
  path (face J) hinv route12r57586 (by decide +kernel)

/-- Row (2,12), `t = 57625 + 177147z`: buyer `135955115794 + 417942208512z`. -/
def route12r57625 : Chain :=
  ⟨⟨135955115794, 417942208512⟩, 18,
    [⟨⟨47742811579, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨50296953556, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨53710663060, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨25148476882, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135955115794 417942208512 :=
  path (face J) hinv route12r57625 (by decide +kernel)

/-- Row (2,12), `t = 57781 + 177147z`: buyer `136323165970 + 417942208512z`. -/
def route12r57781 : Chain :=
  ⟨⟨136323165970, 417942208512⟩, 18,
    [⟨⟨42552940690, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨127658822068, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨26928032779, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨23936029147, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨50433114898, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r57781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136323165970 417942208512 :=
  path (face J) hinv route12r57781 (by decide +kernel)

/-- Row (2,12), `t = 57805 + 177147z`: buyer `136379789074 + 417942208512z`. -/
def route12r57805 : Chain :=
  ⟨⟨136379789074, 417942208512⟩, 18,
    [⟨⟨100908125524, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨25227031348, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26939217556, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨23945971195, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r57805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136379789074 417942208512 :=
  path (face J) hinv route12r57805 (by decide +kernel)

/-- Row (2,12), `t = 57806 + 177147z`: buyer `136382148370 + 417942208512z`. -/
def route12r57806 : Chain :=
  ⟨⟨136382148370, 417942208512⟩, 18,
    [⟨⟨115072437682, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨25227467794, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39462427, 120932352⟩, false, 11, 11⟩,
     ⟨⟨113523605083, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r57806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136382148370 417942208512 :=
  path (face J) hinv route12r57806 (by decide +kernel)

/-- Row (2,12), `t = 57943 + 177147z`: buyer `136705371922 + 417942208512z`. -/
def route12r57943 : Chain :=
  ⟨⟨136705371922, 417942208512⟩, 18,
    [⟨⟨14224081780, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨75861769492, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨101149025995, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r57943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136705371922 417942208512 :=
  path (face J) hinv route12r57943 (by decide +kernel)

/-- Row (2,12), `t = 58017 + 177147z`: buyer `136879959826 + 417942208512z`. -/
def route12r58017 : Chain :=
  ⟨⟨136879959826, 417942208512⟩, 18,
    [⟨⟨121671075403, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨101278204507, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r58017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136879959826 417942208512 :=
  path (face J) hinv route12r58017 (by decide +kernel)

/-- Row (2,12), `t = 58091 + 177147z`: buyer `137054547730 + 417942208512z`. -/
def route12r58091 : Chain :=
  ⟨⟨137054547730, 417942208512⟩, 18,
    [⟨⟨101407383019, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r58091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137054547730 417942208512 :=
  path (face J) hinv route12r58091 (by decide +kernel)

/-- Row (2,12), `t = 58171 + 177147z`: buyer `137243291410 + 417942208512z`. -/
def route12r58171 : Chain :=
  ⟨⟨137243291410, 417942208512⟩, 18,
    [⟨⟨115799027122, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨40664678932, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨28560103732, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨25386758866, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137243291410 417942208512 :=
  path (face J) hinv route12r58171 (by decide +kernel)

/-- Row (2,12), `t = 58303 + 177147z`: buyer `137554718482 + 417942208512z`. -/
def route12r58303 : Chain :=
  ⟨⟨137554718482, 417942208512⟩, 18,
    [⟨⟨116061793714, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨32203025083, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨42937366708, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨6447877426, 19591041024⟩, true, 12, 12⟩,
     ⟨⟨8050756267, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨25444365499, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137554718482 417942208512 :=
  path (face J) hinv route12r58303 (by decide +kernel)

/-- Row (2,12), `t = 58334 + 177147z`: buyer `137627856658 + 417942208512z`. -/
def route12r58334 : Chain :=
  ⟨⟨137627856658, 417942208512⟩, 18,
    [⟨⟨48330221266, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨795559195, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨32220147826, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨50915788660, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r58334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137627856658 417942208512 :=
  path (face J) hinv route12r58334 (by decide +kernel)

/-- Row (2,12), `t = 58393 + 177147z`: buyer `137767055122 + 417942208512z`. -/
def route12r58393 : Chain :=
  ⟨⟨137767055122, 417942208512⟩, 18,
    [⟨⟨24189551515, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨50967285499, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r58393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137767055122 417942208512 :=
  path (face J) hinv route12r58393 (by decide +kernel)

/-- Row (2,12), `t = 58397 + 177147z`: buyer `137776492306 + 417942208512z`. -/
def route12r58397 : Chain :=
  ⟨⟨137776492306, 417942208512⟩, 18,
    [⟨⟨24191208523, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨12095604244, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨43006592971, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨101941553620, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r58397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137776492306 417942208512 :=
  path (face J) hinv route12r58397 (by decide +kernel)

/-- Row (2,12), `t = 58489 + 177147z`: buyer `137993547538 + 417942208512z`. -/
def route12r58489 : Chain :=
  ⟨⟨137993547538, 417942208512⟩, 18,
    [⟨⟨40886977042, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨76576615435, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨25525538452, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨102102153931, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r58489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137993547538 417942208512 :=
  path (face J) hinv route12r58489 (by decide +kernel)

/-- Row (2,12), `t = 58508 + 177147z`: buyer `138038374162 + 417942208512z`. -/
def route12r58508 : Chain :=
  ⟨⟨138038374162, 417942208512⟩, 18,
    [⟨⟨116469878194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨51067660690, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1196898292, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨36355785787, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r58508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138038374162 417942208512 :=
  path (face J) hinv route12r58508 (by decide +kernel)

/-- Row (2,12), `t = 58530 + 177147z`: buyer `138090278674 + 417942208512z`. -/
def route12r58530 : Chain :=
  ⟨⟨138090278674, 417942208512⟩, 18,
    [⟨⟨122746914379, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨24246304075, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨102173725810, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r58530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138090278674 417942208512 :=
  path (face J) hinv route12r58530 (by decide +kernel)

/-- Row (2,12), `t = 58591 + 177147z`: buyer `138234195730 + 417942208512z`. -/
def route12r58591 : Chain :=
  ⟨⟨138234195730, 417942208512⟩, 18,
    [⟨⟨102280210795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r58591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138234195730 417942208512 :=
  path (face J) hinv route12r58591 (by decide +kernel)

/-- Row (2,12), `t = 58642 + 177147z`: buyer `138354519826 + 417942208512z`. -/
def route12r58642 : Chain :=
  ⟨⟨138354519826, 417942208512⟩, 18,
    [⟨⟨25592309803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨129561068404, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r58642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138354519826 417942208512 :=
  path (face J) hinv route12r58642 (by decide +kernel)

/-- Row (2,12), `t = 58666 + 177147z`: buyer `138411142930 + 417942208512z`. -/
def route12r58666 : Chain :=
  ⟨⟨138411142930, 417942208512⟩, 18,
    [⟨⟨116784401842, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨48605284756, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨115212526804, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨51205567483, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r58666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138411142930 417942208512 :=
  path (face J) hinv route12r58666 (by decide +kernel)

/-- Row (2,12), `t = 58670 + 177147z`: buyer `138420580114 + 417942208512z`. -/
def route12r58670 : Chain :=
  ⟨⟨138420580114, 417942208512⟩, 18,
    [⟨⟨72912898162, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨6401132299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨102418117588, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r58670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138420580114 417942208512 :=
  path (face J) hinv route12r58670 (by decide +kernel)

/-- Row (2,12), `t = 58748 + 177147z`: buyer `138604605202 + 417942208512z`. -/
def route12r58748 : Chain :=
  ⟨⟨138604605202, 417942208512⟩, 18,
    [⟨⟨64897629490, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨64897629499, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6409642420, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r58748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138604605202 417942208512 :=
  path (face J) hinv route12r58748 (by decide +kernel)

/-- Row (2,12), `t = 58834 + 177147z`: buyer `138807504658 + 417942208512z`. -/
def route12r58834 : Chain :=
  ⟨⟨138807504658, 417942208512⟩, 18,
    [⟨⟨51352202548, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨86656841803, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r58834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138807504658 417942208512 :=
  path (face J) hinv route12r58834 (by decide +kernel)

/-- Row (2,12), `t = 58880 + 177147z`: buyer `138916032274 + 417942208512z`. -/
def route12r58880 : Chain :=
  ⟨⟨138916032274, 417942208512⟩, 18,
    [⟨⟨2710143595, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨120586834, 362797056⟩, false, 11, 11⟩,
     ⟨⟨51392352628, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r58880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138916032274 417942208512 :=
  path (face J) hinv route12r58880 (by decide +kernel)

/-- Row (2,12), `t = 58942 + 177147z`: buyer `139062308626 + 417942208512z`. -/
def route12r58942 : Chain :=
  ⟨⟨139062308626, 417942208512⟩, 18,
    [⟨⟨115754552875, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨28938637972, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨4578183019, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨97667904052, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨12861616987, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r58942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139062308626 417942208512 :=
  path (face J) hinv route12r58942 (by decide +kernel)

/-- Row (2,12), `t = 59122 + 177147z`: buyer `139486981906 + 417942208512z`. -/
def route12r59122 : Chain :=
  ⟨⟨139486981906, 417942208512⟩, 18,
    [⟨⟨24491541403, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨8163847099, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨48983082859, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨13776492043, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨25801788475, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r59122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139486981906 417942208512 :=
  path (face J) hinv route12r59122 (by decide +kernel)

/-- Row (2,12), `t = 59137 + 177147z`: buyer `139522371346 + 417942208512z`. -/
def route12r59137 : Chain :=
  ⟨⟨139522371346, 417942208512⟩, 18,
    [⟨⟨97991020747, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨103233338731, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r59137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139522371346 417942208512 :=
  path (face J) hinv route12r59137 (by decide +kernel)

/-- Row (2,12), `t = 59153 + 177147z`: buyer `139560120082 + 417942208512z`. -/
def route12r59153 : Chain :=
  ⟨⟨139560120082, 417942208512⟩, 18,
    [⟨⟨51630634612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77445951922, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨19361487979, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r59153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139560120082 417942208512 :=
  path (face J) hinv route12r59153 (by decide +kernel)

/-- Row (2,12), `t = 59396 + 177147z`: buyer `140133429010 + 417942208512z`. -/
def route12r59396 : Chain :=
  ⟨⟨140133429010, 417942208512⟩, 18,
    [⟨⟨65613457387, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨25921365652, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16403364370, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨51842731762, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r59396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140133429010 417942208512 :=
  path (face J) hinv route12r59396 (by decide +kernel)

/-- Row (2,12), `t = 59587 + 177147z`: buyer `140584054546 + 417942208512z`. -/
def route12r59587 : Chain :=
  ⟨⟨140584054546, 417942208512⟩, 18,
    [⟨⟨4114028116, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨52009441867, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r59587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140584054546 417942208512 :=
  path (face J) hinv route12r59587 (by decide +kernel)

/-- Row (2,12), `t = 59614 + 177147z`: buyer `140647755538 + 417942208512z`. -/
def route12r59614 : Chain :=
  ⟨⟨140647755538, 417942208512⟩, 18,
    [⟨⟨13008252052, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨104066016436, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r59614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140647755538 417942208512 :=
  path (face J) hinv route12r59614 (by decide +kernel)

/-- Row (2,12), `t = 59762 + 177147z`: buyer `140996931346 + 417942208512z`. -/
def route12r59762 : Chain :=
  ⟨⟨140996931346, 417942208512⟩, 18,
    [⟨⟨118966160818, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨33008883787, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨49513325707, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3481405714, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨104324373460, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r59762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140996931346 417942208512 :=
  path (face J) hinv route12r59762 (by decide +kernel)

/-- Row (2,12), `t = 59860 + 177147z`: buyer `141228142354 + 417942208512z`. -/
def route12r59860 : Chain :=
  ⟨⟨141228142354, 417942208512⟩, 18,
    [⟨⟨39185792884, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨52247723851, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r59860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141228142354 417942208512 :=
  path (face J) hinv route12r59860 (by decide +kernel)

/-- Row (2,12), `t = 59882 + 177147z`: buyer `141280046866 + 417942208512z`. -/
def route12r59882 : Chain :=
  ⟨⟨141280046866, 417942208512⟩, 18,
    [⟨⟨119205039538, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨132300656587, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨654074290, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨104533852123, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r59882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141280046866 417942208512 :=
  path (face J) hinv route12r59882 (by decide +kernel)

/-- Row (2,12), `t = 59887 + 177147z`: buyer `141291843346 + 417942208512z`. -/
def route12r59887 : Chain :=
  ⟨⟨141291843346, 417942208512⟩, 18,
    [⟨⟨24808444372, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨78406935499, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨104542580404, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r59887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141291843346 417942208512 :=
  path (face J) hinv route12r59887 (by decide +kernel)

/-- Row (2,12), `t = 60028 + 177147z`: buyer `141624504082 + 417942208512z`. -/
def route12r60028 : Chain :=
  ⟨⟨141624504082, 417942208512⟩, 18,
    [⟨⟨41962816018, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨52394358907, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨125888448043, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨24866853931, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨437112667, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨24866853940, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r60028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141624504082 417942208512 :=
  path (face J) hinv route12r60028 (by decide +kernel)

/-- Row (2,12), `t = 60133 + 177147z`: buyer `141872230162 + 417942208512z`. -/
def route12r60133 : Chain :=
  ⟨⟨141872230162, 417942208512⟩, 18,
    [⟨⟨67333890484, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨59046756562, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨39364504372, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨52486005835, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r60133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141872230162 417942208512 :=
  path (face J) hinv route12r60133 (by decide +kernel)

/-- Row (2,12), `t = 60145 + 177147z`: buyer `141900541714 + 417942208512z`. -/
def route12r60145 : Chain :=
  ⟨⟨141900541714, 417942208512⟩, 18,
    [⟨⟨84089209906, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨54745579, 161243136⟩, true, 13, 13⟩,
     ⟨⟨21022302484, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨104992959538, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r60145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141900541714 417942208512 :=
  path (face J) hinv route12r60145 (by decide +kernel)

/-- Row (2,12), `t = 60222 + 177147z`: buyer `142082207506 + 417942208512z`. -/
def route12r60222 : Chain :=
  ⟨⟨142082207506, 417942208512⟩, 18,
    [⟨⟨126295295563, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨12473609428, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨39422765746, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7893455995, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨52563687508, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r60222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142082207506 417942208512 :=
  path (face J) hinv route12r60222 (by decide +kernel)

/-- Row (2,12), `t = 60285 + 177147z`: buyer `142230843154 + 417942208512z`. -/
def route12r60285 : Chain :=
  ⟨⟨142230843154, 417942208512⟩, 18,
    [⟨⟨126427416139, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨97552018, 286654464⟩, true, 17, 17⟩,
     ⟨⟨105237351316, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r60285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142230843154 417942208512 :=
  path (face J) hinv route12r60285 (by decide +kernel)

/-- Row (2,12), `t = 60449 + 177147z`: buyer `142617767698 + 417942208512z`. -/
def route12r60449 : Chain :=
  ⟨⟨142617767698, 417942208512⟩, 18,
    [⟨⟨52761819403, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26380909684, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9892841131, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9892841140, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r60449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142617767698 417942208512 :=
  path (face J) hinv route12r60449 (by decide +kernel)

/-- Row (2,12), `t = 60508 + 177147z`: buyer `142756966162 + 417942208512z`. -/
def route12r60508 : Chain :=
  ⟨⟨142756966162, 417942208512⟩, 18,
    [⟨⟨52813316242, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨6266423755, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨59414980555, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨52813316251, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r60508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142756966162 417942208512 :=
  path (face J) hinv route12r60508 (by decide +kernel)

/-- Row (2,12), `t = 60610 + 177147z`: buyer `142997614354 + 417942208512z`. -/
def route12r60610 : Chain :=
  ⟨⟨142997614354, 417942208512⟩, 18,
    [⟨⟨52902344683, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨89272706482, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨133909059988, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r60610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142997614354 417942208512 :=
  path (face J) hinv route12r60610 (by decide +kernel)

/-- Row (2,12), `t = 60775 + 177147z`: buyer `143386898194 + 417942208512z`. -/
def route12r60775 : Chain :=
  ⟨⟨143386898194, 417942208512⟩, 18,
    [⟨⟨28323337915, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨106092722539, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r60775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143386898194 417942208512 :=
  path (face J) hinv route12r60775 (by decide +kernel)

/-- Row (2,12), `t = 60956 + 177147z`: buyer `143813930770 + 417942208512z`. -/
def route12r60956 : Chain :=
  ⟨⟨143813930770, 417942208512⟩, 18,
    [⟨⟨12625640011, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨443870155, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨50502560050, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨106408686196, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r60956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143813930770 417942208512 :=
  path (face J) hinv route12r60956 (by decide +kernel)

/-- Row (2,12), `t = 61018 + 177147z`: buyer `143960207122 + 417942208512z`. -/
def route12r61018 : Chain :=
  ⟨⟨143960207122, 417942208512⟩, 18,
    [⟨⟨28436584123, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨33702618034, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨53258458420, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r61018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143960207122 417942208512 :=
  path (face J) hinv route12r61018 (by decide +kernel)

/-- Row (2,12), `t = 61054 + 177147z`: buyer `144045141778 + 417942208512z`. -/
def route12r61054 : Chain :=
  ⟨⟨144045141778, 417942208512⟩, 18,
    [⟨⟨42680042002, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨6661235026, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨53289880219, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r61054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144045141778 417942208512 :=
  path (face J) hinv route12r61054 (by decide +kernel)

/-- Row (2,12), `t = 61354 + 177147z`: buyer `144752930578 + 417942208512z`. -/
def route12r61354 : Chain :=
  ⟨⟨144752930578, 417942208512⟩, 18,
    [⟨⟨38124228628, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨26775864523, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨107103457108, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144752930578 417942208512 :=
  path (face J) hinv route12r61354 (by decide +kernel)

/-- Row (2,12), `t = 61372 + 177147z`: buyer `144795397906 + 417942208512z`. -/
def route12r61372 : Chain :=
  ⟨⟨144795397906, 417942208512⟩, 18,
    [⟨⟨107134878907, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r61372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144795397906 417942208512 :=
  path (face J) hinv route12r61372 (by decide +kernel)

/-- Row (2,12), `t = 61490 + 177147z`: buyer `145073794834 + 417942208512z`. -/
def route12r61490 : Chain :=
  ⟨⟨145073794834, 417942208512⟩, 18,
    [⟨⟨26835216562, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨120758474548, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r61490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145073794834 417942208512 :=
  path (face J) hinv route12r61490 (by decide +kernel)

/-- Row (2,12), `t = 61564 + 177147z`: buyer `145248382738 + 417942208512z`. -/
def route12r61564 : Chain :=
  ⟨⟨145248382738, 417942208512⟩, 18,
    [⟨⟨53735022379, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨597729970, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨53735022388, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r61564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145248382738 417942208512 :=
  path (face J) hinv route12r61564 (by decide +kernel)

/-- Row (2,12), `t = 61627 + 177147z`: buyer `145397018386 + 417942208512z`. -/
def route12r61627 : Chain :=
  ⟨⟨145397018386, 417942208512⟩, 18,
    [⟨⟨14360199346, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3590049835, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨53790010516, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨107580021076, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145397018386 417942208512 :=
  path (face J) hinv route12r61627 (by decide +kernel)

/-- Row (2,12), `t = 61696 + 177147z`: buyer `145559809810 + 417942208512z`. -/
def route12r61696 : Chain :=
  ⟨⟨145559809810, 417942208512⟩, 18,
    [⟨⟨122816089522, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨17038551124, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨107700471307, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145559809810 417942208512 :=
  path (face J) hinv route12r61696 (by decide +kernel)

/-- Row (2,12), `t = 61760 + 177147z`: buyer `145710804754 + 417942208512z`. -/
def route12r61760 : Chain :=
  ⟨⟨145710804754, 417942208512⟩, 18,
    [⟨⟨25584338827, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨107812193266, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145710804754 417942208512 :=
  path (face J) hinv route12r61760 (by decide +kernel)

/-- Row (2,12), `t = 61830 + 177147z`: buyer `145875955474 + 417942208512z`. -/
def route12r61830 : Chain :=
  ⟨⟨145875955474, 417942208512⟩, 18,
    [⟨⟨53967194578, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨266805586, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1200625138, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨60713093899, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨51226672978, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r61830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145875955474 417942208512 :=
  path (face J) hinv route12r61830 (by decide +kernel)

/-- Row (2,12), `t = 61918 + 177147z`: buyer `146083573522 + 417942208512z`. -/
def route12r61918 : Chain :=
  ⟨⟨146083573522, 417942208512⟩, 18,
    [⟨⟨108088006843, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146083573522 417942208512 :=
  path (face J) hinv route12r61918 (by decide +kernel)

/-- Row (2,12), `t = 61975 + 177147z`: buyer `146218053394 + 417942208512z`. -/
def route12r61975 : Chain :=
  ⟨⟨146218053394, 417942208512⟩, 18,
    [⟨⟨54093754603, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r61975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146218053394 417942208512 :=
  path (face J) hinv route12r61975 (by decide +kernel)

/-- Row (2,12), `t = 61992 + 177147z`: buyer `146258161426 + 417942208512z`. -/
def route12r61992 : Chain :=
  ⟨⟨146258161426, 417942208512⟩, 18,
    [⟨⟨136962375211, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨1902255211, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨108217185355, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r61992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146258161426 417942208512 :=
  path (face J) hinv route12r61992 (by decide +kernel)

/-- Row (2,12), `t = 62173 + 177147z`: buyer `146685194002 + 417942208512z`. -/
def route12r62173 : Chain :=
  ⟨⟨146685194002, 417942208512⟩, 18,
    [⟨⟨123765632434, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨108533149003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨108533149012, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r62173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146685194002 417942208512 :=
  path (face J) hinv route12r62173 (by decide +kernel)

/-- Row (2,12), `t = 62242 + 177147z`: buyer `146847985426 + 417942208512z`. -/
def route12r62242 : Chain :=
  ⟨⟨146847985426, 417942208512⟩, 18,
    [⟨⟨69695430580, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨137514711538, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨108653599243, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r62242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146847985426 417942208512 :=
  path (face J) hinv route12r62242 (by decide +kernel)

/-- Row (2,12), `t = 62396 + 177147z`: buyer `147211317010 + 417942208512z`. -/
def route12r62396 : Chain :=
  ⟨⟨147211317010, 417942208512⟩, 18,
    [⟨⟨13100225842, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨54461215099, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨38771704891, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r62396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147211317010 417942208512 :=
  path (face J) hinv route12r62396 (by decide +kernel)

/-- Row (2,12), `t = 62464 + 177147z`: buyer `147371749138 + 417942208512z`. -/
def route12r62464 : Chain :=
  ⟨⟨147371749138, 417942208512⟩, 18,
    [⟨⟨138005186203, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨109041134779, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r62464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147371749138 417942208512 :=
  path (face J) hinv route12r62464 (by decide +kernel)

/-- Row (2,12), `t = 62515 + 177147z`: buyer `147492073234 + 417942208512z`. -/
def route12r62515 : Chain :=
  ⟨⟨147492073234, 417942208512⟩, 18,
    [⟨⟨69058931410, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1079045803, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨109130163211, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r62515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147492073234 417942208512 :=
  path (face J) hinv route12r62515 (by decide +kernel)

/-- Row (2,12), `t = 62571 + 177147z`: buyer `147624193810 + 417942208512z`. -/
def route12r62571 : Chain :=
  ⟨⟨147624193810, 417942208512⟩, 18,
    [⟨⟨131221505611, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨13653489844, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17280198091, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨34560396658, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨109227919924, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r62571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147624193810 417942208512 :=
  path (face J) hinv route12r62571 (by decide +kernel)

/-- Row (2,12), `t = 62674 + 177147z`: buyer `147867201298 + 417942208512z`. -/
def route12r62674 : Chain :=
  ⟨⟨147867201298, 417942208512⟩, 18,
    [⟨⟨27351930610, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨34617287188, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6837982651, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨34617287179, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨138469148722, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r62674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147867201298 417942208512 :=
  path (face J) hinv route12r62674 (by decide +kernel)

/-- Row (2,12), `t = 62794 + 177147z`: buyer `148150316818 + 417942208512z`. -/
def route12r62794 : Chain :=
  ⟨⟨148150316818, 417942208512⟩, 18,
    [⟨⟨138734270155, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨54808600555, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r62794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148150316818 417942208512 :=
  path (face J) hinv route12r62794 (by decide +kernel)

/-- Row (2,12), `t = 62908 + 177147z`: buyer `148419276562 + 417942208512z`. -/
def route12r62908 : Chain :=
  ⟨⟨148419276562, 417942208512⟩, 18,
    [⟨⟨70441180084, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨109816205842, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨46328711851, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨482590747, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨6514975090, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨26059900411, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r62908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148419276562 417942208512 :=
  path (face J) hinv route12r62908 (by decide +kernel)

/-- Row (2,12), `t = 63016 + 177147z`: buyer `148674080530 + 417942208512z`. -/
def route12r63016 : Chain :=
  ⟨⟨148674080530, 417942208512⟩, 18,
    [⟨⟨58735439218, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1718823979, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1718823988, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3437648020, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨139224744820, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r63016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148674080530 417942208512 :=
  path (face J) hinv route12r63016 (by decide +kernel)

/-- Row (2,12), `t = 63125 + 177147z`: buyer `148931243794 + 417942208512z`. -/
def route12r63125 : Chain :=
  ⟨⟨148931243794, 417942208512⟩, 18,
    [⟨⟨27548753275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33095831986, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨1838657323, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨39224689723, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r63125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148931243794 417942208512 :=
  path (face J) hinv route12r63125 (by decide +kernel)

/-- Row (2,12), `t = 63163 + 177147z`: buyer `149020897042 + 417942208512z`. -/
def route12r63163 : Chain :=
  ⟨⟨149020897042, 417942208512⟩, 18,
    [⟨⟨110261348011, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r63163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149020897042 417942208512 :=
  path (face J) hinv route12r63163 (by decide +kernel)

/-- Row (2,12), `t = 63352 + 177147z`: buyer `149466803986 + 417942208512z`. -/
def route12r63352 : Chain :=
  ⟨⟨149466803986, 417942208512⟩, 18,
    [⟨⟨126112615858, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨39365742610, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2186985691, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨110591276914, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r63352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149466803986 417942208512 :=
  path (face J) hinv route12r63352 (by decide +kernel)

/-- Row (2,12), `t = 63367 + 177147z`: buyer `149502193426 + 417942208512z`. -/
def route12r63367 : Chain :=
  ⟨⟨149502193426, 417942208512⟩, 18,
    [⟨⟨29531297467, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨27654365323, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8750014066, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨110617461748, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r63367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149502193426 417942208512 :=
  path (face J) hinv route12r63367 (by decide +kernel)

/-- Row (2,12), `t = 63422 + 177147z`: buyer `149631954706 + 417942208512z`. -/
def route12r63422 : Chain :=
  ⟨⟨149631954706, 417942208512⟩, 18,
    [⟨⟨29556929323, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5838405778, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨55356736402, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r63422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149631954706 417942208512 :=
  path (face J) hinv route12r63422 (by decide +kernel)

/-- Row (2,12), `t = 63613 + 177147z`: buyer `150082580242 + 417942208512z`. -/
def route12r63613 : Chain :=
  ⟨⟨150082580242, 417942208512⟩, 18,
    [⟨⟨124927754635, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨650665387, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨55523446507, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r63613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150082580242 417942208512 :=
  path (face J) hinv route12r63613 (by decide +kernel)

/-- Row (2,12), `t = 63640 + 177147z`: buyer `150146281234 + 417942208512z`. -/
def route12r63640 : Chain :=
  ⟨⟨150146281234, 417942208512⟩, 18,
    [⟨⟨41660259643, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨111094025716, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r63640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150146281234 417942208512 :=
  path (face J) hinv route12r63640 (by decide +kernel)

/-- Row (2,12), `t = 64126 + 177147z`: buyer `151292899090 + 417942208512z`. -/
def route12r64126 : Chain :=
  ⟨⟨151292899090, 417942208512⟩, 18,
    [⟨⟨127653383602, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨55971207154, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r64126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151292899090 417942208512 :=
  path (face J) hinv route12r64126 (by decide +kernel)

/-- Row (2,12), `t = 64159 + 177147z`: buyer `151370755858 + 417942208512z`. -/
def route12r64159 : Chain :=
  ⟨⟨151370755858, 417942208512⟩, 18,
    [⟨⟨126000023572, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨42000007636, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨56000010475, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r64159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151370755858 417942208512 :=
  path (face J) hinv route12r64159 (by decide +kernel)

/-- Row (2,12), `t = 64307 + 177147z`: buyer `151719931666 + 417942208512z`. -/
def route12r64307 : Chain :=
  ⟨⟨151719931666, 417942208512⟩, 18,
    [⟨⟨53278878610, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨56129188987, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r64307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151719931666 417942208512 :=
  path (face J) hinv route12r64307 (by decide +kernel)

/-- Row (2,12), `t = 64432 + 177147z`: buyer `152014843666 + 417942208512z`. -/
def route12r64432 : Chain :=
  ⟨⟨152014843666, 417942208512⟩, 18,
    [⟨⟨142353177778, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨56238292459, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r64432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152014843666 417942208512 :=
  path (face J) hinv route12r64432 (by decide +kernel)

/-- Row (2,12), `t = 64580 + 177147z`: buyer `152364019474 + 417942208512z`. -/
def route12r64580 : Chain :=
  ⟨⟨152364019474, 417942208512⟩, 18,
    [⟨⟨14091867739, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨84551206546, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨56367470971, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r64580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152364019474 417942208512 :=
  path (face J) hinv route12r64580 (by decide +kernel)

/-- Row (2,12), `t = 64612 + 177147z`: buyer `152439516946 + 417942208512z`. -/
def route12r64612 : Chain :=
  ⟨⟨152439516946, 417942208512⟩, 18,
    [⟨⟨112790802907, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨28197700651, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨84593102194, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨21148275547, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r64612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152439516946 417942208512 :=
  path (face J) hinv route12r64612 (by decide +kernel)

/-- Row (2,12), `t = 64750 + 177147z`: buyer `152765099794 + 417942208512z`. -/
def route12r64750 : Chain :=
  ⟨⟨152765099794, 417942208512⟩, 18,
    [⟨⟨53645906098, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨120703288852, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨113031703540, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨993442699, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨113031703387, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r64750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152765099794 417942208512 :=
  path (face J) hinv route12r64750 (by decide +kernel)

/-- Row (2,12), `t = 64801 + 177147z`: buyer `152885423890 + 417942208512z`. -/
def route12r64801 : Chain :=
  ⟨⟨152885423890, 417942208512⟩, 18,
    [⟨⟨14140091476, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7070045851, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2516632498, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨113120731819, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r64801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152885423890 417942208512 :=
  path (face J) hinv route12r64801 (by decide +kernel)

/-- Row (2,12), `t = 64909 + 177147z`: buyer `153140227858 + 417942208512z`. -/
def route12r64909 : Chain :=
  ⟨⟨153140227858, 417942208512⟩, 18,
    [⟨⟨53777638315, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨113309262811, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨56654631307, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r64909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153140227858 417942208512 :=
  path (face J) hinv route12r64909 (by decide +kernel)

/-- Row (2,12), `t = 65107 + 177147z`: buyer `153607368466 + 417942208512z`. -/
def route12r65107 : Chain :=
  ⟨⟨153607368466, 417942208512⟩, 18,
    [⟨⟨26970841099, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨113654902420, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r65107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153607368466 417942208512 :=
  path (face J) hinv route12r65107 (by decide +kernel)

/-- Row (2,12), `t = 65288 + 177147z`: buyer `154034401042 + 417942208512z`. -/
def route12r65288 : Chain :=
  ⟨⟨154034401042, 417942208512⟩, 18,
    [⟨⟨129966525874, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨113970866068, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨10684768690, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨72122188690, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r65288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154034401042 417942208512 :=
  path (face J) hinv route12r65288 (by decide +kernel)

/-- Row (2,12), `t = 65309 + 177147z`: buyer `154083946258 + 417942208512z`. -/
def route12r65309 : Chain :=
  ⟨⟨154083946258, 417942208512⟩, 18,
    [⟨⟨72145386802, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨34240876939, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨85505643595, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨28501881211, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r65309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154083946258 417942208512 :=
  path (face J) hinv route12r65309 (by decide +kernel)

/-- Row (2,12), `t = 65347 + 177147z`: buyer `154173599506 + 417942208512z`. -/
def route12r65347 : Chain :=
  ⟨⟨154173599506, 417942208512⟩, 18,
    [⟨⟨130083974578, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨64166546107, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨60908088754, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨5710133323, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10694424331, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨114073859755, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r65347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154173599506 417942208512 :=
  path (face J) hinv route12r65347 (by decide +kernel)

/-- Row (2,12), `t = 65399 + 177147z`: buyer `154296282898 + 417942208512z`. -/
def route12r65399 : Chain :=
  ⟨⟨154296282898, 417942208512⟩, 18,
    [⟨⟨57082316914, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨57082316923, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r65399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154296282898 417942208512 :=
  path (face J) hinv route12r65399 (by decide +kernel)

/-- Row (2,12), `t = 65546 + 177147z`: buyer `154643099410 + 417942208512z`. -/
def route12r65546 : Chain :=
  ⟨⟨154643099410, 417942208512⟩, 18,
    [⟨⟨8045243803, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨114421245211, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r65546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154643099410 417942208512 :=
  path (face J) hinv route12r65546 (by decide +kernel)

/-- Row (2,12), `t = 65590 + 177147z`: buyer `154746908434 + 417942208512z`. -/
def route12r65590 : Chain :=
  ⟨⟨154746908434, 417942208512⟩, 18,
    [⟨⟨45850935826, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨48303866548, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨30567290644, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨57249027028, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r65590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154746908434 417942208512 :=
  path (face J) hinv route12r65590 (by decide +kernel)

/-- Row (2,12), `t = 65645 + 177147z`: buyer `154876669714 + 417942208512z`. -/
def route12r65645 : Chain :=
  ⟨⟨154876669714, 417942208512⟩, 18,
    [⟨⟨130677190066, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨28648516276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45889383700, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨10743193531, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨128918323252, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r65645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154876669714 417942208512 :=
  path (face J) hinv route12r65645 (by decide +kernel)

/-- Row (2,12), `t = 65649 + 177147z`: buyer `154886106898 + 417942208512z`. -/
def route12r65649 : Chain :=
  ⟨⟨154886106898, 417942208512⟩, 18,
    [⟨⟨137676539467, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨12086829172, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨671490514, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨57300523867, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r65649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154886106898 417942208512 :=
  path (face J) hinv route12r65649 (by decide +kernel)

/-- Row (2,12), `t = 65746 + 177147z`: buyer `155114958610 + 417942208512z`. -/
def route12r65746 : Chain :=
  ⟨⟨155114958610, 417942208512⟩, 18,
    [⟨⟨130878246322, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨86077782235, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨14346297010, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3586574260, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r65746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155114958610 417942208512 :=
  path (face J) hinv route12r65746 (by decide +kernel)

/-- Row (2,12), `t = 66074 + 177147z`: buyer `155888807698 + 417942208512z`. -/
def route12r66074 : Chain :=
  ⟨⟨155888807698, 417942208512⟩, 18,
    [⟨⟨14417868916, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨129760820146, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨64880410132, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨115342951348, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r66074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155888807698 417942208512 :=
  path (face J) hinv route12r66074 (by decide +kernel)

/-- Row (2,12), `t = 66092 + 177147z`: buyer `155931275026 + 417942208512z`. -/
def route12r66092 : Chain :=
  ⟨⟨155931275026, 417942208512⟩, 18,
    [⟨⟨115374373147, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r66092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155931275026 417942208512 :=
  path (face J) hinv route12r66092 (by decide +kernel)

/-- Row (2,12), `t = 66286 + 177147z`: buyer `156388978450 + 417942208512z`. -/
def route12r66286 : Chain :=
  ⟨⟨156388978450, 417942208512⟩, 18,
    [⟨⟨109836978004, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨21696193108, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨115713030322, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12204108667, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r66286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156388978450 417942208512 :=
  path (face J) hinv route12r66286 (by decide +kernel)

/-- Row (2,12), `t = 66340 + 177147z`: buyer `156516380434 + 417942208512z`. -/
def route12r66340 : Chain :=
  ⟨⟨156516380434, 417942208512⟩, 18,
    [⟨⟨57903647860, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨43427735947, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨86855471794, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r66340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156516380434 417942208512 :=
  path (face J) hinv route12r66340 (by decide +kernel)

/-- Row (2,12), `t = 66378 + 177147z`: buyer `156606033682 + 417942208512z`. -/
def route12r66378 : Chain :=
  ⟨⟨156606033682, 417942208512⟩, 18,
    [⟨⟨65178917227, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨24442093963, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨28968407659, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r66378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156606033682 417942208512 :=
  path (face J) hinv route12r66378 (by decide +kernel)

/-- Row (2,12), `t = 66451 + 177147z`: buyer `156778262290 + 417942208512z`. -/
def route12r66451 : Chain :=
  ⟨⟨156778262290, 417942208512⟩, 18,
    [⟨⟨18351730747, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨58000531771, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨110110383892, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨16312649554, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨87000797620, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r66451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156778262290 417942208512 :=
  path (face J) hinv route12r66451 (by decide +kernel)

/-- Row (2,12), `t = 66767 + 177147z`: buyer `157523799826 + 417942208512z`. -/
def route12r66767 : Chain :=
  ⟨⟨157523799826, 417942208512⟩, 18,
    [⟨⟨132910706098, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨131121776971, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨12292666507, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨87414517972, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨14569086331, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r66767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157523799826 417942208512 :=
  path (face J) hinv route12r66767 (by decide +kernel)

/-- Row (2,12), `t = 66968 + 177147z`: buyer `157998018322 + 417942208512z`. -/
def route12r66968 : Chain :=
  ⟨⟨157998018322, 417942208512⟩, 18,
    [⟨⟨58451783707, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r66968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157998018322 417942208512 :=
  path (face J) hinv route12r66968 (by decide +kernel)

/-- Row (2,12), `t = 67003 + 177147z`: buyer `158080593682 + 417942208512z`. -/
def route12r67003 : Chain :=
  ⟨⟨158080593682, 417942208512⟩, 18,
    [⟨⟨93677388850, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨9252087787, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨116964665362, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r67003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158080593682 417942208512 :=
  path (face J) hinv route12r67003 (by decide +kernel)

/-- Row (2,12), `t = 67143 + 177147z`: buyer `158410895122 + 417942208512z`. -/
def route12r67143 : Chain :=
  ⟨⟨158410895122, 417942208512⟩, 18,
    [⟨⟨43953396427, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨43953396436, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨117209057140, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r67143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158410895122 417942208512 :=
  path (face J) hinv route12r67143 (by decide +kernel)

/-- Row (2,12), `t = 67217 + 177147z`: buyer `158585483026 + 417942208512z`. -/
def route12r67217 : Chain :=
  ⟨⟨158585483026, 417942208512⟩, 18,
    [⟨⟨29334558907, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨29334558898, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37126551124, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r67217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158585483026 417942208512 :=
  path (face J) hinv route12r67217 (by decide +kernel)

/-- Row (2,12), `t = 67241 + 177147z`: buyer `158642106130 + 417942208512z`. -/
def route12r67241 : Chain :=
  ⟨⟨158642106130, 417942208512⟩, 18,
    [⟨⟨49519742923, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨13927427659, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨58690065691, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r67241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158642106130 417942208512 :=
  path (face J) hinv route12r67241 (by decide +kernel)

/-- Row (2,12), `t = 67350 + 177147z`: buyer `158899269394 + 417942208512z`. -/
def route12r67350 : Chain :=
  ⟨⟨158899269394, 417942208512⟩, 18,
    [⟨⟨141243795019, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨22044451348, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨58785204043, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨14696300980, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r67350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158899269394 417942208512 :=
  path (face J) hinv route12r67350 (by decide +kernel)

/-- Row (2,12), `t = 67478 + 177147z`: buyer `159201259282 + 417942208512z`. -/
def route12r67478 : Chain :=
  ⟨⟨159201259282, 417942208512⟩, 18,
    [⟨⟨74541421810, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨155469979, 408146688⟩, false, 8, 8⟩,
     ⟨⟨3681057844, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨58896925876, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r67478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159201259282 417942208512 :=
  path (face J) hinv route12r67478 (by decide +kernel)

/-- Row (2,12), `t = 67628 + 177147z`: buyer `159555153682 + 417942208512z`. -/
def route12r67628 : Chain :=
  ⟨⟨159555153682, 417942208512⟩, 18,
    [⟨⟨134624660914, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨29513925019, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11067721867, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨99609496948, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r67628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159555153682 417942208512 :=
  path (face J) hinv route12r67628 (by decide +kernel)

/-- Row (2,12), `t = 67751 + 177147z`: buyer `159845347090 + 417942208512z`. -/
def route12r67751 : Chain :=
  ⟨⟨159845347090, 417942208512⟩, 18,
    [⟨⟨33263554420, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨133054217650, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨11087851474, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨59135207860, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r67751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159845347090 417942208512 :=
  path (face J) hinv route12r67751 (by decide +kernel)

/-- Row (2,12), `t = 67814 + 177147z`: buyer `159993982738 + 417942208512z`. -/
def route12r67814 : Chain :=
  ⟨⟨159993982738, 417942208512⟩, 18,
    [⟨⟨7023055483, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨59190195988, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨118380392020, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r67814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159993982738 417942208512 :=
  path (face J) hinv route12r67814 (by decide +kernel)

/-- Row (2,12), `t = 67939 + 177147z`: buyer `160288894738 + 417942208512z`. -/
def route12r67939 : Chain :=
  ⟨⟨160288894738, 417942208512⟩, 18,
    [⟨⟨47493005842, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨33355855954, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3518000434, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨118598598964, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r67939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160288894738 417942208512 :=
  path (face J) hinv route12r67939 (by decide +kernel)

/-- Row (2,12), `t = 67957 + 177147z`: buyer `160331362066 + 417942208512z`. -/
def route12r67957 : Chain :=
  ⟨⟨160331362066, 417942208512⟩, 18,
    [⟨⟨135279586738, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨66729386674, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨118630020763, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r67957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160331362066 417942208512 :=
  path (face J) hinv route12r67957 (by decide +kernel)

/-- Row (2,12), `t = 68014 + 177147z`: buyer `160465841938 + 417942208512z`. -/
def route12r68014 : Chain :=
  ⟨⟨160465841938, 417942208512⟩, 18,
    [⟨⟨135393054130, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨66785356756, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨33392678491, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨31696956532, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨59364761563, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r68014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160465841938 417942208512 :=
  path (face J) hinv route12r68014 (by decide +kernel)

/-- Row (2,12), `t = 68041 + 177147z`: buyer `160529542930 + 417942208512z`. -/
def route12r68041 : Chain :=
  ⟨⟨160529542930, 417942208512⟩, 18,
    [⟨⟨118776655819, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨33405934555, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨28186257268, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨150326705035, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r68041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160529542930 417942208512 :=
  path (face J) hinv route12r68041 (by decide +kernel)

/-- Row (2,12), `t = 68333 + 177147z`: buyer `161218457362 + 417942208512z`. -/
def route12r68333 : Chain :=
  ⟨⟨161218457362, 417942208512⟩, 18,
    [⟨⟨15922810603, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨59643193627, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r68333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161218457362 417942208512 :=
  path (face J) hinv route12r68333 (by decide +kernel)

/-- Row (2,12), `t = 68356 + 177147z`: buyer `161272721170 + 417942208512z`. -/
def route12r68356 : Chain :=
  ⟨⟨161272721170, 417942208512⟩, 18,
    [⟨⟨59663268667, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15928169995, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨15928170004, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1769796667, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨151022648242, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨37755662203, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r68356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161272721170 417942208512 :=
  path (face J) hinv route12r68356 (by decide +kernel)

/-- Row (2,12), `t = 68503 + 177147z`: buyer `161619537682 + 417942208512z`. -/
def route12r68503 : Chain :=
  ⟨⟨161619537682, 417942208512⟩, 18,
    [⟨⟨136366484914, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨67265521138, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨119583148699, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r68503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161619537682 417942208512 :=
  path (face J) hinv route12r68503 (by decide +kernel)

/-- Row (2,12), `t = 68527 + 177147z`: buyer `161676160786 + 417942208512z`. -/
def route12r68527 : Chain :=
  ⟨⟨161676160786, 417942208512⟩, 18,
    [⟨⟨22429695826, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨59812522228, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨44859391435, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨525695995, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨134578174987, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r68527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161676160786 417942208512 :=
  path (face J) hinv route12r68527 (by decide +kernel)

/-- Row (2,12), `t = 68606 + 177147z`: buyer `161862545170 + 417942208512z`. -/
def route12r68606 : Chain :=
  ⟨⟨161862545170, 417942208512⟩, 18,
    [⟨⟨31972848427, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨59881475611, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r68606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161862545170 417942208512 :=
  path (face J) hinv route12r68606 (by decide +kernel)

/-- Row (2,12), `t = 68662 + 177147z`: buyer `161994665746 + 417942208512z`. -/
def route12r68662 : Chain :=
  ⟨⟨161994665746, 417942208512⟩, 18,
    [⟨⟨134843296411, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨127995785236, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨50566236148, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨59930353963, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r68662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161994665746 417942208512 :=
  path (face J) hinv route12r68662 (by decide +kernel)

/-- Row (2,12), `t = 68758 + 177147z`: buyer `162221158162 + 417942208512z`. -/
def route12r68758 : Chain :=
  ⟨⟨162221158162, 417942208512⟩, 18,
    [⟨⟨96131056690, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨25318467604, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨120028290868, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r68758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162221158162 417942208512 :=
  path (face J) hinv route12r68758 (by decide +kernel)

/-- Row (2,12), `t = 69100 + 177147z`: buyer `163028037394 + 417942208512z`. -/
def route12r69100 : Chain :=
  ⟨⟨163028037394, 417942208512⟩, 18,
    [⟨⟨120625305067, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r69100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163028037394 417942208512 :=
  path (face J) hinv route12r69100 (by decide +kernel)

/-- Row (2,12), `t = 69287 + 177147z`: buyer `163469225746 + 417942208512z`. -/
def route12r69287 : Chain :=
  ⟨⟨163469225746, 417942208512⟩, 18,
    [⟨⟨60475871323, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨24217663060, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨9567471826, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨51026516434, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r69287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163469225746 417942208512 :=
  path (face J) hinv route12r69287 (by decide +kernel)

/-- Row (2,12), `t = 69404 + 177147z`: buyer `163745263378 + 417942208512z`. -/
def route12r69404 : Chain :=
  ⟨⟨163745263378, 417942208512⟩, 18,
    [⟨⟨30288996082, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨68150241172, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨38334510676, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r69404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163745263378 417942208512 :=
  path (face J) hinv route12r69404 (by decide +kernel)

/-- Row (2,12), `t = 69616 + 177147z`: buyer `164245434130 + 417942208512z`. -/
def route12r69616 : Chain :=
  ⟨⟨164245434130, 417942208512⟩, 18,
    [⟨⟨43258056724, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨34179205042, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨51268808116, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨60763031668, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r69616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164245434130 417942208512 :=
  path (face J) hinv route12r69616 (by decide +kernel)

/-- Row (2,12), `t = 69662 + 177147z`: buyer `164353961746 + 417942208512z`. -/
def route12r69662 : Chain :=
  ⟨⟨164353961746, 417942208512⟩, 18,
    [⟨⟨60803181739, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨25651342324, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨43286640148, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨76954026898, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r69662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164353961746 417942208512 :=
  path (face J) hinv route12r69662 (by decide +kernel)

/-- Row (2,12), `t = 69827 + 177147z`: buyer `164743245586 + 417942208512z`. -/
def route12r69827 : Chain :=
  ⟨⟨164743245586, 417942208512⟩, 18,
    [⟨⟨38568148939, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨48812813524, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨121894396660, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r69827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164743245586 417942208512 :=
  path (face J) hinv route12r69827 (by decide +kernel)

/-- Row (2,12), `t = 69919 + 177147z`: buyer `164960300818 + 417942208512z`. -/
def route12r69919 : Chain :=
  ⟨⟨164960300818, 417942208512⟩, 18,
    [⟨⟨122054996971, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r69919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164960300818 417942208512 :=
  path (face J) hinv route12r69919 (by decide +kernel)

/-- Row (2,12), `t = 70118 + 177147z`: buyer `165429800722 + 417942208512z`. -/
def route12r70118 : Chain :=
  ⟨⟨165429800722, 417942208512⟩, 18,
    [⟨⟨77457757627, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨122402382427, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r70118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165429800722 417942208512 :=
  path (face J) hinv route12r70118 (by decide +kernel)

/-- Row (2,12), `t = 70162 + 177147z`: buyer `165533609746 + 417942208512z`. -/
def route12r70162 : Chain :=
  ⟨⟨165533609746, 417942208512⟩, 18,
    [⟨⟨98093990962, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨51670908820, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨61239595636, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r70162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165533609746 417942208512 :=
  path (face J) hinv route12r70162 (by decide +kernel)

/-- Row (2,12), `t = 70192 + 177147z`: buyer `165604388626 + 417942208512z`. -/
def route12r70192 : Chain :=
  ⟨⟨165604388626, 417942208512⟩, 18,
    [⟨⟨122531560939, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r70192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165604388626 417942208512 :=
  path (face J) hinv route12r70192 (by decide +kernel)

/-- Row (2,12), `t = 70225 + 177147z`: buyer `165682245394 + 417942208512z`. -/
def route12r70225 : Chain :=
  ⟨⟨165682245394, 417942208512⟩, 18,
    [⟨⟨139794394546, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨122589167563, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨122589167572, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r70225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165682245394 417942208512 :=
  path (face J) hinv route12r70225 (by decide +kernel)

/-- Row (2,12), `t = 70358 + 177147z`: buyer `165996031762 + 417942208512z`. -/
def route12r70358 : Chain :=
  ⟨⟨165996031762, 417942208512⟩, 18,
    [⟨⟨16394669803, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨30705334939, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r70358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165996031762 417942208512 :=
  path (face J) hinv route12r70358 (by decide +kernel)

/-- Row (2,12), `t = 70590 + 177147z`: buyer `166543388434 + 417942208512z`. -/
def route12r70590 : Chain :=
  ⟨⟨166543388434, 417942208512⟩, 18,
    [⟨⟨148038567499, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨51986108683, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨32897459467, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨61613165899, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨24673094587, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨138629623339, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨123226331851, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r70590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166543388434 417942208512 :=
  path (face J) hinv route12r70590 (by decide +kernel)

/-- Row (2,12), `t = 70619 + 177147z`: buyer `166611808018 + 417942208512z`. -/
def route12r70619 : Chain :=
  ⟨⟨166611808018, 417942208512⟩, 18,
    [⟨⟨52007465755, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨61638477931, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r70619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166611808018 417942208512 :=
  path (face J) hinv route12r70619 (by decide +kernel)

/-- Row (2,12), `t = 70631 + 177147z`: buyer `166640119570 + 417942208512z`. -/
def route12r70631 : Chain :=
  ⟨⟨166640119570, 417942208512⟩, 18,
    [⟨⟨104032606267, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨30824475931, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r70631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166640119570 417942208512 :=
  path (face J) hinv route12r70631 (by decide +kernel)

/-- Row (2,12), `t = 70743 + 177147z`: buyer `166904360722 + 417942208512z`. -/
def route12r70743 : Chain :=
  ⟨⟨166904360722, 417942208512⟩, 18,
    [⟨⟨148359431755, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨123493416148, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨5788753867, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨515136916, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨156296356084, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r70743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166904360722 417942208512 :=
  path (face J) hinv route12r70743 (by decide +kernel)

/-- Row (2,12), `t = 70774 + 177147z`: buyer `166977498898 + 417942208512z`. -/
def route12r70774 : Chain :=
  ⟨⟨166977498898, 417942208512⟩, 18,
    [⟨⟨49474814482, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨61773766228, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10994403250, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7721720722, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨156364845787, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r70774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166977498898 417942208512 :=
  path (face J) hinv route12r70774 (by decide +kernel)

/-- Row (2,12), `t = 70919 + 177147z`: buyer `167319596818 + 417942208512z`. -/
def route12r70919 : Chain :=
  ⟨⟨167319596818, 417942208512⟩, 18,
    [⟨⟨123800652523, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨516418507, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨156685200859, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r70919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167319596818 417942208512 :=
  path (face J) hinv route12r70919 (by decide +kernel)

/-- Row (2,12), `t = 70951 + 177147z`: buyer `167395094290 + 417942208512z`. -/
def route12r70951 : Chain :=
  ⟨⟨167395094290, 417942208512⟩, 18,
    [⟨⟨141239610802, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨15482064187, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4898621899, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨61928256754, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r70951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167395094290 417942208512 :=
  path (face J) hinv route12r70951 (by decide +kernel)

/-- Row (2,12), `t = 71105 + 177147z`: buyer `167758425874 + 417942208512z`. -/
def route12r71105 : Chain :=
  ⟨⟨167758425874, 417942208512⟩, 18,
    [⟨⟨141546171826, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨117822104308, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨22091644594, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨230121298, 573308928⟩, true, 18, 18⟩,
     ⟨⟨31031336116, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r71105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167758425874 417942208512 :=
  path (face J) hinv route12r71105 (by decide +kernel)

/-- Row (2,12), `t = 71165 + 177147z`: buyer `167899983634 + 417942208512z`. -/
def route12r71165 : Chain :=
  ⟨⟨167899983634, 417942208512⟩, 18,
    [⟨⟨88441143643, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨19653587506, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨124230083986, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨62115041899, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r71165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167899983634 417942208512 :=
  path (face J) hinv route12r71165 (by decide +kernel)

/-- Row (2,12), `t = 71261 + 177147z`: buyer `168126476050 + 417942208512z`. -/
def route12r71261 : Chain :=
  ⟨⟨168126476050, 417942208512⟩, 18,
    [⟨⟨132840672436, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨37361439154, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨104960531188, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨124397666731, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r71261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168126476050 417942208512 :=
  path (face J) hinv route12r71261 (by decide +kernel)

/-- Row (2,12), `t = 71504 + 177147z`: buyer `168699784978 + 417942208512z`. -/
def route12r71504 : Chain :=
  ⟨⟨168699784978, 417942208512⟩, 18,
    [⟨⟨133293657268, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨33323414356, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨46808198443, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨62410930516, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r71504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168699784978 417942208512 :=
  path (face J) hinv route12r71504 (by decide +kernel)

/-- Row (2,12), `t = 71506 + 177147z`: buyer `168704503570 + 417942208512z`. -/
def route12r71506 : Chain :=
  ⟨⟨168704503570, 417942208512⟩, 18,
    [⟨⟨88864923691, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨15603169042, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨70214260690, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r71506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168704503570 417942208512 :=
  path (face J) hinv route12r71506 (by decide +kernel)

/-- Row (2,12), `t = 71545 + 177147z`: buyer `168796516114 + 417942208512z`. -/
def route12r71545 : Chain :=
  ⟨⟨168796516114, 417942208512⟩, 18,
    [⟨⟨31223358226, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨158068251028, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r71545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168796516114 417942208512 :=
  path (face J) hinv route12r71545 (by decide +kernel)

/-- Row (2,12), `t = 71651 + 177147z`: buyer `169046601490 + 417942208512z`. -/
def route12r71651 : Chain :=
  ⟨⟨169046601490, 417942208512⟩, 18,
    [⟨⟨142633070002, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨17589160180, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8347980331, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨31269618100, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r71651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169046601490 417942208512 :=
  path (face J) hinv route12r71651 (by decide +kernel)

/-- Row (2,12), `t = 71715 + 177147z`: buyer `169197596434 + 417942208512z`. -/
def route12r71715 : Chain :=
  ⟨⟨169197596434, 417942208512⟩, 18,
    [⟨⟨150397863499, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨105629225842, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨5868290251, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨125190194356, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r71715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169197596434 417942208512 :=
  path (face J) hinv route12r71715 (by decide +kernel)

/-- Row (2,12), `t = 71764 + 177147z`: buyer `169313201938 + 417942208512z`. -/
def route12r71764 : Chain :=
  ⟨⟨169313201938, 417942208512⟩, 18,
    [⟨⟨66889166194, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨125275731787, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨125275731508, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨158552097652, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r71764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169313201938 417942208512 :=
  path (face J) hinv route12r71764 (by decide +kernel)

/-- Row (2,12), `t = 71777 + 177147z`: buyer `169343872786 + 417942208512z`. -/
def route12r71777 : Chain :=
  ⟨⟨169343872786, 417942208512⟩, 18,
    [⟨⟨62649212491, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35240182066, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨62649212500, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r71777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169343872786 417942208512 :=
  path (face J) hinv route12r71777 (by decide +kernel)

/-- Row (2,12), `t = 71843 + 177147z`: buyer `169499586322 + 417942208512z`. -/
def route12r71843 : Chain :=
  ⟨⟨169499586322, 417942208512⟩, 18,
    [⟨⟨33481399762, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨62706819124, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨784720306, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨94060228699, 231928233984⟩, true, 33, 33⟩], 18⟩

theorem row12r71843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169499586322 417942208512 :=
  path (face J) hinv route12r71843 (by decide +kernel)

/-- Row (2,12), `t = 71873 + 177147z`: buyer `169570365202 + 417942208512z`. -/
def route12r71873 : Chain :=
  ⟨⟨169570365202, 417942208512⟩, 18,
    [⟨⟨143074995634, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨125466007924, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨49065499, 120932352⟩, false, 11, 11⟩,
     ⟨⟨44660507707, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r71873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169570365202 417942208512 :=
  path (face J) hinv route12r71873 (by decide +kernel)

/-- Row (2,12), `t = 72511 + 177147z`: buyer `171075596050 + 417942208512z`. -/
def route12r72511 : Chain :=
  ⟨⟨171075596050, 417942208512⟩, 18,
    [⟨⟨101378130994, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨6675103252, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨126579736180, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r72511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171075596050 417942208512 :=
  path (face J) hinv route12r72511 (by decide +kernel)

/-- Row (2,12), `t = 72784 + 177147z`: buyer `171719683858 + 417942208512z`. -/
def route12r72784 : Chain :=
  ⟨⟨171719683858, 417942208512⟩, 18,
    [⟨⟨30151055602, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨47646112555, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨40201407307, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨13400469163, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨127056300148, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r72784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171719683858 417942208512 :=
  path (face J) hinv route12r72784 (by decide +kernel)

/-- Row (2,12), `t = 72802 + 177147z`: buyer `171762151186 + 417942208512z`. -/
def route12r72802 : Chain :=
  ⟨⟨171762151186, 417942208512⟩, 18,
    [⟨⟨142973687188, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨71486843698, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨120634048747, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨127087721947, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r72802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171762151186 417942208512 :=
  path (face J) hinv route12r72802 (by decide +kernel)

/-- Row (2,12), `t = 73126 + 177147z`: buyer `172526563090 + 417942208512z`. -/
def route12r73126 : Chain :=
  ⟨⟨172526563090, 417942208512⟩, 18,
    [⟨⟨30292729867, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨127653314347, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r73126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172526563090 417942208512 :=
  path (face J) hinv route12r73126 (by decide +kernel)

/-- Row (2,12), `t = 73155 + 177147z`: buyer `172594982674 + 417942208512z`. -/
def route12r73155 : Chain :=
  ⟨⟨172594982674, 417942208512⟩, 18,
    [⟨⟨153417762379, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨63851969179, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r73155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172594982674 417942208512 :=
  path (face J) hinv route12r73155 (by decide +kernel)

/-- Row (2,12), `t = 73247 + 177147z`: buyer `172812037906 + 417942208512z`. -/
def route12r73247 : Chain :=
  ⟨⟨172812037906, 417942208512⟩, 18,
    [⟨⟨53942852242, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨7585713595, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨63932269330, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨53942852251, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r73247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172812037906 417942208512 :=
  path (face J) hinv route12r73247 (by decide +kernel)

/-- Row (2,12), `t = 73274 + 177147z`: buyer `172875738898 + 417942208512z`. -/
def route12r73274 : Chain :=
  ⟨⟨172875738898, 417942208512⟩, 18,
    [⟨⟨17074147051, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨800350642, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨127911671371, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r73274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172875738898 417942208512 :=
  path (face J) hinv route12r73274 (by decide +kernel)

/-- Row (2,12), `t = 73315 + 177147z`: buyer `172972470034 + 417942208512z`. -/
def route12r73315 : Chain :=
  ⟨⟨172972470034, 417942208512⟩, 18,
    [⟨⟨31995810811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121484094292, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨127983243250, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r73315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172972470034 417942208512 :=
  path (face J) hinv route12r73315 (by decide +kernel)

/-- Row (2,12), `t = 73547 + 177147z`: buyer `173519826706 + 417942208512z`. -/
def route12r73547 : Chain :=
  ⟨⟨173519826706, 417942208512⟩, 18,
    [⟨⟨34275521323, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10155709972, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨128388235339, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r73547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173519826706 417942208512 :=
  path (face J) hinv route12r73547 (by decide +kernel)

/-- Row (2,12), `t = 73682 + 177147z`: buyer `173838331666 + 417942208512z`. -/
def route12r73682 : Chain :=
  ⟨⟨173838331666, 417942208512⟩, 18,
    [⟨⟨128623898827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨38630740402, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨108526414258, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨54263207323, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r73682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173838331666 417942208512 :=
  path (face J) hinv route12r73682 (by decide +kernel)

/-- Row (2,12), `t = 73871 + 177147z`: buyer `174284238610 + 417942208512z`. -/
def route12r73871 : Chain :=
  ⟨⟨174284238610, 417942208512⟩, 18,
    [⟨⟨128953827739, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r73871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174284238610 417942208512 :=
  path (face J) hinv route12r73871 (by decide +kernel)

/-- Row (2,12), `t = 73882 + 177147z`: buyer `174310190866 + 417942208512z`. -/
def route12r73882 : Chain :=
  ⟨⟨174310190866, 417942208512⟩, 18,
    [⟨⟨147074223538, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨64486514971, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨20403936379, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r73882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174310190866 417942208512 :=
  path (face J) hinv route12r73882 (by decide +kernel)

/-- Row (2,12), `t = 73927 + 177147z`: buyer `174416359186 + 417942208512z`. -/
def route12r73927 : Chain :=
  ⟨⟨174416359186, 417942208512⟩, 18,
    [⟨⟨147163803058, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨129051584443, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨108887274379, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r73927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174416359186 417942208512 :=
  path (face J) hinv route12r73927 (by decide +kernel)

/-- Row (2,12), `t = 73951 + 177147z`: buyer `174472982290 + 417942208512z`. -/
def route12r73951 : Chain :=
  ⟨⟨174472982290, 417942208512⟩, 18,
    [⟨⟨68927597938, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨61268975947, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64546740082, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨163383935860, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r73951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174472982290 417942208512 :=
  path (face J) hinv route12r73951 (by decide +kernel)

/-- Row (2,12), `t = 74315 + 177147z`: buyer `175331766034 + 417942208512z`. -/
def route12r74315 : Chain :=
  ⟨⟨175331766034, 417942208512⟩, 18,
    [⟨⟨32432224699, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16216112242, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8108056180, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨164188137556, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r74315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175331766034 417942208512 :=
  path (face J) hinv route12r74315 (by decide +kernel)

/-- Row (2,12), `t = 74548 + 177147z`: buyer `175881482002 + 417942208512z`. -/
def route12r74548 : Chain :=
  ⟨⟨175881482002, 417942208512⟩, 18,
    [⟨⟨148400000434, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨54900971668, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨32533909138, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r74548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175881482002 417942208512 :=
  path (face J) hinv route12r74548 (by decide +kernel)

/-- Row (2,12), `t = 74566 + 177147z`: buyer `175923949330 + 417942208512z`. -/
def route12r74566 : Chain :=
  ⟨⟨175923949330, 417942208512⟩, 18,
    [⟨⟨148435832242, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨65083529170, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨54914227732, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1287052210, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨73218970324, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r74566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175923949330 417942208512 :=
  path (face J) hinv route12r74566 (by decide +kernel)

/-- Row (2,12), `t = 74672 + 177147z`: buyer `176174034706 + 417942208512z`. -/
def route12r74672 : Chain :=
  ⟨⟨176174034706, 417942208512⟩, 18,
    [⟨⟨148646841778, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨130352097835, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨32588024491, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨130352097844, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r74672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176174034706 417942208512 :=
  path (face J) hinv route12r74672 (by decide +kernel)

/-- Row (2,12), `t = 74690 + 177147z`: buyer `176216502034 + 417942208512z`. -/
def route12r74690 : Chain :=
  ⟨⟨176216502034, 417942208512⟩, 18,
    [⟨⟨16297939954, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24446909899, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨130383519643, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r74690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176216502034 417942208512 :=
  path (face J) hinv route12r74690 (by decide +kernel)

/-- Row (2,12), `t = 74746 + 177147z`: buyer `176348622610 + 417942208512z`. -/
def route12r74746 : Chain :=
  ⟨⟨176348622610, 417942208512⟩, 18,
    [⟨⟨148794150322, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨130481276347, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨110093576923, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r74746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176348622610 417942208512 :=
  path (face J) hinv route12r74746 (by decide +kernel)

/-- Row (2,12), `t = 74789 + 177147z`: buyer `176450072338 + 417942208512z`. -/
def route12r74789 : Chain :=
  ⟨⟨176450072338, 417942208512⟩, 18,
    [⟨⟨148879748530, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨32639084884, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8159771179, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨172314523, 408146688⟩, true, 8, 8⟩,
     ⟨⟨46472447035, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r74789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176450072338 417942208512 :=
  path (face J) hinv route12r74789 (by decide +kernel)

/-- Row (2,12), `t = 74917 + 177147z`: buyer `176752062226 + 417942208512z`. -/
def route12r74917 : Chain :=
  ⟨⟨176752062226, 417942208512⟩, 18,
    [⟨⟨130779783451, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨41379540859, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r74917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176752062226 417942208512 :=
  path (face J) hinv route12r74917 (by decide +kernel)

/-- Row (2,12), `t = 74930 + 177147z`: buyer `176782733074 + 417942208512z`. -/
def route12r74930 : Chain :=
  ⟨⟨176782733074, 417942208512⟩, 18,
    [⟨⟨32700619243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨143703892, 339738624⟩, true, 22, 22⟩,
     ⟨⟨98101857844, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨73576393300, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r74930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176782733074 417942208512 :=
  path (face J) hinv route12r74930 (by decide +kernel)

/-- Row (2,12), `t = 74963 + 177147z`: buyer `176860589842 + 417942208512z`. -/
def route12r74963 : Chain :=
  ⟨⟨176860589842, 417942208512⟩, 18,
    [⟨⟨130860083611, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r74963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176860589842 417942208512 :=
  path (face J) hinv route12r74963 (by decide +kernel)

/-- Row (2,12), `t = 74977 + 177147z`: buyer `176893619986 + 417942208512z`. -/
def route12r74977 : Chain :=
  ⟨⟨176893619986, 417942208512⟩, 18,
    [⟨⟨24540848020, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13804227019, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨6902113492, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨65442261394, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r74977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176893619986 417942208512 :=
  path (face J) hinv route12r74977 (by decide +kernel)

/-- Row (2,12), `t = 75094 + 177147z`: buyer `177169657618 + 417942208512z`. -/
def route12r75094 : Chain :=
  ⟨⟨177169657618, 417942208512⟩, 18,
    [⟨⟨98316573364, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨32772191122, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r75094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177169657618 417942208512 :=
  path (face J) hinv route12r75094 (by decide +kernel)

/-- Row (2,12), `t = 75367 + 177147z`: buyer `177813745426 + 417942208512z`. -/
def route12r75367 : Chain :=
  ⟨⟨177813745426, 417942208512⟩, 18,
    [⟨⟨41628092203, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨46831603771, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨70247405332, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨32891332114, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r75367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177813745426 417942208512 :=
  path (face J) hinv route12r75367 (by decide +kernel)

/-- Row (2,12), `t = 75523 + 177147z`: buyer `178181795602 + 417942208512z`. -/
def route12r75523 : Chain :=
  ⟨⟨178181795602, 417942208512⟩, 18,
    [⟨⟨24719559508, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨162946315, 382205952⟩, false, 19, 19⟩,
     ⟨⟨65918825362, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r75523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178181795602 417942208512 :=
  path (face J) hinv route12r75523 (by decide +kernel)

/-- Row (2,12), `t = 75560 + 177147z`: buyer `178269089554 + 417942208512z`. -/
def route12r75560 : Chain :=
  ⟨⟨178269089554, 417942208512⟩, 18,
    [⟨⟨131902239979, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r75560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178269089554 417942208512 :=
  path (face J) hinv route12r75560 (by decide +kernel)

/-- Row (2,12), `t = 75803 + 177147z`: buyer `178842398482 + 417942208512z`. -/
def route12r75803 : Chain :=
  ⟨⟨178842398482, 417942208512⟩, 18,
    [⟨⟨83737821691, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨15700841515, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨35326893556, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨66163217140, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r75803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178842398482 417942208512 :=
  path (face J) hinv route12r75803 (by decide +kernel)

/-- Row (2,12), `t = 75839 + 177147z`: buyer `178927333138 + 417942208512z`. -/
def route12r75839 : Chain :=
  ⟨⟨178927333138, 417942208512⟩, 18,
    [⟨⟨11781223579, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨74468968795, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨167555179828, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨66194638939, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r75839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178927333138 417942208512 :=
  path (face J) hinv route12r75839 (by decide +kernel)

/-- Row (2,12), `t = 75862 + 177147z`: buyer `178981596946 + 417942208512z`. -/
def route12r75862 : Chain :=
  ⟨⟨178981596946, 417942208512⟩, 18,
    [⟨⟨151015722418, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨55868664916, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨2327861035, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨11784796507, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨66214713979, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r75862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178981596946 417942208512 :=
  path (face J) hinv route12r75862 (by decide +kernel)

/-- Row (2,12), `t = 75866 + 177147z`: buyer `178991034130 + 417942208512z`. -/
def route12r75866 : Chain :=
  ⟨⟨178991034130, 417942208512⟩, 18,
    [⟨⟨17678126827, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨11785417867, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨132436410580, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r75866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178991034130 417942208512 :=
  path (face J) hinv route12r75866 (by decide +kernel)

/-- Row (2,12), `t = 76030 + 177147z`: buyer `179377958674 + 417942208512z`. -/
def route12r76030 : Chain :=
  ⟨⟨179377958674, 417942208512⟩, 18,
    [⟨⟨151350152626, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨66361349044, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6999048532, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨31495718395, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r76030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179377958674 417942208512 :=
  path (face J) hinv route12r76030 (by decide +kernel)

/-- Row (2,12), `t = 76135 + 177147z`: buyer `179625684754 + 417942208512z`. -/
def route12r76135 : Chain :=
  ⟨⟨179625684754, 417942208512⟩, 18,
    [⟨⟨21026143252, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1108800523, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨66452995963, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r76135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179625684754 417942208512 :=
  path (face J) hinv route12r76135 (by decide +kernel)

/-- Row (2,12), `t = 76147 + 177147z`: buyer `179653996306 + 417942208512z`. -/
def route12r76147 : Chain :=
  ⟨⟨179653996306, 417942208512⟩, 18,
    [⟨⟨31544185906, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨16615867474, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r76147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179653996306 417942208512 :=
  path (face J) hinv route12r76147 (by decide +kernel)

/-- Row (2,12), `t = 76249 + 177147z`: buyer `179894644498 + 417942208512z`. -/
def route12r76249 : Chain :=
  ⟨⟨179894644498, 417942208512⟩, 18,
    [⟨⟨33276249163, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16638124555, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15793219819, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨133104996658, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r76249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179894644498 417942208512 :=
  path (face J) hinv route12r76249 (by decide +kernel)

/-- Row (2,12), `t = 76487 + 177147z`: buyer `180456156946 + 417942208512z`. -/
def route12r76487 : Chain :=
  ⟨⟨180456156946, 417942208512⟩, 18,
    [⟨⟨66760231339, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r76487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180456156946 417942208512 :=
  path (face J) hinv route12r76487 (by decide +kernel)

/-- Row (2,12), `t = 76605 + 177147z`: buyer `180734553874 + 417942208512z`. -/
def route12r76605 : Chain :=
  ⟨⟨180734553874, 417942208512⟩, 18,
    [⟨⟨5020404274, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨71401305259, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨66863225035, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨25073709364, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨40163234194, 92876046336⟩, false, 19, 19⟩], 18⟩

theorem row12r76605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180734553874 417942208512 :=
  path (face J) hinv route12r76605 (by decide +kernel)

/-- Row (2,12), `t = 76681 + 177147z`: buyer `180913860370 + 417942208512z`. -/
def route12r76681 : Chain :=
  ⟨⟨180913860370, 417942208512⟩, 18,
    [⟨⟨42353862139, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨16732389979, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨66929559931, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨128795121298, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r76681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180913860370 417942208512 :=
  path (face J) hinv route12r76681 (by decide +kernel)

/-- Row (2,12), `t = 76806 + 177147z`: buyer `181208772370 + 417942208512z`. -/
def route12r76806 : Chain :=
  ⟨⟨181208772370, 417942208512⟩, 18,
    [⟨⟨21211452091, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨143177302027, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨67038663403, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨84845808370, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r76806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181208772370 417942208512 :=
  path (face J) hinv route12r76806 (by decide +kernel)

/-- Row (2,12), `t = 76816 + 177147z`: buyer `181232365330 + 417942208512z`. -/
def route12r76816 : Chain :=
  ⟨⟨181232365330, 417942208512⟩, 18,
    [⟨⟨67047391675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨56571236731, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r76816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181232365330 417942208512 :=
  path (face J) hinv route12r76816 (by decide +kernel)

/-- Row (2,12), `t = 76817 + 177147z`: buyer `181234724626 + 417942208512z`. -/
def route12r76817 : Chain :=
  ⟨⟨181234724626, 417942208512⟩, 18,
    [⟨⟨42428979883, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25143099058, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨56571973138, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨67048264459, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨169715919538, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r76817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181234724626 417942208512 :=
  path (face J) hinv route12r76817 (by decide +kernel)

/-- Row (2,12), `t = 76864 + 177147z`: buyer `181345611538 + 417942208512z`. -/
def route12r76864 : Chain :=
  ⟨⟨181345611538, 417942208512⟩, 18,
    [⟨⟨153010359730, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨95523614299, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨8386160923, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1119417355, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨33544643707, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r76864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181345611538 417942208512 :=
  path (face J) hinv route12r76864 (by decide +kernel)

/-- Row (2,12), `t = 76865 + 177147z`: buyer `181347970834 + 417942208512z`. -/
def route12r76865 : Chain :=
  ⟨⟨181347970834, 417942208512⟩, 18,
    [⟨⟨63683238034, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨7960404754, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨67090160242, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r76865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181347970834 417942208512 :=
  path (face J) hinv route12r76865 (by decide +kernel)

/-- Row (2,12), `t = 77068 + 177147z`: buyer `181826907922 + 417942208512z`. -/
def route12r77068 : Chain :=
  ⟨⟨181826907922, 417942208512⟩, 18,
    [⟨⟨28378410868, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨134534688562, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r77068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181826907922 417942208512 :=
  path (face J) hinv route12r77068 (by decide +kernel)

/-- Row (2,12), `t = 77101 + 177147z`: buyer `181904764690 + 417942208512z`. -/
def route12r77101 : Chain :=
  ⟨⟨181904764690, 417942208512⟩, 18,
    [⟨⟨107795416114, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨134592295195, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r77101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181904764690 417942208512 :=
  path (face J) hinv route12r77101 (by decide +kernel)

/-- Row (2,12), `t = 77104 + 177147z`: buyer `181911842578 + 417942208512z`. -/
def route12r77104 : Chain :=
  ⟨⟨181911842578, 417942208512⟩, 18,
    [⟨⟨134597532178, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨127762501042, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨42587500411, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r77104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181911842578 417942208512 :=
  path (face J) hinv route12r77104 (by decide +kernel)

/-- Row (2,12), `t = 77249 + 177147z`: buyer `182253940498 + 417942208512z`. -/
def route12r77249 : Chain :=
  ⟨⟨182253940498, 417942208512⟩, 18,
    [⟨⟨42667589179, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨134850652219, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r77249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182253940498 417942208512 :=
  path (face J) hinv route12r77249 (by decide +kernel)

/-- Row (2,12), `t = 77329 + 177147z`: buyer `182442684178 + 417942208512z`. -/
def route12r77329 : Chain :=
  ⟨⟨182442684178, 417942208512⟩, 18,
    [⟨⟨50621364244, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1334743003, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨75932046379, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨67495152331, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r77329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182442684178 417942208512 :=
  path (face J) hinv route12r77329 (by decide +kernel)

/-- Row (2,12), `t = 77356 + 177147z`: buyer `182506385170 + 417942208512z`. -/
def route12r77356 : Chain :=
  ⟨⟨182506385170, 417942208512⟩, 18,
    [⟨⟨128180067499, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨67518718516, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨135037437364, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r77356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182506385170 417942208512 :=
  path (face J) hinv route12r77356 (by decide +kernel)

/-- Row (2,12), `t = 77374 + 177147z`: buyer `182548852498 + 417942208512z`. -/
def route12r77374 : Chain :=
  ⟨⟨182548852498, 417942208512⟩, 18,
    [⟨⟨135068859163, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r77374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182548852498 417942208512 :=
  path (face J) hinv route12r77374 (by decide +kernel)

/-- Row (2,12), `t = 77524 + 177147z`: buyer `182902746898 + 417942208512z`. -/
def route12r77524 : Chain :=
  ⟨⟨182902746898, 417942208512⟩, 18,
    [⟨⟨54193406482, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨135330707476, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3568290139, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨564514651, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨32114611252, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r77524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182902746898 417942208512 :=
  path (face J) hinv route12r77524 (by decide +kernel)

/-- Row (2,12), `t = 77647 + 177147z`: buyer `183192940306 + 417942208512z`. -/
def route12r77647 : Chain :=
  ⟨⟨183192940306, 417942208512⟩, 18,
    [⟨⟨114366450763, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨85774838068, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨135545423131, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r77647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183192940306 417942208512 :=
  path (face J) hinv route12r77647 (by decide +kernel)

/-- Row (2,12), `t = 78152 + 177147z`: buyer `184384384786 + 417942208512z`. -/
def route12r78152 : Chain :=
  ⟨⟨184384384786, 417942208512⟩, 18,
    [⟨⟨136426979179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2131671538, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨43166348884, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r78152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184384384786 417942208512 :=
  path (face J) hinv route12r78152 (by decide +kernel)

/-- Row (2,12), `t = 78191 + 177147z`: buyer `184476397330 + 417942208512z`. -/
def route12r78191 : Chain :=
  ⟨⟨184476397330, 417942208512⟩, 18,
    [⟨⟨68247529876, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7197981643, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨48586376251, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r78191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184476397330 417942208512 :=
  path (face J) hinv route12r78191 (by decide +kernel)

/-- Row (2,12), `t = 78325 + 177147z`: buyer `184792542994 + 417942208512z`. -/
def route12r78325 : Chain :=
  ⟨⟨184792542994, 417942208512⟩, 18,
    [⟨⟨73004461426, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨43261902964, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨68364488827, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨173047612276, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r78325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184792542994 417942208512 :=
  path (face J) hinv route12r78325 (by decide +kernel)

/-- Row (2,12), `t = 78434 + 177147z`: buyer `185049706258 + 417942208512z`. -/
def route12r78434 : Chain :=
  ⟨⟨185049706258, 417942208512⟩, 18,
    [⟨⟨68459627026, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41122156978, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨2284564267, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨48737371195, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r78434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185049706258 417942208512 :=
  path (face J) hinv route12r78434 (by decide +kernel)

/-- Row (2,12), `t = 78625 + 177147z`: buyer `185500331794 + 417942208512z`. -/
def route12r78625 : Chain :=
  ⟨⟨185500331794, 417942208512⟩, 18,
    [⟨⟨68626337131, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r78625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185500331794 417942208512 :=
  path (face J) hinv route12r78625 (by decide +kernel)

/-- Row (2,12), `t = 78698 + 177147z`: buyer `185672560402 + 417942208512z`. -/
def route12r78698 : Chain :=
  ⟨⟨185672560402, 417942208512⟩, 18,
    [⟨⟨14489308171, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨137380107124, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r78698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185672560402 417942208512 :=
  path (face J) hinv route12r78698 (by decide +kernel)

/-- Row (2,12), `t = 78841 + 177147z`: buyer `186009939730 + 417942208512z`. -/
def route12r78841 : Chain :=
  ⟨⟨186009939730, 417942208512⟩, 18,
    [⟨⟨32660181460, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨137629735867, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r78841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186009939730 417942208512 :=
  path (face J) hinv route12r78841 (by decide +kernel)

/-- Row (2,12), `t = 78868 + 177147z`: buyer `186073640722 + 417942208512z`. -/
def route12r78868 : Chain :=
  ⟨⟨186073640722, 417942208512⟩, 18,
    [⟨⟨156999634354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨154886477131, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨181712539, 408146688⟩, false, 8, 8⟩,
     ⟨⟨12907206379, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17209608571, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r78868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186073640722 417942208512 :=
  path (face J) hinv route12r78868 (by decide +kernel)

/-- Row (2,12), `t = 78971 + 177147z`: buyer `186316648210 + 417942208512z`. -/
def route12r78971 : Chain :=
  ⟨⟨186316648210, 417942208512⟩, 18,
    [⟨⟨157204671922, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨137856671083, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨137856671092, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r78971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186316648210 417942208512 :=
  path (face J) hinv route12r78971 (by decide +kernel)

/-- Row (2,12), `t = 79003 + 177147z`: buyer `186392145682 + 417942208512z`. -/
def route12r79003 : Chain :=
  ⟨⟨186392145682, 417942208512⟩, 18,
    [⟨⟨29090924731, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨68956265611, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12272733874, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨68956266034, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r79003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186392145682 417942208512 :=
  path (face J) hinv route12r79003 (by decide +kernel)

/-- Row (2,12), `t = 79183 + 177147z`: buyer `186816818962 + 417942208512z`. -/
def route12r79183 : Chain :=
  ⟨⟨186816818962, 417942208512⟩, 18,
    [⟨⟨157626690994, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨34556687515, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19438136596, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨116628820372, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r79183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186816818962 417942208512 :=
  path (face J) hinv route12r79183 (by decide +kernel)

/-- Row (2,12), `t = 79217 + 177147z`: buyer `186897035026 + 417942208512z`. -/
def route12r79217 : Chain :=
  ⟨⟨186897035026, 417942208512⟩, 18,
    [⟨⟨36917932843, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨131263760818, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨41532674482, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨69143051179, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r79217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186897035026 417942208512 :=
  path (face J) hinv route12r79217 (by decide +kernel)

/-- Row (2,12), `t = 79232 + 177147z`: buyer `186932424466 + 417942208512z`. -/
def route12r79232 : Chain :=
  ⟨⟨186932424466, 417942208512⟩, 18,
    [⟨⟨34578071794, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69156143380, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨155601323092, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r79232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186932424466 417942208512 :=
  path (face J) hinv route12r79232 (by decide +kernel)

/-- Row (2,12), `t = 79306 + 177147z`: buyer `187107012370 + 417942208512z`. -/
def route12r79306 : Chain :=
  ⟨⟨187107012370, 417942208512⟩, 18,
    [⟨⟨43803745003, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨58404993355, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨69220732852, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r79306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187107012370 417942208512 :=
  path (face J) hinv route12r79306 (by decide +kernel)

/-- Row (2,12), `t = 79342 + 177147z`: buyer `187191947026 + 417942208512z`. -/
def route12r79342 : Chain :=
  ⟨⟨187191947026, 417942208512⟩, 18,
    [⟨⟨157943205298, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨58431505483, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨77908674034, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨69252154651, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r79342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187191947026 417942208512 :=
  path (face J) hinv route12r79342 (by decide +kernel)

/-- Row (2,12), `t = 79369 + 177147z`: buyer `187255648018 + 417942208512z`. -/
def route12r79369 : Chain :=
  ⟨⟨187255648018, 417942208512⟩, 18,
    [⟨⟨19483796530, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨138551442004, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187255648018 417942208512 :=
  path (face J) hinv route12r79369 (by decide +kernel)

/-- Row (2,12), `t = 79387 + 177147z`: buyer `187298115346 + 417942208512z`. -/
def route12r79387 : Chain :=
  ⟨⟨187298115346, 417942208512⟩, 18,
    [⟨⟨34645715947, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨578080603, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨138582863803, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187298115346 417942208512 :=
  path (face J) hinv route12r79387 (by decide +kernel)

/-- Row (2,12), `t = 79414 + 177147z`: buyer `187361816338 + 417942208512z`. -/
def route12r79414 : Chain :=
  ⟨⟨187361816338, 417942208512⟩, 18,
    [⟨⟨17328749563, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨74019483028, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨155958746068, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r79414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187361816338 417942208512 :=
  path (face J) hinv route12r79414 (by decide +kernel)

/-- Row (2,12), `t = 79525 + 177147z`: buyer `187623698194 + 417942208512z`. -/
def route12r79525 : Chain :=
  ⟨⟨187623698194, 417942208512⟩, 18,
    [⟨⟨21962353330, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨19522091890, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨34705941067, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r79525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187623698194 417942208512 :=
  path (face J) hinv route12r79525 (by decide +kernel)

/-- Row (2,12), `t = 79579 + 177147z`: buyer `187751100178 + 417942208512z`. -/
def route12r79579 : Chain :=
  ⟨⟨187751100178, 417942208512⟩, 18,
    [⟨⟨21977266411, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1220959243, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨69459014836, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r79579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187751100178 417942208512 :=
  path (face J) hinv route12r79579 (by decide +kernel)

/-- Row (2,12), `t = 79642 + 177147z`: buyer `187899735826 + 417942208512z`. -/
def route12r79642 : Chain :=
  ⟨⟨187899735826, 417942208512⟩, 18,
    [⟨⟨139028005963, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨114555547, 254803968⟩, true, 20, 20⟩,
     ⟨⟨139028005972, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187899735826 417942208512 :=
  path (face J) hinv route12r79642 (by decide +kernel)

/-- Row (2,12), `t = 79660 + 177147z`: buyer `187942203154 + 417942208512z`. -/
def route12r79660 : Chain :=
  ⟨⟨187942203154, 417942208512⟩, 18,
    [⟨⟨29332848043, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨139059427771, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187942203154 417942208512 :=
  path (face J) hinv route12r79660 (by decide +kernel)

/-- Row (2,12), `t = 79703 + 177147z`: buyer `188043652882 + 417942208512z`. -/
def route12r79703 : Chain :=
  ⟨⟨188043652882, 417942208512⟩, 18,
    [⟨⟨37144425259, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨54410779, 120932352⟩, true, 11, 11⟩,
     ⟨⟨611430868, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨34783622740, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r79703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188043652882 417942208512 :=
  path (face J) hinv route12r79703 (by decide +kernel)

/-- Row (2,12), `t = 79790 + 177147z`: buyer `188248911634 + 417942208512z`. -/
def route12r79790 : Chain :=
  ⟨⟨188248911634, 417942208512⟩, 18,
    [⟨⟨4131663355, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨39174289588, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨139286362996, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188248911634 417942208512 :=
  path (face J) hinv route12r79790 (by decide +kernel)

/-- Row (2,12), `t = 79795 + 177147z`: buyer `188260708114 + 417942208512z`. -/
def route12r79795 : Chain :=
  ⟨⟨188260708114, 417942208512⟩, 18,
    [⟨⟨139295091259, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨24791533579, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨19588372210, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r79795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188260708114 417942208512 :=
  path (face J) hinv route12r79795 (by decide +kernel)

/-- Row (2,12), `t = 79865 + 177147z`: buyer `188425858834 + 417942208512z`. -/
def route12r79865 : Chain :=
  ⟨⟨188425858834, 417942208512⟩, 18,
    [⟨⟨69708643579, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r79865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188425858834 417942208512 :=
  path (face J) hinv route12r79865 (by decide +kernel)

/-- Row (2,12), `t = 79892 + 177147z`: buyer `188489559826 + 417942208512z`. -/
def route12r79892 : Chain :=
  ⟨⟨188489559826, 417942208512⟩, 18,
    [⟨⟨159038066098, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨139464419851, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨49643340859, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r79892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188489559826 417942208512 :=
  path (face J) hinv route12r79892 (by decide +kernel)

/-- Row (2,12), `t = 79915 + 177147z`: buyer `188543823634 + 417942208512z`. -/
def route12r79915 : Chain :=
  ⟨⟨188543823634, 417942208512⟩, 18,
    [⟨⟨49657632562, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13078553428, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨272469844, 603979776⟩, false, 26, 26⟩,
     ⟨⟨49657632715, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨139504569940, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r79915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188543823634 417942208512 :=
  path (face J) hinv route12r79915 (by decide +kernel)

/-- Row (2,12), `t = 80161 + 177147z`: buyer `189124210450 + 417942208512z`. -/
def route12r80161 : Chain :=
  ⟨⟨189124210450, 417942208512⟩, 18,
    [⟨⟨69967000603, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r80161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189124210450 417942208512 :=
  path (face J) hinv route12r80161 (by decide +kernel)

/-- Row (2,12), `t = 80597 + 177147z`: buyer `190152863506 + 417942208512z`. -/
def route12r80597 : Chain :=
  ⟨⟨190152863506, 417942208512⟩, 18,
    [⟨⟨35173776754, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35173776763, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨33387608395, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨89033622418, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r80597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190152863506 417942208512 :=
  path (face J) hinv route12r80597 (by decide +kernel)

/-- Row (2,12), `t = 80707 + 177147z`: buyer `190412386066 + 417942208512z`. -/
def route12r80707 : Chain :=
  ⟨⟨190412386066, 417942208512⟩, 18,
    [⟨⟨160660450738, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨89155136404, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨22288784050, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨70443564571, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r80707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190412386066 417942208512 :=
  path (face J) hinv route12r80707 (by decide +kernel)

/-- Row (2,12), `t = 80785 + 177147z`: buyer `190596411154 + 417942208512z`. -/
def route12r80785 : Chain :=
  ⟨⟨190596411154, 417942208512⟩, 18,
    [⟨⟨160815721906, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨141023290267, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨70511645035, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨178482602260, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨79325600779, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r80785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190596411154 417942208512 :=
  path (face J) hinv route12r80785 (by decide +kernel)

/-- Row (2,12), `t = 80872 + 177147z`: buyer `190801669906 + 417942208512z`. -/
def route12r80872 : Chain :=
  ⟨⟨190801669906, 417942208512⟩, 18,
    [⟨⟨50252291659, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨59558271643, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨89337406996, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨8823447604, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨105881371732, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r80872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190801669906 417942208512 :=
  path (face J) hinv route12r80872 (by decide +kernel)

/-- Row (2,12), `t = 80877 + 177147z`: buyer `190813466386 + 417942208512z`. -/
def route12r80877 : Chain :=
  ⟨⟨190813466386, 417942208512⟩, 18,
    [⟨⟨141183890587, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r80877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190813466386 417942208512 :=
  path (face J) hinv route12r80877 (by decide +kernel)

/-- Row (2,12), `t = 80969 + 177147z`: buyer `191030521618 + 417942208512z`. -/
def route12r80969 : Chain :=
  ⟨⟨191030521618, 417942208512⟩, 18,
    [⟨⟨53004184075, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨67083420466, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨141344490898, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r80969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191030521618 417942208512 :=
  path (face J) hinv route12r80969 (by decide +kernel)

/-- Row (2,12), `t = 81127 + 177147z`: buyer `191403290386 + 417942208512z`. -/
def route12r81127 : Chain :=
  ⟨⟨191403290386, 417942208512⟩, 18,
    [⟨⟨141620304475, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r81127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191403290386 417942208512 :=
  path (face J) hinv route12r81127 (by decide +kernel)

/-- Row (2,12), `t = 81201 + 177147z`: buyer `191577878290 + 417942208512z`. -/
def route12r81201 : Chain :=
  ⟨⟨191577878290, 417942208512⟩, 18,
    [⟨⟨170291447371, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨141749482987, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r81201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191577878290 417942208512 :=
  path (face J) hinv route12r81201 (by decide +kernel)

/-- Row (2,12), `t = 81554 + 177147z`: buyer `192410709778 + 417942208512z`. -/
def route12r81554 : Chain :=
  ⟨⟨192410709778, 417942208512⟩, 18,
    [⟨⟨40040352955, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17795712331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16892023915, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨35591424850, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r81554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192410709778 417942208512 :=
  path (face J) hinv route12r81554 (by decide +kernel)

/-- Row (2,12), `t = 81640 + 177147z`: buyer `192613609234 + 417942208512z`. -/
def route12r81640 : Chain :=
  ⟨⟨192613609234, 417942208512⟩, 18,
    [⟨⟨50729510251, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨35628956308, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨67639347019, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨142515825778, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r81640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192613609234 417942208512 :=
  path (face J) hinv route12r81640 (by decide +kernel)

/-- Row (2,12), `t = 81673 + 177147z`: buyer `192691466002 + 417942208512z`. -/
def route12r81673 : Chain :=
  ⟨⟨192691466002, 417942208512⟩, 18,
    [⟨⟨38062511803, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨71286716116, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨396484498, 859963392⟩, false, 17, 17⟩,
     ⟨⟨142573432411, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r81673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192691466002 417942208512 :=
  path (face J) hinv route12r81673 (by decide +kernel)

/-- Row (2,12), `t = 81678 + 177147z`: buyer `192703262482 + 417942208512z`. -/
def route12r81678 : Chain :=
  ⟨⟨192703262482, 417942208512⟩, 18,
    [⟨⟨171291788875, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨142582160530, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨17822770066, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨180455547124, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r81678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192703262482 417942208512 :=
  path (face J) hinv route12r81678 (by decide +kernel)

/-- Row (2,12), `t = 81784 + 177147z`: buyer `192953347858 + 417942208512z`. -/
def route12r81784 : Chain :=
  ⟨⟨192953347858, 417942208512⟩, 18,
    [⟨⟨80306550100, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨53537700052, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨71383600180, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8922950011, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r81784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192953347858 417942208512 :=
  path (face J) hinv route12r81784 (by decide +kernel)

/-- Row (2,12), `t = 81901 + 177147z`: buyer `193229385490 + 417942208512z`. -/
def route12r81901 : Chain :=
  ⟨⟨193229385490, 417942208512⟩, 18,
    [⟨⟨160842872116, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨71485720939, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r81901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193229385490 417942208512 :=
  path (face J) hinv route12r81901 (by decide +kernel)

/-- Row (2,12), `t = 81913 + 177147z`: buyer `193257697042 + 417942208512z`. -/
def route12r81913 : Chain :=
  ⟨⟨193257697042, 417942208512⟩, 18,
    [⟨⟨35748097435, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨142992389746, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r81913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193257697042 417942208512 :=
  path (face J) hinv route12r81913 (by decide +kernel)

/-- Row (2,12), `t = 82020 + 177147z`: buyer `193510141714 + 417942208512z`. -/
def route12r82020 : Chain :=
  ⟨⟨193510141714, 417942208512⟩, 18,
    [⟨⟨143179174891, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r82020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193510141714 417942208512 :=
  path (face J) hinv route12r82020 (by decide +kernel)

/-- Row (2,12), `t = 82049 + 177147z`: buyer `193578561298 + 417942208512z`. -/
def route12r82049 : Chain :=
  ⟨⟨193578561298, 417942208512⟩, 18,
    [⟨⟨38237740498, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨172069832242, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨71614899442, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨90637607188, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨896197042, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨71614899451, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r82049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193578561298 417942208512 :=
  path (face J) hinv route12r82049 (by decide +kernel)

/-- Row (2,12), `t = 82081 + 177147z`: buyer `193654058770 + 417942208512z`. -/
def route12r82081 : Chain :=
  ⟨⟨193654058770, 417942208512⟩, 18,
    [⟨⟨143285659867, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨17001179371, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨26866061227, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r82081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193654058770 417942208512 :=
  path (face J) hinv route12r82081 (by decide +kernel)

/-- Row (2,12), `t = 82100 + 177147z`: buyer `193698885394 + 417942208512z`. -/
def route12r82100 : Chain :=
  ⟨⟨193698885394, 417942208512⟩, 18,
    [⟨⟨102030688603, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨60462630100, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨120925260658, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨35829706834, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r82100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193698885394 417942208512 :=
  path (face J) hinv route12r82100 (by decide +kernel)

/-- Row (2,12), `t = 82114 + 177147z`: buyer `193731915538 + 417942208512z`. -/
def route12r82114 : Chain :=
  ⟨⟨193731915538, 417942208512⟩, 18,
    [⟨⟨35835816628, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45354705355, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨161261174827, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r82114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193731915538 417942208512 :=
  path (face J) hinv route12r82114 (by decide +kernel)

/-- Row (2,12), `t = 82186 + 177147z`: buyer `193901784850 + 417942208512z`. -/
def route12r82186 : Chain :=
  ⟨⟨193901784850, 417942208512⟩, 18,
    [⟨⟨35867238427, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r82186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193901784850 417942208512 :=
  path (face J) hinv route12r82186 (by decide +kernel)

/-- Row (2,12), `t = 82219 + 177147z`: buyer `193979641618 + 417942208512z`. -/
def route12r82219 : Chain :=
  ⟨⟨193979641618, 417942208512⟩, 18,
    [⟨⟨143526560347, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r82219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193979641618 417942208512 :=
  path (face J) hinv route12r82219 (by decide +kernel)

/-- Row (2,12), `t = 82242 + 177147z`: buyer `194033905426 + 417942208512z`. -/
def route12r82242 : Chain :=
  ⟨⟨194033905426, 417942208512⟩, 18,
    [⟨⟨163716107698, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨45425404468, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨143566710283, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨143566710427, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨68138106706, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r82242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194033905426 417942208512 :=
  path (face J) hinv route12r82242 (by decide +kernel)

/-- Row (2,12), `t = 82263 + 177147z`: buyer `194083450642 + 417942208512z`. -/
def route12r82263 : Chain :=
  ⟨⟨194083450642, 417942208512⟩, 18,
    [⟨⟨172518622795, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨26925631723, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨107702526898, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨71801684596, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r82263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194083450642 417942208512 :=
  path (face J) hinv route12r82263 (by decide +kernel)

/-- Row (2,12), `t = 82270 + 177147z`: buyer `194099965714 + 417942208512z`. -/
def route12r82270 : Chain :=
  ⟨⟨194099965714, 417942208512⟩, 18,
    [⟨⟨143615588779, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r82270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194099965714 417942208512 :=
  path (face J) hinv route12r82270 (by decide +kernel)

/-- Row (2,12), `t = 82334 + 177147z`: buyer `194250960658 + 417942208512z`. -/
def route12r82334 : Chain :=
  ⟨⟨194250960658, 417942208512⟩, 18,
    [⟨⟨17965913842, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨53897741515, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨143727310738, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r82334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194250960658 417942208512 :=
  path (face J) hinv route12r82334 (by decide +kernel)

/-- Row (2,12), `t = 82387 + 177147z`: buyer `194376003346 + 417942208512z`. -/
def route12r82387 : Chain :=
  ⟨⟨194376003346, 417942208512⟩, 18,
    [⟨⟨164004752818, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨45505493236, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35954957620, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r82387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194376003346 417942208512 :=
  path (face J) hinv route12r82387 (by decide +kernel)

/-- Row (2,12), `t = 82414 + 177147z`: buyer `194439704338 + 417942208512z`. -/
def route12r82414 : Chain :=
  ⟨⟨194439704338, 417942208512⟩, 18,
    [⟨⟨164058500530, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨71933481586, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨143866963378, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨60693875092, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r82414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194439704338 417942208512 :=
  path (face J) hinv route12r82414 (by decide +kernel)

/-- Row (2,12), `t = 82459 + 177147z`: buyer `194545872658 + 417942208512z`. -/
def route12r82459 : Chain :=
  ⟨⟨194545872658, 417942208512⟩, 18,
    [⟨⟨136635784363, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨35986379419, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r82459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194545872658 417942208512 :=
  path (face J) hinv route12r82459 (by decide +kernel)

/-- Row (2,12), `t = 82490 + 177147z`: buyer `194619010834 + 417942208512z`. -/
def route12r82490 : Chain :=
  ⟨⟨194619010834, 417942208512⟩, 18,
    [⟨⟨71999816491, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨107999724619, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨121499690347, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r82490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194619010834 417942208512 :=
  path (face J) hinv route12r82490 (by decide +kernel)

/-- Row (2,12), `t = 82720 + 177147z`: buyer `195161648914 + 417942208512z`. -/
def route12r82720 : Chain :=
  ⟨⟨195161648914, 417942208512⟩, 18,
    [⟨⟨60919228315, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨72200566891, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r82720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195161648914 417942208512 :=
  path (face J) hinv route12r82720 (by decide +kernel)

/-- Row (2,12), `t = 82816 + 177147z`: buyer `195388141330 + 417942208512z`. -/
def route12r82816 : Chain :=
  ⟨⟨195388141330, 417942208512⟩, 18,
    [⟨⟨144568716715, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r82816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195388141330 417942208512 :=
  path (face J) hinv route12r82816 (by decide +kernel)

/-- Row (2,12), `t = 82841 + 177147z`: buyer `195447123730 + 417942208512z`. -/
def route12r82841 : Chain :=
  ⟨⟨195447123730, 417942208512⟩, 18,
    [⟨⟨183025015723, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨357470731, 764411904⟩, true, 20, 20⟩,
     ⟨⟨36153089524, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨162688902868, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r82841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195447123730 417942208512 :=
  path (face J) hinv route12r82841 (by decide +kernel)

/-- Row (2,12), `t = 82933 + 177147z`: buyer `195664178962 + 417942208512z`. -/
def route12r82933 : Chain :=
  ⟨⟨195664178962, 417942208512⟩, 18,
    [⟨⟨115949143090, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨144772957963, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27144929620, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨36193239604, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r82933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195664178962 417942208512 :=
  path (face J) hinv route12r82933 (by decide +kernel)

/-- Row (2,12), `t = 83052 + 177147z`: buyer `195944935186 + 417942208512z`. -/
def route12r83052 : Chain :=
  ⟨⟨195944935186, 417942208512⟩, 18,
    [⟨⟨18122586427, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20387909746, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨72490345714, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r83052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195944935186 417942208512 :=
  path (face J) hinv route12r83052 (by decide +kernel)

/-- Row (2,12), `t = 83059 + 177147z`: buyer `195961450258 + 417942208512z`. -/
def route12r83059 : Chain :=
  ⟨⟨195961450258, 417942208512⟩, 18,
    [⟨⟨58062651922, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨72496455499, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40779256267, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨144992911636, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨72496455508, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r83059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195961450258 417942208512 :=
  path (face J) hinv route12r83059 (by decide +kernel)

/-- Row (2,12), `t = 83206 + 177147z`: buyer `196308266770 + 417942208512z`. -/
def route12r83206 : Chain :=
  ⟨⟨196308266770, 417942208512⟩, 18,
    [⟨⟨165635100082, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨25851294388, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨22978928683, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨36312380596, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r83206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196308266770 417942208512 :=
  path (face J) hinv route12r83206 (by decide +kernel)

/-- Row (2,12), `t = 83270 + 177147z`: buyer `196459261714 + 417942208512z`. -/
def route12r83270 : Chain :=
  ⟨⟨196459261714, 417942208512⟩, 18,
    [⟨⟨18170155540, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨109020934612, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨145361244340, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r83270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196459261714 417942208512 :=
  path (face J) hinv route12r83270 (by decide +kernel)

/-- Row (2,12), `t = 83362 + 177147z`: buyer `196676316946 + 417942208512z`. -/
def route12r83362 : Chain :=
  ⟨⟨196676316946, 417942208512⟩, 18,
    [⟨⟨103599047602, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77699285803, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨23022010612, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9095115250, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨145521844651, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r83362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196676316946 417942208512 :=
  path (face J) hinv route12r83362 (by decide +kernel)

/-- Row (2,12), `t = 83605 + 177147z`: buyer `197249625874 + 417942208512z`. -/
def route12r83605 : Chain :=
  ⟨⟨197249625874, 417942208512⟩, 18,
    [⟨⟨72973019467, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41047323508, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨72973019476, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r83605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197249625874 417942208512 :=
  path (face J) hinv route12r83605 (by decide +kernel)

/-- Row (2,12), `t = 83664 + 177147z`: buyer `197388824338 + 417942208512z`. -/
def route12r83664 : Chain :=
  ⟨⟨197388824338, 417942208512⟩, 18,
    [⟨⟨82152580852, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1827674299, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨3850902226, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨73024516315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨123228871282, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r83664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197388824338 417942208512 :=
  path (face J) hinv route12r83664 (by decide +kernel)

/-- Row (2,12), `t = 83668 + 177147z`: buyer `197398261522 + 417942208512z`. -/
def route12r83668 : Chain :=
  ⟨⟨197398261522, 417942208512⟩, 18,
    [⟨⟨10269563572, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨146056015252, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r83668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197398261522 417942208512 :=
  path (face J) hinv route12r83668 (by decide +kernel)

/-- Row (2,12), `t = 83878 + 177147z`: buyer `197893713682 + 417942208512z`. -/
def route12r83878 : Chain :=
  ⟨⟨197893713682, 417942208512⟩, 18,
    [⟨⟨117270348850, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨1143926578, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨73211301460, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r83878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197893713682 417942208512 :=
  path (face J) hinv route12r83878 (by decide +kernel)

/-- Row (2,12), `t = 84121 + 177147z`: buyer `198467022610 + 417942208512z`. -/
def route12r84121 : Chain :=
  ⟨⟨198467022610, 417942208512⟩, 18,
    [⟨⟨26135574994, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨73423398610, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198467022610 417942208512 :=
  path (face J) hinv route12r84121 (by decide +kernel)

/-- Row (2,12), `t = 84209 + 177147z`: buyer `198674640658 + 417942208512z`. -/
def route12r84209 : Chain :=
  ⟨⟨198674640658, 417942208512⟩, 18,
    [⟨⟨19622186731, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨147000414907, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r84209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198674640658 417942208512 :=
  path (face J) hinv route12r84209 (by decide +kernel)

/-- Row (2,12), `t = 84394 + 177147z`: buyer `199111110418 + 417942208512z`. -/
def route12r84394 : Chain :=
  ⟨⟨199111110418, 417942208512⟩, 18,
    [⟨⟨62152042996, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨19665294859, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨73661680594, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199111110418 417942208512 :=
  path (face J) hinv route12r84394 (by decide +kernel)

/-- Row (2,12), `t = 84482 + 177147z`: buyer `199318728466 + 417942208512z`. -/
def route12r84482 : Chain :=
  ⟨⟨199318728466, 417942208512⟩, 18,
    [⟨⟨39371600683, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨147476978875, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r84482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199318728466 417942208512 :=
  path (face J) hinv route12r84482 (by decide +kernel)

/-- Row (2,12), `t = 84667 + 177147z`: buyer `199755198226 + 417942208512z`. -/
def route12r84667 : Chain :=
  ⟨⟨199755198226, 417942208512⟩, 18,
    [⟨⟨187059280267, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨3897068338, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨73899962578, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199755198226 417942208512 :=
  path (face J) hinv route12r84667 (by decide +kernel)

/-- Row (2,12), `t = 84704 + 177147z`: buyer `199842492178 + 417942208512z`. -/
def route12r84704 : Chain :=
  ⟨⟨199842492178, 417942208512⟩, 18,
    [⟨⟨168617102770, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨41586894676, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11696314123, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨147864514411, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r84704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199842492178 417942208512 :=
  path (face J) hinv route12r84704 (by decide +kernel)

/-- Row (2,12), `t = 84733 + 177147z`: buyer `199910911762 + 417942208512z`. -/
def route12r84733 : Chain :=
  ⟨⟨199910911762, 417942208512⟩, 18,
    [⟨⟨59232862738, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨73957569202, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨147915138484, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨73957569211, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199910911762 417942208512 :=
  path (face J) hinv route12r84733 (by decide +kernel)

/-- Row (2,12), `t = 84835 + 177147z`: buyer `200151559954 + 417942208512z`. -/
def route12r84835 : Chain :=
  ⟨⟨200151559954, 417942208512⟩, 18,
    [⟨⟨168877878706, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨93715225138, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨83302421716, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨154437931, 322486272⟩, true, 14, 14⟩,
     ⟨⟨13178703538, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨74046597643, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200151559954 417942208512 :=
  path (face J) hinv route12r84835 (by decide +kernel)

/-- Row (2,12), `t = 84886 + 177147z`: buyer `200271884050 + 417942208512z`. -/
def route12r84886 : Chain :=
  ⟨⟨200271884050, 417942208512⟩, 18,
    [⟨⟨168979402162, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨41676250420, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨148182223762, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨187543126900, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r84886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200271884050 417942208512 :=
  path (face J) hinv route12r84886 (by decide +kernel)

/-- Row (2,12), `t = 84916 + 177147z`: buyer `200342662930 + 417942208512z`. -/
def route12r84916 : Chain :=
  ⟨⟨200342662930, 417942208512⟩, 18,
    [⟨⟨125072938162, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨37058648347, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r84916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200342662930 417942208512 :=
  path (face J) hinv route12r84916 (by decide +kernel)

/-- Row (2,12), `t = 84947 + 177147z`: buyer `200415801106 + 417942208512z`. -/
def route12r84947 : Chain :=
  ⟨⟨200415801106, 417942208512⟩, 18,
    [⟨⟨74144354347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨74144354068, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨74144354356, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r84947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200415801106 417942208512 :=
  path (face J) hinv route12r84947 (by decide +kernel)

/-- Row (2,12), `t = 84964 + 177147z`: buyer `200455909138 + 417942208512z`. -/
def route12r84964 : Chain :=
  ⟨⟨200455909138, 417942208512⟩, 18,
    [⟨⟨148318384843, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1237382155, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨5214318292, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1955369332, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨166858182964, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r84964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200455909138 417942208512 :=
  path (face J) hinv route12r84964 (by decide +kernel)

/-- Row (2,12), `t = 85102 + 177147z`: buyer `200781491986 + 417942208512z`. -/
def route12r85102 : Chain :=
  ⟨⟨200781491986, 417942208512⟩, 18,
    [⟨⟨105761444338, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨55709731954, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨19365499, 40310784⟩, true, 11, 11⟩,
     ⟨⟨148559285323, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r85102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200781491986 417942208512 :=
  path (face J) hinv route12r85102 (by decide +kernel)

/-- Row (2,12), `t = 85143 + 177147z`: buyer `200878223122 + 417942208512z`. -/
def route12r85143 : Chain :=
  ⟨⟨200878223122, 417942208512⟩, 18,
    [⟨⟨178558420555, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨35270798923, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨122468050, 254803968⟩, true, 20, 20⟩,
     ⟨⟨6613274836, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨148630857202, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r85143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200878223122 417942208512 :=
  path (face J) hinv route12r85143 (by decide +kernel)

/-- Row (2,12), `t = 85375 + 177147z`: buyer `201425579794 + 417942208512z`. -/
def route12r85375 : Chain :=
  ⟨⟨201425579794, 417942208512⟩, 18,
    [⟨⟨17683452820, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨149035849291, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r85375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201425579794 417942208512 :=
  path (face J) hinv route12r85375 (by decide +kernel)

/-- Row (2,12), `t = 85381 + 177147z`: buyer `201439735570 + 417942208512z`. -/
def route12r85381 : Chain :=
  ⟨⟨201439735570, 417942208512⟩, 18,
    [⟨⟨11789797051, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨37261580788, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨74523161611, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r85381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201439735570 417942208512 :=
  path (face J) hinv route12r85381 (by decide +kernel)

/-- Row (2,12), `t = 85493 + 177147z`: buyer `201703976722 + 417942208512z`. -/
def route12r85493 : Chain :=
  ⟨⟨201703976722, 417942208512⟩, 18,
    [⟨⟨74620918315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6640460146, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨74620918450, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨74620918324, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r85493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201703976722 417942208512 :=
  path (face J) hinv route12r85493 (by decide +kernel)

/-- Row (2,12), `t = 85648 + 177147z`: buyer `202069667602 + 417942208512z`. -/
def route12r85648 : Chain :=
  ⟨⟨202069667602, 417942208512⟩, 18,
    [⟨⟨189226648027, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨53219994868, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨11826665524, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨149512413259, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r85648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202069667602 417942208512 :=
  path (face J) hinv route12r85648 (by decide +kernel)

/-- Row (2,12), `t = 85699 + 177147z`: buyer `202189991698 + 417942208512z`. -/
def route12r85699 : Chain :=
  ⟨⟨202189991698, 417942208512⟩, 18,
    [⟨⟨149601441691, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r85699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202189991698 417942208512 :=
  path (face J) hinv route12r85699 (by decide +kernel)

/-- Row (2,12), `t = 85802 + 177147z`: buyer `202432999186 + 417942208512z`. -/
def route12r85802 : Chain :=
  ⟨⟨202432999186, 417942208512⟩, 18,
    [⟨⟨9361327762, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨937189810, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨74890622107, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r85802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202432999186 417942208512 :=
  path (face J) hinv route12r85802 (by decide +kernel)

/-- Row (2,12), `t = 85847 + 177147z`: buyer `202539167506 + 417942208512z`. -/
def route12r85847 : Chain :=
  ⟨⟨202539167506, 417942208512⟩, 18,
    [⟨⟨37464949675, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨149859798715, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r85847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202539167506 417942208512 :=
  path (face J) hinv route12r85847 (by decide +kernel)

/-- Row (2,12), `t = 85852 + 177147z`: buyer `202550963986 + 417942208512z`. -/
def route12r85852 : Chain :=
  ⟨⟨202550963986, 417942208512⟩, 18,
    [⟨⟨149868526996, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨10537630804, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨47419338619, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r85852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202550963986 417942208512 :=
  path (face J) hinv route12r85852 (by decide +kernel)

/-- Row (2,12), `t = 86171 + 177147z`: buyer `203303579410 + 417942208512z`. -/
def route12r86171 : Chain :=
  ⟨⟨203303579410, 417942208512⟩, 18,
    [⟨⟨75212695540, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨150425391124, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨150425391115, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203303579410 417942208512 :=
  path (face J) hinv route12r86171 (by decide +kernel)

/-- Row (2,12), `t = 86210 + 177147z`: buyer `203395591954 + 417942208512z`. -/
def route12r86210 : Chain :=
  ⟨⟨203395591954, 417942208512⟩, 18,
    [⟨⟨75246735835, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45199020466, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨2511056683, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨53569209403, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r86210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203395591954 417942208512 :=
  path (face J) hinv route12r86210 (by decide +kernel)

/-- Row (2,12), `t = 86227 + 177147z`: buyer `203435699986 + 417942208512z`. -/
def route12r86227 : Chain :=
  ⟨⟨203435699986, 417942208512⟩, 18,
    [⟨⟨171648871858, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨150523147819, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2645914708, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨150523147828, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203435699986 417942208512 :=
  path (face J) hinv route12r86227 (by decide +kernel)

/-- Row (2,12), `t = 86245 + 177147z`: buyer `203478167314 + 417942208512z`. -/
def route12r86245 : Chain :=
  ⟨⟨203478167314, 417942208512⟩, 18,
    [⟨⟨171684703666, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨150554569618, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18819321211, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨150554569627, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203478167314 417942208512 :=
  path (face J) hinv route12r86245 (by decide +kernel)

/-- Row (2,12), `t = 86375 + 177147z`: buyer `203784875794 + 417942208512z`. -/
def route12r86375 : Chain :=
  ⟨⟨203784875794, 417942208512⟩, 18,
    [⟨⟨127221894676, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨75390752404, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨82826740, 169869312⟩, true, 21, 21⟩,
     ⟨⟨150781504852, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203784875794 417942208512 :=
  path (face J) hinv route12r86375 (by decide +kernel)

/-- Row (2,12), `t = 86450 + 177147z`: buyer `203961822994 + 417942208512z`. -/
def route12r86450 : Chain :=
  ⟨⟨203961822994, 417942208512⟩, 18,
    [⟨⟨172092788146, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨169776482635, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨75456214507, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r86450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203961822994 417942208512 :=
  path (face J) hinv route12r86450 (by decide +kernel)

/-- Row (2,12), `t = 86500 + 177147z`: buyer `204079787794 + 417942208512z`. -/
def route12r86500 : Chain :=
  ⟨⟨204079787794, 417942208512⟩, 18,
    [⟨⟨53749409131, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨143331757867, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨13437352306, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨150999711796, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204079787794 417942208512 :=
  path (face J) hinv route12r86500 (by decide +kernel)

/-- Row (2,12), `t = 86791 + 177147z`: buyer `204766342930 + 417942208512z`. -/
def route12r86791 : Chain :=
  ⟨⟨204766342930, 417942208512⟩, 18,
    [⟨⟨151507697554, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨151507697563, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r86791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204766342930 417942208512 :=
  path (face J) hinv route12r86791 (by decide +kernel)

/-- Row (2,12), `t = 86939 + 177147z`: buyer `205115518738 + 417942208512z`. -/
def route12r86939 : Chain :=
  ⟨⟨205115518738, 417942208512⟩, 18,
    [⟨⟨37941513643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨54022194235, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r86939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205115518738 417942208512 :=
  path (face J) hinv route12r86939 (by decide +kernel)

/-- Row (2,12), `t = 86940 + 177147z`: buyer `205117878034 + 417942208512z`. -/
def route12r86940 : Chain :=
  ⟨⟨205117878034, 417942208512⟩, 18,
    [⟨⟨75883900114, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨72030420811, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨20258555851, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨170738775307, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨85369387636, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r86940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205117878034 417942208512 :=
  path (face J) hinv route12r86940 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row12A
