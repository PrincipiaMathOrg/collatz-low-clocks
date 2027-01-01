import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on row (2,15): 273 new classes

Formalizes the 273 new exact face-price Bottom-helper paths of
n-6e9ff62d20 on row (2,15) (t = 99, 153, 231, 258, 389, 444, 578, 773, 861, 902, 1029, 1086, 1115, 1120, 1169, 1281, 1314, 1410, 1503, 1535, 1537, 1782, 1789, 1809, 2040, 2094, 2102, 2330, 2382, 2466, 2499, 2519, 2551, 2642, 2661, 2711, 2787, 2824, 2970, 3027, 3147, 3188, 3201, 3215, 3222, 3255, 3333, 3442, 3444, 3569, 3696, 3702, 3723, 3750, 3818, 4007, 4113, 4140, 4367, 4407, 4569, 4652, 4739, 4746, 4875, 4911, 4968, 5088, 5129, 5142, 5156, 5163, 5508, 5510, 5577, 5637, 5664, 5782, 5984, 6018, 6054, 6081, 6207, 6303, 6492, 6684, 6707, 6756, 6765, 6941, 6943, 7029, 7083, 7188, 7195, 7283, 7364, 7449, 7487, 7578, 7605, 7650, 7774, 7791, 7868, 7872, 7980, 8230, 8231, 8340, 8462, 8465, 8517, 8594, 8621, 8625, 8757, 8882, 8917, 8970, 8975, 9102, 9114, 9129, 9392, 9483, 9519, 9591, 9610, 9637, 9644, 9898, 9900, 10172, 10185, 10263, 10302, 10374, 10406, 10408, 10497, 10653, 10660, 10680, 10698, 10748, 10751, 10916, 10933, 10973, 11043, 11056, 11070, 11256, 11297, 11328, 11419, 11424, 11585, 11673, 11787, 11862, 11949, 11981, 11999, 12093, 12204, 12222, 12435, 12567, 12594, 12689, 12984, 13011, 13197, 13238, 13331, 13401, 13614, 13617, 13637, 13695, 13803, 13839, 14145, 14163, 14294, 14381, 14456, 14539, 14562, 14796, 14798, 14855, 14865, 14889, 14946, 15016, 15043, 15050, 15078, 15138, 15161, 15306, 15342, 15397, 15464, 15558, 15578, 15723, 15812, 15900, 15941, 15954, 15968, 15975, 16086, 16125, 16154, 16235, 16317, 16503, 16574, 16643, 16662, 16796, 16830, 16991, 17115, 17160, 17211, 17247, 17251, 17304, 17322, 17374, 17465, 17492, 17499, 17538, 17610, 17664, 17700, 17753, 18027, 18258, 18263, 18354, 18508, 18515, 18534, 18599, 18603, 18753, 18769, 18781, 18807, 18828, 18857, 18911, 19023, 19152, 19188, 19277, 19329, 19368, 19406, 19433, 19437, 19440, 19478, 19509, 19550 mod 19683), each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
273 whole ternary progressions only (each 1/19683 of its row
parameter, not lifts of the 1300 mod-6561 classes, whose 3900
lifts are excluded; no parent mod 6561 has all three lifts
paid by separate certificates without a mod-6561 certificate):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Row15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,15), `t = 99 + 19683z`: buyer `1875144466 + 371504185344z`. -/
def route15r99 : Chain :=
  ⟨⟨1875144466, 371504185344⟩, 21,
    [⟨⟨370398907, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨780428971, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r99_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1875144466 371504185344 :=
  path (face J) hinv route15r99 (by decide +kernel)

/-- Row (2,15), `t = 153 + 19683z`: buyer `2894360338 + 371504185344z`. -/
def route15r153 : Chain :=
  ⟨⟨2894360338, 371504185344⟩, 21,
    [⟨⟨677600587, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨361795060, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨1204623307, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨602311636, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2894360338 371504185344 :=
  path (face J) hinv route15r153 (by decide +kernel)

/-- Row (2,15), `t = 231 + 19683z`: buyer `4366561042 + 371504185344z`. -/
def route15r231 : Chain :=
  ⟨⟨4366561042, 371504185344⟩, 21,
    [⟨⟨1533387691, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3634696756, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3634696747, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4366561042 371504185344 :=
  path (face J) hinv route15r231 (by decide +kernel)

/-- Row (2,15), `t = 258 + 19683z`: buyer `4876168978 + 371504185344z`. -/
def route15r258 : Chain :=
  ⟨⟨4876168978, 371504185344⟩, 21,
    [⟨⟨385712587, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨4058891083, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨45149716, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨2029445524, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4876168978 371504185344 :=
  path (face J) hinv route15r258 (by decide +kernel)

/-- Row (2,15), `t = 389 + 19683z`: buyer `7348711186 + 371504185344z`. -/
def route15r389 : Chain :=
  ⟨⟨7348711186, 371504185344⟩, 21,
    [⟨⟨1720411579, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3100237588, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨430102891, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1529254738, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7348711186 371504185344 :=
  path (face J) hinv route15r389 (by decide +kernel)

/-- Row (2,15), `t = 444 + 19683z`: buyer `8386801426 + 371504185344z`. -/
def route15r444 : Chain :=
  ⟨⟨8386801426, 371504185344⟩, 21,
    [⟨⟨663409099, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨3727467307, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨3538181908, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨3490559227, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8386801426 371504185344 :=
  path (face J) hinv route15r444 (by decide +kernel)

/-- Row (2,15), `t = 578 + 19683z`: buyer `10915966738 + 371504185344z`. -/
def route15r578 : Chain :=
  ⟨⟨10915966738, 371504185344⟩, 21,
    [⟨⟨239582260, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4543189588, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9086379058, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10915966738 371504185344 :=
  path (face J) hinv route15r578 (by decide +kernel)

/-- Row (2,15), `t = 773 + 19683z`: buyer `14596468498 + 371504185344z`. -/
def route15r773 : Chain :=
  ⟨⟨14596468498, 371504185344⟩, 21,
    [⟨⟨12315770290, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨12150004555, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨720813259, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨1216372402, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨12150004564, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14596468498 371504185344 :=
  path (face J) hinv route15r773 (by decide +kernel)

/-- Row (2,15), `t = 861 + 19683z`: buyer `16257412882 + 371504185344z`. -/
def route15r861 : Chain :=
  ⟨⟨16257412882, 371504185344⟩, 21,
    [⟨⟨6766281883, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16257412882 371504185344 :=
  path (face J) hinv route15r861 (by decide +kernel)

/-- Row (2,15), `t = 902 + 19683z`: buyer `17031261970 + 371504185344z`. -/
def route15r902 : Chain :=
  ⟨⟨17031261970, 371504185344⟩, 21,
    [⟨⟨1682099947, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6728399794, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨14176710667, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17031261970 371504185344 :=
  path (face J) hinv route15r902 (by decide +kernel)

/-- Row (2,15), `t = 1029 + 19683z`: buyer `19428306706 + 371504185344z`. -/
def route15r1029 : Chain :=
  ⟨⟨19428306706, 371504185344⟩, 21,
    [⟨⟨16171994971, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r1029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19428306706 371504185344 :=
  path (face J) hinv route15r1029 (by decide +kernel)

/-- Row (2,15), `t = 1086 + 19683z`: buyer `20504145682 + 371504185344z`. -/
def route15r1086 : Chain :=
  ⟨⟨20504145682, 371504185344⟩, 21,
    [⟨⟨10800537643, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨4266879067, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r1086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20504145682 371504185344 :=
  path (face J) hinv route15r1086 (by decide +kernel)

/-- Row (2,15), `t = 1115 + 19683z`: buyer `21051502354 + 371504185344z`. -/
def route15r1115 : Chain :=
  ⟨⟨21051502354, 371504185344⟩, 21,
    [⟨⟨19713523915, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨8761566187, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r1115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21051502354 371504185344 :=
  path (face J) hinv route15r1115 (by decide +kernel)

/-- Row (2,15), `t = 1120 + 19683z`: buyer `21145874194 + 371504185344z`. -/
def route15r1120 : Chain :=
  ⟨⟨21145874194, 371504185344⟩, 21,
    [⟨⟨17601686875, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21145874194 371504185344 :=
  path (face J) hinv route15r1120 (by decide +kernel)

/-- Row (2,15), `t = 1169 + 19683z`: buyer `22070718226 + 371504185344z`. -/
def route15r1169 : Chain :=
  ⟨⟨22070718226, 371504185344⟩, 21,
    [⟨⟨4359648043, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9311084308, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨9185760523, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨4592880244, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22070718226 371504185344 :=
  path (face J) hinv route15r1169 (by decide +kernel)

/-- Row (2,15), `t = 1281 + 19683z`: buyer `24184647442 + 371504185344z`. -/
def route15r1281 : Chain :=
  ⟨⟨24184647442, 371504185344⟩, 21,
    [⟨⟨12739238155, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨298575892, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨20131141780, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24184647442 371504185344 :=
  path (face J) hinv route15r1281 (by decide +kernel)

/-- Row (2,15), `t = 1314 + 19683z`: buyer `24807501586 + 371504185344z`. -/
def route15r1314 : Chain :=
  ⟨⟨24807501586, 371504185344⟩, 21,
    [⟨⟨4900247227, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨725962546, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨23230801684, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨5162400370, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24807501586 371504185344 :=
  path (face J) hinv route15r1314 (by decide +kernel)

/-- Row (2,15), `t = 1410 + 19683z`: buyer `26619440914 + 371504185344z`. -/
def route15r1410 : Chain :=
  ⟨⟨26619440914, 371504185344⟩, 21,
    [⟨⟨22460153266, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨6231894715, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11230076692, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨1557973675, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨22157847883, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26619440914 371504185344 :=
  path (face J) hinv route15r1410 (by decide +kernel)

/-- Row (2,15), `t = 1503 + 19683z`: buyer `28374757138 + 371504185344z`. -/
def route15r1503 : Chain :=
  ⟨⟨28374757138, 371504185344⟩, 21,
    [⟨⟨11209780594, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨5904740395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23618961586, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28374757138 371504185344 :=
  path (face J) hinv route15r1503 (by decide +kernel)

/-- Row (2,15), `t = 1535 + 19683z`: buyer `28978736914 + 371504185344z`. -/
def route15r1535 : Chain :=
  ⟨⟨28978736914, 371504185344⟩, 21,
    [⟨⟨2292263371, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨11448389908, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2261410363, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨24121710388, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28978736914 371504185344 :=
  path (face J) hinv route15r1535 (by decide +kernel)

/-- Row (2,15), `t = 1537 + 19683z`: buyer `29016485650 + 371504185344z`. -/
def route15r1537 : Chain :=
  ⟨⟨29016485650, 371504185344⟩, 21,
    [⟨⟨3019141522, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8597477323, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨24153132187, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r1537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29016485650 371504185344 :=
  path (face J) hinv route15r1537 (by decide +kernel)

/-- Row (2,15), `t = 1782 + 19683z`: buyer `33640705810 + 371504185344z`. -/
def route15r1782 : Chain :=
  ⟨⟨33640705810, 371504185344⟩, 21,
    [⟨⟨4430051794, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4983808276, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨14001151348, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r1782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33640705810 371504185344 :=
  path (face J) hinv route15r1782 (by decide +kernel)

/-- Row (2,15), `t = 1789 + 19683z`: buyer `33772826386 + 371504185344z`. -/
def route15r1789 : Chain :=
  ⟨⟨33772826386, 371504185344⟩, 21,
    [⟨⟨2671483339, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨4221603307, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16886413234, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨1317763090, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨28112278996, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33772826386 371504185344 :=
  path (face J) hinv route15r1789 (by decide +kernel)

/-- Row (2,15), `t = 1809 + 19683z`: buyer `34150313746 + 371504185344z`. -/
def route15r1809 : Chain :=
  ⟨⟨34150313746, 371504185344⟩, 21,
    [⟨⟨20237222962, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨999369010, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5059305748, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14213248498, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r1809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34150313746 371504185344 :=
  path (face J) hinv route15r1809 (by decide +kernel)

/-- Row (2,15), `t = 2040 + 19683z`: buyer `38510292754 + 371504185344z`. -/
def route15r2040 : Chain :=
  ⟨⟨38510292754, 371504185344⟩, 21,
    [⟨⟨3046224331, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨16027857460, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨356576788, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨16027857451, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r2040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38510292754 371504185344 :=
  path (face J) hinv route15r2040 (by decide +kernel)

/-- Row (2,15), `t = 2094 + 19683z`: buyer `39529508626 + 371504185344z`. -/
def route15r2094 : Chain :=
  ⟨⟨39529508626, 371504185344⟩, 21,
    [⟨⟨3126845899, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨7808298004, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨366013972, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨8226025876, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39529508626 371504185344 :=
  path (face J) hinv route15r2094 (by decide +kernel)

/-- Row (2,15), `t = 2102 + 19683z`: buyer `39680503570 + 371504185344z`. -/
def route15r2102 : Chain :=
  ⟨⟨39680503570, 371504185344⟩, 21,
    [⟨⟨8257447675, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16514895403, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨33029790706, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39680503570 371504185344 :=
  path (face J) hinv route15r2102 (by decide +kernel)

/-- Row (2,15), `t = 2330 + 19683z`: buyer `43983859474 + 371504185344z`. -/
def route15r2330 : Chain :=
  ⟨⟨43983859474, 371504185344⟩, 21,
    [⟨⟨3479192011, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨9152968978, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43983859474 371504185344 :=
  path (face J) hinv route15r2330 (by decide +kernel)

/-- Row (2,15), `t = 2382 + 19683z`: buyer `44965326610 + 371504185344z`. -/
def route15r2382 : Chain :=
  ⟨⟨44965326610, 371504185344⟩, 21,
    [⟨⟨37939494322, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨9357210676, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23685439636, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨14035816018, 115964116992⟩, false, 32, 32⟩], 21⟩

theorem row15r2382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44965326610 371504185344 :=
  path (face J) hinv route15r2382 (by decide +kernel)

/-- Row (2,15), `t = 2466 + 19683z`: buyer `46550773522 + 371504185344z`. -/
def route15r2466 : Chain :=
  ⟨⟨46550773522, 371504185344⟩, 21,
    [⟨⟨3682238923, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨5818846699, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨23275386802, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨9687139579, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46550773522 371504185344 :=
  path (face J) hinv route15r2466 (by decide +kernel)

/-- Row (2,15), `t = 2499 + 19683z`: buyer `47173627666 + 371504185344z`. -/
def route15r2499 : Chain :=
  ⟨⟨47173627666, 371504185344⟩, 21,
    [⟨⟨7362565876, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2454188626, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r2499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47173627666 371504185344 :=
  path (face J) hinv route15r2499 (by decide +kernel)

/-- Row (2,15), `t = 2519 + 19683z`: buyer `47551115026 + 371504185344z`. -/
def route15r2519 : Chain :=
  ⟨⟨47551115026, 371504185344⟩, 21,
    [⟨⟨25047500914, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨10566914482, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨39581236018, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47551115026 371504185344 :=
  path (face J) hinv route15r2519 (by decide +kernel)

/-- Row (2,15), `t = 2551 + 19683z`: buyer `48155094802 + 371504185344z`. -/
def route15r2551 : Chain :=
  ⟨⟨48155094802, 371504185344⟩, 21,
    [⟨⟨7515747154, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨40083984820, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48155094802 371504185344 :=
  path (face J) hinv route15r2551 (by decide +kernel)

/-- Row (2,15), `t = 2642 + 19683z`: buyer `49872662290 + 371504185344z`. -/
def route15r2642 : Chain :=
  ⟨⟨49872662290, 371504185344⟩, 21,
    [⟨⟨3945005515, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨35027164747, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨41513676724, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49872662290 371504185344 :=
  path (face J) hinv route15r2642 (by decide +kernel)

/-- Row (2,15), `t = 2661 + 19683z`: buyer `50231275282 + 371504185344z`. -/
def route15r2661 : Chain :=
  ⟨⟨50231275282, 371504185344⟩, 21,
    [⟨⟨3973372363, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨9922227220, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1469959570, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨41812183819, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r2661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50231275282 371504185344 :=
  path (face J) hinv route15r2661 (by decide +kernel)

/-- Row (2,15), `t = 2711 + 19683z`: buyer `51174993682 + 371504185344z`. -/
def route15r2711 : Chain :=
  ⟨⟨51174993682, 371504185344⟩, 21,
    [⟨⟨4048021963, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨6396874219, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨25587496882, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨21298864411, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r2711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51174993682 371504185344 :=
  path (face J) hinv route15r2711 (by decide +kernel)

/-- Row (2,15), `t = 2787 + 19683z`: buyer `52609445650 + 371504185344z`. -/
def route15r2787 : Chain :=
  ⟨⟨52609445650, 371504185344⟩, 21,
    [⟨⟨27711971371, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨22194609940, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨4105477234, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨21895878610, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r2787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52609445650 371504185344 :=
  path (face J) hinv route15r2787 (by decide +kernel)

/-- Row (2,15), `t = 2824 + 19683z`: buyer `53307797266 + 371504185344z`. -/
def route15r2824 : Chain :=
  ⟨⟨53307797266, 371504185344⟩, 21,
    [⟨⟨15794902900, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨49919693131, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨44373060532, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53307797266 371504185344 :=
  path (face J) hinv route15r2824 (by decide +kernel)

/-- Row (2,15), `t = 2970 + 19683z`: buyer `56063454994 + 371504185344z`. -/
def route15r2970 : Chain :=
  ⟨⟨56063454994, 371504185344⟩, 21,
    [⟨⟨33222788146, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨46666851931, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r2970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56063454994 371504185344 :=
  path (face J) hinv route15r2970 (by decide +kernel)

/-- Row (2,15), `t = 3027 + 19683z`: buyer `57139293970 + 371504185344z`. -/
def route15r3027 : Chain :=
  ⟨⟨57139293970, 371504185344⟩, 21,
    [⟨⟨48211279282, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨16930161172, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨47562373234, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57139293970 371504185344 :=
  path (face J) hinv route15r3027 (by decide +kernel)

/-- Row (2,15), `t = 3147 + 19683z`: buyer `59404218130 + 371504185344z`. -/
def route15r3147 : Chain :=
  ⟨⟨59404218130, 371504185344⟩, 21,
    [⟨⟨20860740523, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨24723840619, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59404218130 371504185344 :=
  path (face J) hinv route15r3147 (by decide +kernel)

/-- Row (2,15), `t = 3188 + 19683z`: buyer `60178067218 + 371504185344z`. -/
def route15r3188 : Chain :=
  ⟨⟨60178067218, 371504185344⟩, 21,
    [⟨⟨2348054443, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1485878203, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨50091828139, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60178067218 371504185344 :=
  path (face J) hinv route15r3188 (by decide +kernel)

/-- Row (2,15), `t = 3201 + 19683z`: buyer `60423434002 + 371504185344z`. -/
def route15r3201 : Chain :=
  ⟨⟨60423434002, 371504185344⟩, 21,
    [⟨⟨56583078571, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨56583078859, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨12574017460, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60423434002 371504185344 :=
  path (face J) hinv route15r3201 (by decide +kernel)

/-- Row (2,15), `t = 3215 + 19683z`: buyer `60687675154 + 371504185344z`. -/
def route15r3215 : Chain :=
  ⟨⟨60687675154, 371504185344⟩, 21,
    [⟨⟨4800489931, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨15983585236, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨21311446996, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨15983585227, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25258011220, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60687675154 371504185344 :=
  path (face J) hinv route15r3215 (by decide +kernel)

/-- Row (2,15), `t = 3222 + 19683z`: buyer `60819795730 + 371504185344z`. -/
def route15r3222 : Chain :=
  ⟨⟨60819795730, 371504185344⟩, 21,
    [⟨⟨21357843211, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨37969499179, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨50625998740, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60819795730 371504185344 :=
  path (face J) hinv route15r3222 (by decide +kernel)

/-- Row (2,15), `t = 3255 + 19683z`: buyer `61442649874 + 371504185344z`. -/
def route15r3255 : Chain :=
  ⟨⟨61442649874, 371504185344⟩, 21,
    [⟨⟨4860209611, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨12786114619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12786114610, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61442649874 371504185344 :=
  path (face J) hinv route15r3255 (by decide +kernel)

/-- Row (2,15), `t = 3333 + 19683z`: buyer `62914850578 + 371504185344z`. -/
def route15r3333 : Chain :=
  ⟨⟨62914850578, 371504185344⟩, 21,
    [⟨⟨4976662987, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨9320718610, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4909678939, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨19638715762, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨26184954322, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62914850578 371504185344 :=
  path (face J) hinv route15r3333 (by decide +kernel)

/-- Row (2,15), `t = 3442 + 19683z`: buyer `64972156690 + 371504185344z`. -/
def route15r3442 : Chain :=
  ⟨⟨64972156690, 371504185344⟩, 21,
    [⟨⟨7605337042, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨54082396747, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64972156690 371504185344 :=
  path (face J) hinv route15r3442 (by decide +kernel)

/-- Row (2,15), `t = 3444 + 19683z`: buyer `65009905426 + 371504185344z`. -/
def route15r3444 : Chain :=
  ⟨⟨65009905426, 371504185344⟩, 21,
    [⟨⟨13528454635, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r3444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65009905426 371504185344 :=
  path (face J) hinv route15r3444 (by decide +kernel)

/-- Row (2,15), `t = 3569 + 19683z`: buyer `67369201426 + 371504185344z`. -/
def route15r3569 : Chain :=
  ⟨⟨67369201426, 371504185344⟩, 21,
    [⟨⟨56077681051, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67369201426 371504185344 :=
  path (face J) hinv route15r3569 (by decide +kernel)

/-- Row (2,15), `t = 3696 + 19683z`: buyer `69766246162 + 371504185344z`. -/
def route15r3696 : Chain :=
  ⟨⟨69766246162, 371504185344⟩, 21,
    [⟨⟨58072965355, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69766246162 371504185344 :=
  path (face J) hinv route15r3696 (by decide +kernel)

/-- Row (2,15), `t = 3702 + 19683z`: buyer `69879492370 + 371504185344z`. -/
def route15r3702 : Chain :=
  ⟨⟨69879492370, 371504185344⟩, 21,
    [⟨⟨18404475355, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨7270903828, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14541807691, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16359533650, 86973087744⟩, false, 30, 30⟩], 21⟩

theorem row15r3702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69879492370 371504185344 :=
  path (face J) hinv route15r3702 (by decide +kernel)

/-- Row (2,15), `t = 3723 + 19683z`: buyer `70275854098 + 371504185344z`. -/
def route15r3723 : Chain :=
  ⟨⟨70275854098, 371504185344⟩, 21,
    [⟨⟨5558929867, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨58497159691, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3084811156, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨29248579828, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70275854098 371504185344 :=
  path (face J) hinv route15r3723 (by decide +kernel)

/-- Row (2,15), `t = 3750 + 19683z`: buyer `70785462034 + 371504185344z`. -/
def route15r3750 : Chain :=
  ⟨⟨70785462034, 371504185344⟩, 21,
    [⟨⟨18643084651, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨7365169243, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6991156747, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨29460676978, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70785462034 371504185344 :=
  path (face J) hinv route15r3750 (by decide +kernel)

/-- Row (2,15), `t = 3818 + 19683z`: buyer `72068919058 + 371504185344z`. -/
def route15r3818 : Chain :=
  ⟨⟨72068919058, 371504185344⟩, 21,
    [⟨⟨7117917931, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨29994847579, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r3818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72068919058 371504185344 :=
  path (face J) hinv route15r3818 (by decide +kernel)

/-- Row (2,15), `t = 4007 + 19683z`: buyer `75636174610 + 371504185344z`. -/
def route15r4007 : Chain :=
  ⟨⟨75636174610, 371504185344⟩, 21,
    [⟨⟨35414468587, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨245933803, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨58361266, 286654464⟩, false, 17, 17⟩,
     ⟨⟨7869881908, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75636174610 371504185344 :=
  path (face J) hinv route15r4007 (by decide +kernel)

/-- Row (2,15), `t = 4113 + 19683z`: buyer `77636857618 + 371504185344z`. -/
def route15r4113 : Chain :=
  ⟨⟨77636857618, 371504185344⟩, 21,
    [⟨⟨6141196747, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨9704607211, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨38818428850, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨64624410667, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77636857618 371504185344 :=
  path (face J) hinv route15r4113 (by decide +kernel)

/-- Row (2,15), `t = 4140 + 19683z`: buyer `78146465554 + 371504185344z`. -/
def route15r4140 : Chain :=
  ⟨⟨78146465554, 371504185344⟩, 21,
    [⟨⟨18294920146, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨12196613332, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨32524302484, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r4140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78146465554 371504185344 :=
  path (face J) hinv route15r4140 (by decide +kernel)

/-- Row (2,15), `t = 4367 + 19683z`: buyer `82430947090 + 371504185344z`. -/
def route15r4367 : Chain :=
  ⟨⟨82430947090, 371504185344⟩, 21,
    [⟨⟨43420416571, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨68614979275, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82430947090 371504185344 :=
  path (face J) hinv route15r4367 (by decide +kernel)

/-- Row (2,15), `t = 4407 + 19683z`: buyer `83185921810 + 371504185344z`. -/
def route15r4407 : Chain :=
  ⟨⟨83185921810, 371504185344⟩, 21,
    [⟨⟨6580136395, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨10398240235, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨41592960946, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨35094060820, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨4327713451, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17310853819, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83185921810 371504185344 :=
  path (face J) hinv route15r4407 (by decide +kernel)

/-- Row (2,15), `t = 4569 + 19683z`: buyer `86243569426 + 371504185344z`. -/
def route15r4569 : Chain :=
  ⟨⟨86243569426, 371504185344⟩, 21,
    [⟨⟨80762153716, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨8973572635, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86243569426 371504185344 :=
  path (face J) hinv route15r4569 (by decide +kernel)

/-- Row (2,15), `t = 4652 + 19683z`: buyer `87810141970 + 371504185344z`. -/
def route15r4652 : Chain :=
  ⟨⟨87810141970, 371504185344⟩, 21,
    [⟨⟨17345213227, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨36546292891, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r4652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87810141970 371504185344 :=
  path (face J) hinv route15r4652 (by decide +kernel)

/-- Row (2,15), `t = 4739 + 19683z`: buyer `89452211986 + 371504185344z`. -/
def route15r4739 : Chain :=
  ⟨⟨89452211986, 371504185344⟩, 21,
    [⟨⟨7075809739, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨11181526507, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨44726106034, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨13961143819, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨37229717044, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r4739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89452211986 371504185344 :=
  path (face J) hinv route15r4739 (by decide +kernel)

/-- Row (2,15), `t = 4746 + 19683z`: buyer `89584332562 + 371504185344z`. -/
def route15r4746 : Chain :=
  ⟨⟨89584332562, 371504185344⟩, 21,
    [⟨⟨20972646667, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨35391341332, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨74569410388, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89584332562 371504185344 :=
  path (face J) hinv route15r4746 (by decide +kernel)

/-- Row (2,15), `t = 4875 + 19683z`: buyer `92019126034 + 371504185344z`. -/
def route15r4875 : Chain :=
  ⟨⟨92019126034, 371504185344⟩, 21,
    [⟨⟨48470979988, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨4544154388, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨76596116491, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92019126034 371504185344 :=
  path (face J) hinv route15r4875 (by decide +kernel)

/-- Row (2,15), `t = 4911 + 19683z`: buyer `92698603282 + 371504185344z`. -/
def route15r4911 : Chain :=
  ⟨⟨92698603282, 371504185344⟩, 21,
    [⟨⟨77161708891, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r4911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92698603282 371504185344 :=
  path (face J) hinv route15r4911 (by decide +kernel)

/-- Row (2,15), `t = 4968 + 19683z`: buyer `93774442258 + 371504185344z`. -/
def route15r4968 : Chain :=
  ⟨⟨93774442258, 371504185344⟩, 21,
    [⟨⟨55570039858, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨10976797963, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨13892509972, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨78057230194, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93774442258 371504185344 :=
  path (face J) hinv route15r4968 (by decide +kernel)

/-- Row (2,15), `t = 5088 + 19683z`: buyer `96039366418 + 371504185344z`. -/
def route15r5088 : Chain :=
  ⟨⟨96039366418, 371504185344⟩, 21,
    [⟨⟨7596863947, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨42684162859, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨40516607764, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨39971269099, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r5088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96039366418 371504185344 :=
  path (face J) hinv route15r5088 (by decide +kernel)

/-- Row (2,15), `t = 5129 + 19683z`: buyer `96813215506 + 371504185344z`. -/
def route15r5129 : Chain :=
  ⟨⟨96813215506, 371504185344⟩, 21,
    [⟨⟨10073335636, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25498131634, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨30220006834, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨80586685099, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96813215506 371504185344 :=
  path (face J) hinv route15r5129 (by decide +kernel)

/-- Row (2,15), `t = 5142 + 19683z`: buyer `97058582290 + 371504185344z`. -/
def route15r5142 : Chain :=
  ⟨⟨97058582290, 371504185344⟩, 21,
    [⟨⟨7677485515, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨12132322795, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨48529291186, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨3787074676, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20197731700, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r5142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97058582290 371504185344 :=
  path (face J) hinv route15r5142 (by decide +kernel)

/-- Row (2,15), `t = 5156 + 19683z`: buyer `97322823442 + 371504185344z`. -/
def route15r5156 : Chain :=
  ⟨⟨97322823442, 371504185344⟩, 21,
    [⟨⟨7698387403, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨12165352939, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨48661411762, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨8110235314, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨40505439700, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r5156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97322823442 371504185344 :=
  path (face J) hinv route15r5156 (by decide +kernel)

/-- Row (2,15), `t = 5163 + 19683z`: buyer `97454944018 + 371504185344z`. -/
def route15r5163 : Chain :=
  ⟨⟨97454944018, 371504185344⟩, 21,
    [⟨⟨25667145748, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨81120855700, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97454944018 371504185344 :=
  path (face J) hinv route15r5163 (by decide +kernel)

/-- Row (2,15), `t = 5508 + 19683z`: buyer `103966600978 + 371504185344z`. -/
def route15r5508 : Chain :=
  ⟨⟨103966600978, 371504185344⟩, 21,
    [⟨⟨61609837618, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨40110571, 143327232⟩, true, 16, 16⟩,
     ⟨⟨86541116212, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103966600978 371504185344 :=
  path (face J) hinv route15r5508 (by decide +kernel)

/-- Row (2,15), `t = 5510 + 19683z`: buyer `104004349714 + 371504185344z`. -/
def route15r5510 : Chain :=
  ⟨⟨104004349714, 371504185344⟩, 21,
    [⟨⟨54784184212, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨20544069106, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨86572538011, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104004349714 371504185344 :=
  path (face J) hinv route15r5510 (by decide +kernel)

/-- Row (2,15), `t = 5577 + 19683z`: buyer `105268932370 + 371504185344z`. -/
def route15r5577 : Chain :=
  ⟨⟨105268932370, 371504185344⟩, 21,
    [⟨⟨8326937035, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨20793863188, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨43812583858, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨43812584155, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r5577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105268932370 371504185344 :=
  path (face J) hinv route15r5577 (by decide +kernel)

/-- Row (2,15), `t = 5637 + 19683z`: buyer `106401394450 + 371504185344z`. -/
def route15r5637 : Chain :=
  ⟨⟨106401394450, 371504185344⟩, 21,
    [⟨⟨88567822315, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106401394450 371504185344 :=
  path (face J) hinv route15r5637 (by decide +kernel)

/-- Row (2,15), `t = 5664 + 19683z`: buyer `106911002386 + 371504185344z`. -/
def route15r5664 : Chain :=
  ⟨⟨106911002386, 371504185344⟩, 21,
    [⟨⟨8456827339, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨88992016651, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨44496008308, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r5664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106911002386 371504185344 :=
  path (face J) hinv route15r5664 (by decide +kernel)

/-- Row (2,15), `t = 5782 + 19683z`: buyer `109138177810 + 371504185344z`. -/
def route15r5782 : Chain :=
  ⟨⟨109138177810, 371504185344⟩, 21,
    [⟨⟨97011713611, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨97011713458, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨25550410132, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨45422951410, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r5782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109138177810 371504185344 :=
  path (face J) hinv route15r5782 (by decide +kernel)

/-- Row (2,15), `t = 5984 + 19683z`: buyer `112950800146 + 371504185344z`. -/
def route15r5984 : Chain :=
  ⟨⟨112950800146, 371504185344⟩, 21,
    [⟨⟨23504876155, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨94019504626, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r5984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112950800146 371504185344 :=
  path (face J) hinv route15r5984 (by decide +kernel)

/-- Row (2,15), `t = 6018 + 19683z`: buyer `113592528658 + 371504185344z`. -/
def route15r6018 : Chain :=
  ⟨⟨113592528658, 371504185344⟩, 21,
    [⟨⟨59834747602, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2954802322, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨94553675227, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113592528658 371504185344 :=
  path (face J) hinv route15r6018 (by decide +kernel)

/-- Row (2,15), `t = 6054 + 19683z`: buyer `114272005906 + 371504185344z`. -/
def route15r6054 : Chain :=
  ⟨⟨114272005906, 371504185344⟩, 21,
    [⟨⟨9039094219, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨14284000747, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨57136002994, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨45144495892, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨95119267627, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114272005906 371504185344 :=
  path (face J) hinv route15r6054 (by decide +kernel)

/-- Row (2,15), `t = 6081 + 19683z`: buyer `114781613842 + 371504185344z`. -/
def route15r6081 : Chain :=
  ⟨⟨114781613842, 371504185344⟩, 21,
    [⟨⟨9079405003, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨71657596459, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨47771730964, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r6081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114781613842 371504185344 :=
  path (face J) hinv route15r6081 (by decide +kernel)

/-- Row (2,15), `t = 6207 + 19683z`: buyer `117159784210 + 371504185344z`. -/
def route15r6207 : Chain :=
  ⟨⟨117159784210, 371504185344⟩, 21,
    [⟨⟨9267521995, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨12190379419, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3857112244, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨73142276500, 231928233984⟩, false, 33, 33⟩], 21⟩

theorem row15r6207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117159784210 371504185344 :=
  path (face J) hinv route15r6207 (by decide +kernel)

/-- Row (2,15), `t = 6303 + 19683z`: buyer `118971723538 + 371504185344z`. -/
def route15r6303 : Chain :=
  ⟨⟨118971723538, 371504185344⟩, 21,
    [⟨⟨74273461291, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1305588187, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨24757820434, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r6303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118971723538 371504185344 :=
  path (face J) hinv route15r6303 (by decide +kernel)

/-- Row (2,15), `t = 6492 + 19683z`: buyer `122538979090 + 371504185344z`. -/
def route15r6492 : Chain :=
  ⟨⟨122538979090, 371504185344⟩, 21,
    [⟨⟨9693024715, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨15317372395, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨61269489586, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨7171920091, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨102000641842, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122538979090 371504185344 :=
  path (face J) hinv route15r6492 (by decide +kernel)

/-- Row (2,15), `t = 6684 + 19683z`: buyer `126162857746 + 371504185344z`. -/
def route15r6684 : Chain :=
  ⟨⟨126162857746, 371504185344⟩, 21,
    [⟨⟨52508567323, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r6684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126162857746 371504185344 :=
  path (face J) hinv route15r6684 (by decide +kernel)

/-- Row (2,15), `t = 6707 + 19683z`: buyer `126596968210 + 371504185344z`. -/
def route15r6707 : Chain :=
  ⟨⟨126596968210, 371504185344⟩, 21,
    [⟨⟨22228274251, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨66684822868, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨52689242674, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r6707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126596968210 371504185344 :=
  path (face J) hinv route15r6707 (by decide +kernel)

/-- Row (2,15), `t = 6756 + 19683z`: buyer `127521812242 + 371504185344z`. -/
def route15r6756 : Chain :=
  ⟨⟨127521812242, 371504185344⟩, 21,
    [⟨⟨53074159723, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r6756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127521812242 371504185344 :=
  path (face J) hinv route15r6756 (by decide +kernel)

/-- Row (2,15), `t = 6765 + 19683z`: buyer `127691681554 + 371504185344z`. -/
def route15r6765 : Chain :=
  ⟨⟨127691681554, 371504185344⟩, 21,
    [⟨⟨10100611531, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨26572429396, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26572429387, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r6765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127691681554 371504185344 :=
  path (face J) hinv route15r6765 (by decide +kernel)

/-- Row (2,15), `t = 6941 + 19683z`: buyer `131013570322 + 371504185344z`. -/
def route15r6941 : Chain :=
  ⟨⟨131013570322, 371504185344⟩, 21,
    [⟨⟨8626407922, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨109054835956, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131013570322 371504185344 :=
  path (face J) hinv route15r6941 (by decide +kernel)

/-- Row (2,15), `t = 6943 + 19683z`: buyer `131051319058 + 371504185344z`. -/
def route15r6943 : Chain :=
  ⟨⟨131051319058, 371504185344⟩, 21,
    [⟨⟨116490061387, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨109086257755, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r6943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131051319058 371504185344 :=
  path (face J) hinv route15r6943 (by decide +kernel)

/-- Row (2,15), `t = 7029 + 19683z`: buyer `132674514706 + 371504185344z`. -/
def route15r7029 : Chain :=
  ⟨⟨132674514706, 371504185344⟩, 21,
    [⟨⟨124242069547, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨55218697579, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r7029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132674514706 371504185344 :=
  path (face J) hinv route15r7029 (by decide +kernel)

/-- Row (2,15), `t = 7083 + 19683z`: buyer `133693730578 + 371504185344z`. -/
def route15r7083 : Chain :=
  ⟨⟨133693730578, 371504185344⟩, 21,
    [⟨⟨10575382987, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨70423035058, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3713714740, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨27821445940, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r7083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133693730578 371504185344 :=
  path (face J) hinv route15r7083 (by decide +kernel)

/-- Row (2,15), `t = 7188 + 19683z`: buyer `135675539218 + 371504185344z`. -/
def route15r7188 : Chain :=
  ⟨⟨135675539218, 371504185344⟩, 21,
    [⟨⟨10732147147, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨47644633810, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16959442420, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨8933368843, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨56467714132, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r7188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135675539218 371504185344 :=
  path (face J) hinv route15r7188 (by decide +kernel)

/-- Row (2,15), `t = 7195 + 19683z`: buyer `135807659794 + 371504185344z`. -/
def route15r7195 : Chain :=
  ⟨⟨135807659794, 371504185344⟩, 21,
    [⟨⟨120717919819, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨13413102130, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨2980689364, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨113045404564, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r7195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135807659794 371504185344 :=
  path (face J) hinv route15r7195 (by decide +kernel)

/-- Row (2,15), `t = 7283 + 19683z`: buyer `137468604178 + 371504185344z`. -/
def route15r7283 : Chain :=
  ⟨⟨137468604178, 371504185344⟩, 21,
    [⟨⟨57213981874, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨57213981883, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r7283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137468604178 371504185344 :=
  path (face J) hinv route15r7283 (by decide +kernel)

/-- Row (2,15), `t = 7364 + 19683z`: buyer `138997427986 + 371504185344z`. -/
def route15r7364 : Chain :=
  ⟨⟨138997427986, 371504185344⟩, 21,
    [⟨⟨24405584059, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨30888317323, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨58639539988, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨28925136667, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r7364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138997427986 371504185344 :=
  path (face J) hinv route15r7364 (by decide +kernel)

/-- Row (2,15), `t = 7449 + 19683z`: buyer `140601749266 + 371504185344z`. -/
def route15r7449 : Chain :=
  ⟨⟨140601749266, 371504185344⟩, 21,
    [⟨⟨118632725938, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨117035973163, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨117035973172, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r7449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140601749266 371504185344 :=
  path (face J) hinv route15r7449 (by decide +kernel)

/-- Row (2,15), `t = 7487 + 19683z`: buyer `141318975250 + 371504185344z`. -/
def route15r7487 : Chain :=
  ⟨⟨141318975250, 371504185344⟩, 21,
    [⟨⟨117632987371, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r7487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141318975250 371504185344 :=
  path (face J) hinv route15r7487 (by decide +kernel)

/-- Row (2,15), `t = 7578 + 19683z`: buyer `143036542738 + 371504185344z`. -/
def route15r7578 : Chain :=
  ⟨⟨143036542738, 371504185344⟩, 21,
    [⟨⟨56508263794, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1395265771, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨119062679275, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r7578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143036542738 371504185344 :=
  path (face J) hinv route15r7578 (by decide +kernel)

/-- Row (2,15), `t = 7605 + 19683z`: buyer `143546150674 + 371504185344z`. -/
def route15r7605 : Chain :=
  ⟨⟨143546150674, 371504185344⟩, 21,
    [⟨⟨11354724811, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨59743436788, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r7605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143546150674 371504185344 :=
  path (face J) hinv route15r7605 (by decide +kernel)

/-- Row (2,15), `t = 7650 + 19683z`: buyer `144395497234 + 371504185344z`. -/
def route15r7650 : Chain :=
  ⟨⟨144395497234, 371504185344⟩, 21,
    [⟨⟨25353393202, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨120193864075, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r7650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144395497234 371504185344 :=
  path (face J) hinv route15r7650 (by decide +kernel)

/-- Row (2,15), `t = 7774 + 19683z`: buyer `146735918866 + 371504185344z`. -/
def route15r7774 : Chain :=
  ⟨⟨146735918866, 371504185344⟩, 21,
    [⟨⟨91606511755, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨91606511764, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨30535503922, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨51528662866, 130459631616⟩, false, 29, 29⟩], 21⟩

theorem row15r7774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146735918866 371504185344 :=
  path (face J) hinv route15r7774 (by decide +kernel)

/-- Row (2,15), `t = 7791 + 19683z`: buyer `147056783122 + 371504185344z`. -/
def route15r7791 : Chain :=
  ⟨⟨147056783122, 371504185344⟩, 21,
    [⟨⟨77462009236, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨22951706482, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨61204550491, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r7791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147056783122 371504185344 :=
  path (face J) hinv route15r7791 (by decide +kernel)

/-- Row (2,15), `t = 7868 + 19683z`: buyer `148510109458 + 371504185344z`. -/
def route15r7868 : Chain :=
  ⟨⟨148510109458, 371504185344⟩, 21,
    [⟨⟨14667665131, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨123618840283, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r7868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148510109458 371504185344 :=
  path (face J) hinv route15r7868 (by decide +kernel)

/-- Row (2,15), `t = 7872 + 19683z`: buyer `148585606930 + 371504185344z`. -/
def route15r7872 : Chain :=
  ⟨⟨148585606930, 371504185344⟩, 21,
    [⟨⟨11753353675, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨30920420980, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26089105195, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨30920420971, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r7872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148585606930 371504185344 :=
  path (face J) hinv route15r7872 (by decide +kernel)

/-- Row (2,15), `t = 7980 + 19683z`: buyer `150624038674 + 371504185344z`. -/
def route15r7980 : Chain :=
  ⟨⟨150624038674, 371504185344⟩, 21,
    [⟨⟨70525384363, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨13223509579, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15672307636, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r7980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150624038674 371504185344 :=
  path (face J) hinv route15r7980 (by decide +kernel)

/-- Row (2,15), `t = 8230 + 19683z`: buyer `155342630674 + 371504185344z`. -/
def route15r8230 : Chain :=
  ⟨⟨155342630674, 371504185344⟩, 21,
    [⟨⟨138082338379, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨3030613723, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨568240075, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨129306186100, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155342630674 371504185344 :=
  path (face J) hinv route15r8230 (by decide +kernel)

/-- Row (2,15), `t = 8231 + 19683z`: buyer `155361505042 + 371504185344z`. -/
def route15r8231 : Chain :=
  ⟨⟨155361505042, 371504185344⟩, 21,
    [⟨⟨12289337803, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨11508259636, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨134862418, 322486272⟩, false, 14, 14⟩,
     ⟨⟨8082618571, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨64660948498, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r8231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155361505042 371504185344 :=
  path (face J) hinv route15r8231 (by decide +kernel)

/-- Row (2,15), `t = 8340 + 19683z`: buyer `157418811154 + 371504185344z`. -/
def route15r8340 : Chain :=
  ⟨⟨157418811154, 371504185344⟩, 21,
    [⟨⟨98275788820, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨24568947163, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨131034385099, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157418811154 371504185344 :=
  path (face J) hinv route15r8340 (by decide +kernel)

/-- Row (2,15), `t = 8462 + 19683z`: buyer `159721484050 + 371504185344z`. -/
def route15r8462 : Chain :=
  ⟨⟨159721484050, 371504185344⟩, 21,
    [⟨⟨134765002162, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨9348125266, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨66475557451, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r8462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159721484050 371504185344 :=
  path (face J) hinv route15r8462 (by decide +kernel)

/-- Row (2,15), `t = 8465 + 19683z`: buyer `159778107154 + 371504185344z`. -/
def route15r8465 : Chain :=
  ⟨⟨159778107154, 371504185344⟩, 21,
    [⟨⟨16624780948, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨132998247604, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159778107154 371504185344 :=
  path (face J) hinv route15r8465 (by decide +kernel)

/-- Row (2,15), `t = 8517 + 19683z`: buyer `160759574290 + 371504185344z`. -/
def route15r8517 : Chain :=
  ⟨⟨160759574290, 371504185344⟩, 21,
    [⟨⟨12716333515, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨20094946795, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨80379787186, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨16726901707, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨100361410804, 231928233984⟩, false, 33, 33⟩], 21⟩

theorem row15r8517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160759574290 371504185344 :=
  path (face J) hinv route15r8517 (by decide +kernel)

/-- Row (2,15), `t = 8594 + 19683z`: buyer `162212900626 + 371504185344z`. -/
def route15r8594 : Chain :=
  ⟨⟨162212900626, 371504185344⟩, 21,
    [⟨⟨85445478514, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨135024953707, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162212900626 371504185344 :=
  path (face J) hinv route15r8594 (by decide +kernel)

/-- Row (2,15), `t = 8621 + 19683z`: buyer `162722508562 + 371504185344z`. -/
def route15r8621 : Chain :=
  ⟨⟨162722508562, 371504185344⟩, 21,
    [⟨⟨32142717739, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨50793430546, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨20340313588, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨67724574004, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r8621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162722508562 371504185344 :=
  path (face J) hinv route15r8621 (by decide +kernel)

/-- Row (2,15), `t = 8625 + 19683z`: buyer `162798006034 + 371504185344z`. -/
def route15r8625 : Chain :=
  ⟨⟨162798006034, 371504185344⟩, 21,
    [⟨⟨12877576651, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨20349750763, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨81399003058, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨67755995803, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r8625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162798006034 371504185344 :=
  path (face J) hinv route15r8625 (by decide +kernel)

/-- Row (2,15), `t = 8757 + 19683z`: buyer `165289422610 + 371504185344z`. -/
def route15r8757 : Chain :=
  ⟨⟨165289422610, 371504185344⟩, 21,
    [⟨⟨43533016660, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨58044022363, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨137585830411, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165289422610 371504185344 :=
  path (face J) hinv route15r8757 (by decide +kernel)

/-- Row (2,15), `t = 8882 + 19683z`: buyer `167648718610 + 371504185344z`. -/
def route15r8882 : Chain :=
  ⟨⟨167648718610, 371504185344⟩, 21,
    [⟨⟨13261275595, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨20956089835, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨99347388850, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨20956089844, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨139549692916, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167648718610 371504185344 :=
  path (face J) hinv route15r8882 (by decide +kernel)

/-- Row (2,15), `t = 8917 + 19683z`: buyer `168309321490 + 371504185344z`. -/
def route15r8917 : Chain :=
  ⟨⟨168309321490, 371504185344⟩, 21,
    [⟨⟨19701502651, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨71005495060, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨112206214450, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨70049787211, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨78806010610, 173946175488⟩, false, 31, 31⟩], 21⟩

theorem row15r8917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168309321490 371504185344 :=
  path (face J) hinv route15r8917 (by decide +kernel)

/-- Row (2,15), `t = 8970 + 19683z`: buyer `169309662994 + 371504185344z`. -/
def route15r8970 : Chain :=
  ⟨⟨169309662994, 371504185344⟩, 21,
    [⟨⟨158548783627, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨70466126059, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r8970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169309662994 371504185344 :=
  path (face J) hinv route15r8970 (by decide +kernel)

/-- Row (2,15), `t = 8975 + 19683z`: buyer `169404034834 + 371504185344z`. -/
def route15r8975 : Chain :=
  ⟨⟨169404034834, 371504185344⟩, 21,
    [⟨⟨141010806619, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169404034834 371504185344 :=
  path (face J) hinv route15r8975 (by decide +kernel)

/-- Row (2,15), `t = 9102 + 19683z`: buyer `171801079570 + 371504185344z`. -/
def route15r9102 : Chain :=
  ⟨⟨171801079570, 371504185344⟩, 21,
    [⟨⟨67872031435, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨143006090923, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171801079570 371504185344 :=
  path (face J) hinv route15r9102 (by decide +kernel)

/-- Row (2,15), `t = 9114 + 19683z`: buyer `172027571986 + 371504185344z`. -/
def route15r9114 : Chain :=
  ⟨⟨172027571986, 371504185344⟩, 21,
    [⟨⟨13607649739, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨21503446507, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨86013786034, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨71597310859, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r9114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172027571986 371504185344 :=
  path (face J) hinv route15r9114 (by decide +kernel)

/-- Row (2,15), `t = 9129 + 19683z`: buyer `172310687506 + 371504185344z`. -/
def route15r9129 : Chain :=
  ⟨⟨172310687506, 371504185344⟩, 21,
    [⟨⟨71715142603, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨53786356939, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨72693571348, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨71715142612, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r9129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172310687506 371504185344 :=
  path (face J) hinv route15r9129 (by decide +kernel)

/-- Row (2,15), `t = 9392 + 19683z`: buyer `177274646290 + 371504185344z`. -/
def route15r9392 : Chain :=
  ⟨⟨177274646290, 371504185344⟩, 21,
    [⟨⟨83003766706, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨41501883250, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨147562251931, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r9392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177274646290 371504185344 :=
  path (face J) hinv route15r9392 (by decide +kernel)

/-- Row (2,15), `t = 9483 + 19683z`: buyer `178992213778 + 371504185344z`. -/
def route15r9483 : Chain :=
  ⟨⟨178992213778, 371504185344⟩, 21,
    [⟨⟨148991943835, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178992213778 371504185344 :=
  path (face J) hinv route15r9483 (by decide +kernel)

/-- Row (2,15), `t = 9519 + 19683z`: buyer `179671691026 + 371504185344z`. -/
def route15r9519 : Chain :=
  ⟨⟨179671691026, 371504185344⟩, 21,
    [⟨⟨149557536235, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r9519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179671691026 371504185344 :=
  path (face J) hinv route15r9519 (by decide +kernel)

/-- Row (2,15), `t = 9591 + 19683z`: buyer `181030645522 + 371504185344z`. -/
def route15r9591 : Chain :=
  ⟨⟨181030645522, 371504185344⟩, 21,
    [⟨⟨95357706283, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2354511250, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨150688721035, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r9591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181030645522 371504185344 :=
  path (face J) hinv route15r9591 (by decide +kernel)

/-- Row (2,15), `t = 9610 + 19683z`: buyer `181389258514 + 371504185344z`. -/
def route15r9610 : Chain :=
  ⟨⟨181389258514, 371504185344⟩, 21,
    [⟨⟨150987228139, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181389258514 371504185344 :=
  path (face J) hinv route15r9610 (by decide +kernel)

/-- Row (2,15), `t = 9637 + 19683z`: buyer `181898866450 + 371504185344z`. -/
def route15r9637 : Chain :=
  ⟨⟨181898866450, 371504185344⟩, 21,
    [⟨⟨14388484555, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨22737358315, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨90949433266, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨76738584340, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨151411422475, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨75705711220, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r9637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181898866450 371504185344 :=
  path (face J) hinv route15r9637 (by decide +kernel)

/-- Row (2,15), `t = 9644 + 19683z`: buyer `182030987026 + 371504185344z`. -/
def route15r9644 : Chain :=
  ⟨⟨182030987026, 371504185344⟩, 21,
    [⟨⟨95884635124, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨8532702514, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨56820524491, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨151521398740, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182030987026 371504185344 :=
  path (face J) hinv route15r9644 (by decide +kernel)

/-- Row (2,15), `t = 9898 + 19683z`: buyer `186825076498 + 371504185344z`. -/
def route15r9898 : Chain :=
  ⟨⟨186825076498, 371504185344⟩, 21,
    [⟨⟨14778155467, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨20758341835, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨155511967348, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186825076498 371504185344 :=
  path (face J) hinv route15r9898 (by decide +kernel)

/-- Row (2,15), `t = 9900 + 19683z`: buyer `186862825234 + 371504185344z`. -/
def route15r9900 : Chain :=
  ⟨⟨186862825234, 371504185344⟩, 21,
    [⟨⟨174986312788, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨7291096363, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨155543389147, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186862825234 371504185344 :=
  path (face J) hinv route15r9900 (by decide +kernel)

/-- Row (2,15), `t = 10172 + 19683z`: buyer `191996653330 + 371504185344z`. -/
def route15r10172 : Chain :=
  ⟨⟨191996653330, 371504185344⟩, 21,
    [⟨⟨29965641364, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨79908376978, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r10172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191996653330 371504185344 :=
  path (face J) hinv route15r10172 (by decide +kernel)

/-- Row (2,15), `t = 10185 + 19683z`: buyer `192242020114 + 371504185344z`. -/
def route15r10185 : Chain :=
  ⟨⟨192242020114, 371504185344⟩, 21,
    [⟨⟨15206644171, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨16877214388, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨45005905108, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨40005248914, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r10185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192242020114 371504185344 :=
  path (face J) hinv route15r10185 (by decide +kernel)

/-- Row (2,15), `t = 10263 + 19683z`: buyer `193714220818 + 371504185344z`. -/
def route15r10263 : Chain :=
  ⟨⟨193714220818, 371504185344⟩, 21,
    [⟨⟨163446373810, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨57396806164, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨80623222930, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45350562898, 86973087744⟩, false, 30, 30⟩], 21⟩

theorem row15r10263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193714220818 371504185344 :=
  path (face J) hinv route15r10263 (by decide +kernel)

/-- Row (2,15), `t = 10302 + 19683z`: buyer `194450321170 + 371504185344z`. -/
def route15r10302 : Chain :=
  ⟨⟨194450321170, 371504185344⟩, 21,
    [⟨⟨60697189108, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨20232396370, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r10302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194450321170 371504185344 :=
  path (face J) hinv route15r10302 (by decide +kernel)

/-- Row (2,15), `t = 10374 + 19683z`: buyer `195809275666 + 371504185344z`. -/
def route15r10374 : Chain :=
  ⟨⟨195809275666, 371504185344⟩, 21,
    [⟨⟨15488819659, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨24476159467, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨97904637874, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨38678375467, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨162990355762, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195809275666 371504185344 :=
  path (face J) hinv route15r10374 (by decide +kernel)

/-- Row (2,15), `t = 10406 + 19683z`: buyer `196413255442 + 371504185344z`. -/
def route15r10406 : Chain :=
  ⟨⟨196413255442, 371504185344⟩, 21,
    [⟨⟨12932560027, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨43647390091, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨116393040370, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨163493104564, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196413255442 371504185344 :=
  path (face J) hinv route15r10406 (by decide +kernel)

/-- Row (2,15), `t = 10408 + 19683z`: buyer `196451004178 + 371504185344z`. -/
def route15r10408 : Chain :=
  ⟨⟨196451004178, 371504185344⟩, 21,
    [⟨⟨174623114827, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨163524526363, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r10408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196451004178 371504185344 :=
  path (face J) hinv route15r10408 (by decide +kernel)

/-- Row (2,15), `t = 10497 + 19683z`: buyer `198130822930 + 371504185344z`. -/
def route15r10497 : Chain :=
  ⟨⟨198130822930, 371504185344⟩, 21,
    [⟨⟨15672457675, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨24766352875, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨99065411506, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨30923024338, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨164922796468, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198130822930 371504185344 :=
  path (face J) hinv route15r10497 (by decide +kernel)

/-- Row (2,15), `t = 10653 + 19683z`: buyer `201075224338 + 371504185344z`. -/
def route15r10653 : Chain :=
  ⟨⟨201075224338, 371504185344⟩, 21,
    [⟨⟨47073852244, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨83686848436, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r10653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201075224338 371504185344 :=
  path (face J) hinv route15r10653 (by decide +kernel)

/-- Row (2,15), `t = 10660 + 19683z`: buyer `201207344914 + 371504185344z`. -/
def route15r10660 : Chain :=
  ⟨⟨201207344914, 371504185344⟩, 21,
    [⟨⟨178850973259, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨1768423924, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨19872330292, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨167483673172, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201207344914 371504185344 :=
  path (face J) hinv route15r10660 (by decide +kernel)

/-- Row (2,15), `t = 10680 + 19683z`: buyer `201584832274 + 371504185344z`. -/
def route15r10680 : Chain :=
  ⟨⟨201584832274, 371504185344⟩, 21,
    [⟨⟨15945675211, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨39819226132, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨13273075378, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨83898945586, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r10680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201584832274 371504185344 :=
  path (face J) hinv route15r10680 (by decide +kernel)

/-- Row (2,15), `t = 10698 + 19683z`: buyer `201924570898 + 371504185344z`. -/
def route15r10698 : Chain :=
  ⟨⟨201924570898, 371504185344⟩, 21,
    [⟨⟨170373856690, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨53181779986, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨63030257515, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨3323861236, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨168080687371, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201924570898 371504185344 :=
  path (face J) hinv route15r10698 (by decide +kernel)

/-- Row (2,15), `t = 10748 + 19683z`: buyer `202868289298 + 371504185344z`. -/
def route15r10748 : Chain :=
  ⟨⟨202868289298, 371504185344⟩, 21,
    [⟨⟨84433116187, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r10748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202868289298 371504185344 :=
  path (face J) hinv route15r10748 (by decide +kernel)

/-- Row (2,15), `t = 10751 + 19683z`: buyer `202924912402 + 371504185344z`. -/
def route15r10751 : Chain :=
  ⟨⟨202924912402, 371504185344⟩, 21,
    [⟨⟨190027535707, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨35630162866, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨168913365076, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202924912402 371504185344 :=
  path (face J) hinv route15r10751 (by decide +kernel)

/-- Row (2,15), `t = 10916 + 19683z`: buyer `206039183122 + 371504185344z`. -/
def route15r10916 : Chain :=
  ⟨⟨206039183122, 371504185344⟩, 21,
    [⟨⟨128629247707, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨45786485170, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨171505663579, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206039183122 371504185344 :=
  path (face J) hinv route15r10916 (by decide +kernel)

/-- Row (2,15), `t = 10933 + 19683z`: buyer `206360047378 + 371504185344z`. -/
def route15r10933 : Chain :=
  ⟨⟨206360047378, 371504185344⟩, 21,
    [⟨⟨171772748875, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨171772748884, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206360047378 371504185344 :=
  path (face J) hinv route15r10933 (by decide +kernel)

/-- Row (2,15), `t = 10973 + 19683z`: buyer `207115022098 + 371504185344z`. -/
def route15r10973 : Chain :=
  ⟨⟨207115022098, 371504185344⟩, 21,
    [⟨⟨43100296219, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r10973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207115022098 371504185344 :=
  path (face J) hinv route15r10973 (by decide +kernel)

/-- Row (2,15), `t = 11043 + 19683z`: buyer `208436227858 + 371504185344z`. -/
def route15r11043 : Chain :=
  ⟨⟨208436227858, 371504185344⟩, 21,
    [⟨⟨173500947883, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208436227858 371504185344 :=
  path (face J) hinv route15r11043 (by decide +kernel)

/-- Row (2,15), `t = 11056 + 19683z`: buyer `208681594642 + 371504185344z`. -/
def route15r11056 : Chain :=
  ⟨⟨208681594642, 371504185344⟩, 21,
    [⟨⟨185494750795, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨5428287154, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨43426297396, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r11056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208681594642 371504185344 :=
  path (face J) hinv route15r11056 (by decide +kernel)

/-- Row (2,15), `t = 11070 + 19683z`: buyer `208945835794 + 371504185344z`. -/
def route15r11070 : Chain :=
  ⟨⟨208945835794, 371504185344⟩, 21,
    [⟨⟨123819754546, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨36687334699, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨18343667476, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨86962571092, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r11070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208945835794 371504185344 :=
  path (face J) hinv route15r11070 (by decide +kernel)

/-- Row (2,15), `t = 11256 + 19683z`: buyer `212456468242 + 371504185344z`. -/
def route15r11256 : Chain :=
  ⟨⟨212456468242, 371504185344⟩, 21,
    [⟨⟨16805638603, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨176847369652, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3108645163, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨88423684795, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r11256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212456468242 371504185344 :=
  path (face J) hinv route15r11256 (by decide +kernel)

/-- Row (2,15), `t = 11297 + 19683z`: buyer `213230317330 + 371504185344z`. -/
def route15r11297 : Chain :=
  ⟨⟨213230317330, 371504185344⟩, 21,
    [⟨⟨101201107636, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨133118637364, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨177491516491, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213230317330 371504185344 :=
  path (face J) hinv route15r11297 (by decide +kernel)

/-- Row (2,15), `t = 11328 + 19683z`: buyer `213815422738 + 371504185344z`. -/
def route15r11328 : Chain :=
  ⟨⟨213815422738, 371504185344⟩, 21,
    [⟨⟨16913134027, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨88989277204, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨88989277195, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r11328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213815422738 371504185344 :=
  path (face J) hinv route15r11328 (by decide +kernel)

/-- Row (2,15), `t = 11419 + 19683z`: buyer `215532990226 + 371504185344z`. -/
def route15r11419 : Chain :=
  ⟨⟨215532990226, 371504185344⟩, 21,
    [⟨⟨17048996299, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨75687853915, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨90927980308, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨89704123147, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨75687853906, 130459631616⟩, false, 29, 29⟩], 21⟩

theorem row15r11419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215532990226 371504185344 :=
  path (face J) hinv route15r11419 (by decide +kernel)

/-- Row (2,15), `t = 11424 + 19683z`: buyer `215627362066 + 371504185344z`. -/
def route15r11424 : Chain :=
  ⟨⟨215627362066, 371504185344⟩, 21,
    [⟨⟨21296529586, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨179486800795, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215627362066 371504185344 :=
  path (face J) hinv route15r11424 (by decide +kernel)

/-- Row (2,15), `t = 11585 + 19683z`: buyer `218666135314 + 371504185344z`. -/
def route15r11585 : Chain :=
  ⟨⟨218666135314, 371504185344⟩, 21,
    [⟨⟨204768287659, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨43193310706, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨27333266932, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨182016255700, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218666135314 371504185344 :=
  path (face J) hinv route15r11585 (by decide +kernel)

/-- Row (2,15), `t = 11673 + 19683z`: buyer `220327079698 + 371504185344z`. -/
def route15r11673 : Chain :=
  ⟨⟨220327079698, 371504185344⟩, 21,
    [⟨⟨91699407451, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r11673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220327079698 371504185344 :=
  path (face J) hinv route15r11673 (by decide +kernel)

/-- Row (2,15), `t = 11787 + 19683z`: buyer `222478757650 + 371504185344z`. -/
def route15r11787 : Chain :=
  ⟨⟨222478757650, 371504185344⟩, 21,
    [⟨⟨187716451762, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨23148732187, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r11787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222478757650 371504185344 :=
  path (face J) hinv route15r11787 (by decide +kernel)

/-- Row (2,15), `t = 11862 + 19683z`: buyer `223894335250 + 371504185344z`. -/
def route15r11862 : Chain :=
  ⟨⟨223894335250, 371504185344⟩, 21,
    [⟨⟨17710391755, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨34944032818, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨23296021876, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r11862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223894335250 371504185344 :=
  path (face J) hinv route15r11862 (by decide +kernel)

/-- Row (2,15), `t = 11949 + 19683z`: buyer `225536405266 + 371504185344z`. -/
def route15r11949 : Chain :=
  ⟨⟨225536405266, 371504185344⟩, 21,
    [⟨⟨187735023307, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r11949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225536405266 371504185344 :=
  path (face J) hinv route15r11949 (by decide +kernel)

/-- Row (2,15), `t = 11981 + 19683z`: buyer `226140385042 + 371504185344z`. -/
def route15r11981 : Chain :=
  ⟨⟨226140385042, 371504185344⟩, 21,
    [⟨⟨190805949874, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨52941873403, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨35294582260, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨52941874708, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨91912978, 150994944⟩, true, 24, 24⟩,
     ⟨⟨47059443028, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r11981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226140385042 371504185344 :=
  path (face J) hinv route15r11981 (by decide +kernel)

/-- Row (2,15), `t = 11999 + 19683z`: buyer `226480123666 + 371504185344z`. -/
def route15r11999 : Chain :=
  ⟨⟨226480123666, 371504185344⟩, 21,
    [⟨⟨22368407275, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨94260284155, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r11999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226480123666 371504185344 :=
  path (face J) hinv route15r11999 (by decide +kernel)

/-- Row (2,15), `t = 12093 + 19683z`: buyer `228254314258 + 371504185344z`. -/
def route15r12093 : Chain :=
  ⟨⟨228254314258, 371504185344⟩, 21,
    [⟨⟨192589577650, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨189997392907, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨189997392916, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r12093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228254314258 371504185344 :=
  path (face J) hinv route15r12093 (by decide +kernel)

/-- Row (2,15), `t = 12204 + 19683z`: buyer `230349369106 + 371504185344z`. -/
def route15r12204 : Chain :=
  ⟨⟨230349369106, 371504185344⟩, 21,
    [⟨⟨136503329842, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨97178640148, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨60668146603, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨95870651410, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r12204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230349369106 371504185344 :=
  path (face J) hinv route15r12204 (by decide +kernel)

/-- Row (2,15), `t = 12222 + 19683z`: buyer `230689107730 + 371504185344z`. -/
def route15r12222 : Chain :=
  ⟨⟨230689107730, 371504185344⟩, 21,
    [⟨⟨194643934642, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨81010166770, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨192024099019, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r12222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230689107730 371504185344 :=
  path (face J) hinv route15r12222 (by decide +kernel)

/-- Row (2,15), `t = 12435 + 19683z`: buyer `234709348114 + 371504185344z`. -/
def route15r12435 : Chain :=
  ⟨⟨234709348114, 371504185344⟩, 21,
    [⟨⟨18565876171, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨29338668523, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨117354674098, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨97685260075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨97685260363, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r12435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234709348114 371504185344 :=
  path (face J) hinv route15r12435 (by decide +kernel)

/-- Row (2,15), `t = 12567 + 19683z`: buyer `237200764690 + 371504185344z`. -/
def route15r12567 : Chain :=
  ⟨⟨237200764690, 371504185344⟩, 21,
    [⟨⟨18762951115, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨105422562091, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨100069072660, 156728328192⟩, true, 15, 15⟩,
     ⟨⟨197444359531, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r12567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237200764690 371504185344 :=
  path (face J) hinv route15r12567 (by decide +kernel)

/-- Row (2,15), `t = 12594 + 19683z`: buyer `237710372626 + 371504185344z`. -/
def route15r12594 : Chain :=
  ⟨⟨237710372626, 371504185344⟩, 21,
    [⟨⟨98934276907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨27825265387, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨111301061554, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨98934276916, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r12594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237710372626 371504185344 :=
  path (face J) hinv route15r12594 (by decide +kernel)

/-- Row (2,15), `t = 12689 + 19683z`: buyer `239503437586 + 371504185344z`. -/
def route15r12689 : Chain :=
  ⟨⟨239503437586, 371504185344⟩, 21,
    [⟨⟨189237284020, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨53222986162, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨99680544667, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r12689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239503437586 371504185344 :=
  path (face J) hinv route15r12689 (by decide +kernel)

/-- Row (2,15), `t = 12984 + 19683z`: buyer `245071376146 + 371504185344z`. -/
def route15r12984 : Chain :=
  ⟨⟨245071376146, 371504185344⟩, 21,
    [⟨⟨64545547627, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12749737771, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨203995804843, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r12984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245071376146 371504185344 :=
  path (face J) hinv route15r12984 (by decide +kernel)

/-- Row (2,15), `t = 13011 + 19683z`: buyer `245580984082 + 371504185344z`. -/
def route15r13011 : Chain :=
  ⟨⟨245580984082, 371504185344⟩, 21,
    [⟨⟨19425839563, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨153314999371, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨25552499851, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨102209999572, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r13011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245580984082 371504185344 :=
  path (face J) hinv route15r13011 (by decide +kernel)

/-- Row (2,15), `t = 13197 + 19683z`: buyer `249091616530 + 371504185344z`. -/
def route15r13197 : Chain :=
  ⟨⟨249091616530, 371504185344⟩, 21,
    [⟨⟨19703536075, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨110707385131, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨116630002450, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨103671113275, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r13197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 249091616530 371504185344 :=
  path (face J) hinv route15r13197 (by decide +kernel)

/-- Row (2,15), `t = 13238 + 19683z`: buyer `249865465618 + 371504185344z`. -/
def route15r13238 : Chain :=
  ⟨⟨249865465618, 371504185344⟩, 21,
    [⟨⟨131616376948, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨207986373451, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r13238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 249865465618 371504185344 :=
  path (face J) hinv route15r13238 (by decide +kernel)

/-- Row (2,15), `t = 13331 + 19683z`: buyer `251620781842 + 371504185344z`. -/
def route15r13331 : Chain :=
  ⟨⟨251620781842, 371504185344⟩, 21,
    [⟨⟨149108611474, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨29453552884, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨209447487154, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r13331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251620781842 371504185344 :=
  path (face J) hinv route15r13331 (by decide +kernel)

/-- Row (2,15), `t = 13401 + 19683z`: buyer `252941987602 + 371504185344z`. -/
def route15r13401 : Chain :=
  ⟨⟨252941987602, 371504185344⟩, 21,
    [⟨⟨210547250155, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r13401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252941987602 371504185344 :=
  path (face J) hinv route15r13401 (by decide +kernel)

/-- Row (2,15), `t = 13614 + 19683z`: buyer `256962227986 + 371504185344z`. -/
def route15r13614 : Chain :=
  ⟨⟨256962227986, 371504185344⟩, 21,
    [⟨⟨120315190420, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨106946835931, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r13614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256962227986 371504185344 :=
  path (face J) hinv route15r13614 (by decide +kernel)

/-- Row (2,15), `t = 13617 + 19683z`: buyer `257018851090 + 371504185344z`. -/
def route15r13617 : Chain :=
  ⟨⟨257018851090, 371504185344⟩, 21,
    [⟨⟨67692207691, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨32127356404, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨11282034619, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨213940804564, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r13617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257018851090 371504185344 :=
  path (face J) hinv route15r13617 (by decide +kernel)

/-- Row (2,15), `t = 13637 + 19683z`: buyer `257396338450 + 371504185344z`. -/
def route15r13637 : Chain :=
  ⟨⟨257396338450, 371504185344⟩, 21,
    [⟨⟨26781877819, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨107127511282, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r13637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257396338450 371504185344 :=
  path (face J) hinv route15r13637 (by decide +kernel)

/-- Row (2,15), `t = 13695 + 19683z`: buyer `258491051794 + 371504185344z`. -/
def route15r13695 : Chain :=
  ⟨⟨258491051794, 371504185344⟩, 21,
    [⟨⟨20447046091, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨136159895611, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨30257754580, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨107583127444, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨53791563691, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r13695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258491051794 371504185344 :=
  path (face J) hinv route15r13695 (by decide +kernel)

/-- Row (2,15), `t = 13803 + 19683z`: buyer `260529483538 + 371504185344z`. -/
def route15r13803 : Chain :=
  ⟨⟨260529483538, 371504185344⟩, 21,
    [⟨⟨20608289227, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨216863031988, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨40661818507, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨238252843, 339738624⟩, true, 22, 22⟩,
     ⟨⟨27107878996, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r13803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260529483538 371504185344 :=
  path (face J) hinv route15r13803 (by decide +kernel)

/-- Row (2,15), `t = 13839 + 19683z`: buyer `261208960786 + 371504185344z`. -/
def route15r13839 : Chain :=
  ⟨⟨261208960786, 371504185344⟩, 21,
    [⟨⟨54357156091, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r13839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261208960786 371504185344 :=
  path (face J) hinv route15r13839 (by decide +kernel)

/-- Row (2,15), `t = 14145 + 19683z`: buyer `266984517394 + 371504185344z`. -/
def route15r14145 : Chain :=
  ⟨⟨266984517394, 371504185344⟩, 21,
    [⟨⟨41669279956, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10417319956, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨17579227483, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨111118079890, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r14145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 266984517394 371504185344 :=
  path (face J) hinv route15r14145 (by decide +kernel)

/-- Row (2,15), `t = 14163 + 19683z`: buyer `267324256018 + 371504185344z`. -/
def route15r14163 : Chain :=
  ⟨⟨267324256018, 371504185344⟩, 21,
    [⟨⟨187750369108, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨222518955979, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267324256018 371504185344 :=
  path (face J) hinv route15r14163 (by decide +kernel)

/-- Row (2,15), `t = 14294 + 19683z`: buyer `269796798226 + 371504185344z`. -/
def route15r14294 : Chain :=
  ⟨⟨269796798226, 371504185344⟩, 21,
    [⟨⟨17764398235, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨47371728628, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨56144270971, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r14294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269796798226 371504185344 :=
  path (face J) hinv route15r14294 (by decide +kernel)

/-- Row (2,15), `t = 14381 + 19683z`: buyer `271438868242 + 371504185344z`. -/
def route15r14381 : Chain :=
  ⟨⟨271438868242, 371504185344⟩, 21,
    [⟨⟨225943932187, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271438868242 371504185344 :=
  path (face J) hinv route15r14381 (by decide +kernel)

/-- Row (2,15), `t = 14456 + 19683z`: buyer `272854445842 + 371504185344z`. -/
def route15r14456 : Chain :=
  ⟨⟨272854445842, 371504185344⟩, 21,
    [⟨⟨230220938674, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨255512530891, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨95817199060, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨85170843604, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨28390281211, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r14456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272854445842 371504185344 :=
  path (face J) hinv route15r14456 (by decide +kernel)

/-- Row (2,15), `t = 14539 + 19683z`: buyer `274421018386 + 371504185344z`. -/
def route15r14539 : Chain :=
  ⟨⟨274421018386, 371504185344⟩, 21,
    [⟨⟨243929794123, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨114213127195, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r14539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274421018386 371504185344 :=
  path (face J) hinv route15r14539 (by decide +kernel)

/-- Row (2,15), `t = 14562 + 19683z`: buyer `274855128850 + 371504185344z`. -/
def route15r14562 : Chain :=
  ⟨⟨274855128850, 371504185344⟩, 21,
    [⟨⟨21741470155, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨34356891115, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨137427564466, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨193039542091, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨114393802546, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r14562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274855128850 371504185344 :=
  path (face J) hinv route15r14562 (by decide +kernel)

/-- Row (2,15), `t = 14796 + 19683z`: buyer `279271730962 + 371504185344z`. -/
def route15r14796 : Chain :=
  ⟨⟨279271730962, 371504185344⟩, 21,
    [⟨⟨165494359090, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨4086280459, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨41373589780, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨232463955700, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279271730962 371504185344 :=
  path (face J) hinv route15r14796 (by decide +kernel)

/-- Row (2,15), `t = 14798 + 19683z`: buyer `279309479698 + 371504185344z`. -/
def route15r14798 : Chain :=
  ⟨⟨279309479698, 371504185344⟩, 21,
    [⟨⟨22093816267, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨34913684971, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨139654739890, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨232495377499, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r14798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279309479698 371504185344 :=
  path (face J) hinv route15r14798 (by decide +kernel)

/-- Row (2,15), `t = 14855 + 19683z`: buyer `280385318674 + 371504185344z`. -/
def route15r14855 : Chain :=
  ⟨⟨280385318674, 371504185344⟩, 21,
    [⟨⟨58347724699, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1823366395, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨233390898802, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280385318674 371504185344 :=
  path (face J) hinv route15r14855 (by decide +kernel)

/-- Row (2,15), `t = 14865 + 19683z`: buyer `280574062354 + 371504185344z`. -/
def route15r14865 : Chain :=
  ⟨⟨280574062354, 371504185344⟩, 21,
    [⟨⟨116774003899, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r14865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280574062354 371504185344 :=
  path (face J) hinv route15r14865 (by decide +kernel)

/-- Row (2,15), `t = 14889 + 19683z`: buyer `281027047186 + 371504185344z`. -/
def route15r14889 : Chain :=
  ⟨⟨281027047186, 371504185344⟩, 21,
    [⟨⟨233925069403, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281027047186 371504185344 :=
  path (face J) hinv route15r14889 (by decide +kernel)

/-- Row (2,15), `t = 14946 + 19683z`: buyer `282102886162 + 371504185344z`. -/
def route15r14946 : Chain :=
  ⟨⟨282102886162, 371504185344⟩, 21,
    [⟨⟨58705147675, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r14946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282102886162 371504185344 :=
  path (face J) hinv route15r14946 (by decide +kernel)

/-- Row (2,15), `t = 15016 + 19683z`: buyer `283424091922 + 371504185344z`. -/
def route15r15016 : Chain :=
  ⟨⟨283424091922, 371504185344⟩, 21,
    [⟨⟨235920353707, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283424091922 371504185344 :=
  path (face J) hinv route15r15016 (by decide +kernel)

/-- Row (2,15), `t = 15043 + 19683z`: buyer `283933699858 + 371504185344z`. -/
def route15r15043 : Chain :=
  ⟨⟨283933699858, 371504185344⟩, 21,
    [⟨⟨252385510987, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨3327348043, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨29543068468, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨118172274004, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283933699858 371504185344 :=
  path (face J) hinv route15r15043 (by decide +kernel)

/-- Row (2,15), `t = 15050 + 19683z`: buyer `284065820434 + 371504185344z`. -/
def route15r15050 : Chain :=
  ⟨⟨284065820434, 371504185344⟩, 21,
    [⟨⟨22470050251, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨133005669931, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨22167611668, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨236454524308, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284065820434 371504185344 :=
  path (face J) hinv route15r15050 (by decide +kernel)

/-- Row (2,15), `t = 15078 + 19683z`: buyer `284594302738 + 371504185344z`. -/
def route15r15078 : Chain :=
  ⟨⟨284594302738, 371504185344⟩, 21,
    [⟨⟨22511854027, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨35574287851, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨142297151410, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨14805901810, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨177670822132, 231928233984⟩, false, 33, 33⟩], 21⟩

theorem row15r15078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284594302738 371504185344 :=
  path (face J) hinv route15r15078 (by decide +kernel)

/-- Row (2,15), `t = 15138 + 19683z`: buyer `285726764818 + 371504185344z`. -/
def route15r15138 : Chain :=
  ⟨⟨285726764818, 371504185344⟩, 21,
    [⟨⟨241081957810, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨100337519602, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨118918541755, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285726764818 371504185344 :=
  path (face J) hinv route15r15138 (by decide +kernel)

/-- Row (2,15), `t = 15161 + 19683z`: buyer `286160875282 + 371504185344z`. -/
def route15r15161 : Chain :=
  ⟨⟨286160875282, 371504185344⟩, 21,
    [⟨⟨133986619243, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨7443701074, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨25465243924, 33059881728⟩, true, 8, 8⟩,
     ⟨⟨119099217106, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286160875282 371504185344 :=
  path (face J) hinv route15r15161 (by decide +kernel)

/-- Row (2,15), `t = 15306 + 19683z`: buyer `288897658642 + 371504185344z`. -/
def route15r15306 : Chain :=
  ⟨⟨288897658642, 371504185344⟩, 21,
    [⟨⟨240476514715, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r15306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288897658642 371504185344 :=
  path (face J) hinv route15r15306 (by decide +kernel)

/-- Row (2,15), `t = 15342 + 19683z`: buyer `289577135890 + 371504185344z`. -/
def route15r15342 : Chain :=
  ⟨⟨289577135890, 371504185344⟩, 21,
    [⟨⟨22906003915, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨36197141995, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨144788567986, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨241042107115, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r15342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289577135890 371504185344 :=
  path (face J) hinv route15r15342 (by decide +kernel)

/-- Row (2,15), `t = 15397 + 19683z`: buyer `290615226130 + 371504185344z`. -/
def route15r15397 : Chain :=
  ⟨⟨290615226130, 371504185344⟩, 21,
    [⟨⟨241906206619, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290615226130 371504185344 :=
  path (face J) hinv route15r15397 (by decide +kernel)

/-- Row (2,15), `t = 15464 + 19683z`: buyer `291879808786 + 371504185344z`. -/
def route15r15464 : Chain :=
  ⟨⟨291879808786, 371504185344⟩, 21,
    [⟨⟨23088148939, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨36484976107, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨145939904434, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨121479418459, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r15464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291879808786 371504185344 :=
  path (face J) hinv route15r15464 (by decide +kernel)

/-- Row (2,15), `t = 15558 + 19683z`: buyer `293653999378 + 371504185344z`. -/
def route15r15558 : Chain :=
  ⟨⟨293653999378, 371504185344⟩, 21,
    [⟨⟨247770561970, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨77340971026, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1812679003, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨4833810676, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨244435661524, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293653999378 371504185344 :=
  path (face J) hinv route15r15558 (by decide +kernel)

/-- Row (2,15), `t = 15578 + 19683z`: buyer `294031486738 + 371504185344z`. -/
def route15r15578 : Chain :=
  ⟨⟨294031486738, 371504185344⟩, 21,
    [⟨⟨30593734939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨65340330418, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨122374939762, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294031486738 371504185344 :=
  path (face J) hinv route15r15578 (by decide +kernel)

/-- Row (2,15), `t = 15723 + 19683z`: buyer `296768270098 + 371504185344z`. -/
def route15r15723 : Chain :=
  ⟨⟨296768270098, 371504185344⟩, 21,
    [⟨⟨104214920635, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨30878494939, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9770148811, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨247027960027, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r15723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296768270098 371504185344 :=
  path (face J) hinv route15r15723 (by decide +kernel)

/-- Row (2,15), `t = 15812 + 19683z`: buyer `298448088850 + 371504185344z`. -/
def route15r15812 : Chain :=
  ⟨⟨298448088850, 371504185344⟩, 21,
    [⟨⟨13100601979, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨37306011124, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨248426230132, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298448088850 371504185344 :=
  path (face J) hinv route15r15812 (by decide +kernel)

/-- Row (2,15), `t = 15900 + 19683z`: buyer `300109033234 + 371504185344z`. -/
def route15r15900 : Chain :=
  ⟨⟨300109033234, 371504185344⟩, 21,
    [⟨⟨79041062251, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨124904394667, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300109033234 371504185344 :=
  path (face J) hinv route15r15900 (by decide +kernel)

/-- Row (2,15), `t = 15941 + 19683z`: buyer `300882882322 + 371504185344z`. -/
def route15r15941 : Chain :=
  ⟨⟨300882882322, 371504185344⟩, 21,
    [⟨⟨105659832466, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨13207479058, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨250452936235, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300882882322 371504185344 :=
  path (face J) hinv route15r15941 (by decide +kernel)

/-- Row (2,15), `t = 15954 + 19683z`: buyer `301128249106 + 371504185344z`. -/
def route15r15954 : Chain :=
  ⟨⟨301128249106, 371504185344⟩, 21,
    [⟨⟨254076960178, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨281989325170, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨93996441586, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨125328587860, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨62664294484, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r15954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301128249106 371504185344 :=
  path (face J) hinv route15r15954 (by decide +kernel)

/-- Row (2,15), `t = 15968 + 19683z`: buyer `301392490258 + 371504185344z`. -/
def route15r15968 : Chain :=
  ⟨⟨301392490258, 371504185344⟩, 21,
    [⟨⟨125438565259, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨105838789483, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨125438565268, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r15968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301392490258 371504185344 :=
  path (face J) hinv route15r15968 (by decide +kernel)

/-- Row (2,15), `t = 15975 + 19683z`: buyer `301524610834 + 371504185344z`. -/
def route15r15975 : Chain :=
  ⟨⟨301524610834, 371504185344⟩, 21,
    [⟨⟨59560416955, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨125493553099, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨250987106836, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r15975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301524610834 371504185344 :=
  path (face J) hinv route15r15975 (by decide +kernel)

/-- Row (2,15), `t = 16086 + 19683z`: buyer `303619665682 + 371504185344z`. -/
def route15r16086 : Chain :=
  ⟨⟨303619665682, 371504185344⟩, 21,
    [⟨⟨24016789963, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨134942073643, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨106620897682, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨126365508370, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303619665682 371504185344 :=
  path (face J) hinv route15r16086 (by decide +kernel)

/-- Row (2,15), `t = 16125 + 19683z`: buyer `304355766034 + 371504185344z`. -/
def route15r16125 : Chain :=
  ⟨⟨304355766034, 371504185344⟩, 21,
    [⟨⟨24075016651, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨142505854795, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨7916991931, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨31667967730, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r16125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304355766034 371504185344 :=
  path (face J) hinv route15r16125 (by decide +kernel)

/-- Row (2,15), `t = 16154 + 19683z`: buyer `304903122706 + 371504185344z`. -/
def route15r16154 : Chain :=
  ⟨⟨304903122706, 371504185344⟩, 21,
    [⟨⟨60227777323, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨126899678971, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304903122706 371504185344 :=
  path (face J) hinv route15r16154 (by decide +kernel)

/-- Row (2,15), `t = 16235 + 19683z`: buyer `306431946514 + 371504185344z`. -/
def route15r16235 : Chain :=
  ⟨⟨306431946514, 371504185344⟩, 21,
    [⟨⟨60529767211, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨68095988146, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨63767985211, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r16235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306431946514 371504185344 :=
  path (face J) hinv route15r16235 (by decide +kernel)

/-- Row (2,15), `t = 16317 + 19683z`: buyer `307979644690 + 371504185344z`. -/
def route15r16317 : Chain :=
  ⟨⟨307979644690, 371504185344⟩, 21,
    [⟨⟨36050657995, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6008443003, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨128180117323, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307979644690 371504185344 :=
  path (face J) hinv route15r16317 (by decide +kernel)

/-- Row (2,15), `t = 16503 + 19683z`: buyer `311490277138 + 371504185344z`. -/
def route15r16503 : Chain :=
  ⟨⟨311490277138, 371504185344⟩, 21,
    [⟨⟨24639367627, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨38936284651, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨32410307764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨129641231026, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311490277138 371504185344 :=
  path (face J) hinv route15r16503 (by decide +kernel)

/-- Row (2,15), `t = 16574 + 19683z`: buyer `312830357266 + 371504185344z`. -/
def route15r16574 : Chain :=
  ⟨⟨312830357266, 371504185344⟩, 21,
    [⟨⟨24745370059, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨23172619060, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3051538354, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨260397935956, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312830357266 371504185344 :=
  path (face J) hinv route15r16574 (by decide +kernel)

/-- Row (2,15), `t = 16643 + 19683z`: buyer `314132688658 + 371504185344z`. -/
def route15r16643 : Chain :=
  ⟨⟨314132688658, 371504185344⟩, 21,
    [⟨⟨265049456050, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨294167236555, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨3064242043, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨130740994027, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r16643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314132688658 371504185344 :=
  path (face J) hinv route15r16643 (by decide +kernel)

/-- Row (2,15), `t = 16662 + 19683z`: buyer `314491301650 + 371504185344z`. -/
def route15r16662 : Chain :=
  ⟨⟨314491301650, 371504185344⟩, 21,
    [⟨⟨24876753355, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨261780495220, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨130890247579, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314491301650 371504185344 :=
  path (face J) hinv route15r16662 (by decide +kernel)

/-- Row (2,15), `t = 16796 + 19683z`: buyer `317020466962 + 371504185344z`. -/
def route15r16796 : Chain :=
  ⟨⟨317020466962, 371504185344⟩, 21,
    [⟨⟨65971438939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7827665851, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨263885755762, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317020466962 371504185344 :=
  path (face J) hinv route15r16796 (by decide +kernel)

/-- Row (2,15), `t = 16830 + 19683z`: buyer `317662195474 + 371504185344z`. -/
def route15r16830 : Chain :=
  ⟨⟨317662195474, 371504185344⟩, 21,
    [⟨⟨25127576011, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨167328234676, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨62748088084, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6972009778, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨264419926363, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317662195474 371504185344 :=
  path (face J) hinv route15r16830 (by decide +kernel)

/-- Row (2,15), `t = 16991 + 19683z`: buyer `320700968722 + 371504185344z`. -/
def route15r16991 : Chain :=
  ⟨⟨320700968722, 371504185344⟩, 21,
    [⟨⟨150159026962, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨16684336306, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨266949381268, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320700968722 371504185344 :=
  path (face J) hinv route15r16991 (by decide +kernel)

/-- Row (2,15), `t = 17115 + 19683z`: buyer `323041390354 + 371504185344z`. -/
def route15r17115 : Chain :=
  ⟨⟨323041390354, 371504185344⟩, 21,
    [⟨⟨201673149643, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨31905322507, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨67224383218, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r17115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323041390354 371504185344 :=
  path (face J) hinv route15r17115 (by decide +kernel)

/-- Row (2,15), `t = 17160 + 19683z`: buyer `323890736914 + 371504185344z`. -/
def route15r17160 : Chain :=
  ⟨⟨323890736914, 371504185344⟩, 21,
    [⟨⟨25620263371, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨63978417172, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨67401130699, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨67401130843, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r17160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323890736914 371504185344 :=
  path (face J) hinv route15r17160 (by decide +kernel)

/-- Row (2,15), `t = 17211 + 19683z`: buyer `324853329682 + 371504185344z`. -/
def route15r17211 : Chain :=
  ⟨⟨324853329682, 371504185344⟩, 21,
    [⟨⟨154178435764, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨202804334452, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨270405779275, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324853329682 371504185344 :=
  path (face J) hinv route15r17211 (by decide +kernel)

/-- Row (2,15), `t = 17247 + 19683z`: buyer `325532806930 + 371504185344z`. -/
def route15r17247 : Chain :=
  ⟨⟨325532806930, 371504185344⟩, 21,
    [⟨⟨274668305842, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨33871421458, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28579011796, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨270971371675, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r17247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325532806930 371504185344 :=
  path (face J) hinv route15r17247 (by decide +kernel)

/-- Row (2,15), `t = 17251 + 19683z`: buyer `325608304402 + 371504185344z`. -/
def route15r17251 : Chain :=
  ⟨⟨325608304402, 371504185344⟩, 21,
    [⟨⟨274732006834, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨76228373044, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨271034215282, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨114342559570, 130459631616⟩, false, 29, 29⟩], 21⟩

theorem row15r17251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325608304402 371504185344 :=
  path (face J) hinv route15r17251 (by decide +kernel)

/-- Row (2,15), `t = 17304 + 19683z`: buyer `326608645906 + 371504185344z`. -/
def route15r17304 : Chain :=
  ⟨⟨326608645906, 371504185344⟩, 21,
    [⟨⟨25835254219, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨40826080747, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨163304322994, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨21505096027, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨271866892978, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326608645906 371504185344 :=
  path (face J) hinv route15r17304 (by decide +kernel)

/-- Row (2,15), `t = 17322 + 19683z`: buyer `326948384530 + 371504185344z`. -/
def route15r17322 : Chain :=
  ⟨⟨326948384530, 371504185344⟩, 21,
    [⟨⟨25862128075, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨64582396948, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨114813150130, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨34018711147, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r17322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326948384530 371504185344 :=
  path (face J) hinv route15r17322 (by decide +kernel)

/-- Row (2,15), `t = 17374 + 19683z`: buyer `327929851666 + 371504185344z`. -/
def route15r17374 : Chain :=
  ⟨⟨327929851666, 371504185344⟩, 21,
    [⟨⟨291493201483, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨272966655979, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r17374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327929851666 371504185344 :=
  path (face J) hinv route15r17374 (by decide +kernel)

/-- Row (2,15), `t = 17465 + 19683z`: buyer `329647419154 + 371504185344z`. -/
def route15r17465 : Chain :=
  ⟨⟨329647419154, 371504185344⟩, 21,
    [⟨⟨274396347883, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329647419154 371504185344 :=
  path (face J) hinv route15r17465 (by decide +kernel)

/-- Row (2,15), `t = 17492 + 19683z`: buyer `330157027090 + 371504185344z`. -/
def route15r17492 : Chain :=
  ⟨⟨330157027090, 371504185344⟩, 21,
    [⟨⟨26115936715, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨130432405780, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨77293277515, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨137410271092, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r17492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330157027090 371504185344 :=
  path (face J) hinv route15r17492 (by decide +kernel)

/-- Row (2,15), `t = 17499 + 19683z`: buyer `330289147666 + 371504185344z`. -/
def route15r17499 : Chain :=
  ⟨⟨330289147666, 371504185344⟩, 21,
    [⟨⟨32621150386, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8155287595, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨206197888843, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨274930518484, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330289147666 371504185344 :=
  path (face J) hinv route15r17499 (by decide +kernel)

/-- Row (2,15), `t = 17538 + 19683z`: buyer `331025248018 + 371504185344z`. -/
def route15r17538 : Chain :=
  ⟨⟨331025248018, 371504185344⟩, 21,
    [⟨⟨26184614347, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨77496537268, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34442905483, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17221452724, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r17538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331025248018 371504185344 :=
  path (face J) hinv route15r17538 (by decide +kernel)

/-- Row (2,15), `t = 17610 + 19683z`: buyer `332384202514 + 371504185344z`. -/
def route15r17610 : Chain :=
  ⟨⟨332384202514, 371504185344⟩, 21,
    [⟨⟨175083036715, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨140224585492, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨207505821259, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨138337214194, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r17610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332384202514 371504185344 :=
  path (face J) hinv route15r17610 (by decide +kernel)

/-- Row (2,15), `t = 17664 + 19683z`: buyer `333403418386 + 371504185344z`. -/
def route15r17664 : Chain :=
  ⟨⟨333403418386, 371504185344⟩, 21,
    [⟨⟨312213169099, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨65857465387, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨277522816987, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r17664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333403418386 371504185344 :=
  path (face J) hinv route15r17664 (by decide +kernel)

/-- Row (2,15), `t = 17700 + 19683z`: buyer `334082895634 + 371504185344z`. -/
def route15r17700 : Chain :=
  ⟨⟨334082895634, 371504185344⟩, 21,
    [⟨⟨281882443186, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨78212365138, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨278088409387, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r17700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334082895634 371504185344 :=
  path (face J) hinv route15r17700 (by decide +kernel)

/-- Row (2,15), `t = 17753 + 19683z`: buyer `335083237138 + 371504185344z`. -/
def route15r17753 : Chain :=
  ⟨⟨335083237138, 371504185344⟩, 21,
    [⟨⟨26505607627, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨104595407668, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨278921087092, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335083237138 371504185344 :=
  path (face J) hinv route15r17753 (by decide +kernel)

/-- Row (2,15), `t = 18027 + 19683z`: buyer `340254813970 + 371504185344z`. -/
def route15r18027 : Chain :=
  ⟨⟨340254813970, 371504185344⟩, 21,
    [⟨⟨134421654898, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨79657276978, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨141612936850, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340254813970 371504185344 :=
  path (face J) hinv route15r18027 (by decide +kernel)

/-- Row (2,15), `t = 18258 + 19683z`: buyer `344614792978 + 371504185344z`. -/
def route15r18258 : Chain :=
  ⟨⟨344614792978, 371504185344⟩, 21,
    [⟨⟨107570659348, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨286855091956, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨145384365844, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨107570659339, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨143427545803, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344614792978 371504185344 :=
  path (face J) hinv route15r18258 (by decide +kernel)

/-- Row (2,15), `t = 18263 + 19683z`: buyer `344709164818 + 371504185344z`. -/
def route15r18263 : Chain :=
  ⟨⟨344709164818, 371504185344⟩, 21,
    [⟨⟨286933646107, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r18263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344709164818 371504185344 :=
  path (face J) hinv route15r18263 (by decide +kernel)

/-- Row (2,15), `t = 18354 + 19683z`: buyer `346426732306 + 371504185344z`. -/
def route15r18354 : Chain :=
  ⟨⟨346426732306, 371504185344⟩, 21,
    [⟨⟨288363338011, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r18354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346426732306 371504185344 :=
  path (face J) hinv route15r18354 (by decide +kernel)

/-- Row (2,15), `t = 18508 + 19683z`: buyer `349333384978 + 371504185344z`. -/
def route15r18508 : Chain :=
  ⟨⟨349333384978, 371504185344⟩, 21,
    [⟨⟨310518564427, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨61337000404, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨145391408308, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349333384978 371504185344 :=
  path (face J) hinv route15r18508 (by decide +kernel)

/-- Row (2,15), `t = 18515 + 19683z`: buyer `349465505554 + 371504185344z`. -/
def route15r18515 : Chain :=
  ⟨⟨349465505554, 371504185344⟩, 21,
    [⟨⟨27643267531, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨25886333746, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨218169594802, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨218169595540, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨290892792916, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r18515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349465505554 371504185344 :=
  path (face J) hinv route15r18515 (by decide +kernel)

/-- Row (2,15), `t = 18534 + 19683z`: buyer `349824118546 + 371504185344z`. -/
def route15r18534 : Chain :=
  ⟨⟨349824118546, 371504185344⟩, 21,
    [⟨⟨36398912500, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨291191300020, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r18534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349824118546 371504185344 :=
  path (face J) hinv route15r18534 (by decide +kernel)

/-- Row (2,15), `t = 18599 + 19683z`: buyer `351050952466 + 371504185344z`. -/
def route15r18599 : Chain :=
  ⟨⟨351050952466, 371504185344⟩, 21,
    [⟨⟨219159381403, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨123277152052, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨146106254260, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351050952466 371504185344 :=
  path (face J) hinv route15r18599 (by decide +kernel)

/-- Row (2,15), `t = 18603 + 19683z`: buyer `351126449938 + 371504185344z`. -/
def route15r18603 : Chain :=
  ⟨⟨351126449938, 371504185344⟩, 21,
    [⟨⟨146137676059, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351126449938 371504185344 :=
  path (face J) hinv route15r18603 (by decide +kernel)

/-- Row (2,15), `t = 18753 + 19683z`: buyer `353957605138 + 371504185344z`. -/
def route15r18753 : Chain :=
  ⟨⟨353957605138, 371504185344⟩, 21,
    [⟨⟨27998599627, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨73657996786, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18414499195, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r18753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353957605138 371504185344 :=
  path (face J) hinv route15r18753 (by decide +kernel)

/-- Row (2,15), `t = 18769 + 19683z`: buyer `354259595026 + 371504185344z`. -/
def route15r18769 : Chain :=
  ⟨⟨354259595026, 371504185344⟩, 21,
    [⟨⟨314897417803, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨149453266708, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨74726633332, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨139954407922, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨294883361524, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r18769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354259595026 371504185344 :=
  path (face J) hinv route15r18769 (by decide +kernel)

/-- Row (2,15), `t = 18781 + 19683z`: buyer `354486087442 + 371504185344z`. -/
def route15r18781 : Chain :=
  ⟨⟨354486087442, 371504185344⟩, 21,
    [⟨⟨31120863643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨82988969716, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨147535946164, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354486087442 371504185344 :=
  path (face J) hinv route15r18781 (by decide +kernel)

/-- Row (2,15), `t = 18807 + 19683z`: buyer `354976821010 + 371504185344z`. -/
def route15r18807 : Chain :=
  ⟨⟨354976821010, 371504185344⟩, 21,
    [⟨⟨295480375723, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r18807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354976821010 371504185344 :=
  path (face J) hinv route15r18807 (by decide +kernel)

/-- Row (2,15), `t = 18828 + 19683z`: buyer `355373182738 + 371504185344z`. -/
def route15r18828 : Chain :=
  ⟨⟨355373182738, 371504185344⟩, 21,
    [⟨⟨249589944523, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨73952576155, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r18828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355373182738 371504185344 :=
  path (face J) hinv route15r18828 (by decide +kernel)

/-- Row (2,15), `t = 18857 + 19683z`: buyer `355920539410 + 371504185344z`. -/
def route15r18857 : Chain :=
  ⟨⟨355920539410, 371504185344⟩, 21,
    [⟨⟨124987185307, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨148132960363, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355920539410 371504185344 :=
  path (face J) hinv route15r18857 (by decide +kernel)

/-- Row (2,15), `t = 18911 + 19683z`: buyer `356939755282 + 371504185344z`. -/
def route15r18911 : Chain :=
  ⟨⟨356939755282, 371504185344⟩, 21,
    [⟨⟨297114309298, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨74278577323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨74278577332, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r18911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356939755282 371504185344 :=
  path (face J) hinv route15r18911 (by decide +kernel)

/-- Row (2,15), `t = 19023 + 19683z`: buyer `359053684498 + 371504185344z`. -/
def route15r19023 : Chain :=
  ⟨⟨359053684498, 371504185344⟩, 21,
    [⟨⟨28401707467, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨70924184596, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨298873930132, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359053684498 371504185344 :=
  path (face J) hinv route15r19023 (by decide +kernel)

/-- Row (2,15), `t = 19152 + 19683z`: buyer `361488477970 + 371504185344z`. -/
def route15r19152 : Chain :=
  ⟨⟨361488477970, 371504185344⟩, 21,
    [⟨⟨225675477172, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨300900636235, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361488477970 371504185344 :=
  path (face J) hinv route15r19152 (by decide +kernel)

/-- Row (2,15), `t = 19188 + 19683z`: buyer `362167955218 + 371504185344z`. -/
def route15r19188 : Chain :=
  ⟨⟨362167955218, 371504185344⟩, 21,
    [⟨⟨301466228635, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r19188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362167955218 371504185344 :=
  path (face J) hinv route15r19188 (by decide +kernel)

/-- Row (2,15), `t = 19277 + 19683z`: buyer `363847773970 + 371504185344z`. -/
def route15r19277 : Chain :=
  ⟨⟨363847773970, 371504185344⟩, 21,
    [⟨⟨28780927435, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨45480971755, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨181923887026, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨113574186802, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨302864498740, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363847773970 371504185344 :=
  path (face J) hinv route15r19277 (by decide +kernel)

/-- Row (2,15), `t = 19329 + 19683z`: buyer `364829241106 + 371504185344z`. -/
def route15r19329 : Chain :=
  ⟨⟨364829241106, 371504185344⟩, 21,
    [⟨⟨28858563019, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨45603655147, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨182414620594, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨75920366386, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨227761099156, 231928233984⟩, false, 33, 33⟩], 21⟩

theorem row15r19329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364829241106 371504185344 :=
  path (face J) hinv route15r19329 (by decide +kernel)

/-- Row (2,15), `t = 19368 + 19683z`: buyer `365565341458 + 371504185344z`. -/
def route15r19368 : Chain :=
  ⟨⟨365565341458, 371504185344⟩, 21,
    [⟨⟨128374111675, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨9026304724, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨304294190644, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365565341458 371504185344 :=
  path (face J) hinv route15r19368 (by decide +kernel)

/-- Row (2,15), `t = 19406 + 19683z`: buyer `366282567442 + 371504185344z`. -/
def route15r19406 : Chain :=
  ⟨⟨366282567442, 371504185344⟩, 21,
    [⟨⟨304891204843, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366282567442 371504185344 :=
  path (face J) hinv route15r19406 (by decide +kernel)

/-- Row (2,15), `t = 19433 + 19683z`: buyer `366792175378 + 371504185344z`. -/
def route15r19433 : Chain :=
  ⟨⟨366792175378, 371504185344⟩, 21,
    [⟨⟨29013834187, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨27169790770, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨152657699572, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r19433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366792175378 371504185344 :=
  path (face J) hinv route15r19433 (by decide +kernel)

/-- Row (2,15), `t = 19437 + 19683z`: buyer `366867672850 + 371504185344z`. -/
def route15r19437 : Chain :=
  ⟨⟨366867672850, 371504185344⟩, 21,
    [⟨⟨309544598962, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨48311792308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6038974027, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨152689121371, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r19437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366867672850 371504185344 :=
  path (face J) hinv route15r19437 (by decide +kernel)

/-- Row (2,15), `t = 19440 + 19683z`: buyer `366924295954 + 371504185344z`. -/
def route15r19440 : Chain :=
  ⟨⟨366924295954, 371504185344⟩, 21,
    [⟨⟨217436619826, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨72478873108, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨42950443348, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨305425375444, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366924295954 371504185344 :=
  path (face J) hinv route15r19440 (by decide +kernel)

/-- Row (2,15), `t = 19478 + 19683z`: buyer `367641521938 + 371504185344z`. -/
def route15r19478 : Chain :=
  ⟨⟨367641521938, 371504185344⟩, 21,
    [⟨⟨29081018827, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨45955190251, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨183820761010, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨306022389643, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r19478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367641521938 371504185344 :=
  path (face J) hinv route15r19478 (by decide +kernel)

/-- Row (2,15), `t = 19509 + 19683z`: buyer `368226627346 + 371504185344z`. -/
def route15r19509 : Chain :=
  ⟨⟨368226627346, 371504185344⟩, 21,
    [⟨⟨153254713771, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r19509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368226627346 371504185344 :=
  path (face J) hinv route15r19509 (by decide +kernel)

/-- Row (2,15), `t = 19550 + 19683z`: buyer `369000476434 + 371504185344z`. -/
def route15r19550 : Chain :=
  ⟨⟨369000476434, 371504185344⟩, 21,
    [⟨⟨10798367851, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨43193471410, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨307153574452, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369000476434 371504185344 :=
  path (face J) hinv route15r19550 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Row15
