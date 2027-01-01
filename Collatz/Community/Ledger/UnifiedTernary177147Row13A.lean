import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,13) part A: 896 of 1791 new classes

Formalizes part A of the 1791 new exact face-price Bottom-helper
paths of n-d3b5c69e10 on row (2,13) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 896 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11959 mod-59049
classes, whose 35877 lifts are excluded; parents 1307, 20990, 24944, 37277, 40673, 40821, 48509, 51385, 53170, 55589 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row13A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 23 + 177147z`: buyer `112750354 + 835884417024z`. -/
def route13r23 : Chain :=
  ⟨⟨112750354, 835884417024⟩, 19,
    [⟨⟨41712283, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9898516, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨19797067, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨62567956, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨23463163, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r23_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112750354 835884417024 :=
  path (face J) hinv route13r23 (by decide +kernel)

/-- Row (2,12), `t = 47 + 177147z`: buyer `225996562 + 835884417024z`. -/
def route13r47 : Chain :=
  ⟨⟨225996562, 835884417024⟩, 19,
    [⟨⟨94059019, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨94059028, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨167216050, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨41804011, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r47_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225996562 835884417024 :=
  path (face J) hinv route13r47 (by decide +kernel)

/-- Row (2,12), `t = 92 + 177147z`: buyer `438333202 + 835884417024z`. -/
def route13r92 : Chain :=
  ⟨⟨438333202, 835884417024⟩, 19,
    [⟨⟨230891563, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨162162523, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r92_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438333202 835884417024 :=
  path (face J) hinv route13r92 (by decide +kernel)

/-- Row (2,12), `t = 256 + 177147z`: buyer `1212182290 + 835884417024z`. -/
def route13r256 : Chain :=
  ⟨⟨1212182290, 835884417024⟩, 19,
    [⟨⟨1022778802, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨896900059, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨168168763, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1212182290 835884417024 :=
  path (face J) hinv route13r256 (by decide +kernel)

/-- Row (2,12), `t = 320 + 177147z`: buyer `1514172178 + 835884417024z`. -/
def route13r320 : Chain :=
  ⟨⟨1514172178, 835884417024⟩, 19,
    [⟨⟨630193483, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨49849291, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1120343986, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨280085995, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1514172178 835884417024 :=
  path (face J) hinv route13r320 (by decide +kernel)

/-- Row (2,12), `t = 593 + 177147z`: buyer `2802347794 + 835884417024z`. -/
def route13r593 : Chain :=
  ⟨⟨2802347794, 835884417024⟩, 19,
    [⟨⟨2364480946, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨830325268, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨518367979, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨656059474, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2802347794 835884417024 :=
  path (face J) hinv route13r593 (by decide +kernel)

/-- Row (2,12), `t = 806 + 177147z`: buyer `3807407890 + 835884417024z`. -/
def route13r806 : Chain :=
  ⟨⟨3807407890, 835884417024⟩, 19,
    [⟨⟨668516059, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨132052555, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨352140148, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3807407890 835884417024 :=
  path (face J) hinv route13r806 (by decide +kernel)

/-- Row (2,12), `t = 941 + 177147z`: buyer `4444417810 + 835884417024z`. -/
def route13r941 : Chain :=
  ⟨⟨4444417810, 835884417024⟩, 19,
    [⟨⟨3288448171, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1849752082, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨208332082, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨693657019, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨4161942235, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4444417810 835884417024 :=
  path (face J) hinv route13r941 (by decide +kernel)

/-- Row (2,12), `t = 1036 + 177147z`: buyer `4892684050 + 835884417024z`. -/
def route13r1036 : Chain :=
  ⟨⟨4892684050, 835884417024⟩, 19,
    [⟨⟨1288608139, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨1810061371, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r1036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4892684050 835884417024 :=
  path (face J) hinv route13r1036 (by decide +kernel)

/-- Row (2,12), `t = 1042 + 177147z`: buyer `4920995602 + 835884417024z`. -/
def route13r1042 : Chain :=
  ⟨⟨4920995602, 835884417024⟩, 19,
    [⟨⟨576028747, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3641070610, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r1042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4920995602 835884417024 :=
  path (face J) hinv route13r1042 (by decide +kernel)

/-- Row (2,12), `t = 1084 + 177147z`: buyer `5119176466 + 835884417024z`. -/
def route13r1084 : Chain :=
  ⟨⟨5119176466, 835884417024⟩, 19,
    [⟨⟨4319305138, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨1065292219, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨23699890, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨2840779252, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨3787705675, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r1084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5119176466 835884417024 :=
  path (face J) hinv route13r1084 (by decide +kernel)

/-- Row (2,12), `t = 1112 + 177147z`: buyer `5251297042 + 835884417024z`. -/
def route13r1112 : Chain :=
  ⟨⟨5251297042, 835884417024⟩, 19,
    [⟨⟨2074586482, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨364262059, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3885462388, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r1112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5251297042 835884417024 :=
  path (face J) hinv route13r1112 (by decide +kernel)

/-- Row (2,12), `t = 1265 + 177147z`: buyer `5973241618 + 835884417024z`. -/
def route13r1265 : Chain :=
  ⟨⟨5973241618, 835884417024⟩, 19,
    [⟨⟨1769849362, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨4419632971, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2209816468, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨207170290, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5593598002, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r1265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5973241618 835884417024 :=
  path (face J) hinv route13r1265 (by decide +kernel)

/-- Row (2,12), `t = 1307 + 177147z`: buyer `6171422482 + 835884417024z`. -/
def route13r1307 : Chain :=
  ⟨⟨6171422482, 835884417024⟩, 19,
    [⟨⟨3250790443, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨71347924, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨107021908, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2568525778, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r1307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6171422482 835884417024 :=
  path (face J) hinv route13r1307 (by decide +kernel)

/-- Row (2,12), `t = 1416 + 177147z`: buyer `6685749010 + 835884417024z`. -/
def route13r1416 : Chain :=
  ⟨⟨6685749010, 835884417024⟩, 19,
    [⟨⟨1391293396, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨927529012, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2473410484, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r1416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6685749010 835884417024 :=
  path (face J) hinv route13r1416 (by decide +kernel)

/-- Row (2,12), `t = 1478 + 177147z`: buyer `6978301714 + 835884417024z`. -/
def route13r1478 : Chain :=
  ⟨⟨6978301714, 835884417024⟩, 19,
    [⟨⟨1452173131, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1936230859, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨1290820564, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r1478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6978301714 835884417024 :=
  path (face J) hinv route13r1478 (by decide +kernel)

/-- Row (2,12), `t = 1533 + 177147z`: buyer `7237824274 + 835884417024z`. -/
def route13r1533 : Chain :=
  ⟨⟨7237824274, 835884417024⟩, 19,
    [⟨⟨6433621579, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2677651858, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6024717460, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨5355304372, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r1533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7237824274 835884417024 :=
  path (face J) hinv route13r1533 (by decide +kernel)

/-- Row (2,12), `t = 1639 + 177147z`: buyer `7737995026 + 835884417024z`. -/
def route13r1639 : Chain :=
  ⟨⟨7737995026, 835884417024⟩, 19,
    [⟨⟨1528492843, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨715672882, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5725383346, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r1639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7737995026 835884417024 :=
  path (face J) hinv route13r1639 (by decide +kernel)

/-- Row (2,12), `t = 1837 + 177147z`: buyer `8672276242 + 835884417024z`. -/
def route13r1837 : Chain :=
  ⟨⟨8672276242, 835884417024⟩, 19,
    [⟨⟨3208331467, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨428260564, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨8121089044, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r1837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8672276242 835884417024 :=
  path (face J) hinv route13r1837 (by decide +kernel)

/-- Row (2,12), `t = 1858 + 177147z`: buyer `8771366674 + 835884417024z`. -/
def route13r1858 : Chain :=
  ⟨⟨8771366674, 835884417024⟩, 19,
    [⟨⟨2737960507, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨1949192587, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨3244990258, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨811247563, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4867485364, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r1858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8771366674 835884417024 :=
  path (face J) hinv route13r1858 (by decide +kernel)

/-- Row (2,12), `t = 1954 + 177147z`: buyer `9224351506 + 835884417024z`. -/
def route13r1954 : Chain :=
  ⟨⟨9224351506, 835884417024⟩, 19,
    [⟨⟨6825146347, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r1954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9224351506 835884417024 :=
  path (face J) hinv route13r1954 (by decide +kernel)

/-- Row (2,12), `t = 2153 + 177147z`: buyer `10163351314 + 835884417024z`. -/
def route13r2153 : Chain :=
  ⟨⟨10163351314, 835884417024⟩, 19,
    [⟨⟨2379348820, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨7519917259, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r2153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10163351314 835884417024 :=
  path (face J) hinv route13r2153 (by decide +kernel)

/-- Row (2,12), `t = 2383 + 177147z`: buyer `11248627474 + 835884417024z`. -/
def route13r2383 : Chain :=
  ⟨⟨11248627474, 835884417024⟩, 19,
    [⟨⟨9491029426, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨4161459403, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2169874, 161243136⟩, false, 13, 13⟩,
     ⟨⟨987533812, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨10533694132, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r2383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11248627474 835884417024 :=
  path (face J) hinv route13r2383 (by decide +kernel)

/-- Row (2,12), `t = 2540 + 177147z`: buyer `11989446418 + 835884417024z`. -/
def route13r2540 : Chain :=
  ⟨⟨11989446418, 835884417024⟩, 19,
    [⟨⟨10116095410, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨1578857140, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2105142859, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨2217763666, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r2540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11989446418 835884417024 :=
  path (face J) hinv route13r2540 (by decide +kernel)

/-- Row (2,12), `t = 2584 + 177147z`: buyer `12197064466 + 835884417024z`. -/
def route13r2584 : Chain :=
  ⟨⟨12197064466, 835884417024⟩, 19,
    [⟨⟨9024672340, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨475910443, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3212395579, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r2584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12197064466 835884417024 :=
  path (face J) hinv route13r2584 (by decide +kernel)

/-- Row (2,12), `t = 2697 + 177147z`: buyer `12730265362 + 835884417024z`. -/
def route13r2697 : Chain :=
  ⟨⟨12730265362, 835884417024⟩, 19,
    [⟨⟨4709595250, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨745072660, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨8940872242, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r2697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12730265362 835884417024 :=
  path (face J) hinv route13r2697 (by decide +kernel)

/-- Row (2,12), `t = 2758 + 177147z`: buyer `13018099474 + 835884417024z`. -/
def route13r2758 : Chain :=
  ⟨⟨13018099474, 835884417024⟩, 19,
    [⟨⟨1285738219, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1285738228, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4816080244, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r2758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13018099474 835884417024 :=
  path (face J) hinv route13r2758 (by decide +kernel)

/-- Row (2,12), `t = 2801 + 177147z`: buyer `13220998930 + 835884417024z`. -/
def route13r2801 : Chain :=
  ⟨⟨13220998930, 835884417024⟩, 19,
    [⟨⟨9782286859, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r2801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13220998930 835884417024 :=
  path (face J) hinv route13r2801 (by decide +kernel)

/-- Row (2,12), `t = 2837 + 177147z`: buyer `13390868242 + 835884417024z`. -/
def route13r2837 : Chain :=
  ⟨⟨13390868242, 835884417024⟩, 19,
    [⟨⟨11298545074, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨4953987028, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5573235412, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r2837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13390868242 835884417024 :=
  path (face J) hinv route13r2837 (by decide +kernel)

/-- Row (2,12), `t = 3254 + 177147z`: buyer `15358521106 + 835884417024z`. -/
def route13r3254 : Chain :=
  ⟨⟨15358521106, 835884417024⟩, 19,
    [⟨⟨399510379, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4794124564, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨11363850802, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r3254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15358521106 835884417024 :=
  path (face J) hinv route13r3254 (by decide +kernel)

/-- Row (2,12), `t = 3569 + 177147z`: buyer `16844877586 + 835884417024z`. -/
def route13r3569 : Chain :=
  ⟨⟨16844877586, 835884417024⟩, 19,
    [⟨⟨12463613803, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2957673979, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r3569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16844877586 835884417024 :=
  path (face J) hinv route13r3569 (by decide +kernel)

/-- Row (2,12), `t = 3597 + 177147z`: buyer `16976998162 + 835884417024z`. -/
def route13r3597 : Chain :=
  ⟨⟨16976998162, 835884417024⟩, 19,
    [⟨⟨883221364, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨12561370516, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r3597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16976998162 835884417024 :=
  path (face J) hinv route13r3597 (by decide +kernel)

/-- Row (2,12), `t = 3827 + 177147z`: buyer `18062274322 + 835884417024z`. -/
def route13r3827 : Chain :=
  ⟨⟨18062274322, 835884417024⟩, 19,
    [⟨⟨6682186027, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨2114285419, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨846669106, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨3341092978, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨6682186036, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r3827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18062274322 835884417024 :=
  path (face J) hinv route13r3827 (by decide +kernel)

/-- Row (2,12), `t = 3919 + 177147z`: buyer `18496384786 + 835884417024z`. -/
def route13r3919 : Chain :=
  ⟨⟨18496384786, 835884417024⟩, 19,
    [⟨⟨15606324658, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨3901581163, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨17320802932, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨85631410, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨6842786347, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r3919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18496384786 835884417024 :=
  path (face J) hinv route13r3919 (by decide +kernel)

/-- Row (2,12), `t = 4004 + 177147z`: buyer `18897465106 + 835884417024z`. -/
def route13r4004 : Chain :=
  ⟨⟨18897465106, 835884417024⟩, 19,
    [⟨⟨17696391643, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨13982334139, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r4004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18897465106 835884417024 :=
  path (face J) hinv route13r4004 (by decide +kernel)

/-- Row (2,12), `t = 4100 + 177147z`: buyer `19350449938 + 835884417024z`. -/
def route13r4100 : Chain :=
  ⟨⟨19350449938, 835884417024⟩, 19,
    [⟨⟨5733466642, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨13590439444, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨13590439435, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨251674804, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7158750004, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r4100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19350449938 835884417024 :=
  path (face J) hinv route13r4100 (by decide +kernel)

/-- Row (2,12), `t = 4115 + 177147z`: buyer `19421228818 + 835884417024z`. -/
def route13r4115 : Chain :=
  ⟨⟨19421228818, 835884417024⟩, 19,
    [⟨⟨16386661810, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨4041525844, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5388701131, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨14369869675, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19421228818 835884417024 :=
  path (face J) hinv route13r4115 (by decide +kernel)

/-- Row (2,12), `t = 4198 + 177147z`: buyer `19812871954 + 835884417024z`. -/
def route13r4198 : Chain :=
  ⟨⟨19812871954, 835884417024⟩, 19,
    [⟨⟨6957606610, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨229057003, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨978413428, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨4638404404, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨14659648498, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19812871954 835884417024 :=
  path (face J) hinv route13r4198 (by decide +kernel)

/-- Row (2,12), `t = 4268 + 177147z`: buyer `20143173394 + 835884417024z`. -/
def route13r4268 : Chain :=
  ⟨⟨20143173394, 835884417024⟩, 19,
    [⟨⟨10610395858, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨2095880635, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14904040276, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20143173394 835884417024 :=
  path (face J) hinv route13r4268 (by decide +kernel)

/-- Row (2,12), `t = 4277 + 177147z`: buyer `20185640722 + 835884417024z`. -/
def route13r4277 : Chain :=
  ⟨⟨20185640722, 835884417024⟩, 19,
    [⟨⟨17031634354, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨5316382738, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨2100299284, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14935462075, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20185640722 835884417024 :=
  path (face J) hinv route13r4277 (by decide +kernel)

/-- Row (2,12), `t = 4294 + 177147z`: buyer `20265856786 + 835884417024z`. -/
def route13r4294 : Chain :=
  ⟨⟨20265856786, 835884417024⟩, 19,
    [⟨⟨7497407179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨4503523762, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨2372226418, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨18977811931, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r4294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20265856786 835884417024 :=
  path (face J) hinv route13r4294 (by decide +kernel)

/-- Row (2,12), `t = 4439 + 177147z`: buyer `20950052626 + 835884417024z`. -/
def route13r4439 : Chain :=
  ⟨⟨20950052626, 835884417024⟩, 19,
    [⟨⟨19618522075, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨5812895179, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨4138282027, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨15501054475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20950052626 835884417024 :=
  path (face J) hinv route13r4439 (by decide +kernel)

/-- Row (2,12), `t = 4550 + 177147z`: buyer `21473816338 + 835884417024z`. -/
def route13r4550 : Chain :=
  ⟨⟨21473816338, 835884417024⟩, 19,
    [⟨⟨15888590011, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21473816338 835884417024 :=
  path (face J) hinv route13r4550 (by decide +kernel)

/-- Row (2,12), `t = 4652 + 177147z`: buyer `21955112722 + 835884417024z`. -/
def route13r4652 : Chain :=
  ⟨⟨21955112722, 835884417024⟩, 19,
    [⟨⟨16244703730, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨321245362, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨7709888692, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r4652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21955112722 835884417024 :=
  path (face J) hinv route13r4652 (by decide +kernel)

/-- Row (2,12), `t = 4740 + 177147z`: buyer `22370348818 + 835884417024z`. -/
def route13r4740 : Chain :=
  ⟨⟨22370348818, 835884417024⟩, 19,
    [⟨⟨3491424658, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16551939124, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r4740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22370348818 835884417024 :=
  path (face J) hinv route13r4740 (by decide +kernel)

/-- Row (2,12), `t = 5068 + 177147z`: buyer `23918046994 + 835884417024z`. -/
def route13r5068 : Chain :=
  ⟨⟨23918046994, 835884417024⟩, 19,
    [⟨⟨2212136146, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17697089170, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r5068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23918046994 835884417024 :=
  path (face J) hinv route13r5068 (by decide +kernel)

/-- Row (2,12), `t = 5381 + 177147z`: buyer `25394966290 + 835884417024z`. -/
def route13r5381 : Chain :=
  ⟨⟨25394966290, 835884417024⟩, 19,
    [⟨⟨21427002802, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨9394934770, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5945232178, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨8917848244, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r5381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25394966290 835884417024 :=
  path (face J) hinv route13r5381 (by decide +kernel)

/-- Row (2,12), `t = 5582 + 177147z`: buyer `26343403282 + 835884417024z`. -/
def route13r5582 : Chain :=
  ⟨⟨26343403282, 835884417024⟩, 19,
    [⟨⟨10964037979, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨24669085618, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨19491623083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r5582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26343403282 835884417024 :=
  path (face J) hinv route13r5582 (by decide +kernel)

/-- Row (2,12), `t = 5613 + 177147z`: buyer `26489679634 + 835884417024z`. -/
def route13r5613 : Chain :=
  ⟨⟨26489679634, 835884417024⟩, 19,
    [⟨⟨9799926859, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2449981684, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3674972530, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨18604548658, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r5613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26489679634 835884417024 :=
  path (face J) hinv route13r5613 (by decide +kernel)

/-- Row (2,12), `t = 5756 + 177147z`: buyer `27164438290 + 835884417024z`. -/
def route13r5756 : Chain :=
  ⟨⟨27164438290, 835884417024⟩, 19,
    [⟨⟨10049555602, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨4769613307, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r5756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27164438290 835884417024 :=
  path (face J) hinv route13r5756 (by decide +kernel)

/-- Row (2,12), `t = 5836 + 177147z`: buyer `27541925650 + 835884417024z`. -/
def route13r5836 : Chain :=
  ⟨⟨27541925650, 835884417024⟩, 19,
    [⟨⟨2720190187, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10880760754, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨6120427924, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨5094604027, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r5836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27541925650 835884417024 :=
  path (face J) hinv route13r5836 (by decide +kernel)

/-- Row (2,12), `t = 5855 + 177147z`: buyer `27631578898 + 835884417024z`. -/
def route13r5855 : Chain :=
  ⟨⟨27631578898, 835884417024⟩, 19,
    [⟨⟨6468847003, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨5111187634, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨4851635275, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨20444751019, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r5855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27631578898 835884417024 :=
  path (face J) hinv route13r5855 (by decide +kernel)

/-- Row (2,12), `t = 5897 + 177147z`: buyer `27829759762 + 835884417024z`. -/
def route13r5897 : Chain :=
  ⟨⟨27829759762, 835884417024⟩, 19,
    [⟨⟨20591386075, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1085873851, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨5497236523, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨3860884891, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r5897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27829759762 835884417024 :=
  path (face J) hinv route13r5897 (by decide +kernel)

/-- Row (2,12), `t = 6004 + 177147z`: buyer `28334649106 + 835884417024z`. -/
def route13r6004 : Chain :=
  ⟨⟨28334649106, 835884417024⟩, 19,
    [⟨⟨23907360178, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨5241239092, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨92131156, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨5596967764, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨23585575924, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r6004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28334649106 835884417024 :=
  path (face J) hinv route13r6004 (by decide +kernel)

/-- Row (2,12), `t = 6050 + 177147z`: buyer `28551704338 + 835884417024z`. -/
def route13r6050 : Chain :=
  ⟨⟨28551704338, 835884417024⟩, 19,
    [⟨⟨5013193627, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2228086036, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5281389172, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r6050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28551704338 835884417024 :=
  path (face J) hinv route13r6050 (by decide +kernel)

/-- Row (2,12), `t = 6091 + 177147z`: buyer `28745166610 + 835884417024z`. -/
def route13r6091 : Chain :=
  ⟨⟨28745166610, 835884417024⟩, 19,
    [⟨⟨10094324626, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨315447643, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨21268700443, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r6091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28745166610 835884417024 :=
  path (face J) hinv route13r6091 (by decide +kernel)

/-- Row (2,12), `t = 6154 + 177147z`: buyer `29042437906 + 835884417024z`. -/
def route13r6154 : Chain :=
  ⟨⟨29042437906, 835884417024⟩, 19,
    [⟨⟨10744326514, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨119516203, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨16116489748, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨10744326523, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r6154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29042437906 835884417024 :=
  path (face J) hinv route13r6154 (by decide +kernel)

/-- Row (2,12), `t = 6293 + 177147z`: buyer `29698322194 + 835884417024z`. -/
def route13r6293 : Chain :=
  ⟨⟨29698322194, 835884417024⟩, 19,
    [⟨⟨5493486322, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨24720688468, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨24720696532, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨10986972148, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6952693627, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r6293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29698322194 835884417024 :=
  path (face J) hinv route13r6293 (by decide +kernel)

/-- Row (2,12), `t = 6355 + 177147z`: buyer `29990874898 + 835884417024z`. -/
def route13r6355 : Chain :=
  ⟨⟨29990874898, 835884417024⟩, 19,
    [⟨⟨12482103691, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨22190406580, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r6355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29990874898 835884417024 :=
  path (face J) hinv route13r6355 (by decide +kernel)

/-- Row (2,12), `t = 6364 + 177147z`: buyer `30033342226 + 835884417024z`. -/
def route13r6364 : Chain :=
  ⟨⟨30033342226, 835884417024⟩, 19,
    [⟨⟨18749667691, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨22221828379, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r6364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30033342226 835884417024 :=
  path (face J) hinv route13r6364 (by decide +kernel)

/-- Row (2,12), `t = 6637 + 177147z`: buyer `31321517842 + 835884417024z`. -/
def route13r6637 : Chain :=
  ⟨⟨31321517842, 835884417024⟩, 19,
    [⟨⟨19553869387, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨773370811, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨23174956315, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r6637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31321517842 835884417024 :=
  path (face J) hinv route13r6637 (by decide +kernel)

/-- Row (2,12), `t = 6761 + 177147z`: buyer `31906623250 + 835884417024z`. -/
def route13r6761 : Chain :=
  ⟨⟨31906623250, 835884417024⟩, 19,
    [⟨⟨11803939444, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9959573908, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r6761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31906623250 835884417024 :=
  path (face J) hinv route13r6761 (by decide +kernel)

/-- Row (2,12), `t = 6762 + 177147z`: buyer `31911341842 + 835884417024z`. -/
def route13r6762 : Chain :=
  ⟨⟨31911341842, 835884417024⟩, 19,
    [⟨⟨28365637195, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨23611370203, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r6762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31911341842 835884417024 :=
  path (face J) hinv route13r6762 (by decide +kernel)

/-- Row (2,12), `t = 6956 + 177147z`: buyer `32826748690 + 835884417024z`. -/
def route13r6956 : Chain :=
  ⟨⟨32826748690, 835884417024⟩, 19,
    [⟨⟨7685091595, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨24288684562, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r6956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32826748690 835884417024 :=
  path (face J) hinv route13r6956 (by decide +kernel)

/-- Row (2,12), `t = 6998 + 177147z`: buyer `33024929554 + 835884417024z`. -/
def route13r6998 : Chain :=
  ⟨⟨33024929554, 835884417024⟩, 19,
    [⟨⟨6523442875, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨17395847668, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨24435319627, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r6998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33024929554 835884417024 :=
  path (face J) hinv route13r6998 (by decide +kernel)

/-- Row (2,12), `t = 7225 + 177147z`: buyer `34096049938 + 835884417024z`. -/
def route13r7225 : Chain :=
  ⟨⟨34096049938, 835884417024⟩, 19,
    [⟨⟨28768542130, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨25227847243, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨11692747, 286654464⟩, true, 17, 17⟩,
     ⟨⟨25227847252, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r7225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34096049938 835884417024 :=
  path (face J) hinv route13r7225 (by decide +kernel)

/-- Row (2,12), `t = 7271 + 177147z`: buyer `34313105170 + 835884417024z`. -/
def route13r7271 : Chain :=
  ⟨⟨34313105170, 835884417024⟩, 19,
    [⟨⟨19041335659, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨12049595218, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨1608426802, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨21421502578, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨25388447563, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r7271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34313105170 835884417024 :=
  path (face J) hinv route13r7271 (by decide +kernel)

/-- Row (2,12), `t = 7447 + 177147z`: buyer `35143577362 + 835884417024z`. -/
def route13r7447 : Chain :=
  ⟨⟨35143577362, 835884417024⟩, 19,
    [⟨⟨26002918315, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4875547186, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨26002918324, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r7447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35143577362 835884417024 :=
  path (face J) hinv route13r7447 (by decide +kernel)

/-- Row (2,12), `t = 7451 + 177147z`: buyer `35162451730 + 835884417024z`. -/
def route13r7451 : Chain :=
  ⟨⟨35162451730, 835884417024⟩, 19,
    [⟨⟨13891338955, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨1626055156, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6504220891, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10975872754, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r7451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35162451730 835884417024 :=
  path (face J) hinv route13r7451 (by decide +kernel)

/-- Row (2,12), `t = 7625 + 177147z`: buyer `35983486738 + 835884417024z`. -/
def route13r7625 : Chain :=
  ⟨⟨35983486738, 835884417024⟩, 19,
    [⟨⟨4992069691, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1664023339, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13312185940, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨19968278770, 463856467968⟩, true, 34, 34⟩], 19⟩

theorem row13r7625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35983486738 835884417024 :=
  path (face J) hinv route13r7625 (by decide +kernel)

/-- Row (2,12), `t = 7697 + 177147z`: buyer `36323225362 + 835884417024z`. -/
def route13r7697 : Chain :=
  ⟨⟨36323225362, 835884417024⟩, 19,
    [⟨⟨30647721394, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨26875746091, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨314950132, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨26875746100, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r7697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36323225362 835884417024 :=
  path (face J) hinv route13r7697 (by decide +kernel)

/-- Row (2,12), `t = 7896 + 177147z`: buyer `37262225170 + 835884417024z`. -/
def route13r7896 : Chain :=
  ⟨⟨37262225170, 835884417024⟩, 19,
    [⟨⟨33121977931, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨3446314516, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4906960084, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨27570517012, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r7896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37262225170 835884417024 :=
  path (face J) hinv route13r7896 (by decide +kernel)

/-- Row (2,12), `t = 7961 + 177147z`: buyer `37568933650 + 835884417024z`. -/
def route13r7961 : Chain :=
  ⟨⟨37568933650, 835884417024⟩, 19,
    [⟨⟨27797452219, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨115953499, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨6596465716, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r7961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37568933650 835884417024 :=
  path (face J) hinv route13r7961 (by decide +kernel)

/-- Row (2,12), `t = 8104 + 177147z`: buyer `38243692306 + 835884417024z`. -/
def route13r8104 : Chain :=
  ⟨⟨38243692306, 835884417024⟩, 19,
    [⟨⟨3777154795, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨28296709723, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r8104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38243692306 835884417024 :=
  path (face J) hinv route13r8104 (by decide +kernel)

/-- Row (2,12), `t = 8141 + 177147z`: buyer `38418280210 + 835884417024z`. -/
def route13r8141 : Chain :=
  ⟨⟨38418280210, 835884417024⟩, 19,
    [⟨⟨22766388274, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨28425888235, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r8141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38418280210 835884417024 :=
  path (face J) hinv route13r8141 (by decide +kernel)

/-- Row (2,12), `t = 8218 + 177147z`: buyer `38781611794 + 835884417024z`. -/
def route13r8218 : Chain :=
  ⟨⟨38781611794, 835884417024⟩, 19,
    [⟨⟨14347359595, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5380259851, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨32281559092, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r8218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38781611794 835884417024 :=
  path (face J) hinv route13r8218 (by decide +kernel)

/-- Row (2,12), `t = 8399 + 177147z`: buyer `39635676946 + 835884417024z`. -/
def route13r8399 : Chain :=
  ⟨⟨39635676946, 835884417024⟩, 19,
    [⟨⟨20878052050, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨21994985035, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨14663323252, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r8399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39635676946 835884417024 :=
  path (face J) hinv route13r8399 (by decide +kernel)

/-- Row (2,12), `t = 8414 + 177147z`: buyer `39706455826 + 835884417024z`. -/
def route13r8414 : Chain :=
  ⟨⟨39706455826, 835884417024⟩, 19,
    [⟨⟨29379016171, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r8414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39706455826 835884417024 :=
  path (face J) hinv route13r8414 (by decide +kernel)

/-- Row (2,12), `t = 9085 + 177147z`: buyer `42872631058 + 835884417024z`. -/
def route13r9085 : Chain :=
  ⟨⟨42872631058, 835884417024⟩, 19,
    [⟨⟨22583114299, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨31721685931, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r9085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42872631058 835884417024 :=
  path (face J) hinv route13r9085 (by decide +kernel)

/-- Row (2,12), `t = 9238 + 177147z`: buyer `43594575634 + 835884417024z`. -/
def route13r9238 : Chain :=
  ⟨⟨43594575634, 835884417024⟩, 19,
    [⟨⟨956808244, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨32255856532, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r9238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43594575634 835884417024 :=
  path (face J) hinv route13r9238 (by decide +kernel)

/-- Row (2,12), `t = 9340 + 177147z`: buyer `44075872018 + 835884417024z`. -/
def route13r9340 : Chain :=
  ⟨⟨44075872018, 835884417024⟩, 19,
    [⟨⟨32611970251, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨24458977810, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨4897319131, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨30955893652, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r9340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44075872018 835884417024 :=
  path (face J) hinv route13r9340 (by decide +kernel)

/-- Row (2,12), `t = 9435 + 177147z`: buyer `44524138258 + 835884417024z`. -/
def route13r9435 : Chain :=
  ⟨⟨44524138258, 835884417024⟩, 19,
    [⟨⟨39577011787, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2316349963, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨16471821835, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨16471822555, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨16471822411, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r9435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44524138258 835884417024 :=
  path (face J) hinv route13r9435 (by decide +kernel)

/-- Row (2,12), `t = 10029 + 177147z`: buyer `47326981906 + 835884417024z`. -/
def route13r10029 : Chain :=
  ⟨⟨47326981906, 835884417024⟩, 19,
    [⟨⟨42068428363, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨6565778164, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨35017483627, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r10029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47326981906 835884417024 :=
  path (face J) hinv route13r10029 (by decide +kernel)

/-- Row (2,12), `t = 10039 + 177147z`: buyer `47374167826 + 835884417024z`. -/
def route13r10039 : Chain :=
  ⟨⟨47374167826, 835884417024⟩, 19,
    [⟨⟨35052396715, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨14787729874, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r10039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47374167826 835884417024 :=
  path (face J) hinv route13r10039 (by decide +kernel)

/-- Row (2,12), `t = 10117 + 177147z`: buyer `47742218002 + 835884417024z`. -/
def route13r10117 : Chain :=
  ⟨⟨47742218002, 835884417024⟩, 19,
    [⟨⟨4415589874, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨310471156, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨12574082107, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r10117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47742218002 835884417024 :=
  path (face J) hinv route13r10117 (by decide +kernel)

/-- Row (2,12), `t = 10228 + 177147z`: buyer `48265981714 + 835884417024z`. -/
def route13r10228 : Chain :=
  ⟨⟨48265981714, 835884417024⟩, 19,
    [⟨⟨5022035794, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨35712254539, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r10228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48265981714 835884417024 :=
  path (face J) hinv route13r10228 (by decide +kernel)

/-- Row (2,12), `t = 10237 + 177147z`: buyer `48308449042 + 835884417024z`. -/
def route13r10237 : Chain :=
  ⟨⟨48308449042, 835884417024⟩, 19,
    [⟨⟨22619045170, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨10735210891, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨5654761291, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35743676338, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r10237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48308449042 835884417024 :=
  path (face J) hinv route13r10237 (by decide +kernel)

/-- Row (2,12), `t = 10250 + 177147z`: buyer `48369790738 + 835884417024z`. -/
def route13r10250 : Chain :=
  ⟨⟨48369790738, 835884417024⟩, 19,
    [⟨⟨12739368754, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨8947265842, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40262696308, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r10250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48369790738 835884417024 :=
  path (face J) hinv route13r10250 (by decide +kernel)

/-- Row (2,12), `t = 10603 + 177147z`: buyer `50035453714 + 835884417024z`. -/
def route13r10603 : Chain :=
  ⟨⟨50035453714, 835884417024⟩, 19,
    [⟨⟨37021496203, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨13178061883, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r10603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50035453714 835884417024 :=
  path (face J) hinv route13r10603 (by decide +kernel)

/-- Row (2,12), `t = 10634 + 177147z`: buyer `50181730066 + 835884417024z`. -/
def route13r10634 : Chain :=
  ⟨⟨50181730066, 835884417024⟩, 19,
    [⟨⟨18564863419, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18564863410, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨10442735380, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨15664103515, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r10634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50181730066 835884417024 :=
  path (face J) hinv route13r10634 (by decide +kernel)

/-- Row (2,12), `t = 10654 + 177147z`: buyer `50276101906 + 835884417024z`. -/
def route13r10654 : Chain :=
  ⟨⟨50276101906, 835884417024⟩, 19,
    [⟨⟨42420460978, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨37199553067, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨37199553076, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r10654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50276101906 835884417024 :=
  path (face J) hinv route13r10654 (by decide +kernel)

/-- Row (2,12), `t = 10865 + 177147z`: buyer `51271724818 + 835884417024z`. -/
def route13r10865 : Chain :=
  ⟨⟨51271724818, 835884417024⟩, 19,
    [⟨⟨36009771067, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨32008684978, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨9484054930, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r10865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51271724818 835884417024 :=
  path (face J) hinv route13r10865 (by decide +kernel)

/-- Row (2,12), `t = 10982 + 177147z`: buyer `51823800082 + 835884417024z`. -/
def route13r10982 : Chain :=
  ⟨⟨51823800082, 835884417024⟩, 19,
    [⟨⟨21568895506, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨38344703122, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r10982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51823800082 835884417024 :=
  path (face J) hinv route13r10982 (by decide +kernel)

/-- Row (2,12), `t = 11131 + 177147z`: buyer `52526870290 + 835884417024z`. -/
def route13r11131 : Chain :=
  ⟨⟨52526870290, 835884417024⟩, 19,
    [⟨⟨4858113556, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12297099988, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨5836318939, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨49188399796, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r11131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52526870290 835884417024 :=
  path (face J) hinv route13r11131 (by decide +kernel)

/-- Row (2,12), `t = 11191 + 177147z`: buyer `52809985810 + 835884417024z`. -/
def route13r11191 : Chain :=
  ⟨⟨52809985810, 835884417024⟩, 19,
    [⟨⟨39074387122, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨16484507092, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨12363380308, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r11191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52809985810 835884417024 :=
  path (face J) hinv route13r11191 (by decide +kernel)

/-- Row (2,12), `t = 11255 + 177147z`: buyer `53111975698 + 835884417024z`. -/
def route13r11255 : Chain :=
  ⟨⟨53111975698, 835884417024⟩, 19,
    [⟨⟨24868158706, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨47210645044, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨1748542411, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4912228882, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r11255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53111975698 835884417024 :=
  path (face J) hinv route13r11255 (by decide +kernel)

/-- Row (2,12), `t = 11333 + 177147z`: buyer `53480025874 + 835884417024z`. -/
def route13r11333 : Chain :=
  ⟨⟨53480025874, 835884417024⟩, 19,
    [⟨⟨19785076660, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3709701874, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r11333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53480025874 835884417024 :=
  path (face J) hinv route13r11333 (by decide +kernel)

/-- Row (2,12), `t = 11346 + 177147z`: buyer `53541367570 + 835884417024z`. -/
def route13r11346 : Chain :=
  ⟨⟨53541367570, 835884417024⟩, 19,
    [⟨⟨45175528882, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨14855827636, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨19807770187, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨22283741458, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r11346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53541367570 835884417024 :=
  path (face J) hinv route13r11346 (by decide +kernel)

/-- Row (2,12), `t = 11371 + 177147z`: buyer `53659332370 + 835884417024z`. -/
def route13r11371 : Chain :=
  ⟨⟨53659332370, 835884417024⟩, 19,
    [⟨⟨25467222196, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨14132499058, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨39702823147, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r11371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53659332370 835884417024 :=
  path (face J) hinv route13r11371 (by decide +kernel)

/-- Row (2,12), `t = 11443 + 177147z`: buyer `53999070994 + 835884417024z`. -/
def route13r11443 : Chain :=
  ⟨⟨53999070994, 835884417024⟩, 19,
    [⟨⟨45561716146, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨19977098770, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1872853003, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨22474236187, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨25283515636, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r11443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53999070994 835884417024 :=
  path (face J) hinv route13r11443 (by decide +kernel)

/-- Row (2,12), `t = 11614 + 177147z`: buyer `54805950226 + 835884417024z`. -/
def route13r11614 : Chain :=
  ⟨⟨54805950226, 835884417024⟩, 19,
    [⟨⟨1069221403, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨20275605874, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r11614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54805950226 835884417024 :=
  path (face J) hinv route13r11614 (by decide +kernel)

/-- Row (2,12), `t = 11750 + 177147z`: buyer `55447678738 + 835884417024z`. -/
def route13r11750 : Chain :=
  ⟨⟨55447678738, 835884417024⟩, 19,
    [⟨⟨10256507506, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨30769522507, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨12980892331, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨10256507515, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r11750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55447678738 835884417024 :=
  path (face J) hinv route13r11750 (by decide +kernel)

/-- Row (2,12), `t = 12035 + 177147z`: buyer `56792477458 + 835884417024z`. -/
def route13r12035 : Chain :=
  ⟨⟨56792477458, 835884417024⟩, 19,
    [⟨⟨7878947572, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2626315858, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r12035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56792477458 835884417024 :=
  path (face J) hinv route13r12035 (by decide +kernel)

/-- Row (2,12), `t = 12464 + 177147z`: buyer `58816753426 + 835884417024z`. -/
def route13r12464 : Chain :=
  ⟨⟨58816753426, 835884417024⟩, 19,
    [⟨⟨49626635698, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨10879706548, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨764979355, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨9179752402, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨48958679476, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r12464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58816753426 835884417024 :=
  path (face J) hinv route13r12464 (by decide +kernel)

/-- Row (2,12), `t = 12479 + 177147z`: buyer `58887532306 + 835884417024z`. -/
def route13r12479 : Chain :=
  ⟨⟨58887532306, 835884417024⟩, 19,
    [⟨⟨31018947058, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨55144794772, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨5446399483, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58887532306 835884417024 :=
  path (face J) hinv route13r12479 (by decide +kernel)

/-- Row (2,12), `t = 12683 + 177147z`: buyer `59850125074 + 835884417024z`. -/
def route13r12683 : Chain :=
  ⟨⟨59850125074, 835884417024⟩, 19,
    [⟨⟨28023103828, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨22141711666, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r12683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59850125074 835884417024 :=
  path (face J) hinv route13r12683 (by decide +kernel)

/-- Row (2,12), `t = 12752 + 177147z`: buyer `60175707922 + 835884417024z`. -/
def route13r12752 : Chain :=
  ⟨⟨60175707922, 835884417024⟩, 19,
    [⟨⟨50089864267, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨5565540475, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60175707922 835884417024 :=
  path (face J) hinv route13r12752 (by decide +kernel)

/-- Row (2,12), `t = 12903 + 177147z`: buyer `60888215314 + 835884417024z`. -/
def route13r12903 : Chain :=
  ⟨⟨60888215314, 835884417024⟩, 19,
    [⟨⟨51374431666, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨45051511771, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨33788633716, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨22525755787, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨42763739698, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r12903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60888215314 835884417024 :=
  path (face J) hinv route13r12903 (by decide +kernel)

/-- Row (2,12), `t = 12956 + 177147z`: buyer `61138300690 + 835884417024z`. -/
def route13r12956 : Chain :=
  ⟨⟨61138300690, 835884417024⟩, 19,
    [⟨⟨21469691323, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2385521227, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨22618275634, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r12956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61138300690 835884417024 :=
  path (face J) hinv route13r12956 (by decide +kernel)

/-- Row (2,12), `t = 12989 + 177147z`: buyer `61294014226 + 835884417024z`. -/
def route13r12989 : Chain :=
  ⟨⟨61294014226, 835884417024⟩, 19,
    [⟨⟨51716824498, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨8071639732, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨112106107, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨22675882267, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r12989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61294014226 835884417024 :=
  path (face J) hinv route13r12989 (by decide +kernel)

/-- Row (2,12), `t = 13042 + 177147z`: buyer `61544099602 + 835884417024z`. -/
def route13r13042 : Chain :=
  ⟨⟨61544099602, 835884417024⟩, 19,
    [⟨⟨45536804020, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨168845266, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨57632517595, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r13042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61544099602 835884417024 :=
  path (face J) hinv route13r13042 (by decide +kernel)

/-- Row (2,12), `t = 13046 + 177147z`: buyer `61562973970 + 835884417024z`. -/
def route13r13046 : Chain :=
  ⟨⟨61562973970, 835884417024⟩, 19,
    [⟨⟨45550769266, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨10809411067, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r13046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61562973970 835884417024 :=
  path (face J) hinv route13r13046 (by decide +kernel)

/-- Row (2,12), `t = 13139 + 177147z`: buyer `62001803026 + 835884417024z`. -/
def route13r13139 : Chain :=
  ⟨⟨62001803026, 835884417024⟩, 19,
    [⟨⟨45875461195, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨22937730580, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨382727179, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨45875461204, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r13139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62001803026 835884417024 :=
  path (face J) hinv route13r13139 (by decide +kernel)

/-- Row (2,12), `t = 13244 + 177147z`: buyer `62497255186 + 835884417024z`. -/
def route13r13244 : Chain :=
  ⟨⟨62497255186, 835884417024⟩, 19,
    [⟨⟨37035410482, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨24111595, 322486272⟩, true, 14, 14⟩,
     ⟨⟨23121024436, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r13244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62497255186 835884417024 :=
  path (face J) hinv route13r13244 (by decide +kernel)

/-- Row (2,12), `t = 13318 + 177147z`: buyer `62846430994 + 835884417024z`. -/
def route13r13318 : Chain :=
  ⟨⟨62846430994, 835884417024⟩, 19,
    [⟨⟨23250202939, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12123154, 161243136⟩, false, 13, 13⟩,
     ⟨⟨5517382132, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨58852076212, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r13318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62846430994 835884417024 :=
  path (face J) hinv route13r13318 (by decide +kernel)

/-- Row (2,12), `t = 13331 + 177147z`: buyer `62907772690 + 835884417024z`. -/
def route13r13331 : Chain :=
  ⟨⟨62907772690, 835884417024⟩, 19,
    [⟨⟨29454759595, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨23272896466, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r13331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62907772690 835884417024 :=
  path (face J) hinv route13r13331 (by decide +kernel)

/-- Row (2,12), `t = 13369 + 177147z`: buyer `63087079186 + 835884417024z`. -/
def route13r13369 : Chain :=
  ⟨⟨63087079186, 835884417024⟩, 19,
    [⟨⟨14769357355, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨28038701908, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨23339231380, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r13369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63087079186 835884417024 :=
  path (face J) hinv route13r13369 (by decide +kernel)

/-- Row (2,12), `t = 13370 + 177147z`: buyer `63091797778 + 835884417024z`. -/
def route13r13370 : Chain :=
  ⟨⟨63091797778, 835884417024⟩, 19,
    [⟨⟨9846974683, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨46681953940, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨46681954075, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r13370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63091797778 835884417024 :=
  path (face J) hinv route13r13370 (by decide +kernel)

/-- Row (2,12), `t = 13384 + 177147z`: buyer `63157858066 + 835884417024z`. -/
def route13r13384 : Chain :=
  ⟨⟨63157858066, 835884417024⟩, 19,
    [⟨⟨2772361396, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨46730832427, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r13384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63157858066 835884417024 :=
  path (face J) hinv route13r13384 (by decide +kernel)

/-- Row (2,12), `t = 13421 + 177147z`: buyer `63332445970 + 835884417024z`. -/
def route13r13421 : Chain :=
  ⟨⟨63332445970, 835884417024⟩, 19,
    [⟨⟨16680150379, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨46860010939, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r13421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63332445970 835884417024 :=
  path (face J) hinv route13r13421 (by decide +kernel)

/-- Row (2,12), `t = 13517 + 177147z`: buyer `63785430802 + 835884417024z`. -/
def route13r13517 : Chain :=
  ⟨⟨63785430802, 835884417024⟩, 19,
    [⟨⟨14932848907, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨13273643467, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨23597588404, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r13517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63785430802 835884417024 :=
  path (face J) hinv route13r13517 (by decide +kernel)

/-- Row (2,12), `t = 13611 + 177147z`: buyer `64228978450 + 835884417024z`. -/
def route13r13611 : Chain :=
  ⟨⟨64228978450, 835884417024⟩, 19,
    [⟨⟨57092425291, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨17821260091, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨4229068564, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨47523360052, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r13611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64228978450 835884417024 :=
  path (face J) hinv route13r13611 (by decide +kernel)

/-- Row (2,12), `t = 13620 + 177147z`: buyer `64271445778 + 835884417024z`. -/
def route13r13620 : Chain :=
  ⟨⟨64271445778, 835884417024⟩, 19,
    [⟨⟨57130174027, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨47554781851, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r13620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64271445778 835884417024 :=
  path (face J) hinv route13r13620 (by decide +kernel)

/-- Row (2,12), `t = 13804 + 177147z`: buyer `65139666706 + 835884417024z`. -/
def route13r13804 : Chain :=
  ⟨⟨65139666706, 835884417024⟩, 19,
    [⟨⟨15249889963, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨48197182987, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨60999559858, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r13804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65139666706 835884417024 :=
  path (face J) hinv route13r13804 (by decide +kernel)

/-- Row (2,12), `t = 14009 + 177147z`: buyer `66106978066 + 835884417024z`. -/
def route13r14009 : Chain :=
  ⟨⟨66106978066, 835884417024⟩, 19,
    [⟨⟨17410891339, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨2292792274, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨26116337044, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨48912901876, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r14009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66106978066 835884417024 :=
  path (face J) hinv route13r14009 (by decide +kernel)

/-- Row (2,12), `t = 14063 + 177147z`: buyer `66361782034 + 835884417024z`. -/
def route13r14063 : Chain :=
  ⟨⟨66361782034, 835884417024⟩, 19,
    [⟨⟨24550716331, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨971000011, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨27619555915, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨62144000731, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r14063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66361782034 835884417024 :=
  path (face J) hinv route13r14063 (by decide +kernel)

/-- Row (2,12), `t = 14173 + 177147z`: buyer `66880827154 + 835884417024z`. -/
def route13r14173 : Chain :=
  ⟨⟨66880827154, 835884417024⟩, 19,
    [⟨⟨31315028338, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨7828757083, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨46972542484, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨24742738450, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r14173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66880827154 835884417024 :=
  path (face J) hinv route13r14173 (by decide +kernel)

/-- Row (2,12), `t = 14282 + 177147z`: buyer `67395153682 + 835884417024z`. -/
def route13r14282 : Chain :=
  ⟨⟨67395153682, 835884417024⟩, 19,
    [⟨⟨35500327858, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨14024820916, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨28049643316, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨49866029812, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r14282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67395153682 835884417024 :=
  path (face J) hinv route13r14282 (by decide +kernel)

/-- Row (2,12), `t = 14411 + 177147z`: buyer `68003852050 + 835884417024z`. -/
def route13r14411 : Chain :=
  ⟨⟨68003852050, 835884417024⟩, 19,
    [⟨⟨12579102235, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r14411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68003852050 835884417024 :=
  path (face J) hinv route13r14411 (by decide +kernel)

/-- Row (2,12), `t = 14564 + 177147z`: buyer `68725796626 + 835884417024z`. -/
def route13r14564 : Chain :=
  ⟨⟨68725796626, 835884417024⟩, 19,
    [⟨⟨50850579547, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨42905176498, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨10726294123, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r14564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68725796626 835884417024 :=
  path (face J) hinv route13r14564 (by decide +kernel)

/-- Row (2,12), `t = 14586 + 177147z`: buyer `68829605650 + 835884417024z`. -/
def route13r14586 : Chain :=
  ⟨⟨68829605650, 835884417024⟩, 19,
    [⟨⟨48341231947, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨4774442644, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨25463694196, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r14586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68829605650 835884417024 :=
  path (face J) hinv route13r14586 (by decide +kernel)

/-- Row (2,12), `t = 14678 + 177147z`: buyer `69263716114 + 835884417024z`. -/
def route13r14678 : Chain :=
  ⟨⟨69263716114, 835884417024⟩, 19,
    [⟨⟨21620498491, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨25624294507, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r14678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69263716114 835884417024 :=
  path (face J) hinv route13r14678 (by decide +kernel)

/-- Row (2,12), `t = 14726 + 177147z`: buyer `69490208530 + 835884417024z`. -/
def route13r14726 : Chain :=
  ⟨⟨69490208530, 835884417024⟩, 19,
    [⟨⟨6427021492, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7230399499, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨51416171947, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r14726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69490208530 835884417024 :=
  path (face J) hinv route13r14726 (by decide +kernel)

/-- Row (2,12), `t = 14754 + 177147z`: buyer `69622329106 + 835884417024z`. -/
def route13r14754 : Chain :=
  ⟨⟨69622329106, 835884417024⟩, 19,
    [⟨⟨61886514763, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨65197315828, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨966976795, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨51513928660, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r14754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69622329106 835884417024 :=
  path (face J) hinv route13r14754 (by decide +kernel)

/-- Row (2,12), `t = 14921 + 177147z`: buyer `70410333970 + 835884417024z`. -/
def route13r14921 : Chain :=
  ⟨⟨70410333970, 835884417024⟩, 19,
    [⟨⟨59408719282, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨37088570971, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨19802906443, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨19536366619, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨26048488852, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13024244404, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r14921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70410333970 835884417024 :=
  path (face J) hinv route13r14921 (by decide +kernel)

/-- Row (2,12), `t = 14999 + 177147z`: buyer `70778384146 + 835884417024z`. -/
def route13r14999 : Chain :=
  ⟨⟨70778384146, 835884417024⟩, 19,
    [⟨⟨52369299883, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r14999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70778384146 835884417024 :=
  path (face J) hinv route13r14999 (by decide +kernel)

/-- Row (2,12), `t = 15041 + 177147z`: buyer `70976565010 + 835884417024z`. -/
def route13r15041 : Chain :=
  ⟨⟨70976565010, 835884417024⟩, 19,
    [⟨⟨59886476722, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨52515934939, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨9846737812, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨49849109938, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨16616370043, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r15041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70976565010 835884417024 :=
  path (face J) hinv route13r15041 (by decide +kernel)

/-- Row (2,12), `t = 15194 + 177147z`: buyer `71698509586 + 835884417024z`. -/
def route13r15194 : Chain :=
  ⟨⟨71698509586, 835884417024⟩, 19,
    [⟨⟨59681368747, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨12589038514, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨2360444779, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨13262526388, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r15194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71698509586 835884417024 :=
  path (face J) hinv route13r15194 (by decide +kernel)

/-- Row (2,12), `t = 15226 + 177147z`: buyer `71849504530 + 835884417024z`. -/
def route13r15226 : Chain :=
  ⟨⟨71849504530, 835884417024⟩, 19,
    [⟨⟨6645228436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨730891, 8503056⟩, true, 4, 4⟩,
     ⟨⟨788471956, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨53161827508, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r15226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71849504530 835884417024 :=
  path (face J) hinv route13r15226 (by decide +kernel)

/-- Row (2,12), `t = 15275 + 177147z`: buyer `72080715538 + 835884417024z`. -/
def route13r15275 : Chain :=
  ⟨⟨72080715538, 835884417024⟩, 19,
    [⟨⟨16874863444, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨26666450875, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r15275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72080715538 835884417024 :=
  path (face J) hinv route13r15275 (by decide +kernel)

/-- Row (2,12), `t = 15425 + 177147z`: buyer `72788504338 + 835884417024z`. -/
def route13r15425 : Chain :=
  ⟨⟨72788504338, 835884417024⟩, 19,
    [⟨⟨25560846514, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨26928299179, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨10098112267, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨53856598420, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r15425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72788504338 835884417024 :=
  path (face J) hinv route13r15425 (by decide +kernel)

/-- Row (2,12), `t = 15437 + 177147z`: buyer `72845127442 + 835884417024z`. -/
def route13r15437 : Chain :=
  ⟨⟨72845127442, 835884417024⟩, 19,
    [⟨⟨40423870612, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨13474623538, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r15437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72845127442 835884417024 :=
  path (face J) hinv route13r15437 (by decide +kernel)

/-- Row (2,12), `t = 15897 + 177147z`: buyer `75015679762 + 835884417024z`. -/
def route13r15897 : Chain :=
  ⟨⟨75015679762, 835884417024⟩, 19,
    [⟨⟨66680604235, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨17561969812, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨7805319931, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨31221279730, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨55504497268, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r15897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75015679762 835884417024 :=
  path (face J) hinv route13r15897 (by decide +kernel)

/-- Row (2,12), `t = 16049 + 177147z`: buyer `75732905746 + 835884417024z`. -/
def route13r16049 : Chain :=
  ⟨⟨75732905746, 835884417024⟩, 19,
    [⟨⟨35943547060, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨53189640244, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨1313324434, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨14008794139, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r16049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75732905746 835884417024 :=
  path (face J) hinv route13r16049 (by decide +kernel)

/-- Row (2,12), `t = 16096 + 177147z`: buyer `75954679570 + 835884417024z`. -/
def route13r16096 : Chain :=
  ⟨⟨75954679570, 835884417024⟩, 19,
    [⟨⟨64086760882, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨56199268171, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨56199268180, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r16096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75954679570 835884417024 :=
  path (face J) hinv route13r16096 (by decide +kernel)

/-- Row (2,12), `t = 16193 + 177147z`: buyer `76412382994 + 835884417024z`. -/
def route13r16193 : Chain :=
  ⟨⟨76412382994, 835884417024⟩, 19,
    [⟨⟨64472948146, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨53666858827, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨21201722002, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨56537925355, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r16193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76412382994 835884417024 :=
  path (face J) hinv route13r16193 (by decide +kernel)

/-- Row (2,12), `t = 16304 + 177147z`: buyer `76936146706 + 835884417024z`. -/
def route13r16304 : Chain :=
  ⟨⟨76936146706, 835884417024⟩, 19,
    [⟨⟨56925460891, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r16304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76936146706 835884417024 :=
  path (face J) hinv route13r16304 (by decide +kernel)

/-- Row (2,12), `t = 16543 + 177147z`: buyer `78063890194 + 835884417024z`. -/
def route13r16543 : Chain :=
  ⟨⟨78063890194, 835884417024⟩, 19,
    [⟨⟨28879942123, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r16543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78063890194 835884417024 :=
  path (face J) hinv route13r16543 (by decide +kernel)

/-- Row (2,12), `t = 16568 + 177147z`: buyer `78181854994 + 835884417024z`. -/
def route13r16568 : Chain :=
  ⟨⟨78181854994, 835884417024⟩, 19,
    [⟨⟨20591105842, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨54909615691, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨6101068411, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨57847167028, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r16568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78181854994 835884417024 :=
  path (face J) hinv route13r16568 (by decide +kernel)

/-- Row (2,12), `t = 16600 + 177147z`: buyer `78332849938 + 835884417024z`. -/
def route13r16600 : Chain :=
  ⟨⟨78332849938, 835884417024⟩, 19,
    [⟨⟨37177504948, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨57958888978, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1934144443, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨24451406290, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r16600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78332849938 835884417024 :=
  path (face J) hinv route13r16600 (by decide +kernel)

/-- Row (2,12), `t = 16850 + 177147z`: buyer `79512497938 + 835884417024z`. -/
def route13r16850 : Chain :=
  ⟨⟨79512497938, 835884417024⟩, 19,
    [⟨⟨58831716763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r16850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79512497938 835884417024 :=
  path (face J) hinv route13r16850 (by decide +kernel)

/-- Row (2,12), `t = 16975 + 177147z`: buyer `80102321938 + 835884417024z`. -/
def route13r16975 : Chain :=
  ⟨⟨80102321938, 835884417024⟩, 19,
    [⟨⟨59268130651, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r16975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80102321938 835884417024 :=
  path (face J) hinv route13r16975 (by decide +kernel)

/-- Row (2,12), `t = 16989 + 177147z`: buyer `80168382226 + 835884417024z`. -/
def route13r16989 : Chain :=
  ⟨⟨80168382226, 835884417024⟩, 19,
    [⟨⟨50048726347, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨75073089394, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨28152408619, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨22243878388, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨59317009012, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r16989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80168382226 835884417024 :=
  path (face J) hinv route13r16989 (by decide +kernel)

/-- Row (2,12), `t = 17084 + 177147z`: buyer `80616648466 + 835884417024z`. -/
def route13r17084 : Chain :=
  ⟨⟨80616648466, 835884417024⟩, 19,
    [⟨⟨68020297138, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨29824341778, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r17084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80616648466 835884417024 :=
  path (face J) hinv route13r17084 (by decide +kernel)

/-- Row (2,12), `t = 17095 + 177147z`: buyer `80668552978 + 835884417024z`. -/
def route13r17095 : Chain :=
  ⟨⟨80668552978, 835884417024⟩, 19,
    [⟨⟨7967264491, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨14921771995, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨59687087986, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r17095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80668552978 835884417024 :=
  path (face J) hinv route13r17095 (by decide +kernel)

/-- Row (2,12), `t = 17130 + 177147z`: buyer `80833703698 + 835884417024z`. -/
def route13r17130 : Chain :=
  ⟨⟨80833703698, 835884417024⟩, 19,
    [⟨⟨71852181067, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2803560148, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨67285444402, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨29904641947, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29904641938, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r17130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80833703698 835884417024 :=
  path (face J) hinv route13r17130 (by decide +kernel)

/-- Row (2,12), `t = 17286 + 177147z`: buyer `81569804050 + 835884417024z`. -/
def route13r17286 : Chain :=
  ⟨⟨81569804050, 835884417024⟩, 19,
    [⟨⟨15088482100, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨353636299, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨22632723154, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r17286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81569804050 835884417024 :=
  path (face J) hinv route13r17286 (by decide +kernel)

/-- Row (2,12), `t = 17357 + 177147z`: buyer `81904824082 + 835884417024z`. -/
def route13r17357 : Chain :=
  ⟨⟨81904824082, 835884417024⟩, 19,
    [⟨⟨69107195314, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨30300905746, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r17357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81904824082 835884417024 :=
  path (face J) hinv route13r17357 (by decide +kernel)

/-- Row (2,12), `t = 17521 + 177147z`: buyer `82678673170 + 835884417024z`. -/
def route13r17521 : Chain :=
  ⟨⟨82678673170, 835884417024⟩, 19,
    [⟨⟨61174386523, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r17521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82678673170 835884417024 :=
  path (face J) hinv route13r17521 (by decide +kernel)

/-- Row (2,12), `t = 17561 + 177147z`: buyer `82867416850 + 835884417024z`. -/
def route13r17561 : Chain :=
  ⟨⟨82867416850, 835884417024⟩, 19,
    [⟨⟨77600580571, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨2425018123, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨30657019483, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r17561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82867416850 835884417024 :=
  path (face J) hinv route13r17561 (by decide +kernel)

/-- Row (2,12), `t = 17611 + 177147z`: buyer `83103346450 + 835884417024z`. -/
def route13r17611 : Chain :=
  ⟨⟨83103346450, 835884417024⟩, 19,
    [⟨⟨61488604468, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨17293670011, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨46116453394, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r17611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83103346450 835884417024 :=
  path (face J) hinv route13r17611 (by decide +kernel)

/-- Row (2,12), `t = 17878 + 177147z`: buyer `84363210514 + 835884417024z`. -/
def route13r17878 : Chain :=
  ⟨⟨84363210514, 835884417024⟩, 19,
    [⟨⟨62420784571, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨23407794235, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨15605196148, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84363210514 835884417024 :=
  path (face J) hinv route13r17878 (by decide +kernel)

/-- Row (2,12), `t = 17924 + 177147z`: buyer `84580265746 + 835884417024z`. -/
def route13r17924 : Chain :=
  ⟨⟨84580265746, 835884417024⟩, 19,
    [⟨⟨62581384891, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨39602282635, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨13200760891, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨8800507252, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r17924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84580265746 835884417024 :=
  path (face J) hinv route13r17924 (by decide +kernel)

/-- Row (2,12), `t = 17993 + 177147z`: buyer `84905848594 + 835884417024z`. -/
def route13r17993 : Chain :=
  ⟨⟨84905848594, 835884417024⟩, 19,
    [⟨⟨71639309746, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨62822285362, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨15705571348, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨62822285371, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r17993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84905848594 835884417024 :=
  path (face J) hinv route13r17993 (by decide +kernel)

/-- Row (2,12), `t = 18074 + 177147z`: buyer `85288054546 + 835884417024z`. -/
def route13r18074 : Chain :=
  ⟨⟨85288054546, 835884417024⟩, 19,
    [⟨⟨26622456283, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨7888135195, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r18074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85288054546 835884417024 :=
  path (face J) hinv route13r18074 (by decide +kernel)

/-- Row (2,12), `t = 18109 + 177147z`: buyer `85453205266 + 835884417024z`. -/
def route13r18109 : Chain :=
  ⟨⟨85453205266, 835884417024⟩, 19,
    [⟨⟨40011011515, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨24726043, 241864704⟩, true, 12, 12⟩,
     ⟨⟨63227277460, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r18109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85453205266 835884417024 :=
  path (face J) hinv route13r18109 (by decide +kernel)

/-- Row (2,12), `t = 18183 + 177147z`: buyer `85802381074 + 835884417024z`. -/
def route13r18183 : Chain :=
  ⟨⟨85802381074, 835884417024⟩, 19,
    [⟨⟨76268783179, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨35710669396, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨63485634484, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r18183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85802381074 835884417024 :=
  path (face J) hinv route13r18183 (by decide +kernel)

/-- Row (2,12), `t = 18511 + 177147z`: buyer `87350079250 + 835884417024z`. -/
def route13r18511 : Chain :=
  ⟨⟨87350079250, 835884417024⟩, 19,
    [⟨⟨46011564379, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨24236544052, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨6059136043, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨64630784530, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r18511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87350079250 835884417024 :=
  path (face J) hinv route13r18511 (by decide +kernel)

/-- Row (2,12), `t = 18803 + 177147z`: buyer `88727908114 + 835884417024z`. -/
def route13r18803 : Chain :=
  ⟨⟨88727908114, 835884417024⟩, 19,
    [⟨⟨46737334315, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨65650247371, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r18803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88727908114 835884417024 :=
  path (face J) hinv route13r18803 (by decide +kernel)

/-- Row (2,12), `t = 18821 + 177147z`: buyer `88812842770 + 835884417024z`. -/
def route13r18821 : Chain :=
  ⟨⟨88812842770, 835884417024⟩, 19,
    [⟨⟨36963613675, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨32856545044, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8214136372, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r18821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88812842770 835884417024 :=
  path (face J) hinv route13r18821 (by decide +kernel)

/-- Row (2,12), `t = 18903 + 177147z`: buyer `89199767314 + 835884417024z`. -/
def route13r18903 : Chain :=
  ⟨⟨89199767314, 835884417024⟩, 19,
    [⟨⟨79288682059, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨32999689243, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r18903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89199767314 835884417024 :=
  path (face J) hinv route13r18903 (by decide +kernel)

/-- Row (2,12), `t = 18977 + 177147z`: buyer `89548943122 + 835884417024z`. -/
def route13r18977 : Chain :=
  ⟨⟨89548943122, 835884417024⟩, 19,
    [⟨⟨20964361627, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨33128867755, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r18977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89548943122 835884417024 :=
  path (face J) hinv route13r18977 (by decide +kernel)

/-- Row (2,12), `t = 19028 + 177147z`: buyer `89789591314 + 835884417024z`. -/
def route13r19028 : Chain :=
  ⟨⟨89789591314, 835884417024⟩, 19,
    [⟨⟨33217896187, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r19028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89789591314 835884417024 :=
  path (face J) hinv route13r19028 (by decide +kernel)

/-- Row (2,12), `t = 19051 + 177147z`: buyer `89898118930 + 835884417024z`. -/
def route13r19051 : Chain :=
  ⟨⟨89898118930, 835884417024⟩, 19,
    [⟨⟨8314511563, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨56122953076, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r19051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89898118930 835884417024 :=
  path (face J) hinv route13r19051 (by decide +kernel)

/-- Row (2,12), `t = 19057 + 177147z`: buyer `89926430482 + 835884417024z`. -/
def route13r19057 : Chain :=
  ⟨⟨89926430482, 835884417024⟩, 19,
    [⟨⟨21052735435, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨7017578443, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨37427085172, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨66537040402, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r19057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89926430482 835884417024 :=
  path (face J) hinv route13r19057 (by decide +kernel)

/-- Row (2,12), `t = 19220 + 177147z`: buyer `90695560978 + 835884417024z`. -/
def route13r19220 : Chain :=
  ⟨⟨90695560978, 835884417024⟩, 19,
    [⟨⟨18873597403, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨56620792306, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨33553062100, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨16776531028, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90695560978 835884417024 :=
  path (face J) hinv route13r19220 (by decide +kernel)

/-- Row (2,12), `t = 19283 + 177147z`: buyer `90992832274 + 835884417024z`. -/
def route13r19283 : Chain :=
  ⟨⟨90992832274, 835884417024⟩, 19,
    [⟨⟨47930380786, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨31953587122, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨842526226, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨33663038356, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r19283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90992832274 835884417024 :=
  path (face J) hinv route13r19283 (by decide +kernel)

/-- Row (2,12), `t = 19301 + 177147z`: buyer `91077766930 + 835884417024z`. -/
def route13r19301 : Chain :=
  ⟨⟨91077766930, 835884417024⟩, 19,
    [⟨⟨15991706674, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3553712596, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨6317711218, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨33694460155, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r19301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91077766930 835884417024 :=
  path (face J) hinv route13r19301 (by decide +kernel)

/-- Row (2,12), `t = 19451 + 177147z`: buyer `91785555730 + 835884417024z`. -/
def route13r19451 : Chain :=
  ⟨⟨91785555730, 835884417024⟩, 19,
    [⟨⟨77444062642, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨67912616971, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨19100423602, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨67912616980, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r19451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91785555730 835884417024 :=
  path (face J) hinv route13r19451 (by decide +kernel)

/-- Row (2,12), `t = 19525 + 177147z`: buyer `92134731538 + 835884417024z`. -/
def route13r19525 : Chain :=
  ⟨⟨92134731538, 835884417024⟩, 19,
    [⟨⟨9099726571, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨9099726580, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨68170974004, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r19525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92134731538 835884417024 :=
  path (face J) hinv route13r19525 (by decide +kernel)

/-- Row (2,12), `t = 19534 + 177147z`: buyer `92177198866 + 835884417024z`. -/
def route13r19534 : Chain :=
  ⟨⟨92177198866, 835884417024⟩, 19,
    [⟨⟨48554244667, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨68202395803, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r19534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92177198866 835884417024 :=
  path (face J) hinv route13r19534 (by decide +kernel)

/-- Row (2,12), `t = 19556 + 177147z`: buyer `92281007890 + 835884417024z`. -/
def route13r19556 : Chain :=
  ⟨⟨92281007890, 835884417024⟩, 19,
    [⟨⟨10801983547, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2400440788, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨34139602324, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r19556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92281007890 835884417024 :=
  path (face J) hinv route13r19556 (by decide +kernel)

/-- Row (2,12), `t = 19603 + 177147z`: buyer `92502781714 + 835884417024z`. -/
def route13r19603 : Chain :=
  ⟨⟨92502781714, 835884417024⟩, 19,
    [⟨⟨68443296274, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨8555411890, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨86623546843, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r19603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92502781714 835884417024 :=
  path (face J) hinv route13r19603 (by decide +kernel)

/-- Row (2,12), `t = 19814 + 177147z`: buyer `93498404626 + 835884417024z`. -/
def route13r19814 : Chain :=
  ⟨⟨93498404626, 835884417024⟩, 19,
    [⟨⟨32833458955, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨36937641394, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨9728432299, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨34589981458, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r19814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93498404626 835884417024 :=
  path (face J) hinv route13r19814 (by decide +kernel)

/-- Row (2,12), `t = 19969 + 177147z`: buyer `94229786386 + 835884417024z`. -/
def route13r19969 : Chain :=
  ⟨⟨94229786386, 835884417024⟩, 19,
    [⟨⟨49635443035, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨69721116139, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r19969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94229786386 835884417024 :=
  path (face J) hinv route13r19969 (by decide +kernel)

/-- Row (2,12), `t = 20009 + 177147z`: buyer `94418530066 + 835884417024z`. -/
def route13r20009 : Chain :=
  ⟨⟨94418530066, 835884417024⟩, 19,
    [⟨⟨52395576436, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨17465192146, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r20009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94418530066 835884417024 :=
  path (face J) hinv route13r20009 (by decide +kernel)

/-- Row (2,12), `t = 20080 + 177147z`: buyer `94753550098 + 835884417024z`. -/
def route13r20080 : Chain :=
  ⟨⟨94753550098, 835884417024⟩, 19,
    [⟨⟨79948307890, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨8763581458, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12477833812, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨24955667515, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r20080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94753550098 835884417024 :=
  path (face J) hinv route13r20080 (by decide +kernel)

/-- Row (2,12), `t = 20087 + 177147z`: buyer `94786580242 + 835884417024z`. -/
def route13r20087 : Chain :=
  ⟨⟨94786580242, 835884417024⟩, 19,
    [⟨⟨22190548276, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨29587397707, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨35066545426, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94786580242 835884417024 :=
  path (face J) hinv route13r20087 (by decide +kernel)

/-- Row (2,12), `t = 20120 + 177147z`: buyer `94942293778 + 835884417024z`. -/
def route13r20120 : Chain :=
  ⟨⟨94942293778, 835884417024⟩, 19,
    [⟨⟨18754033339, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨35124152059, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94942293778 835884417024 :=
  path (face J) hinv route13r20120 (by decide +kernel)

/-- Row (2,12), `t = 20126 + 177147z`: buyer `94970605330 + 835884417024z`. -/
def route13r20126 : Chain :=
  ⟨⟨94970605330, 835884417024⟩, 19,
    [⟨⟨14822420338, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨17567313067, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨70269251986, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r20126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94970605330 835884417024 :=
  path (face J) hinv route13r20126 (by decide +kernel)

/-- Row (2,12), `t = 20204 + 177147z`: buyer `95338655506 + 835884417024z`. -/
def route13r20204 : Chain :=
  ⟨⟨95338655506, 835884417024⟩, 19,
    [⟨⟨35270787124, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨44639590708, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨35270786836, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨59519453275, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r20204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95338655506 835884417024 :=
  path (face J) hinv route13r20204 (by decide +kernel)

/-- Row (2,12), `t = 20227 + 177147z`: buyer `95447183122 + 835884417024z`. -/
def route13r20227 : Chain :=
  ⟨⟨95447183122, 835884417024⟩, 19,
    [⟨⟨29793603259, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨21210485131, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨1655200180, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨35310937204, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95447183122 835884417024 :=
  path (face J) hinv route13r20227 (by decide +kernel)

/-- Row (2,12), `t = 20242 + 177147z`: buyer `95517962002 + 835884417024z`. -/
def route13r20242 : Chain :=
  ⟨⟨95517962002, 835884417024⟩, 19,
    [⟨⟨70674244075, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r20242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95517962002 835884417024 :=
  path (face J) hinv route13r20242 (by decide +kernel)

/-- Row (2,12), `t = 20393 + 177147z`: buyer `96230469394 + 835884417024z`. -/
def route13r20393 : Chain :=
  ⟨⟨96230469394, 835884417024⟩, 19,
    [⟨⟨35600716027, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96230469394 835884417024 :=
  path (face J) hinv route13r20393 (by decide +kernel)

/-- Row (2,12), `t = 20441 + 177147z`: buyer `96456961810 + 835884417024z`. -/
def route13r20441 : Chain :=
  ⟨⟨96456961810, 835884417024⟩, 19,
    [⟨⟨45163204795, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨71369014987, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r20441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96456961810 835884417024 :=
  path (face J) hinv route13r20441 (by decide +kernel)

/-- Row (2,12), `t = 20478 + 177147z`: buyer `96631549714 + 835884417024z`. -/
def route13r20478 : Chain :=
  ⟨⟨96631549714, 835884417024⟩, 19,
    [⟨⟨71498193499, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r20478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96631549714 835884417024 :=
  path (face J) hinv route13r20478 (by decide +kernel)

/-- Row (2,12), `t = 20486 + 177147z`: buyer `96669298450 + 835884417024z`. -/
def route13r20486 : Chain :=
  ⟨⟨96669298450, 835884417024⟩, 19,
    [⟨⟨17881530994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6365056690, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17881530868, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨80466889483, 695784701952⟩, true, 33, 33⟩], 19⟩

theorem row13r20486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96669298450 835884417024 :=
  path (face J) hinv route13r20486 (by decide +kernel)

/-- Row (2,12), `t = 20508 + 177147z`: buyer `96773107474 + 835884417024z`. -/
def route13r20508 : Chain :=
  ⟨⟨96773107474, 835884417024⟩, 19,
    [⟨⟨81652309426, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨50975134795, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨35801466418, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨60414974578, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r20508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96773107474 835884417024 :=
  path (face J) hinv route13r20508 (by decide +kernel)

/-- Row (2,12), `t = 20758 + 177147z`: buyer `97952755474 + 835884417024z`. -/
def route13r20758 : Chain :=
  ⟨⟨97952755474, 835884417024⟩, 19,
    [⟨⟨2149854715, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨36237880306, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97952755474 835884417024 :=
  path (face J) hinv route13r20758 (by decide +kernel)

/-- Row (2,12), `t = 20990 + 177147z`: buyer `99047468818 + 835884417024z`. -/
def route13r20990 : Chain :=
  ⟨⟨99047468818, 835884417024⟩, 19,
    [⟨⟨27482154292, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨36642872395, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r20990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99047468818 835884417024 :=
  path (face J) hinv route13r20990 (by decide +kernel)

/-- Row (2,12), `t = 21062 + 177147z`: buyer `99387207442 + 835884417024z`. -/
def route13r21062 : Chain :=
  ⟨⟨99387207442, 835884417024⟩, 19,
    [⟨⟨83857956274, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨18384279796, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨82729259092, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r21062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99387207442 835884417024 :=
  path (face J) hinv route13r21062 (by decide +kernel)

/-- Row (2,12), `t = 21140 + 177147z`: buyer `99755257618 + 835884417024z`. -/
def route13r21140 : Chain :=
  ⟨⟨99755257618, 835884417024⟩, 19,
    [⟨⟨39409484491, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨19704742219, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨73809441460, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r21140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99755257618 835884417024 :=
  path (face J) hinv route13r21140 (by decide +kernel)

/-- Row (2,12), `t = 21171 + 177147z`: buyer `99901533970 + 835884417024z`. -/
def route13r21171 : Chain :=
  ⟨⟨99901533970, 835884417024⟩, 19,
    [⟨⟨88801363531, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨20789345044, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4385254987, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨216555796, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨36958836052, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r21171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99901533970 835884417024 :=
  path (face J) hinv route13r21171 (by decide +kernel)

/-- Row (2,12), `t = 21314 + 177147z`: buyer `100576292626 + 835884417024z`. -/
def route13r21314 : Chain :=
  ⟨⟨100576292626, 835884417024⟩, 19,
    [⟨⟨37208464795, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r21314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100576292626 835884417024 :=
  path (face J) hinv route13r21314 (by decide +kernel)

/-- Row (2,12), `t = 21350 + 177147z`: buyer `100746161938 + 835884417024z`. -/
def route13r21350 : Chain :=
  ⟨⟨100746161938, 835884417024⟩, 19,
    [⟨⟨83860443892, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨9317827099, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r21350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100746161938 835884417024 :=
  path (face J) hinv route13r21350 (by decide +kernel)

/-- Row (2,12), `t = 21781 + 177147z`: buyer `102779875090 + 835884417024z`. -/
def route13r21781 : Chain :=
  ⟨⟨102779875090, 835884417024⟩, 19,
    [⟨⟨86720519602, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨38023685938, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13534798420, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨27069596731, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r21781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102779875090 835884417024 :=
  path (face J) hinv route13r21781 (by decide +kernel)

/-- Row (2,12), `t = 21812 + 177147z`: buyer `102926151442 + 835884417024z`. -/
def route13r21812 : Chain :=
  ⟨⟨102926151442, 835884417024⟩, 19,
    [⟨⟨30496637458, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨19038900628, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨85675053259, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨18072081460, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r21812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102926151442 835884417024 :=
  path (face J) hinv route13r21812 (by decide +kernel)

/-- Row (2,12), `t = 21820 + 177147z`: buyer `102963900178 + 835884417024z`. -/
def route13r21820 : Chain :=
  ⟨⟨102963900178, 835884417024⟩, 19,
    [⟨⟨14284412434, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨72314837938, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨76183533019, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r21820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102963900178 835884417024 :=
  path (face J) hinv route13r21820 (by decide +kernel)

/-- Row (2,12), `t = 21842 + 177147z`: buyer `103067709202 + 835884417024z`. -/
def route13r21842 : Chain :=
  ⟨⟨103067709202, 835884417024⟩, 19,
    [⟨⟨38130170923, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨38130170644, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨38130170932, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r21842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103067709202 835884417024 :=
  path (face J) hinv route13r21842 (by decide +kernel)

/-- Row (2,12), `t = 21982 + 177147z`: buyer `103728312082 + 835884417024z`. -/
def route13r21982 : Chain :=
  ⟨⟨103728312082, 835884417024⟩, 19,
    [⟨⟨87520763314, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨9106463611, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9593640658, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨57561843988, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨76749125419, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r21982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103728312082 835884417024 :=
  path (face J) hinv route13r21982 (by decide +kernel)

/-- Row (2,12), `t = 22292 + 177147z`: buyer `105191075602 + 835884417024z`. -/
def route13r22292 : Chain :=
  ⟨⟨105191075602, 835884417024⟩, 19,
    [⟨⟨77831431858, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨288590059, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨649327627, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨77831431867, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r22292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105191075602 835884417024 :=
  path (face J) hinv route13r22292 (by decide +kernel)

/-- Row (2,12), `t = 22406 + 177147z`: buyer `105728995090 + 835884417024z`. -/
def route13r22406 : Chain :=
  ⟨⟨105728995090, 835884417024⟩, 19,
    [⟨⟨31327109650, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨39114720658, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨41769479755, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨3667005019, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨39114720667, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r22406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105728995090 835884417024 :=
  path (face J) hinv route13r22406 (by decide +kernel)

/-- Row (2,12), `t = 22462 + 177147z`: buyer `105993236242 + 835884417024z`. -/
def route13r22462 : Chain :=
  ⟨⟨105993236242, 835884417024⟩, 19,
    [⟨⟨39212477371, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨22057018507, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨12407072914, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨74442437524, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r22462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105993236242 835884417024 :=
  path (face J) hinv route13r22462 (by decide +kernel)

/-- Row (2,12), `t = 22510 + 177147z`: buyer `106219728658 + 835884417024z`. -/
def route13r22510 : Chain :=
  ⟨⟨106219728658, 835884417024⟩, 19,
    [⟨⟨89622896050, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨78592537684, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨29472201748, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨27975566395, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r22510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106219728658 835884417024 :=
  path (face J) hinv route13r22510 (by decide +kernel)

/-- Row (2,12), `t = 22702 + 177147z`: buyer `107125698322 + 835884417024z`. -/
def route13r22702 : Chain :=
  ⟨⟨107125698322, 835884417024⟩, 19,
    [⟨⟨39631434706, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨39631434580, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨59447152180, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨44585364052, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r22702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107125698322 835884417024 :=
  path (face J) hinv route13r22702 (by decide +kernel)

/-- Row (2,12), `t = 22764 + 177147z`: buyer `107418251026 + 835884417024z`. -/
def route13r22764 : Chain :=
  ⟨⟨107418251026, 835884417024⟩, 19,
    [⟨⟨79479330715, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r22764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107418251026 835884417024 :=
  path (face J) hinv route13r22764 (by decide +kernel)

/-- Row (2,12), `t = 22889 + 177147z`: buyer `108008075026 + 835884417024z`. -/
def route13r22889 : Chain :=
  ⟨⟨108008075026, 835884417024⟩, 19,
    [⟨⟨79915744603, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r22889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108008075026 835884417024 :=
  path (face J) hinv route13r22889 (by decide +kernel)

/-- Row (2,12), `t = 23009 + 177147z`: buyer `108574306066 + 835884417024z`. -/
def route13r23009 : Chain :=
  ⟨⟨108574306066, 835884417024⟩, 19,
    [⟨⟨91609570738, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨38127602674, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨20083675483, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨80334701938, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r23009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108574306066 835884417024 :=
  path (face J) hinv route13r23009 (by decide +kernel)

/-- Row (2,12), `t = 23083 + 177147z`: buyer `108923481874 + 835884417024z`. -/
def route13r23083 : Chain :=
  ⟨⟨108923481874, 835884417024⟩, 19,
    [⟨⟨80593058962, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨45333595666, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r23083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108923481874 835884417024 :=
  path (face J) hinv route13r23083 (by decide +kernel)

/-- Row (2,12), `t = 23162 + 177147z`: buyer `109296250642 + 835884417024z`. -/
def route13r23162 : Chain :=
  ⟨⟨109296250642, 835884417024⟩, 19,
    [⟨⟨38381125051, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨80868872539, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r23162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109296250642 835884417024 :=
  path (face J) hinv route13r23162 (by decide +kernel)

/-- Row (2,12), `t = 23350 + 177147z`: buyer `110183345938 + 835884417024z`. -/
def route13r23350 : Chain :=
  ⟨⟨110183345938, 835884417024⟩, 19,
    [⟨⟨34393460212, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨40762619515, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r23350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110183345938 835884417024 :=
  path (face J) hinv route13r23350 (by decide +kernel)

/-- Row (2,12), `t = 23435 + 177147z`: buyer `110584426258 + 835884417024z`. -/
def route13r23435 : Chain :=
  ⟨⟨110584426258, 835884417024⟩, 19,
    [⟨⟨29125116379, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨81822000475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r23435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110584426258 835884417024 :=
  path (face J) hinv route13r23435 (by decide +kernel)

/-- Row (2,12), `t = 23582 + 177147z`: buyer `111278059282 + 835884417024z`. -/
def route13r23582 : Chain :=
  ⟨⟨111278059282, 835884417024⟩, 19,
    [⟨⟨93890862514, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨46313563051, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨108669979, 816293376⟩, false, 9, 9⟩,
     ⟨⟨7718927122, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨41167611604, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r23582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111278059282 835884417024 :=
  path (face J) hinv route13r23582 (by decide +kernel)

/-- Row (2,12), `t = 23606 + 177147z`: buyer `111391305490 + 835884417024z`. -/
def route13r23606 : Chain :=
  ⟨⟨111391305490, 835884417024⟩, 19,
    [⟨⟨82419014674, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨39116837044, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r23606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111391305490 835884417024 :=
  path (face J) hinv route13r23606 (by decide +kernel)

/-- Row (2,12), `t = 23870 + 177147z`: buyer `112637013778 + 835884417024z`. -/
def route13r23870 : Chain :=
  ⟨⟨112637013778, 835884417024⟩, 19,
    [⟨⟨29665715563, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨83340720811, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r23870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112637013778 835884417024 :=
  path (face J) hinv route13r23870 (by decide +kernel)

/-- Row (2,12), `t = 23907 + 177147z`: buyer `112811601682 + 835884417024z`. -/
def route13r23907 : Chain :=
  ⟨⟨112811601682, 835884417024⟩, 19,
    [⟨⟨100276979275, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨46951818580, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨9903899188, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨83469899323, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r23907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112811601682 835884417024 :=
  path (face J) hinv route13r23907 (by decide +kernel)

/-- Row (2,12), `t = 23977 + 177147z`: buyer `113141903122 + 835884417024z`. -/
def route13r23977 : Chain :=
  ⟨⟨113141903122, 835884417024⟩, 19,
    [⟨⟨95463480754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨83714291092, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5232143179, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨105950899675, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r23977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113141903122 835884417024 :=
  path (face J) hinv route13r23977 (by decide +kernel)

/-- Row (2,12), `t = 23981 + 177147z`: buyer `113160777490 + 835884417024z`. -/
def route13r23981 : Chain :=
  ⟨⟨113160777490, 835884417024⟩, 19,
    [⟨⟨83728256347, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨19869107707, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r23981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113160777490 835884417024 :=
  path (face J) hinv route13r23981 (by decide +kernel)

/-- Row (2,12), `t = 24023 + 177147z`: buyer `113358958354 + 835884417024z`. -/
def route13r24023 : Chain :=
  ⟨⟨113358958354, 835884417024⟩, 19,
    [⟨⟨26538539860, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨83874891412, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r24023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113358958354 835884417024 :=
  path (face J) hinv route13r24023 (by decide +kernel)

/-- Row (2,12), `t = 24106 + 177147z`: buyer `113750601490 + 835884417024z`. -/
def route13r24106 : Chain :=
  ⟨⟨113750601490, 835884417024⟩, 19,
    [⟨⟨59918012308, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨19972670770, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨84164670235, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r24106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113750601490 835884417024 :=
  path (face J) hinv route13r24106 (by decide +kernel)

/-- Row (2,12), `t = 24313 + 177147z`: buyer `114727350034 + 835884417024z`. -/
def route13r24313 : Chain :=
  ⟨⟨114727350034, 835884417024⟩, 19,
    [⟨⟨2652730363, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨47749146571, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨26858894932, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r24313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114727350034 835884417024 :=
  path (face J) hinv route13r24313 (by decide +kernel)

/-- Row (2,12), `t = 24374 + 177147z`: buyer `115015184146 + 835884417024z`. -/
def route13r24374 : Chain :=
  ⟨⟨115015184146, 835884417024⟩, 19,
    [⟨⟨97044061618, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨53852559922, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨21275085403, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115015184146 835884417024 :=
  path (face J) hinv route13r24374 (by decide +kernel)

/-- Row (2,12), `t = 24419 + 177147z`: buyer `115227520786 + 835884417024z`. -/
def route13r24419 : Chain :=
  ⟨⟨115227520786, 835884417024⟩, 19,
    [⟨⟨30347989012, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨42628725307, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r24419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115227520786 835884417024 :=
  path (face J) hinv route13r24419 (by decide +kernel)

/-- Row (2,12), `t = 24425 + 177147z`: buyer `115255832338 + 835884417024z`. -/
def route13r24425 : Chain :=
  ⟨⟨115255832338, 835884417024⟩, 19,
    [⟨⟨80947854811, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨95938198363, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨8537469067, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨85278398482, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r24425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115255832338 835884417024 :=
  path (face J) hinv route13r24425 (by decide +kernel)

/-- Row (2,12), `t = 24442 + 177147z`: buyer `115336048402 + 835884417024z`. -/
def route13r24442 : Chain :=
  ⟨⟨115336048402, 835884417024⟩, 19,
    [⟨⟨10667218843, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨36001863595, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨20251048267, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨54002795410, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r24442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115336048402 835884417024 :=
  path (face J) hinv route13r24442 (by decide +kernel)

/-- Row (2,12), `t = 24647 + 177147z`: buyer `116303359762 + 835884417024z`. -/
def route13r24647 : Chain :=
  ⟨⟨116303359762, 835884417024⟩, 19,
    [⟨⟨81683566795, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨21513367387, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116303359762 835884417024 :=
  path (face J) hinv route13r24647 (by decide +kernel)

/-- Row (2,12), `t = 24692 + 177147z`: buyer `116515696402 + 835884417024z`. -/
def route13r24692 : Chain :=
  ⟨⟨116515696402, 835884417024⟩, 19,
    [⟨⟨69046338610, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨24246725140, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨17261584660, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨43105289275, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r24692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116515696402 835884417024 :=
  path (face J) hinv route13r24692 (by decide +kernel)

/-- Row (2,12), `t = 24853 + 177147z`: buyer `117275389714 + 835884417024z`. -/
def route13r24853 : Chain :=
  ⟨⟨117275389714, 835884417024⟩, 19,
    [⟨⟨10846584955, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2171766475, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨5791377268, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨73214449300, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨97619264596, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r24853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117275389714 835884417024 :=
  path (face J) hinv route13r24853 (by decide +kernel)

/-- Row (2,12), `t = 24944 + 177147z`: buyer `117704781586 + 835884417024z`. -/
def route13r24944 : Chain :=
  ⟨⟨117704781586, 835884417024⟩, 19,
    [⟨⟨87090388939, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨3444492916, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨13777971634, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨97976687572, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r24944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117704781586 835884417024 :=
  path (face J) hinv route13r24944 (by decide +kernel)

/-- Row (2,12), `t = 24998 + 177147z`: buyer `117959585554 + 835884417024z`. -/
def route13r24998 : Chain :=
  ⟨⟨117959585554, 835884417024⟩, 19,
    [⟨⟨34950988306, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨43639459867, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨49094392411, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨10909864891, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨110462382811, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r24998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117959585554 835884417024 :=
  path (face J) hinv route13r24998 (by decide +kernel)

/-- Row (2,12), `t = 25022 + 177147z`: buyer `118072831762 + 835884417024z`. -/
def route13r25022 : Chain :=
  ⟨⟨118072831762, 835884417024⟩, 19,
    [⟨⟨21840677803, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10920338866, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6910526962, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨87362711218, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118072831762 835884417024 :=
  path (face J) hinv route13r25022 (by decide +kernel)

/-- Row (2,12), `t = 25072 + 177147z`: buyer `118308761362 + 835884417024z`. -/
def route13r25072 : Chain :=
  ⟨⟨118308761362, 835884417024⟩, 19,
    [⟨⟨62319018331, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨32826478708, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨43768638388, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r25072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118308761362 835884417024 :=
  path (face J) hinv route13r25072 (by decide +kernel)

/-- Row (2,12), `t = 25166 + 177147z`: buyer `118752309010 + 835884417024z`. -/
def route13r25166 : Chain :=
  ⟨⟨118752309010, 835884417024⟩, 19,
    [⟨⟨62552656594, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨21966364891, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨87865460020, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118752309010 835884417024 :=
  path (face J) hinv route13r25166 (by decide +kernel)

/-- Row (2,12), `t = 25189 + 177147z`: buyer `118860836626 + 835884417024z`. -/
def route13r25189 : Chain :=
  ⟨⟨118860836626, 835884417024⟩, 19,
    [⟨⟨87945760171, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨27826588180, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨49469490100, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r25189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118860836626 835884417024 :=
  path (face J) hinv route13r25189 (by decide +kernel)

/-- Row (2,12), `t = 25249 + 177147z`: buyer `119143952146 + 835884417024z`. -/
def route13r25249 : Chain :=
  ⟨⟨119143952146, 835884417024⟩, 19,
    [⟨⟨74380982770, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨88155238843, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119143952146 835884417024 :=
  path (face J) hinv route13r25249 (by decide +kernel)

/-- Row (2,12), `t = 25256 + 177147z`: buyer `119176982290 + 835884417024z`. -/
def route13r25256 : Chain :=
  ⟨⟨119176982290, 835884417024⟩, 19,
    [⟨⟨5511229876, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44089839028, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨24800534443, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r25256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119176982290 835884417024 :=
  path (face J) hinv route13r25256 (by decide +kernel)

/-- Row (2,12), `t = 25363 + 177147z`: buyer `119681871634 + 835884417024z`. -/
def route13r25363 : Chain :=
  ⟨⟨119681871634, 835884417024⟩, 19,
    [⟨⟨44276624155, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r25363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119681871634 835884417024 :=
  path (face J) hinv route13r25363 (by decide +kernel)

/-- Row (2,12), `t = 25376 + 177147z`: buyer `119743213330 + 835884417024z`. -/
def route13r25376 : Chain :=
  ⟨⟨119743213330, 835884417024⟩, 19,
    [⟨⟨84099485899, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨9344387323, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨11074829419, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r25376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119743213330 835884417024 :=
  path (face J) hinv route13r25376 (by decide +kernel)

/-- Row (2,12), `t = 25400 + 177147z`: buyer `119856459538 + 835884417024z`. -/
def route13r25400 : Chain :=
  ⟨⟨119856459538, 835884417024⟩, 19,
    [⟨⟨66511820107, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨16627954996, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5542651675, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r25400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119856459538 835884417024 :=
  path (face J) hinv route13r25400 (by decide +kernel)

/-- Row (2,12), `t = 25448 + 177147z`: buyer `120082951954 + 835884417024z`. -/
def route13r25448 : Chain :=
  ⟨⟨120082951954, 835884417024⟩, 19,
    [⟨⟨101319990706, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨49978130482, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨88850009755, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r25448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120082951954 835884417024 :=
  path (face J) hinv route13r25448 (by decide +kernel)

/-- Row (2,12), `t = 25513 + 177147z`: buyer `120389660434 + 835884417024z`. -/
def route13r25513 : Chain :=
  ⟨⟨120389660434, 835884417024⟩, 19,
    [⟨⟨100211563099, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨391451410, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨11134617940, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨89076944980, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120389660434 835884417024 :=
  path (face J) hinv route13r25513 (by decide +kernel)

/-- Row (2,12), `t = 25610 + 177147z`: buyer `120847363858 + 835884417024z`. -/
def route13r25610 : Chain :=
  ⟨⟨120847363858, 835884417024⟩, 19,
    [⟨⟨8382712699, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1491942763, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨89415602155, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r25610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120847363858 835884417024 :=
  path (face J) hinv route13r25610 (by decide +kernel)

/-- Row (2,12), `t = 25675 + 177147z`: buyer `121154072338 + 835884417024z`. -/
def route13r25675 : Chain :=
  ⟨⟨121154072338, 835884417024⟩, 19,
    [⟨⟨11205317170, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨113453836372, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r25675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121154072338 835884417024 :=
  path (face J) hinv route13r25675 (by decide +kernel)

/-- Row (2,12), `t = 25687 + 177147z`: buyer `121210695442 + 835884417024z`. -/
def route13r25687 : Chain :=
  ⟨⟨121210695442, 835884417024⟩, 19,
    [⟨⟨44842216555, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨113506860466, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨26935710130, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨100894987252, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r25687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121210695442 835884417024 :=
  path (face J) hinv route13r25687 (by decide +kernel)

/-- Row (2,12), `t = 25790 + 177147z`: buyer `121696710418 + 835884417024z`. -/
def route13r25790 : Chain :=
  ⟨⟨121696710418, 835884417024⟩, 19,
    [⟨⟨24038856379, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨2374208020, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4748416075, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨90044038162, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121696710418 835884417024 :=
  path (face J) hinv route13r25790 (by decide +kernel)

/-- Row (2,12), `t = 25860 + 177147z`: buyer `122027011858 + 835884417024z`. -/
def route13r25860 : Chain :=
  ⟨⟨122027011858, 835884417024⟩, 19,
    [⟨⟨108468454987, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨33858161227, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨90288429940, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r25860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122027011858 835884417024 :=
  path (face J) hinv route13r25860 (by decide +kernel)

/-- Row (2,12), `t = 26025 + 177147z`: buyer `122805579538 + 835884417024z`. -/
def route13r26025 : Chain :=
  ⟨⟨122805579538, 835884417024⟩, 19,
    [⟨⟨2839515508, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11358061012, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25555639339, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨86250283570, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r26025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122805579538 835884417024 :=
  path (face J) hinv route13r26025 (by decide +kernel)

/-- Row (2,12), `t = 26040 + 177147z`: buyer `122876358418 + 835884417024z`. -/
def route13r26040 : Chain :=
  ⟨⟨122876358418, 835884417024⟩, 19,
    [⟨⟨109223429707, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨168554674, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨16181248852, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨90916865938, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r26040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122876358418 835884417024 :=
  path (face J) hinv route13r26040 (by decide +kernel)

/-- Row (2,12), `t = 26075 + 177147z`: buyer `123041509138 + 835884417024z`. -/
def route13r26075 : Chain :=
  ⟨⟨123041509138, 835884417024⟩, 19,
    [⟨⟨43207992235, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨115221312370, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨5689941364, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r26075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123041509138 835884417024 :=
  path (face J) hinv route13r26075 (by decide +kernel)

/-- Row (2,12), `t = 26141 + 177147z`: buyer `123352936210 + 835884417024z`. -/
def route13r26141 : Chain :=
  ⟨⟨123352936210, 835884417024⟩, 19,
    [⟨⟨12183006043, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨45634744171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨16244008084, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨45634744180, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r26141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123352936210 835884417024 :=
  path (face J) hinv route13r26141 (by decide +kernel)

/-- Row (2,12), `t = 26156 + 177147z`: buyer `123423715090 + 835884417024z`. -/
def route13r26156 : Chain :=
  ⟨⟨123423715090, 835884417024⟩, 19,
    [⟨⟨91321858027, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r26156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123423715090 835884417024 :=
  path (face J) hinv route13r26156 (by decide +kernel)

/-- Row (2,12), `t = 26164 + 177147z`: buyer `123461463826 + 835884417024z`. -/
def route13r26164 : Chain :=
  ⟨⟨123461463826, 835884417024⟩, 19,
    [⟨⟨45674894251, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12846063979, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨115614576091, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r26164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123461463826 835884417024 :=
  path (face J) hinv route13r26164 (by decide +kernel)

/-- Row (2,12), `t = 26196 + 177147z`: buyer `123612458770 + 835884417024z`. -/
def route13r26196 : Chain :=
  ⟨⟨123612458770, 835884417024⟩, 19,
    [⟨⟨25723549819, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨68596132852, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨22865377618, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123612458770 835884417024 :=
  path (face J) hinv route13r26196 (by decide +kernel)

/-- Row (2,12), `t = 26239 + 177147z`: buyer `123815358226 + 835884417024z`. -/
def route13r26239 : Chain :=
  ⟨⟨123815358226, 835884417024⟩, 19,
    [⟨⟨22902909211, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3057169339, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨91611636850, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r26239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123815358226 835884417024 :=
  path (face J) hinv route13r26239 (by decide +kernel)

/-- Row (2,12), `t = 26348 + 177147z`: buyer `124329684754 + 835884417024z`. -/
def route13r26348 : Chain :=
  ⟨⟨124329684754, 835884417024⟩, 19,
    [⟨⟨104903171506, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨58213807579, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨116427615220, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨3453602356, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨5749511860, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r26348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124329684754 835884417024 :=
  path (face J) hinv route13r26348 (by decide +kernel)

/-- Row (2,12), `t = 26506 + 177147z`: buyer `125075222290 + 835884417024z`. -/
def route13r26506 : Chain :=
  ⟨⟨125075222290, 835884417024⟩, 19,
    [⟨⟨29281442068, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨69407862706, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨46271908459, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r26506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125075222290 835884417024 :=
  path (face J) hinv route13r26506 (by decide +kernel)

/-- Row (2,12), `t = 26582 + 177147z`: buyer `125433835282 + 835884417024z`. -/
def route13r26582 : Chain :=
  ⟨⟨125433835282, 835884417024⟩, 19,
    [⟨⟨4129508980, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨92809156564, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r26582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125433835282 835884417024 :=
  path (face J) hinv route13r26582 (by decide +kernel)

/-- Row (2,12), `t = 26660 + 177147z`: buyer `125801885458 + 835884417024z`. -/
def route13r26660 : Chain :=
  ⟨⟨125801885458, 835884417024⟩, 19,
    [⟨⟨52358331835, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨23270369707, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125801885458 835884417024 :=
  path (face J) hinv route13r26660 (by decide +kernel)

/-- Row (2,12), `t = 26749 + 177147z`: buyer `126221840146 + 835884417024z`. -/
def route13r26749 : Chain :=
  ⟨⟨126221840146, 835884417024⟩, 19,
    [⟨⟨106499677618, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨13133278900, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨23348051380, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126221840146 835884417024 :=
  path (face J) hinv route13r26749 (by decide +kernel)

/-- Row (2,12), `t = 26804 + 177147z`: buyer `126481362706 + 835884417024z`. -/
def route13r26804 : Chain :=
  ⟨⟨126481362706, 835884417024⟩, 19,
    [⟨⟨26320564018, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨93584227627, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r26804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126481362706 835884417024 :=
  path (face J) hinv route13r26804 (by decide +kernel)

/-- Row (2,12), `t = 26858 + 177147z`: buyer `126736166674 + 835884417024z`. -/
def route13r26858 : Chain :=
  ⟨⟨126736166674, 835884417024⟩, 19,
    [⟨⟨106933640626, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨46886379211, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r26858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126736166674 835884417024 :=
  path (face J) hinv route13r26858 (by decide +kernel)

/-- Row (2,12), `t = 26878 + 177147z`: buyer `126830538514 + 835884417024z`. -/
def route13r26878 : Chain :=
  ⟨⟨126830538514, 835884417024⟩, 19,
    [⟨⟨93842584651, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨118769521204, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r26878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126830538514 835884417024 :=
  path (face J) hinv route13r26878 (by decide +kernel)

/-- Row (2,12), `t = 27052 + 177147z`: buyer `127651573522 + 835884417024z`. -/
def route13r27052 : Chain :=
  ⟨⟨127651573522, 835884417024⟩, 19,
    [⟨⟨22413445003, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨47225036395, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r27052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127651573522 835884417024 :=
  path (face J) hinv route13r27052 (by decide +kernel)

/-- Row (2,12), `t = 27077 + 177147z`: buyer `127769538322 + 835884417024z`. -/
def route13r27077 : Chain :=
  ⟨⟨127769538322, 835884417024⟩, 19,
    [⟨⟨29912210155, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨94537355563, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r27077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127769538322 835884417024 :=
  path (face J) hinv route13r27077 (by decide +kernel)

/-- Row (2,12), `t = 27085 + 177147z`: buyer `127807287058 + 835884417024z`. -/
def route13r27085 : Chain :=
  ⟨⟨127807287058, 835884417024⟩, 19,
    [⟨⟨107837398450, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨11220392827, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨43829659, 286654464⟩, true, 17, 17⟩,
     ⟨⟨47282643028, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r27085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127807287058 835884417024 :=
  path (face J) hinv route13r27085 (by decide +kernel)

/-- Row (2,12), `t = 27295 + 177147z`: buyer `128798191378 + 835884417024z`. -/
def route13r27295 : Chain :=
  ⟨⟨128798191378, 835884417024⟩, 19,
    [⟨⟨60306057586, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨23824615339, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨53605384498, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨23824615348, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r27295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128798191378 835884417024 :=
  path (face J) hinv route13r27295 (by decide +kernel)

/-- Row (2,12), `t = 27308 + 177147z`: buyer `128859533074 + 835884417024z`. -/
def route13r27308 : Chain :=
  ⟨⟨128859533074, 835884417024⟩, 19,
    [⟨⟨67876626475, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨23835962107, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r27308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128859533074 835884417024 :=
  path (face J) hinv route13r27308 (by decide +kernel)

/-- Row (2,12), `t = 27660 + 177147z`: buyer `130520477458 + 835884417024z`. -/
def route13r27660 : Chain :=
  ⟨⟨130520477458, 835884417024⟩, 19,
    [⟨⟨116018202187, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨96572789947, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r27660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130520477458 835884417024 :=
  path (face J) hinv route13r27660 (by decide +kernel)

/-- Row (2,12), `t = 27771 + 177147z`: buyer `131044241170 + 835884417024z`. -/
def route13r27771 : Chain :=
  ⟨⟨131044241170, 835884417024⟩, 19,
    [⟨⟨23009139739, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨96960325483, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r27771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131044241170 835884417024 :=
  path (face J) hinv route13r27771 (by decide +kernel)

/-- Row (2,12), `t = 27854 + 177147z`: buyer `131435884306 + 835884417024z`. -/
def route13r27854 : Chain :=
  ⟨⟨131435884306, 835884417024⟩, 19,
    [⟨⟨24312526075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨97250104306, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r27854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131435884306 835884417024 :=
  path (face J) hinv route13r27854 (by decide +kernel)

/-- Row (2,12), `t = 27877 + 177147z`: buyer `131544411922 + 835884417024z`. -/
def route13r27877 : Chain :=
  ⟨⟨131544411922, 835884417024⟩, 19,
    [⟨⟨24332601115, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r27877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131544411922 835884417024 :=
  path (face J) hinv route13r27877 (by decide +kernel)

/-- Row (2,12), `t = 27970 + 177147z`: buyer `131983240978 + 835884417024z`. -/
def route13r27970 : Chain :=
  ⟨⟨131983240978, 835884417024⟩, 19,
    [⟨⟨111360859570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨34761018196, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨18310330603, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨97655096395, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r27970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131983240978 835884417024 :=
  path (face J) hinv route13r27970 (by decide +kernel)

/-- Row (2,12), `t = 28081 + 177147z`: buyer `132507004690 + 835884417024z`. -/
def route13r28081 : Chain :=
  ⟨⟨132507004690, 835884417024⟩, 19,
    [⟨⟨24510657979, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6127664491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨124085206036, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r28081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132507004690 835884417024 :=
  path (face J) hinv route13r28081 (by decide +kernel)

/-- Row (2,12), `t = 28154 + 177147z`: buyer `132851461906 + 835884417024z`. -/
def route13r28154 : Chain :=
  ⟨⟨132851461906, 835884417024⟩, 19,
    [⟨⟨112093420978, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨31101942610, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨129737755, 816293376⟩, false, 9, 9⟩,
     ⟨⟨24574374235, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨49148748820, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r28154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132851461906 835884417024 :=
  path (face J) hinv route13r28154 (by decide +kernel)

/-- Row (2,12), `t = 28451 + 177147z`: buyer `134252883730 + 835884417024z`. -/
def route13r28451 : Chain :=
  ⟨⟨134252883730, 835884417024⟩, 19,
    [⟨⟨55875609586, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨99334417042, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r28451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134252883730 835884417024 :=
  path (face J) hinv route13r28451 (by decide +kernel)

/-- Row (2,12), `t = 28627 + 177147z`: buyer `135083355922 + 835884417024z`. -/
def route13r28627 : Chain :=
  ⟨⟨135083355922, 835884417024⟩, 19,
    [⟨⟨113976581554, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨24987221947, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26057746, 161243136⟩, false, 13, 13⟩,
     ⟨⟨37480832884, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨126497811124, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r28627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135083355922 835884417024 :=
  path (face J) hinv route13r28627 (by decide +kernel)

/-- Row (2,12), `t = 28639 + 177147z`: buyer `135139979026 + 835884417024z`. -/
def route13r28639 : Chain :=
  ⟨⟨135139979026, 835884417024⟩, 19,
    [⟨⟨114024357298, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨49995391762, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨30031106482, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨84367223218, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨42183611803, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r28639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135139979026 835884417024 :=
  path (face J) hinv route13r28639 (by decide +kernel)

/-- Row (2,12), `t = 29098 + 177147z`: buyer `137305812754 + 835884417024z`. -/
def route13r29098 : Chain :=
  ⟨⟨137305812754, 835884417024⟩, 19,
    [⟨⟨27122135851, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨8036188363, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨57925889812, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨50796647668, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r29098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137305812754 835884417024 :=
  path (face J) hinv route13r29098 (by decide +kernel)

/-- Row (2,12), `t = 29164 + 177147z`: buyer `137617239826 + 835884417024z`. -/
def route13r29164 : Chain :=
  ⟨⟨137617239826, 835884417024⟩, 19,
    [⟨⟨5369610331, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨101823721867, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r29164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137617239826 835884417024 :=
  path (face J) hinv route13r29164 (by decide +kernel)

/-- Row (2,12), `t = 29315 + 177147z`: buyer `138329747218 + 835884417024z`. -/
def route13r29315 : Chain :=
  ⟨⟨138329747218, 835884417024⟩, 19,
    [⟨⟨116715724210, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨97153402699, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨21589645051, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨51175454923, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r29315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138329747218 835884417024 :=
  path (face J) hinv route13r29315 (by decide +kernel)

/-- Row (2,12), `t = 29588 + 177147z`: buyer `139617922834 + 835884417024z`. -/
def route13r29588 : Chain :=
  ⟨⟨139617922834, 835884417024⟩, 19,
    [⟨⟨38739014164, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨25826009419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨51652018891, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r29588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139617922834 835884417024 :=
  path (face J) hinv route13r29588 (by decide +kernel)

/-- Row (2,12), `t = 29696 + 177147z`: buyer `140127530770 + 835884417024z`. -/
def route13r29696 : Chain :=
  ⟨⟨140127530770, 835884417024⟩, 19,
    [⟨⟨25920274843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32805347851, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨131221391410, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r29696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140127530770 835884417024 :=
  path (face J) hinv route13r29696 (by decide +kernel)

/-- Row (2,12), `t = 29747 + 177147z`: buyer `140368178962 + 835884417024z`. -/
def route13r29747 : Chain :=
  ⟨⟨140368178962, 835884417024⟩, 19,
    [⟨⟨118435650994, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨103859156251, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r29747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140368178962 835884417024 :=
  path (face J) hinv route13r29747 (by decide +kernel)

/-- Row (2,12), `t = 29765 + 177147z`: buyer `140453113618 + 835884417024z`. -/
def route13r29765 : Chain :=
  ⟨⟨140453113618, 835884417024⟩, 19,
    [⟨⟨36991766548, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77941499860, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨36991766539, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨25980499963, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r29765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140453113618 835884417024 :=
  path (face J) hinv route13r29765 (by decide +kernel)

/-- Row (2,12), `t = 30011 + 177147z`: buyer `141613887250 + 835884417024z`. -/
def route13r30011 : Chain :=
  ⟨⟨141613887250, 835884417024⟩, 19,
    [⟨⟨83919340594, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨138294811, 816293376⟩, false, 9, 9⟩,
     ⟨⟨19646411572, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨104780862388, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r30011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141613887250 835884417024 :=
  path (face J) hinv route13r30011 (by decide +kernel)

/-- Row (2,12), `t = 30020 + 177147z`: buyer `141656354578 + 835884417024z`. -/
def route13r30020 : Chain :=
  ⟨⟨141656354578, 835884417024⟩, 19,
    [⟨⟨49744892683, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨104812284187, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r30020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141656354578 835884417024 :=
  path (face J) hinv route13r30020 (by decide +kernel)

/-- Row (2,12), `t = 30163 + 177147z`: buyer `142331113234 + 835884417024z`. -/
def route13r30163 : Chain :=
  ⟨⟨142331113234, 835884417024⟩, 19,
    [⟨⟨120091876786, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨30022969195, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨133284919924, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨22214153323, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨26327885419, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142331113234 835884417024 :=
  path (face J) hinv route13r30163 (by decide +kernel)

/-- Row (2,12), `t = 30284 + 177147z`: buyer `142902062866 + 835884417024z`. -/
def route13r30284 : Chain :=
  ⟨⟨142902062866, 835884417024⟩, 19,
    [⟨⟨59475369556, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨13216748788, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨59475369547, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨105733990324, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r30284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142902062866 835884417024 :=
  path (face J) hinv route13r30284 (by decide +kernel)

/-- Row (2,12), `t = 30450 + 177147z`: buyer `143685349138 + 835884417024z`. -/
def route13r30450 : Chain :=
  ⟨⟨143685349138, 835884417024⟩, 19,
    [⟨⟨127720310347, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨26578386955, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨134553084148, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r30450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143685349138 835884417024 :=
  path (face J) hinv route13r30450 (by decide +kernel)

/-- Row (2,12), `t = 30495 + 177147z`: buyer `143897685778 + 835884417024z`. -/
def route13r30495 : Chain :=
  ⟨⟨143897685778, 835884417024⟩, 19,
    [⟨⟨127909054027, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨53235328267, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨29944873108, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨119779489108, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨26617664242, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143897685778 835884417024 :=
  path (face J) hinv route13r30495 (by decide +kernel)

/-- Row (2,12), `t = 30538 + 177147z`: buyer `144100585234 + 835884417024z`. -/
def route13r30538 : Chain :=
  ⟨⟨144100585234, 835884417024⟩, 19,
    [⟨⟨26655195835, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32022352306, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨16867741042, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨134941928923, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r30538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144100585234 835884417024 :=
  path (face J) hinv route13r30538 (by decide +kernel)

/-- Row (2,12), `t = 30560 + 177147z`: buyer `144204394258 + 835884417024z`. -/
def route13r30560 : Chain :=
  ⟨⟨144204394258, 835884417024⟩, 19,
    [⟨⟨53348796091, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨445075291, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨25319838772, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r30560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144204394258 835884417024 :=
  path (face J) hinv route13r30560 (by decide +kernel)

/-- Row (2,12), `t = 30649 + 177147z`: buyer `144624348946 + 835884417024z`. -/
def route13r30649 : Chain :=
  ⟨⟨144624348946, 835884417024⟩, 19,
    [⟨⟨7524022420, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13376039860, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r30649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144624348946 835884417024 :=
  path (face J) hinv route13r30649 (by decide +kernel)

/-- Row (2,12), `t = 30676 + 177147z`: buyer `144751750930 + 835884417024z`. -/
def route13r30676 : Chain :=
  ⟨⟨144751750930, 835884417024⟩, 19,
    [⟨⟨26775646066, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨120490407316, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r30676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144751750930 835884417024 :=
  path (face J) hinv route13r30676 (by decide +kernel)

/-- Row (2,12), `t = 30713 + 177147z`: buyer `144926338834 + 835884417024z`. -/
def route13r30713 : Chain :=
  ⟨⟨144926338834, 835884417024⟩, 19,
    [⟨⟨53615881387, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨53615881396, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r30713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144926338834 835884417024 :=
  path (face J) hinv route13r30713 (by decide +kernel)

/-- Row (2,12), `t = 30788 + 177147z`: buyer `145280233234 + 835884417024z`. -/
def route13r30788 : Chain :=
  ⟨⟨145280233234, 835884417024⟩, 19,
    [⟨⟨26873402779, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨60465156274, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨90697734388, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r30788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145280233234 835884417024 :=
  path (face J) hinv route13r30788 (by decide +kernel)

/-- Row (2,12), `t = 30927 + 177147z`: buyer `145936117522 + 835884417024z`. -/
def route13r30927 : Chain :=
  ⟨⟨145936117522, 835884417024⟩, 19,
    [⟨⟨129720993355, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨136660798603, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨31670164, 181398528⟩, true, 10, 10⟩,
     ⟨⟨107978903371, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r30927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145936117522 835884417024 :=
  path (face J) hinv route13r30927 (by decide +kernel)

/-- Row (2,12), `t = 30971 + 177147z`: buyer `146143735570 + 835884417024z`. -/
def route13r30971 : Chain :=
  ⟨⟨146143735570, 835884417024⟩, 19,
    [⟨⟨91236814642, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨25660354123, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨54066260530, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r30971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146143735570 835884417024 :=
  path (face J) hinv route13r30971 (by decide +kernel)

/-- Row (2,12), `t = 30986 + 177147z`: buyer `146214514450 + 835884417024z`. -/
def route13r30986 : Chain :=
  ⟨⟨146214514450, 835884417024⟩, 19,
    [⟨⟨102691126747, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨3803375026, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨102691127764, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨54092445364, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r30986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146214514450 835884417024 :=
  path (face J) hinv route13r30986 (by decide +kernel)

/-- Row (2,12), `t = 31015 + 177147z`: buyer `146351353618 + 835884417024z`. -/
def route13r31015 : Chain :=
  ⟨⟨146351353618, 835884417024⟩, 19,
    [⟨⟨27071534683, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨42347035, 241864704⟩, false, 12, 12⟩,
     ⟨⟨38545212475, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r31015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146351353618 835884417024 :=
  path (face J) hinv route13r31015 (by decide +kernel)

/-- Row (2,12), `t = 31279 + 177147z`: buyer `147597061906 + 835884417024z`. -/
def route13r31279 : Chain :=
  ⟨⟨147597061906, 835884417024⟩, 19,
    [⟨⟨124535020978, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨109207844875, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨27301961179, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨11518014898, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨109207844884, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r31279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147597061906 835884417024 :=
  path (face J) hinv route13r31279 (by decide +kernel)

/-- Row (2,12), `t = 31353 + 177147z`: buyer `147946237714 + 835884417024z`. -/
def route13r31353 : Chain :=
  ⟨⟨147946237714, 835884417024⟩, 19,
    [⟨⟨23090526964, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨109466201908, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r31353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147946237714 835884417024 :=
  path (face J) hinv route13r31353 (by decide +kernel)

/-- Row (2,12), `t = 31774 + 177147z`: buyer `149932764946 + 835884417024z`. -/
def route13r31774 : Chain :=
  ⟨⟨149932764946, 835884417024⟩, 19,
    [⟨⟨9872116210, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨23400571762, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨110936043892, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r31774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149932764946 835884417024 :=
  path (face J) hinv route13r31774 (by decide +kernel)

/-- Row (2,12), `t = 31857 + 177147z`: buyer `150324408082 + 835884417024z`. -/
def route13r31857 : Chain :=
  ⟨⟨150324408082, 835884417024⟩, 19,
    [⟨⟨27806455675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨105577636402, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r31857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150324408082 835884417024 :=
  path (face J) hinv route13r31857 (by decide +kernel)

/-- Row (2,12), `t = 31880 + 177147z`: buyer `150432935698 + 835884417024z`. -/
def route13r31880 : Chain :=
  ⟨⟨150432935698, 835884417024⟩, 19,
    [⟨⟨27826530715, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r31880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150432935698 835884417024 :=
  path (face J) hinv route13r31880 (by decide +kernel)

/-- Row (2,12), `t = 31925 + 177147z`: buyer `150645272338 + 835884417024z`. -/
def route13r31925 : Chain :=
  ⟨⟨150645272338, 835884417024⟩, 19,
    [⟨⟨79352242219, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨55731615931, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r31925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150645272338 835884417024 :=
  path (face J) hinv route13r31925 (by decide +kernel)

/-- Row (2,12), `t = 31987 + 177147z`: buyer `150937825042 + 835884417024z`. -/
def route13r31987 : Chain :=
  ⟨⟨150937825042, 835884417024⟩, 19,
    [⟨⟨127353789874, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨111679693147, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨33541738930, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨47114870482, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨39753172027, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r31987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150937825042 835884417024 :=
  path (face J) hinv route13r31987 (by decide +kernel)

/-- Row (2,12), `t = 32024 + 177147z`: buyer `151112412946 + 835884417024z`. -/
def route13r32024 : Chain :=
  ⟨⟨151112412946, 835884417024⟩, 19,
    [⟨⟨70754051602, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6988054420, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨111808871668, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r32024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151112412946 835884417024 :=
  path (face J) hinv route13r32024 (by decide +kernel)

/-- Row (2,12), `t = 32147 + 177147z`: buyer `151692799762 + 835884417024z`. -/
def route13r32147 : Chain :=
  ⟨⟨151692799762, 835884417024⟩, 19,
    [⟨⟨56119151467, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨19976006548, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨29964009835, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨126268090804, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r32147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151692799762 835884417024 :=
  path (face J) hinv route13r32147 (by decide +kernel)

/-- Row (2,12), `t = 32153 + 177147z`: buyer `151721111314 + 835884417024z`. -/
def route13r32153 : Chain :=
  ⟨⟨151721111314, 835884417024⟩, 19,
    [⟨⟨26639646427, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨28064812699, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r32153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151721111314 835884417024 :=
  path (face J) hinv route13r32153 (by decide +kernel)

/-- Row (2,12), `t = 32269 + 177147z`: buyer `152268467986 + 835884417024z`. -/
def route13r32269 : Chain :=
  ⟨⟨152268467986, 835884417024⟩, 19,
    [⟨⟨10025907355, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨84498182155, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨112664242891, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r32269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152268467986 835884417024 :=
  path (face J) hinv route13r32269 (by decide +kernel)

/-- Row (2,12), `t = 32420 + 177147z`: buyer `152980975378 + 835884417024z`. -/
def route13r32420 : Chain :=
  ⟨⟨152980975378, 835884417024⟩, 19,
    [⟨⟨127340359723, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨63670179979, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨113191431058, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨56595715435, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r32420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152980975378 835884417024 :=
  path (face J) hinv route13r32420 (by decide +kernel)

/-- Row (2,12), `t = 32473 + 177147z`: buyer `153231060754 + 835884417024z`. -/
def route13r32473 : Chain :=
  ⟨⟨153231060754, 835884417024⟩, 19,
    [⟨⟨113376470347, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨40357151803, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r32473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153231060754 835884417024 :=
  path (face J) hinv route13r32473 (by decide +kernel)

/-- Row (2,12), `t = 32586 + 177147z`: buyer `153764261650 + 835884417024z`. -/
def route13r32586 : Chain :=
  ⟨⟨153764261650, 835884417024⟩, 19,
    [⟨⟨14221373563, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2249865739, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨26998388875, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨107993555506, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r32586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153764261650 835884417024 :=
  path (face J) hinv route13r32586 (by decide +kernel)

/-- Row (2,12), `t = 32663 + 177147z`: buyer `154127593234 + 835884417024z`. -/
def route13r32663 : Chain :=
  ⟨⟨154127593234, 835884417024⟩, 19,
    [⟨⟨108248734891, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨751727323, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨28509954868, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r32663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154127593234 835884417024 :=
  path (face J) hinv route13r32663 (by decide +kernel)

/-- Row (2,12), `t = 32741 + 177147z`: buyer `154495643410 + 835884417024z`. -/
def route13r32741 : Chain :=
  ⟨⟨154495643410, 835884417024⟩, 19,
    [⟨⟨64300579723, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨114312141739, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r32741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154495643410 835884417024 :=
  path (face J) hinv route13r32741 (by decide +kernel)

/-- Row (2,12), `t = 32818 + 177147z`: buyer `154858974994 + 835884417024z`. -/
def route13r32818 : Chain :=
  ⟨⟨154858974994, 835884417024⟩, 19,
    [⟨⟨130662260146, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨8056474642, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨57290486347, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r32818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154858974994 835884417024 :=
  path (face J) hinv route13r32818 (by decide +kernel)

/-- Row (2,12), `t = 32824 + 177147z`: buyer `154887286546 + 835884417024z`. -/
def route13r32824 : Chain :=
  ⟨⟨154887286546, 835884417024⟩, 19,
    [⟨⟨30595019563, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨57300960043, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨34419397042, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨114601920562, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r32824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154887286546 835884417024 :=
  path (face J) hinv route13r32824 (by decide +kernel)

/-- Row (2,12), `t = 33005 + 177147z`: buyer `155741351698 + 835884417024z`. -/
def route13r33005 : Chain :=
  ⟨⟨155741351698, 835884417024⟩, 19,
    [⟨⟨131406765490, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨115233847867, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨48614279986, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨1350396658, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨48614279572, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r33005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155741351698 835884417024 :=
  path (face J) hinv route13r33005 (by decide +kernel)

/-- Row (2,12), `t = 33167 + 177147z`: buyer `156505763602 + 835884417024z`. -/
def route13r33167 : Chain :=
  ⟨⟨156505763602, 835884417024⟩, 19,
    [⟨⟨41219624980, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨14474930068, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨115799440276, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r33167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156505763602 835884417024 :=
  path (face J) hinv route13r33167 (by decide +kernel)

/-- Row (2,12), `t = 33190 + 177147z`: buyer `156614291218 + 835884417024z`. -/
def route13r33190 : Chain :=
  ⟨⟨156614291218, 835884417024⟩, 19,
    [⟨⟨57939870196, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨73330148242, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r33190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156614291218 835884417024 :=
  path (face J) hinv route13r33190 (by decide +kernel)

/-- Row (2,12), `t = 33383 + 177147z`: buyer `157524979474 + 835884417024z`. -/
def route13r33383 : Chain :=
  ⟨⟨157524979474, 835884417024⟩, 19,
    [⟨⟨29138390866, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r33383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157524979474 835884417024 :=
  path (face J) hinv route13r33383 (by decide +kernel)

/-- Row (2,12), `t = 33397 + 177147z`: buyer `157591039762 + 835884417024z`. -/
def route13r33397 : Chain :=
  ⟨⟨157591039762, 835884417024⟩, 19,
    [⟨⟨58301220907, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨410393332, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨24595827499, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨98383310299, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨110681224084, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r33397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157591039762 835884417024 :=
  path (face J) hinv route13r33397 (by decide +kernel)

/-- Row (2,12), `t = 33445 + 177147z`: buyer `157817532178 + 835884417024z`. -/
def route13r33445 : Chain :=
  ⟨⟨157817532178, 835884417024⟩, 19,
    [⟨⟨116770024756, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5473594900, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨41565111355, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r33445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157817532178 835884417024 :=
  path (face J) hinv route13r33445 (by decide +kernel)

/-- Row (2,12), `t = 33448 + 177147z`: buyer `157831687954 + 835884417024z`. -/
def route13r33448 : Chain :=
  ⟨⟨157831687954, 835884417024⟩, 19,
    [⟨⟨58390249339, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨35073708427, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨14597562331, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨98533545778, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r33448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157831687954 835884417024 :=
  path (face J) hinv route13r33448 (by decide +kernel)

/-- Row (2,12), `t = 33500 + 177147z`: buyer `158077054738 + 835884417024z`. -/
def route13r33500 : Chain :=
  ⟨⟨158077054738, 835884417024⟩, 19,
    [⟨⟨14620255858, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10965191851, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨116962046875, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r33500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158077054738 835884417024 :=
  path (face J) hinv route13r33500 (by decide +kernel)

/-- Row (2,12), `t = 33563 + 177147z`: buyer `158374326034 + 835884417024z`. -/
def route13r33563 : Chain :=
  ⟨⟨158374326034, 835884417024⟩, 19,
    [⟨⟨74154234043, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨58590999739, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r33563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158374326034 835884417024 :=
  path (face J) hinv route13r33563 (by decide +kernel)

/-- Row (2,12), `t = 33611 + 177147z`: buyer `158600818450 + 835884417024z`. -/
def route13r33611 : Chain :=
  ⟨⟨158600818450, 835884417024⟩, 19,
    [⟨⟨111390423922, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨5221426123, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨117349582411, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r33611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158600818450 835884417024 :=
  path (face J) hinv route13r33611 (by decide +kernel)

/-- Row (2,12), `t = 33648 + 177147z`: buyer `158775406354 + 835884417024z`. -/
def route13r33648 : Chain :=
  ⟨⟨158775406354, 835884417024⟩, 19,
    [⟨⟨132163606027, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨117478760923, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨55756521298, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r33648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158775406354 835884417024 :=
  path (face J) hinv route13r33648 (by decide +kernel)

/-- Row (2,12), `t = 33670 + 177147z`: buyer `158879215378 + 835884417024z`. -/
def route13r33670 : Chain :=
  ⟨⟨158879215378, 835884417024⟩, 19,
    [⟨⟨24796877995, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨551663947, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨58777784884, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r33670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158879215378 835884417024 :=
  path (face J) hinv route13r33670 (by decide +kernel)

/-- Row (2,12), `t = 33824 + 177147z`: buyer `159605878546 + 835884417024z`. -/
def route13r33824 : Chain :=
  ⟨⟨159605878546, 835884417024⟩, 19,
    [⟨⟨118093231675, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r33824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159605878546 835884417024 :=
  path (face J) hinv route13r33824 (by decide +kernel)

/-- Row (2,12), `t = 33838 + 177147z`: buyer `159671938834 + 835884417024z`. -/
def route13r33838 : Chain :=
  ⟨⟨159671938834, 835884417024⟩, 19,
    [⟨⟨84107029492, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨59071054987, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨118142110036, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r33838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159671938834 835884417024 :=
  path (face J) hinv route13r33838 (by decide +kernel)

/-- Row (2,12), `t = 33884 + 177147z`: buyer `159888994066 + 835884417024z`. -/
def route13r33884 : Chain :=
  ⟨⟨159888994066, 835884417024⟩, 19,
    [⟨⟨88727032747, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨49908955915, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨1754611732, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨118302710347, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r33884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159888994066 835884417024 :=
  path (face J) hinv route13r33884 (by decide +kernel)

/-- Row (2,12), `t = 34120 + 177147z`: buyer `161002581778 + 835884417024z`. -/
def route13r34120 : Chain :=
  ⟨⟨161002581778, 835884417024⟩, 19,
    [⟨⟨31802979115, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨119126659771, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161002581778 835884417024 :=
  path (face J) hinv route13r34120 (by decide +kernel)

/-- Row (2,12), `t = 34282 + 177147z`: buyer `161766993682 + 835884417024z`. -/
def route13r34282 : Chain :=
  ⟨⟨161766993682, 835884417024⟩, 19,
    [⟨⟨31953974059, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨525991339, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨119692252171, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161766993682 835884417024 :=
  path (face J) hinv route13r34282 (by decide +kernel)

/-- Row (2,12), `t = 34310 + 177147z`: buyer `161899114258 + 835884417024z`. -/
def route13r34310 : Chain :=
  ⟨⟨161899114258, 835884417024⟩, 19,
    [⟨⟨136602377650, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨119790008875, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨119790008884, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161899114258 835884417024 :=
  path (face J) hinv route13r34310 (by decide +kernel)

/-- Row (2,12), `t = 34319 + 177147z`: buyer `161941581586 + 835884417024z`. -/
def route13r34319 : Chain :=
  ⟨⟨161941581586, 835884417024⟩, 19,
    [⟨⟨42651280747, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨44933036338, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨119821430683, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161941581586 835884417024 :=
  path (face J) hinv route13r34319 (by decide +kernel)

/-- Row (2,12), `t = 34481 + 177147z`: buyer `162705993490 + 835884417024z`. -/
def route13r34481 : Chain :=
  ⟨⟨162705993490, 835884417024⟩, 19,
    [⟨⟨120387023083, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r34481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162705993490 835884417024 :=
  path (face J) hinv route13r34481 (by decide +kernel)

/-- Row (2,12), `t = 34754 + 177147z`: buyer `163994169106 + 835884417024z`. -/
def route13r34754 : Chain :=
  ⟨⟨163994169106, 835884417024⟩, 19,
    [⟨⟨51190376203, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨121340151019, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163994169106 835884417024 :=
  path (face J) hinv route13r34754 (by decide +kernel)

/-- Row (2,12), `t = 34907 + 177147z`: buyer `164716113682 + 835884417024z`. -/
def route13r34907 : Chain :=
  ⟨⟨164716113682, 835884417024⟩, 19,
    [⟨⟨43382021707, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨14460673915, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨1428214699, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨803370772, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨121874321620, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r34907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164716113682 835884417024 :=
  path (face J) hinv route13r34907 (by decide +kernel)

/-- Row (2,12), `t = 34916 + 177147z`: buyer `164758581010 + 835884417024z`. -/
def route13r34916 : Chain :=
  ⟨⟨164758581010, 835884417024⟩, 19,
    [⟨⟨139015052722, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨121905743410, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨28928804347, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r34916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164758581010 835884417024 :=
  path (face J) hinv route13r34916 (by decide +kernel)

/-- Row (2,12), `t = 35078 + 177147z`: buyer `165522992914 + 835884417024z`. -/
def route13r35078 : Chain :=
  ⟨⟨165522992914, 835884417024⟩, 19,
    [⟨⟨87189066226, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨6458449339, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨122471335828, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨122471335819, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r35078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165522992914 835884417024 :=
  path (face J) hinv route13r35078 (by decide +kernel)

/-- Row (2,12), `t = 35104 + 177147z`: buyer `165645676306 + 835884417024z`. -/
def route13r35104 : Chain :=
  ⟨⟨165645676306, 835884417024⟩, 19,
    [⟨⟨139763539378, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨14542281595, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨61281054955, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r35104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165645676306 835884417024 :=
  path (face J) hinv route13r35104 (by decide +kernel)

/-- Row (2,12), `t = 35178 + 177147z`: buyer `165994852114 + 835884417024z`. -/
def route13r35178 : Chain :=
  ⟨⟨165994852114, 835884417024⟩, 19,
    [⟨⟨10929702196, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨61410233467, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r35178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165994852114 835884417024 :=
  path (face J) hinv route13r35178 (by decide +kernel)

/-- Row (2,12), `t = 35248 + 177147z`: buyer `166325153554 + 835884417024z`. -/
def route13r35248 : Chain :=
  ⟨⟨166325153554, 835884417024⟩, 19,
    [⟨⟨30766214674, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11537330482, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨38938490452, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r35248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166325153554 835884417024 :=
  path (face J) hinv route13r35248 (by decide +kernel)

/-- Row (2,12), `t = 35679 + 177147z`: buyer `168358866706 + 835884417024z`. -/
def route13r35679 : Chain :=
  ⟨⟨168358866706, 835884417024⟩, 19,
    [⟨⟨149652325963, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨46713605140, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1231706386, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨24942054331, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨31142403451, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r35679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168358866706 835884417024 :=
  path (face J) hinv route13r35679 (by decide +kernel)

/-- Row (2,12), `t = 35698 + 177147z`: buyer `168448519954 + 835884417024z`. -/
def route13r35698 : Chain :=
  ⟨⟨168448519954, 835884417024⟩, 19,
    [⟨⟨59153389723, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨124635948715, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r35698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168448519954 835884417024 :=
  path (face J) hinv route13r35698 (by decide +kernel)

/-- Row (2,12), `t = 35752 + 177147z`: buyer `168703323922 + 835884417024z`. -/
def route13r35752 : Chain :=
  ⟨⟨168703323922, 835884417024⟩, 19,
    [⟨⟨26330163643, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨37489627531, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨157980981835, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨17553442420, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨62412239755, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r35752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168703323922 835884417024 :=
  path (face J) hinv route13r35752 (by decide +kernel)

/-- Row (2,12), `t = 35999 + 177147z`: buyer `169868816146 + 835884417024z`. -/
def route13r35999 : Chain :=
  ⟨⟨169868816146, 835884417024⟩, 19,
    [⟨⟨125686833355, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨828502075, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨59652149428, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r35999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169868816146 835884417024 :=
  path (face J) hinv route13r35999 (by decide +kernel)

/-- Row (2,12), `t = 36257 + 177147z`: buyer `171086212882 + 835884417024z`. -/
def route13r36257 : Chain :=
  ⟨⟨171086212882, 835884417024⟩, 19,
    [⟨⟨50692211218, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨63293795803, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨40053105163, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨160212420658, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r36257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171086212882 835884417024 :=
  path (face J) hinv route13r36257 (by decide +kernel)

/-- Row (2,12), `t = 36374 + 177147z`: buyer `171638288146 + 835884417024z`. -/
def route13r36374 : Chain :=
  ⟨⟨171638288146, 835884417024⟩, 19,
    [⟨⟨144819805618, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨126996075019, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨30136763899, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r36374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171638288146 835884417024 :=
  path (face J) hinv route13r36374 (by decide +kernel)

/-- Row (2,12), `t = 36408 + 177147z`: buyer `171798720274 + 835884417024z`. -/
def route13r36408 : Chain :=
  ⟨⟨171798720274, 835884417024⟩, 19,
    [⟨⟨144955170226, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨143004127051, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨14316560020, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨25451662267, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨15889347451, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r36408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171798720274 835884417024 :=
  path (face J) hinv route13r36408 (by decide +kernel)

/-- Row (2,12), `t = 36596 + 177147z`: buyer `172685815570 + 835884417024z`. -/
def route13r36596 : Chain :=
  ⟨⟨172685815570, 835884417024⟩, 19,
    [⟨⟨127771146091, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2526724315, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨127771146100, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r36596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172685815570 835884417024 :=
  path (face J) hinv route13r36596 (by decide +kernel)

/-- Row (2,12), `t = 36645 + 177147z`: buyer `172917026578 + 835884417024z`. -/
def route13r36645 : Chain :=
  ⟨⟨172917026578, 835884417024⟩, 19,
    [⟨⟨53975624203, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨63971110171, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r36645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172917026578 835884417024 :=
  path (face J) hinv route13r36645 (by decide +kernel)

/-- Row (2,12), `t = 36681 + 177147z`: buyer `173086895890 + 835884417024z`. -/
def route13r36681 : Chain :=
  ⟨⟨173086895890, 835884417024⟩, 19,
    [⟨⟨16008488443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨96050930635, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨144076395988, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r36681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173086895890 835884417024 :=
  path (face J) hinv route13r36681 (by decide +kernel)

/-- Row (2,12), `t = 36771 + 177147z`: buyer `173511569170 + 835884417024z`. -/
def route13r36771 : Chain :=
  ⟨⟨173511569170, 835884417024⟩, 19,
    [⟨⟨81241813819, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨144429891220, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨91397040562, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨32095531387, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r36771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173511569170 835884417024 :=
  path (face J) hinv route13r36771 (by decide +kernel)

/-- Row (2,12), `t = 36772 + 177147z`: buyer `173516287762 + 835884417024z`. -/
def route13r36772 : Chain :=
  ⟨⟨173516287762, 835884417024⟩, 19,
    [⟨⟨128385616843, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨22849881490, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨16048202068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨144433818964, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r36772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173516287762 835884417024 :=
  path (face J) hinv route13r36772 (by decide +kernel)

/-- Row (2,12), `t = 36994 + 177147z`: buyer `174563815186 + 835884417024z`. -/
def route13r36994 : Chain :=
  ⟨⟨174563815186, 835884417024⟩, 19,
    [⟨⟨40867248907, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨40867248916, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨129160687924, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r36994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174563815186 835884417024 :=
  path (face J) hinv route13r36994 (by decide +kernel)

/-- Row (2,12), `t = 37003 + 177147z`: buyer `174606282514 + 835884417024z`. -/
def route13r37003 : Chain :=
  ⟨⟨174606282514, 835884417024⟩, 19,
    [⟨⟨61315786450, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨129192109723, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r37003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174606282514 835884417024 :=
  path (face J) hinv route13r37003 (by decide +kernel)

/-- Row (2,12), `t = 37040 + 177147z`: buyer `174780870418 + 835884417024z`. -/
def route13r37040 : Chain :=
  ⟨⟨174780870418, 835884417024⟩, 19,
    [⟨⟨54557418475, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨48495483028, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨129321288235, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r37040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174780870418 835884417024 :=
  path (face J) hinv route13r37040 (by decide +kernel)

/-- Row (2,12), `t = 37276 + 177147z`: buyer `175894458130 + 835884417024z`. -/
def route13r37276 : Chain :=
  ⟨⟨175894458130, 835884417024⟩, 19,
    [⟨⟨148410949042, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨73206696178, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨130145237659, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r37276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175894458130 835884417024 :=
  path (face J) hinv route13r37276 (by decide +kernel)

/-- Row (2,12), `t = 37277 + 177147z`: buyer `175899176722 + 835884417024z`. -/
def route13r37277 : Chain :=
  ⟨⟨175899176722, 835884417024⟩, 19,
    [⟨⟨148414930354, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨92654710363, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨73208660059, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨164719485172, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨8134295563, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨48805773364, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r37277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175899176722 835884417024 :=
  path (face J) hinv route13r37277 (by decide +kernel)

/-- Row (2,12), `t = 37595 + 177147z`: buyer `177399688978 + 835884417024z`. -/
def route13r37595 : Chain :=
  ⟨⟨177399688978, 835884417024⟩, 19,
    [⟨⟨149680987570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨49222112212, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨32814741547, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16407370738, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r37595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177399688978 835884417024 :=
  path (face J) hinv route13r37595 (by decide +kernel)

/-- Row (2,12), `t = 37751 + 177147z`: buyer `178135789330 + 835884417024z`. -/
def route13r37751 : Chain :=
  ⟨⟨178135789330, 835884417024⟩, 19,
    [⟨⟨93832843762, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨8237725588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4948216372, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨125110458379, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨32950902610, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178135789330 835884417024 :=
  path (face J) hinv route13r37751 (by decide +kernel)

/-- Row (2,12), `t = 37868 + 177147z`: buyer `178687864594 + 835884417024z`. -/
def route13r37868 : Chain :=
  ⟨⟨178687864594, 835884417024⟩, 19,
    [⟨⟨23530912210, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨132212093842, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r37868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178687864594 835884417024 :=
  path (face J) hinv route13r37868 (by decide +kernel)

/-- Row (2,12), `t = 37901 + 177147z`: buyer `178843578130 + 835884417024z`. -/
def route13r37901 : Chain :=
  ⟨⟨178843578130, 835884417024⟩, 19,
    [⟨⟨150899269042, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨132327307099, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨3101421259, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨37217055124, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r37901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178843578130 835884417024 :=
  path (face J) hinv route13r37901 (by decide +kernel)

/-- Row (2,12), `t = 37947 + 177147z`: buyer `179060633362 + 835884417024z`. -/
def route13r37947 : Chain :=
  ⟨⟨179060633362, 835884417024⟩, 19,
    [⟨⟨159165007435, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨132487907419, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r37947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179060633362 835884417024 :=
  path (face J) hinv route13r37947 (by decide +kernel)

/-- Row (2,12), `t = 37984 + 177147z`: buyer `179235221266 + 835884417024z`. -/
def route13r37984 : Chain :=
  ⟨⟨179235221266, 835884417024⟩, 19,
    [⟨⟨49731407218, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨4425561019, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨132617085931, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r37984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179235221266 835884417024 :=
  path (face J) hinv route13r37984 (by decide +kernel)

/-- Row (2,12), `t = 38024 + 177147z`: buyer `179423964946 + 835884417024z`. -/
def route13r38024 : Chain :=
  ⟨⟨179423964946, 835884417024⟩, 19,
    [⟨⟨99567553771, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨168020246962, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨79743984427, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨63007592635, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨33189184594, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r38024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179423964946 835884417024 :=
  path (face J) hinv route13r38024 (by decide +kernel)

/-- Row (2,12), `t = 38109 + 177147z`: buyer `179825045266 + 835884417024z`. -/
def route13r38109 : Chain :=
  ⟨⟨179825045266, 835884417024⟩, 19,
    [⟨⟨159844484683, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨133053499819, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r38109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179825045266 835884417024 :=
  path (face J) hinv route13r38109 (by decide +kernel)

/-- Row (2,12), `t = 38137 + 177147z`: buyer `179957165842 + 835884417024z`. -/
def route13r38137 : Chain :=
  ⟨⟨179957165842, 835884417024⟩, 19,
    [⟨⟨151838858674, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨133151256523, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨56173186324, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨133151256532, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r38137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179957165842 835884417024 :=
  path (face J) hinv route13r38137 (by decide +kernel)

/-- Row (2,12), `t = 38174 + 177147z`: buyer `180131753746 + 835884417024z`. -/
def route13r38174 : Chain :=
  ⟨⟨180131753746, 835884417024⟩, 19,
    [⟨⟨133280435035, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨555962203, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨42170762674, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨37485122356, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r38174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180131753746 835884417024 :=
  path (face J) hinv route13r38174 (by decide +kernel)

/-- Row (2,12), `t = 38410 + 177147z`: buyer `181245341458 + 835884417024z`. -/
def route13r38410 : Chain :=
  ⟨⟨181245341458, 835884417024⟩, 19,
    [⟨⟨2651966587, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨157331026, 725594112⟩, false, 12, 12⟩,
     ⟨⟨134104384468, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r38410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181245341458 835884417024 :=
  path (face J) hinv route13r38410 (by decide +kernel)

/-- Row (2,12), `t = 38459 + 177147z`: buyer `181476552466 + 835884417024z`. -/
def route13r38459 : Chain :=
  ⟨⟨181476552466, 835884417024⟩, 19,
    [⟨⟨63728391538, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨67137729355, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r38459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181476552466 835884417024 :=
  path (face J) hinv route13r38459 (by decide +kernel)

/-- Row (2,12), `t = 38461 + 177147z`: buyer `181485989650 + 835884417024z`. -/
def route13r38461 : Chain :=
  ⟨⟨181485989650, 835884417024⟩, 19,
    [⟨⟨63731705554, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨67141220491, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨8962271092, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3360851659, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨113300809876, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r38461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181485989650 835884417024 :=
  path (face J) hinv route13r38461 (by decide +kernel)

/-- Row (2,12), `t = 38594 + 177147z`: buyer `182113562386 + 835884417024z`. -/
def route13r38594 : Chain :=
  ⟨⟨182113562386, 835884417024⟩, 19,
    [⟨⟨153658318258, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨67373392852, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨75795066964, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r38594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182113562386 835884417024 :=
  path (face J) hinv route13r38594 (by decide +kernel)

/-- Row (2,12), `t = 38609 + 177147z`: buyer `182184341266 + 835884417024z`. -/
def route13r38609 : Chain :=
  ⟨⟨182184341266, 835884417024⟩, 19,
    [⟨⟨16849894420, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨134799155380, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r38609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182184341266 835884417024 :=
  path (face J) hinv route13r38609 (by decide +kernel)

/-- Row (2,12), `t = 38882 + 177147z`: buyer `183472516882 + 835884417024z`. -/
def route13r38882 : Chain :=
  ⟨⟨183472516882, 835884417024⟩, 19,
    [⟨⟨42952870891, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨38180329588, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨135752283316, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r38882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183472516882 835884417024 :=
  path (face J) hinv route13r38882 (by decide +kernel)

/-- Row (2,12), `t = 38913 + 177147z`: buyer `183618793234 + 835884417024z`. -/
def route13r38913 : Chain :=
  ⟨⟨183618793234, 835884417024⟩, 19,
    [⟨⟨76421539099, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨1194086548, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨67930256980, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r38913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183618793234 835884417024 :=
  path (face J) hinv route13r38913 (by decide +kernel)

/-- Row (2,12), `t = 39039 + 177147z`: buyer `184213335826 + 835884417024z`. -/
def route13r39039 : Chain :=
  ⟨⟨184213335826, 835884417024⟩, 19,
    [⟨⟨16172364187, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨136300419163, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r39039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184213335826 835884417024 :=
  path (face J) hinv route13r39039 (by decide +kernel)

/-- Row (2,12), `t = 39081 + 177147z`: buyer `184411516690 + 835884417024z`. -/
def route13r39081 : Chain :=
  ⟨⟨184411516690, 835884417024⟩, 19,
    [⟨⟨163921348171, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨19187866900, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨136447054228, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r39081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184411516690 835884417024 :=
  path (face J) hinv route13r39081 (by decide +kernel)

/-- Row (2,12), `t = 39229 + 177147z`: buyer `185109868306 + 835884417024z`. -/
def route13r39229 : Chain :=
  ⟨⟨185109868306, 835884417024⟩, 19,
    [⟨⟨136963768267, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨173344769236, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨130008576916, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r39229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185109868306 835884417024 :=
  path (face J) hinv route13r39229 (by decide +kernel)

/-- Row (2,12), `t = 39280 + 177147z`: buyer `185350516498 + 835884417024z`. -/
def route13r39280 : Chain :=
  ⟨⟨185350516498, 835884417024⟩, 19,
    [⟨⟨156389498290, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨115713414955, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨54918671572, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨137141825140, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r39280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185350516498 835884417024 :=
  path (face J) hinv route13r39280 (by decide +kernel)

/-- Row (2,12), `t = 39296 + 177147z`: buyer `185426013970 + 835884417024z`. -/
def route13r39296 : Chain :=
  ⟨⟨185426013970, 835884417024⟩, 19,
    [⟨⟨130230616123, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨904379275, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨68598843058, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r39296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185426013970 835884417024 :=
  path (face J) hinv route13r39296 (by decide +kernel)

/-- Row (2,12), `t = 39326 + 177147z`: buyer `185567571730 + 835884417024z`. -/
def route13r39326 : Chain :=
  ⟨⟨185567571730, 835884417024⟩, 19,
    [⟨⟨24436881874, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨137302425451, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r39326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185567571730 835884417024 :=
  path (face J) hinv route13r39326 (by decide +kernel)

/-- Row (2,12), `t = 39479 + 177147z`: buyer `186289516306 + 835884417024z`. -/
def route13r39479 : Chain :=
  ⟨⟨186289516306, 835884417024⟩, 19,
    [⟨⟨36797929147, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨51688723636, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨137836596052, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r39479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186289516306 835884417024 :=
  path (face J) hinv route13r39479 (by decide +kernel)

/-- Row (2,12), `t = 39584 + 177147z`: buyer `186784968466 + 835884417024z`. -/
def route13r39584 : Chain :=
  ⟨⟨186784968466, 835884417024⟩, 19,
    [⟨⟨32796263323, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3644029234, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨69101591860, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r39584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186784968466 835884417024 :=
  path (face J) hinv route13r39584 (by decide +kernel)

/-- Row (2,12), `t = 39604 + 177147z`: buyer `186879340306 + 835884417024z`. -/
def route13r39604 : Chain :=
  ⟨⟨186879340306, 835884417024⟩, 19,
    [⟨⟨138273009931, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4614304699, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨116667852139, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r39604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186879340306 835884417024 :=
  path (face J) hinv route13r39604 (by decide +kernel)

/-- Row (2,12), `t = 39752 + 177147z`: buyer `187577691922 + 835884417024z`. -/
def route13r39752 : Chain :=
  ⟨⟨187577691922, 835884417024⟩, 19,
    [⟨⟨138789723979, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨138789723988, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r39752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187577691922 835884417024 :=
  path (face J) hinv route13r39752 (by decide +kernel)

/-- Row (2,12), `t = 39875 + 177147z`: buyer `188158078738 + 835884417024z`. -/
def route13r39875 : Chain :=
  ⟨⟨188158078738, 835884417024⟩, 19,
    [⟨⟨69609577627, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r39875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188158078738 835884417024 :=
  path (face J) hinv route13r39875 (by decide +kernel)

/-- Row (2,12), `t = 39926 + 177147z`: buyer `188398726930 + 835884417024z`. -/
def route13r39926 : Chain :=
  ⟨⟨188398726930, 835884417024⟩, 19,
    [⟨⟨69698606059, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r39926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188398726930 835884417024 :=
  path (face J) hinv route13r39926 (by decide +kernel)

/-- Row (2,12), `t = 40034 + 177147z`: buyer `188908334866 + 835884417024z`. -/
def route13r40034 : Chain :=
  ⟨⟨188908334866, 835884417024⟩, 19,
    [⟨⟨34943568427, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨14741817931, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨176901815179, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r40034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188908334866 835884417024 :=
  path (face J) hinv route13r40034 (by decide +kernel)

/-- Row (2,12), `t = 40169 + 177147z`: buyer `189545344786 + 835884417024z`. -/
def route13r40169 : Chain :=
  ⟨⟨189545344786, 835884417024⟩, 19,
    [⟨⟨35061400180, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52592100274, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨13148025067, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨157776300811, 695784701952⟩, true, 33, 33⟩], 19⟩

theorem row13r40169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189545344786 835884417024 :=
  path (face J) hinv route13r40169 (by decide +kernel)

/-- Row (2,12), `t = 40196 + 177147z`: buyer `189672746770 + 835884417024z`. -/
def route13r40196 : Chain :=
  ⟨⟨189672746770, 835884417024⟩, 19,
    [⟨⟨177617643058, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨44404410763, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨140339866123, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r40196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189672746770 835884417024 :=
  path (face J) hinv route13r40196 (by decide +kernel)

/-- Row (2,12), `t = 40199 + 177147z`: buyer `189686902546 + 835884417024z`. -/
def route13r40199 : Chain :=
  ⟨⟨189686902546, 835884417024⟩, 19,
    [⟨⟨44407724779, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨168610580299, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨140350340251, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨70175170027, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r40199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189686902546 835884417024 :=
  path (face J) hinv route13r40199 (by decide +kernel)

/-- Row (2,12), `t = 40224 + 177147z`: buyer `189804867346 + 835884417024z`. -/
def route13r40224 : Chain :=
  ⟨⟨189804867346, 835884417024⟩, 19,
    [⟨⟨168715437643, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2777208850, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨140437622836, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r40224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189804867346 835884417024 :=
  path (face J) hinv route13r40224 (by decide +kernel)

/-- Row (2,12), `t = 40506 + 177147z`: buyer `191135510290 + 835884417024z`. -/
def route13r40506 : Chain :=
  ⟨⟨191135510290, 835884417024⟩, 19,
    [⟨⟨141422172571, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r40506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191135510290 835884417024 :=
  path (face J) hinv route13r40506 (by decide +kernel)

/-- Row (2,12), `t = 40513 + 177147z`: buyer `191168540434 + 835884417024z`. -/
def route13r40513 : Chain :=
  ⟨⟨191168540434, 835884417024⟩, 19,
    [⟨⟨26521239700, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨25174458379, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨70723305874, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r40513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191168540434 835884417024 :=
  path (face J) hinv route13r40513 (by decide +kernel)

/-- Row (2,12), `t = 40631 + 177147z`: buyer `191725334290 + 835884417024z`. -/
def route13r40631 : Chain :=
  ⟨⟨191725334290, 835884417024⟩, 19,
    [⟨⟨141858586459, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r40631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191725334290 835884417024 :=
  path (face J) hinv route13r40631 (by decide +kernel)

/-- Row (2,12), `t = 40673 + 177147z`: buyer `191923515154 + 835884417024z`. -/
def route13r40673 : Chain :=
  ⟨⟨191923515154, 835884417024⟩, 19,
    [⟨⟨101095514155, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨142005220660, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨2496185515, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨142005221515, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨79877937106, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r40673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191923515154 835884417024 :=
  path (face J) hinv route13r40673 (by decide +kernel)

/-- Row (2,12), `t = 40708 + 177147z`: buyer `192088665874 + 835884417024z`. -/
def route13r40708 : Chain :=
  ⟨⟨192088665874, 835884417024⟩, 19,
    [⟨⟨179880012658, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨35531854354, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192088665874 835884417024 :=
  path (face J) hinv route13r40708 (by decide +kernel)

/-- Row (2,12), `t = 40821 + 177147z`: buyer `192621866770 + 835884417024z`. -/
def route13r40821 : Chain :=
  ⟨⟨192621866770, 835884417024⟩, 19,
    [⟨⟨160337177515, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨2226905227, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨106891451668, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨180379324747, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨160337177524, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r40821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192621866770 835884417024 :=
  path (face J) hinv route13r40821 (by decide +kernel)

/-- Row (2,12), `t = 40944 + 177147z`: buyer `193202253586 + 835884417024z`. -/
def route13r40944 : Chain :=
  ⟨⟨193202253586, 835884417024⟩, 19,
    [⟨⟨171735336523, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨71475683419, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r40944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193202253586 835884417024 :=
  path (face J) hinv route13r40944 (by decide +kernel)

/-- Row (2,12), `t = 41006 + 177147z`: buyer `193494806290 + 835884417024z`. -/
def route13r41006 : Chain :=
  ⟨⟨193494806290, 835884417024⟩, 19,
    [⟨⟨143167828123, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨80531903323, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r41006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193494806290 835884417024 :=
  path (face J) hinv route13r41006 (by decide +kernel)

/-- Row (2,12), `t = 41092 + 177147z`: buyer `193900605202 + 835884417024z`. -/
def route13r41092 : Chain :=
  ⟨⟨193900605202, 835884417024⟩, 19,
    [⟨⟨71734040434, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨71734040443, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r41092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193900605202 835884417024 :=
  path (face J) hinv route13r41092 (by decide +kernel)

/-- Row (2,12), `t = 41098 + 177147z`: buyer `193928916754 + 835884417024z`. -/
def route13r41098 : Chain :=
  ⟨⟨193928916754, 835884417024⟩, 19,
    [⟨⟨163627523506, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨20178144667, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20178144532, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨53808385780, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨17936128594, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r41098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193928916754 835884417024 :=
  path (face J) hinv route13r41098 (by decide +kernel)

/-- Row (2,12), `t = 41177 + 177147z`: buyer `194301685522 + 835884417024z`. -/
def route13r41177 : Chain :=
  ⟨⟨194301685522, 835884417024⟩, 19,
    [⟨⟨143764842331, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r41177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194301685522 835884417024 :=
  path (face J) hinv route13r41177 (by decide +kernel)

/-- Row (2,12), `t = 41261 + 177147z`: buyer `194698047250 + 835884417024z`. -/
def route13r41261 : Chain :=
  ⟨⟨194698047250, 835884417024⟩, 19,
    [⟨⟨38458873531, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨190134811, 816293376⟩, false, 9, 9⟩,
     ⟨⟨36014527963, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨36014528116, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194698047250 835884417024 :=
  path (face J) hinv route13r41261 (by decide +kernel)

/-- Row (2,12), `t = 41291 + 177147z`: buyer `194839605010 + 835884417024z`. -/
def route13r41291 : Chain :=
  ⟨⟨194839605010, 835884417024⟩, 19,
    [⟨⟨72081425899, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r41291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194839605010 835884417024 :=
  path (face J) hinv route13r41291 (by decide +kernel)

/-- Row (2,12), `t = 41320 + 177147z`: buyer `194976444178 + 835884417024z`. -/
def route13r41320 : Chain :=
  ⟨⟨194976444178, 835884417024⟩, 19,
    [⟨⟨154055462068, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨36066024955, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194976444178 835884417024 :=
  path (face J) hinv route13r41320 (by decide +kernel)

/-- Row (2,12), `t = 41422 + 177147z`: buyer `195457740562 + 835884417024z`. -/
def route13r41422 : Chain :=
  ⟨⟨195457740562, 835884417024⟩, 19,
    [⟨⟨10168608763, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨91517478859, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨144620213554, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r41422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195457740562 835884417024 :=
  path (face J) hinv route13r41422 (by decide +kernel)

/-- Row (2,12), `t = 41492 + 177147z`: buyer `195788042002 + 835884417024z`. -/
def route13r41492 : Chain :=
  ⟨⟨195788042002, 835884417024⟩, 19,
    [⟨⟨81486340498, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨144864605332, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r41492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195788042002 835884417024 :=
  path (face J) hinv route13r41492 (by decide +kernel)

/-- Row (2,12), `t = 41649 + 177147z`: buyer `196528860946 + 835884417024z`. -/
def route13r41649 : Chain :=
  ⟨⟨196528860946, 835884417024⟩, 19,
    [⟨⟨46009500139, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨145412741179, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r41649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196528860946 835884417024 :=
  path (face J) hinv route13r41649 (by decide +kernel)

/-- Row (2,12), `t = 41761 + 177147z`: buyer `197057343250 + 835884417024z`. -/
def route13r41761 : Chain :=
  ⟨⟨197057343250, 835884417024⟩, 19,
    [⟨⟨166267133362, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨36450942004, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨684226891, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨27338206411, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨61510964635, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r41761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197057343250 835884417024 :=
  path (face J) hinv route13r41761 (by decide +kernel)

/-- Row (2,12), `t = 41765 + 177147z`: buyer `197076217618 + 835884417024z`. -/
def route13r41765 : Chain :=
  ⟨⟨197076217618, 835884417024⟩, 19,
    [⟨⟨92275284331, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨30758428018, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨51904847476, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77857271218, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨145817733268, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r41765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197076217618 835884417024 :=
  path (face J) hinv route13r41765 (by decide +kernel)

/-- Row (2,12), `t = 41843 + 177147z`: buyer `197444267794 + 835884417024z`. -/
def route13r41843 : Chain :=
  ⟨⟨197444267794, 835884417024⟩, 19,
    [⟨⟨41087828116, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨27391885426, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨36522513883, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197444267794 835884417024 :=
  path (face J) hinv route13r41843 (by decide +kernel)

/-- Row (2,12), `t = 41870 + 177147z`: buyer `197571669778 + 835884417024z`. -/
def route13r41870 : Chain :=
  ⟨⟨197571669778, 835884417024⟩, 19,
    [⟨⟨82228680523, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨73092160468, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r41870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197571669778 835884417024 :=
  path (face J) hinv route13r41870 (by decide +kernel)

/-- Row (2,12), `t = 41950 + 177147z`: buyer `197949157138 + 835884417024z`. -/
def route13r41950 : Chain :=
  ⟨⟨197949157138, 835884417024⟩, 19,
    [⟨⟨146463625819, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨7723667755, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨52134757435, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r41950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197949157138 835884417024 :=
  path (face J) hinv route13r41950 (by decide +kernel)

/-- Row (2,12), `t = 42050 + 177147z`: buyer `198421016338 + 835884417024z`. -/
def route13r42050 : Chain :=
  ⟨⟨198421016338, 835884417024⟩, 19,
    [⟨⟨167417732530, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨123873263659, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨193770523, 816293376⟩, false, 9, 9⟩,
     ⟨⟨11613118411, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨36703189234, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r42050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198421016338 835884417024 :=
  path (face J) hinv route13r42050 (by decide +kernel)

/-- Row (2,12), `t = 42286 + 177147z`: buyer `199534604050 + 835884417024z`. -/
def route13r42286 : Chain :=
  ⟨⟨199534604050, 835884417024⟩, 19,
    [⟨⟨19707121387, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨73818353179, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r42286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199534604050 835884417024 :=
  path (face J) hinv route13r42286 (by decide +kernel)

/-- Row (2,12), `t = 42293 + 177147z`: buyer `199567634194 + 835884417024z`. -/
def route13r42293 : Chain :=
  ⟨⟨199567634194, 835884417024⟩, 19,
    [⟨⟨27686464786, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨18457643188, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨83059394482, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨124589091547, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r42293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199567634194 835884417024 :=
  path (face J) hinv route13r42293 (by decide +kernel)

/-- Row (2,12), `t = 42385 + 177147z`: buyer `200001744658 + 835884417024z`. -/
def route13r42385 : Chain :=
  ⟨⟨200001744658, 835884417024⟩, 19,
    [⟨⟨18497793268, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨83240069716, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r42385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200001744658 835884417024 :=
  path (face J) hinv route13r42385 (by decide +kernel)

/-- Row (2,12), `t = 42482 + 177147z`: buyer `200459448082 + 835884417024z`. -/
def route13r42482 : Chain :=
  ⟨⟨200459448082, 835884417024⟩, 19,
    [⟨⟨166861128754, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨55620376372, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨148321003339, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200459448082 835884417024 :=
  path (face J) hinv route13r42482 (by decide +kernel)

/-- Row (2,12), `t = 42510 + 177147z`: buyer `200591568658 + 835884417024z`. -/
def route13r42510 : Chain :=
  ⟨⟨200591568658, 835884417024⟩, 19,
    [⟨⟨178303616587, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨55657034740, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨6957129259, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨148418760052, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200591568658 835884417024 :=
  path (face J) hinv route13r42510 (by decide +kernel)

/-- Row (2,12), `t = 42541 + 177147z`: buyer `200737845010 + 835884417024z`. -/
def route13r42541 : Chain :=
  ⟨⟨200737845010, 835884417024⟩, 19,
    [⟨⟨74263495339, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨174251602, 725594112⟩, false, 12, 12⟩,
     ⟨⟨74263495348, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r42541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200737845010 835884417024 :=
  path (face J) hinv route13r42541 (by decide +kernel)

/-- Row (2,12), `t = 42709 + 177147z`: buyer `201530568466 + 835884417024z`. -/
def route13r42709 : Chain :=
  ⟨⟨201530568466, 835884417024⟩, 19,
    [⟨⟨13269502450, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨13269502459, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨149113530964, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201530568466 835884417024 :=
  path (face J) hinv route13r42709 (by decide +kernel)

/-- Row (2,12), `t = 42718 + 177147z`: buyer `201573035794 + 835884417024z`. -/
def route13r42718 : Chain :=
  ⟨⟨201573035794, 835884417024⟩, 19,
    [⟨⟨83894035915, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨47190395188, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨13982339314, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨149144952763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201573035794 835884417024 :=
  path (face J) hinv route13r42718 (by decide +kernel)

/-- Row (2,12), `t = 42857 + 177147z`: buyer `202228920082 + 835884417024z`. -/
def route13r42857 : Chain :=
  ⟨⟨202228920082, 835884417024⟩, 19,
    [⟨⟨149630245012, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨63125259634, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨84167012818, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r42857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202228920082 835884417024 :=
  path (face J) hinv route13r42857 (by decide +kernel)

/-- Row (2,12), `t = 42880 + 177147z`: buyer `202337447698 + 835884417024z`. -/
def route13r42880 : Chain :=
  ⟨⟨202337447698, 835884417024⟩, 19,
    [⟨⟨112282908850, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨44963877259, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨112282908859, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨149710545163, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202337447698 835884417024 :=
  path (face J) hinv route13r42880 (by decide +kernel)

/-- Row (2,12), `t = 42908 + 177147z`: buyer `202469568274 + 835884417024z`. -/
def route13r42908 : Chain :=
  ⟨⟨202469568274, 835884417024⟩, 19,
    [⟨⟨170833698226, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨149808301867, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨3511132075, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨149808301876, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r42908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202469568274 835884417024 :=
  path (face J) hinv route13r42908 (by decide +kernel)

/-- Row (2,12), `t = 42917 + 177147z`: buyer `202512035602 + 835884417024z`. -/
def route13r42917 : Chain :=
  ⟨⟨202512035602, 835884417024⟩, 19,
    [⟨⟨120007132210, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨149839723675, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r42917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202512035602 835884417024 :=
  path (face J) hinv route13r42917 (by decide +kernel)

/-- Row (2,12), `t = 42922 + 177147z`: buyer `202535628562 + 835884417024z`. -/
def route13r42922 : Chain :=
  ⟨⟨202535628562, 835884417024⟩, 19,
    [⟨⟨149857180219, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨45007917490, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨2500439851, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨53342716987, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r42922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202535628562 835884417024 :=
  path (face J) hinv route13r42922 (by decide +kernel)

/-- Row (2,12), `t = 43105 + 177147z`: buyer `203399130898 + 835884417024z`. -/
def route13r43105 : Chain :=
  ⟨⟨203399130898, 835884417024⟩, 19,
    [⟨⟨75248045083, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r43105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203399130898 835884417024 :=
  path (face J) hinv route13r43105 (by decide +kernel)

/-- Row (2,12), `t = 43181 + 177147z`: buyer `203757743890 + 835884417024z`. -/
def route13r43181 : Chain :=
  ⟨⟨203757743890, 835884417024⟩, 19,
    [⟨⟨171920596402, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨95403717298, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨75380714866, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨248447179, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨150761429812, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r43181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203757743890 835884417024 :=
  path (face J) hinv route13r43181 (by decide +kernel)

/-- Row (2,12), `t = 43212 + 177147z`: buyer `203904020242 + 835884417024z`. -/
def route13r43212 : Chain :=
  ⟨⟨203904020242, 835884417024⟩, 19,
    [⟨⟨181248017995, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨11934025876, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨75434830228, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r43212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203904020242 835884417024 :=
  path (face J) hinv route13r43212 (by decide +kernel)

/-- Row (2,12), `t = 43408 + 177147z`: buyer `204828864274 + 835884417024z`. -/
def route13r43408 : Chain :=
  ⟨⟨204828864274, 835884417024⟩, 19,
    [⟨⟨172824354226, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨43206088555, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨151553957428, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5328069076, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5328068779, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨53946696763, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r43408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204828864274 835884417024 :=
  path (face J) hinv route13r43408 (by decide +kernel)

/-- Row (2,12), `t = 43439 + 177147z`: buyer `204975140626 + 835884417024z`. -/
def route13r43439 : Chain :=
  ⟨⟨204975140626, 835884417024⟩, 19,
    [⟨⟨60733374994, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨75831094027, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨632639323, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨151662187954, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨63982485595, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r43439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204975140626 835884417024 :=
  path (face J) hinv route13r43439 (by decide +kernel)

/-- Row (2,12), `t = 43602 + 177147z`: buyer `205744271122 + 835884417024z`. -/
def route13r43602 : Chain :=
  ⟨⟨205744271122, 835884417024⟩, 19,
    [⟨⟨152231271787, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨250869403, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨846684244, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨152231271796, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r43602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205744271122 835884417024 :=
  path (face J) hinv route13r43602 (by decide +kernel)

/-- Row (2,12), `t = 43603 + 177147z`: buyer `205748989714 + 835884417024z`. -/
def route13r43603 : Chain :=
  ⟨⟨205748989714, 835884417024⟩, 19,
    [⟨⟨38058690772, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76117384468, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨250875154, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨16056010171, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨144504091540, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r43603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205748989714 835884417024 :=
  path (face J) hinv route13r43603 (by decide +kernel)

/-- Row (2,12), `t = 43625 + 177147z`: buyer `205852798738 + 835884417024z`. -/
def route13r43625 : Chain :=
  ⟨⟨205852798738, 835884417024⟩, 19,
    [⟨⟨152311571947, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r43625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205852798738 835884417024 :=
  path (face J) hinv route13r43625 (by decide +kernel)

/-- Row (2,12), `t = 43651 + 177147z`: buyer `205975482130 + 835884417024z`. -/
def route13r43651 : Chain :=
  ⟨⟨205975482130, 835884417024⟩, 19,
    [⟨⟨76201173019, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨54248686651, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r43651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205975482130 835884417024 :=
  path (face J) hinv route13r43651 (by decide +kernel)

/-- Row (2,12), `t = 43743 + 177147z`: buyer `206409592594 + 835884417024z`. -/
def route13r43743 : Chain :=
  ⟨⟨206409592594, 835884417024⟩, 19,
    [⟨⟨174158093746, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨122316795604, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨76361773330, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r43743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206409592594 835884417024 :=
  path (face J) hinv route13r43743 (by decide +kernel)

/-- Row (2,12), `t = 43778 + 177147z`: buyer `206574743314 + 835884417024z`. -/
def route13r43778 : Chain :=
  ⟨⟨206574743314, 835884417024⟩, 19,
    [⟨⟨171951460363, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨152845742836, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨152845742548, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r43778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206574743314 835884417024 :=
  path (face J) hinv route13r43778 (by decide +kernel)

/-- Row (2,12), `t = 43868 + 177147z`: buyer `206999416594 + 835884417024z`. -/
def route13r43868 : Chain :=
  ⟨⟨206999416594, 835884417024⟩, 19,
    [⟨⟨19144995067, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r43868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206999416594 835884417024 :=
  path (face J) hinv route13r43868 (by decide +kernel)

/-- Row (2,12), `t = 43949 + 177147z`: buyer `207381622546 + 835884417024z`. -/
def route13r43949 : Chain :=
  ⟨⟨207381622546, 835884417024⟩, 19,
    [⟨⟨97100494507, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨19180344466, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨153442756747, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r43949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207381622546 835884417024 :=
  path (face J) hinv route13r43949 (by decide +kernel)

/-- Row (2,12), `t = 43981 + 177147z`: buyer `207532617490 + 835884417024z`. -/
def route13r43981 : Chain :=
  ⟨⟨207532617490, 835884417024⟩, 19,
    [⟨⟨38388619675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨48585596779, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨153554478706, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r43981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207532617490 835884417024 :=
  path (face J) hinv route13r43981 (by decide +kernel)

/-- Row (2,12), `t = 44049 + 177147z`: buyer `207853481746 + 835884417024z`. -/
def route13r44049 : Chain :=
  ⟨⟨207853481746, 835884417024⟩, 19,
    [⟨⟨184758650443, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨76895943931, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r44049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207853481746 835884417024 :=
  path (face J) hinv route13r44049 (by decide +kernel)

/-- Row (2,12), `t = 44051 + 177147z`: buyer `207862918930 + 835884417024z`. -/
def route13r44051 : Chain :=
  ⟨⟨207862918930, 835884417024⟩, 19,
    [⟨⟨123178026034, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨9612429364, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨153798870484, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r44051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207862918930 835884417024 :=
  path (face J) hinv route13r44051 (by decide +kernel)

/-- Row (2,12), `t = 44111 + 177147z`: buyer `208146034450 + 835884417024z`. -/
def route13r44111 : Chain :=
  ⟨⟨208146034450, 835884417024⟩, 19,
    [⟨⟨154008349147, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r44111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208146034450 835884417024 :=
  path (face J) hinv route13r44111 (by decide +kernel)

/-- Row (2,12), `t = 44141 + 177147z`: buyer `208287592210 + 835884417024z`. -/
def route13r44141 : Chain :=
  ⟨⟨208287592210, 835884417024⟩, 19,
    [⟨⟨48762344404, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨77056544242, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r44141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208287592210 835884417024 :=
  path (face J) hinv route13r44141 (by decide +kernel)

/-- Row (2,12), `t = 44250 + 177147z`: buyer `208801918738 + 835884417024z`. -/
def route13r44250 : Chain :=
  ⟨⟨208801918738, 835884417024⟩, 19,
    [⟨⟨154493641387, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨12220688404, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨146648261170, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r44250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208801918738 835884417024 :=
  path (face J) hinv route13r44250 (by decide +kernel)

/-- Row (2,12), `t = 44491 + 177147z`: buyer `209939099410 + 835884417024z`. -/
def route13r44491 : Chain :=
  ⟨⟨209939099410, 835884417024⟩, 19,
    [⟨⟨16382993275, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨41469451732, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1943880562, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨58250643220, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨38833761844, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r44491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209939099410 835884417024 :=
  path (face J) hinv route13r44491 (by decide +kernel)

/-- Row (2,12), `t = 44531 + 177147z`: buyer `210127843090 + 835884417024z`. -/
def route13r44531 : Chain :=
  ⟨⟨210127843090, 835884417024⟩, 19,
    [⟨⟨77737349899, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨87454518571, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨65590888987, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r44531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210127843090 835884417024 :=
  path (face J) hinv route13r44531 (by decide +kernel)

/-- Row (2,12), `t = 44554 + 177147z`: buyer `210236370706 + 835884417024z`. -/
def route13r44554 : Chain :=
  ⟨⟨210236370706, 835884417024⟩, 19,
    [⟨⟨21874921867, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨1367182612, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨77777499988, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r44554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210236370706 835884417024 :=
  path (face J) hinv route13r44554 (by decide +kernel)

/-- Row (2,12), `t = 44569 + 177147z`: buyer `210307149586 + 835884417024z`. -/
def route13r44569 : Chain :=
  ⟨⟨210307149586, 835884417024⟩, 19,
    [⟨⟨41542153003, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨155607369643, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r44569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210307149586 835884417024 :=
  path (face J) hinv route13r44569 (by decide +kernel)

/-- Row (2,12), `t = 44796 + 177147z`: buyer `211378269970 + 835884417024z`. -/
def route13r44796 : Chain :=
  ⟨⟨211378269970, 835884417024⟩, 19,
    [⟨⟨187891795531, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨18557214283, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨19549986859, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨156399897268, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r44796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211378269970 835884417024 :=
  path (face J) hinv route13r44796 (by decide +kernel)

/-- Row (2,12), `t = 45085 + 177147z`: buyer `212741943058 + 835884417024z`. -/
def route13r45085 : Chain :=
  ⟨⟨212741943058, 835884417024⟩, 19,
    [⟨⟨49805155387, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨189103949362, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨47275987339, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨10505774962, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨78704443090, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r45085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212741943058 835884417024 :=
  path (face J) hinv route13r45085 (by decide +kernel)

/-- Row (2,12), `t = 45370 + 177147z`: buyer `214086741778 + 835884417024z`. -/
def route13r45370 : Chain :=
  ⟨⟨214086741778, 835884417024⟩, 19,
    [⟨⟨158403909835, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨42288739156, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨178204398580, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r45370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214086741778 835884417024 :=
  path (face J) hinv route13r45370 (by decide +kernel)

/-- Row (2,12), `t = 45391 + 177147z`: buyer `214185832210 + 835884417024z`. -/
def route13r45391 : Chain :=
  ⟨⟨214185832210, 835884417024⟩, 19,
    [⟨⟨14102770843, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨79238613682, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨79238613691, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r45391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214185832210 835884417024 :=
  path (face J) hinv route13r45391 (by decide +kernel)

/-- Row (2,12), `t = 45552 + 177147z`: buyer `214945525522 + 835884417024z`. -/
def route13r45552 : Chain :=
  ⟨⟨214945525522, 835884417024⟩, 19,
    [⟨⟨19879916059, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨178919244532, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r45552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214945525522 835884417024 :=
  path (face J) hinv route13r45552 (by decide +kernel)

/-- Row (2,12), `t = 46147 + 177147z`: buyer `217753087762 + 835884417024z`. -/
def route13r46147 : Chain :=
  ⟨⟨217753087762, 835884417024⟩, 19,
    [⟨⟨161116658578, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨161116658587, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r46147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217753087762 835884417024 :=
  path (face J) hinv route13r46147 (by decide +kernel)

/-- Row (2,12), `t = 46154 + 177147z`: buyer `217786117906 + 835884417024z`. -/
def route13r46154 : Chain :=
  ⟨⟨217786117906, 835884417024⟩, 19,
    [⟨⟨10071318610, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨76479075739, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2389971115, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨80570548882, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r46154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217786117906 835884417024 :=
  path (face J) hinv route13r46154 (by decide +kernel)

/-- Row (2,12), `t = 46437 + 177147z`: buyer `219121479442 + 835884417024z`. -/
def route13r46437 : Chain :=
  ⟨⟨219121479442, 835884417024⟩, 19,
    [⟨⟨81064569403, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12824668180, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨153896018482, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r46437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219121479442 835884417024 :=
  path (face J) hinv route13r46437 (by decide +kernel)

/-- Row (2,12), `t = 46622 + 177147z`: buyer `219994418962 + 835884417024z`. -/
def route13r46622 : Chain :=
  ⟨⟨219994418962, 835884417024⟩, 19,
    [⟨⟨122081273524, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨40693757842, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r46622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219994418962 835884417024 :=
  path (face J) hinv route13r46622 (by decide +kernel)

/-- Row (2,12), `t = 46856 + 177147z`: buyer `221098569490 + 835884417024z`. -/
def route13r46856 : Chain :=
  ⟨⟨221098569490, 835884417024⟩, 19,
    [⟨⟨186551918002, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨40897999540, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨61346999314, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r46856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221098569490 835884417024 :=
  path (face J) hinv route13r46856 (by decide +kernel)

/-- Row (2,12), `t = 46937 + 177147z`: buyer `221480775442 + 835884417024z`. -/
def route13r46937 : Chain :=
  ⟨⟨221480775442, 835884417024⟩, 19,
    [⟨⟨81937397179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨69134678875, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r46937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221480775442 835884417024 :=
  path (face J) hinv route13r46937 (by decide +kernel)

/-- Row (2,12), `t = 46938 + 177147z`: buyer `221485494034 + 835884417024z`. -/
def route13r46938 : Chain :=
  ⟨⟨221485494034, 835884417024⟩, 19,
    [⟨⟨103704227659, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨8642018971, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨163878285682, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r46938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221485494034 835884417024 :=
  path (face J) hinv route13r46938 (by decide +kernel)

/-- Row (2,12), `t = 47091 + 177147z`: buyer `222207438610 + 835884417024z`. -/
def route13r47091 : Chain :=
  ⟨⟨222207438610, 835884417024⟩, 19,
    [⟨⟨164412456283, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r47091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222207438610 835884417024 :=
  path (face J) hinv route13r47091 (by decide +kernel)

/-- Row (2,12), `t = 47192 + 177147z`: buyer `222684016402 + 835884417024z`. -/
def route13r47192 : Chain :=
  ⟨⟨222684016402, 835884417024⟩, 19,
    [⟨⟨187889638834, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨82382539348, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨82382539060, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨208530802738, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r47192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222684016402 835884417024 :=
  path (face J) hinv route13r47192 (by decide +kernel)

/-- Row (2,12), `t = 47246 + 177147z`: buyer `222938820370 + 835884417024z`. -/
def route13r47246 : Chain :=
  ⟨⟨222938820370, 835884417024⟩, 19,
    [⟨⟨139179608011, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨10309600594, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r47246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222938820370 835884417024 :=
  path (face J) hinv route13r47246 (by decide +kernel)

/-- Row (2,12), `t = 47290 + 177147z`: buyer `223146438418 + 835884417024z`. -/
def route13r47290 : Chain :=
  ⟨⟨223146438418, 835884417024⟩, 19,
    [⟨⟨165107227186, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨3673192402, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨165107227195, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r47290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223146438418 835884417024 :=
  path (face J) hinv route13r47290 (by decide +kernel)

/-- Row (2,12), `t = 47336 + 177147z`: buyer `223363493650 + 835884417024z`. -/
def route13r47336 : Chain :=
  ⟨⟨223363493650, 835884417024⟩, 19,
    [⟨⟨44121183931, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41316956875, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨165267827506, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r47336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223363493650 835884417024 :=
  path (face J) hinv route13r47336 (by decide +kernel)

/-- Row (2,12), `t = 47402 + 177147z`: buyer `223674920722 + 835884417024z`. -/
def route13r47402 : Chain :=
  ⟨⟨223674920722, 835884417024⟩, 19,
    [⟨⟨41374563508, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2181861748, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨186185535796, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r47402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223674920722 835884417024 :=
  path (face J) hinv route13r47402 (by decide +kernel)

/-- Row (2,12), `t = 47404 + 177147z`: buyer `223684357906 + 835884417024z`. -/
def route13r47404 : Chain :=
  ⟨⟨223684357906, 835884417024⟩, 19,
    [⟨⟨44184564523, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨82752618331, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r47404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223684357906 835884417024 :=
  path (face J) hinv route13r47404 (by decide +kernel)

/-- Row (2,12), `t = 47507 + 177147z`: buyer `224170372882 + 835884417024z`. -/
def route13r47507 : Chain :=
  ⟨⟨224170372882, 835884417024⟩, 19,
    [⟨⟨132841702450, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨86485483, 322486272⟩, true, 14, 14⟩,
     ⟨⟨33210425620, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨41466210427, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r47507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224170372882 835884417024 :=
  path (face J) hinv route13r47507 (by decide +kernel)

/-- Row (2,12), `t = 47540 + 177147z`: buyer `224326086418 + 835884417024z`. -/
def route13r47540 : Chain :=
  ⟨⟨224326086418, 835884417024⟩, 19,
    [⟨⟨165980054971, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r47540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224326086418 835884417024 :=
  path (face J) hinv route13r47540 (by decide +kernel)

/-- Row (2,12), `t = 47702 + 177147z`: buyer `225090498322 + 835884417024z`. -/
def route13r47702 : Chain :=
  ⟨⟨225090498322, 835884417024⟩, 19,
    [⟨⟨35130722491, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨93681926155, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨70261445170, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨166545647371, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r47702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225090498322 835884417024 :=
  path (face J) hinv route13r47702 (by decide +kernel)

/-- Row (2,12), `t = 47753 + 177147z`: buyer `225331146514 + 835884417024z`. -/
def route13r47753 : Chain :=
  ⟨⟨225331146514, 835884417024⟩, 19,
    [⟨⟨158257266139, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨31260694546, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨166723704244, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r47753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225331146514 835884417024 :=
  path (face J) hinv route13r47753 (by decide +kernel)

/-- Row (2,12), `t = 47762 + 177147z`: buyer `225373613842 + 835884417024z`. -/
def route13r47762 : Chain :=
  ⟨⟨225373613842, 835884417024⟩, 19,
    [⟨⟨166755126043, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r47762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225373613842 835884417024 :=
  path (face J) hinv route13r47762 (by decide +kernel)

/-- Row (2,12), `t = 47813 + 177147z`: buyer `225614262034 + 835884417024z`. -/
def route13r47813 : Chain :=
  ⟨⟨225614262034, 835884417024⟩, 19,
    [⟨⟨93899915380, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨105637404916, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨83466591499, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨39614026699, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨166933182907, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r47813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225614262034 835884417024 :=
  path (face J) hinv route13r47813 (by decide +kernel)

/-- Row (2,12), `t = 47963 + 177147z`: buyer `226322050834 + 835884417024z`. -/
def route13r47963 : Chain :=
  ⟨⟨226322050834, 835884417024⟩, 19,
    [⟨⟨119214907435, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨62796329650, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨167456879659, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨20932109947, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r47963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226322050834 835884417024 :=
  path (face J) hinv route13r47963 (by decide +kernel)

/-- Row (2,12), `t = 47975 + 177147z`: buyer `226378673938 + 835884417024z`. -/
def route13r47975 : Chain :=
  ⟨⟨226378673938, 835884417024⟩, 19,
    [⟨⟨158992978123, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨94218060619, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨94218061330, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨698699611, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨167498775307, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r47975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226378673938 835884417024 :=
  path (face J) hinv route13r47975 (by decide +kernel)

/-- Row (2,12), `t = 48118 + 177147z`: buyer `227053432594 + 835884417024z`. -/
def route13r48118 : Chain :=
  ⟨⟨227053432594, 835884417024⟩, 19,
    [⟨⟨22425030379, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨221731867, 816293376⟩, false, 9, 9⟩,
     ⟨⟨3937453876, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20999754100, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r48118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227053432594 835884417024 :=
  path (face J) hinv route13r48118 (by decide +kernel)

/-- Row (2,12), `t = 48151 + 177147z`: buyer `227209146130 + 835884417024z`. -/
def route13r48151 : Chain :=
  ⟨⟨227209146130, 835884417024⟩, 19,
    [⟨⟨191707717042, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨168113246059, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨84056622859, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨168113246068, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r48151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227209146130 835884417024 :=
  path (face J) hinv route13r48151 (by decide +kernel)

/-- Row (2,12), `t = 48269 + 177147z`: buyer `227765939986 + 835884417024z`. -/
def route13r48269 : Chain :=
  ⟨⟨227765939986, 835884417024⟩, 19,
    [⟨⟨192177511858, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨84262610386, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r48269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227765939986 835884417024 :=
  path (face J) hinv route13r48269 (by decide +kernel)

/-- Row (2,12), `t = 48322 + 177147z`: buyer `228016025362 + 835884417024z`. -/
def route13r48322 : Chain :=
  ⟨⟨228016025362, 835884417024⟩, 19,
    [⟨⟨168710260267, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨65976859, 241864704⟩, false, 12, 12⟩,
     ⟨⟨71174641051, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r48322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228016025362 835884417024 :=
  path (face J) hinv route13r48322 (by decide +kernel)

/-- Row (2,12), `t = 48424 + 177147z`: buyer `228497321746 + 835884417024z`. -/
def route13r48424 : Chain :=
  ⟨⟨228497321746, 835884417024⟩, 19,
    [⟨⟨47549917684, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨169066374004, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r48424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228497321746 835884417024 :=
  path (face J) hinv route13r48424 (by decide +kernel)

/-- Row (2,12), `t = 48455 + 177147z`: buyer `228643598098 + 835884417024z`. -/
def route13r48455 : Chain :=
  ⟨⟨228643598098, 835884417024⟩, 19,
    [⟨⟨26763951124, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨84587302324, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r48455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228643598098 835884417024 :=
  path (face J) hinv route13r48455 (by decide +kernel)

/-- Row (2,12), `t = 48509 + 177147z`: buyer `228898402066 + 835884417024z`. -/
def route13r48509 : Chain :=
  ⟨⟨228898402066, 835884417024⟩, 19,
    [⟨⟨53587554571, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨67821748795, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨169363135531, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨190533527380, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r48509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228898402066 835884417024 :=
  path (face J) hinv route13r48509 (by decide +kernel)

/-- Row (2,12), `t = 48632 + 177147z`: buyer `229478788882 + 835884417024z`. -/
def route13r48632 : Chain :=
  ⟨⟨229478788882, 835884417024⟩, 19,
    [⟨⟨42448141675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨169792566715, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r48632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229478788882 835884417024 :=
  path (face J) hinv route13r48632 (by decide +kernel)

/-- Row (2,12), `t = 48746 + 177147z`: buyer `230016708370 + 835884417024z`. -/
def route13r48746 : Chain :=
  ⟨⟨230016708370, 835884417024⟩, 19,
    [⟨⟨85095288091, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r48746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230016708370 835884417024 :=
  path (face J) hinv route13r48746 (by decide +kernel)

/-- Row (2,12), `t = 48905 + 177147z`: buyer `230766964498 + 835884417024z`. -/
def route13r48905 : Chain :=
  ⟨⟨230766964498, 835884417024⟩, 19,
    [⟨⟨144066679858, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨10129688434, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨128059271218, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨170745694651, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r48905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230766964498 835884417024 :=
  path (face J) hinv route13r48905 (by decide +kernel)

/-- Row (2,12), `t = 49001 + 177147z`: buyer `231219949330 + 835884417024z`. -/
def route13r49001 : Chain :=
  ⟨⟨231219949330, 835884417024⟩, 19,
    [⟨⟨60897435211, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨108262107028, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨10692553780, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨85540430260, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r49001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231219949330 835884417024 :=
  path (face J) hinv route13r49001 (by decide +kernel)

/-- Row (2,12), `t = 49019 + 177147z`: buyer `231304883986 + 835884417024z`. -/
def route13r49019 : Chain :=
  ⟨⟨231304883986, 835884417024⟩, 19,
    [⟨⟨85571852059, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r49019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231304883986 835884417024 :=
  path (face J) hinv route13r49019 (by decide +kernel)

/-- Row (2,12), `t = 49121 + 177147z`: buyer `231786180370 + 835884417024z`. -/
def route13r49121 : Chain :=
  ⟨⟨231786180370, 835884417024⟩, 19,
    [⟨⟨85749908923, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1130491963, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨81395421364, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r49121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231786180370 835884417024 :=
  path (face J) hinv route13r49121 (by decide +kernel)

/-- Row (2,12), `t = 49405 + 177147z`: buyer `233126260498 + 835884417024z`. -/
def route13r49405 : Chain :=
  ⟨⟨233126260498, 835884417024⟩, 19,
    [⟨⟨43122837547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨72769788370, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r49405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233126260498 835884417024 :=
  path (face J) hinv route13r49405 (by decide +kernel)

/-- Row (2,12), `t = 49421 + 177147z`: buyer `233201757970 + 835884417024z`. -/
def route13r49421 : Chain :=
  ⟨⟨233201757970, 835884417024⟩, 19,
    [⟨⟨122838786091, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨8088150475, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨97057806283, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨10784200699, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r49421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233201757970 835884417024 :=
  path (face J) hinv route13r49421 (by decide +kernel)

/-- Row (2,12), `t = 49423 + 177147z`: buyer `233211195154 + 835884417024z`. -/
def route13r49423 : Chain :=
  ⟨⟨233211195154, 835884417024⟩, 19,
    [⟨⟨122843757115, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨32353911307, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨172554193810, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r49423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233211195154 835884417024 :=
  path (face J) hinv route13r49423 (by decide +kernel)

/-- Row (2,12), `t = 49496 + 177147z`: buyer `233555652370 + 835884417024z`. -/
def route13r49496 : Chain :=
  ⟨⟨233555652370, 835884417024⟩, 19,
    [⟨⟨197062581682, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨86404529755, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨43202264788, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨46134449812, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41008399867, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r49496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233555652370 835884417024 :=
  path (face J) hinv route13r49496 (by decide +kernel)

/-- Row (2,12), `t = 49622 + 177147z`: buyer `234150194962 + 835884417024z`. -/
def route13r49622 : Chain :=
  ⟨⟨234150194962, 835884417024⟩, 19,
    [⟨⟨43312241179, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73089407035, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨129936723058, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨41112791506, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨173248964722, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r49622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234150194962 835884417024 :=
  path (face J) hinv route13r49622 (by decide +kernel)

/-- Row (2,12), `t = 49657 + 177147z`: buyer `234315345682 + 835884417024z`. -/
def route13r49657 : Chain :=
  ⟨⟨234315345682, 835884417024⟩, 19,
    [⟨⟨23142256363, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨195042555892, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨86685580306, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r49657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234315345682 835884417024 :=
  path (face J) hinv route13r49657 (by decide +kernel)

/-- Row (2,12), `t = 49775 + 177147z`: buyer `234872139538 + 835884417024z`. -/
def route13r49775 : Chain :=
  ⟨⟨234872139538, 835884417024⟩, 19,
    [⟨⟨30929664466, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨36657380107, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨173783135323, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r49775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234872139538 835884417024 :=
  path (face J) hinv route13r49775 (by decide +kernel)

/-- Row (2,12), `t = 49889 + 177147z`: buyer `235410059026 + 835884417024z`. -/
def route13r49889 : Chain :=
  ⟨⟨235410059026, 835884417024⟩, 19,
    [⟨⟨87090572395, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨73482670459, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r49889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235410059026 835884417024 :=
  path (face J) hinv route13r49889 (by decide +kernel)

/-- Row (2,12), `t = 50000 + 177147z`: buyer `235933822738 + 835884417024z`. -/
def route13r50000 : Chain :=
  ⟨⟨235933822738, 835884417024⟩, 19,
    [⟨⟨69906317842, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨130926510226, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨43642170091, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨49097441044, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨73646162011, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r50000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235933822738 835884417024 :=
  path (face J) hinv route13r50000 (by decide +kernel)

/-- Row (2,12), `t = 50070 + 177147z`: buyer `236264124178 + 835884417024z`. -/
def route13r50070 : Chain :=
  ⟨⟨236264124178, 835884417024⟩, 19,
    [⟨⟨210012554827, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨230726683, 816293376⟩, false, 9, 9⟩,
     ⟨⟨43703267851, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨87406536052, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r50070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236264124178 835884417024 :=
  path (face J) hinv route13r50070 (by decide +kernel)

/-- Row (2,12), `t = 50093 + 177147z`: buyer `236372651794 + 835884417024z`. -/
def route13r50093 : Chain :=
  ⟨⟨236372651794, 835884417024⟩, 19,
    [⟨⟨87446686123, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨18445785355, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨49188760948, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r50093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236372651794 835884417024 :=
  path (face J) hinv route13r50093 (by decide +kernel)

/-- Row (2,12), `t = 50133 + 177147z`: buyer `236561395474 + 835884417024z`. -/
def route13r50133 : Chain :=
  ⟨⟨236561395474, 835884417024⟩, 19,
    [⟨⟨210276795979, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2734890994, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1538376148, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨730127764, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨221526171892, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r50133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236561395474 835884417024 :=
  path (face J) hinv route13r50133 (by decide +kernel)

/-- Row (2,12), `t = 50168 + 177147z`: buyer `236726546194 + 835884417024z`. -/
def route13r50168 : Chain :=
  ⟨⟨236726546194, 835884417024⟩, 19,
    [⟨⟨147787217371, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨43788805147, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r50168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236726546194 835884417024 :=
  path (face J) hinv route13r50168 (by decide +kernel)

/-- Row (2,12), `t = 50282 + 177147z`: buyer `237264465682 + 835884417024z`. -/
def route13r50282 : Chain :=
  ⟨⟨237264465682, 835884417024⟩, 19,
    [⟨⟨87776615026, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨32916230578, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨74061518932, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r50282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237264465682 835884417024 :=
  path (face J) hinv route13r50282 (by decide +kernel)

/-- Row (2,12), `t = 50359 + 177147z`: buyer `237627797266 + 835884417024z`. -/
def route13r50359 : Chain :=
  ⟨⟨237627797266, 835884417024⟩, 19,
    [⟨⟨200498453938, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨43955515252, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨197799818644, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r50359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237627797266 835884417024 :=
  path (face J) hinv route13r50359 (by decide +kernel)

/-- Row (2,12), `t = 50375 + 177147z`: buyer `237703294738 + 835884417024z`. -/
def route13r50375 : Chain :=
  ⟨⟨237703294738, 835884417024⟩, 19,
    [⟨⟨131908441492, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨43969480498, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r50375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237703294738 835884417024 :=
  path (face J) hinv route13r50375 (by decide +kernel)

/-- Row (2,12), `t = 50468 + 177147z`: buyer `238142123794 + 835884417024z`. -/
def route13r50468 : Chain :=
  ⟨⟨238142123794, 835884417024⟩, 19,
    [⟨⟨55751608306, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨13937902075, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨74335477771, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨88101306964, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r50468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238142123794 835884417024 :=
  path (face J) hinv route13r50468 (by decide +kernel)

/-- Row (2,12), `t = 50497 + 177147z`: buyer `238278962962 + 835884417024z`. -/
def route13r50497 : Chain :=
  ⟨⟨238278962962, 835884417024⟩, 19,
    [⟨⟨44075965483, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45964306, 161243136⟩, false, 13, 13⟩,
     ⟨⟨20918866420, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨223134575284, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r50497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238278962962 835884417024 :=
  path (face J) hinv route13r50497 (by decide +kernel)

/-- Row (2,12), `t = 50566 + 177147z`: buyer `238604545810 + 835884417024z`. -/
def route13r50566 : Chain :=
  ⟨⟨238604545810, 835884417024⟩, 19,
    [⟨⟨6206651803, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨176544762418, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r50566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238604545810 835884417024 :=
  path (face J) hinv route13r50566 (by decide +kernel)

/-- Row (2,12), `t = 50579 + 177147z`: buyer `238665887506 + 835884417024z`. -/
def route13r50579 : Chain :=
  ⟨⟨238665887506, 835884417024⟩, 19,
    [⟨⟨44147537362, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨49665979531, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨83811340468, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r50579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238665887506 835884417024 :=
  path (face J) hinv route13r50579 (by decide +kernel)

/-- Row (2,12), `t = 50609 + 177147z`: buyer `238807445266 + 835884417024z`. -/
def route13r50609 : Chain :=
  ⟨⟨238807445266, 835884417024⟩, 19,
    [⟨⟨44173722196, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨132521166676, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨29850930676, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨27953683579, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r50609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238807445266 835884417024 :=
  path (face J) hinv route13r50609 (by decide +kernel)

/-- Row (2,12), `t = 50648 + 177147z`: buyer `238991470354 + 835884417024z`. -/
def route13r50648 : Chain :=
  ⟨⟨238991470354, 835884417024⟩, 19,
    [⟨⟨9325074898, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨44207762482, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r50648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238991470354 835884417024 :=
  path (face J) hinv route13r50648 (by decide +kernel)

/-- Row (2,12), `t = 50741 + 177147z`: buyer `239430299410 + 835884417024z`. -/
def route13r50741 : Chain :=
  ⟨⟨239430299410, 835884417024⟩, 19,
    [⟨⟨99650104795, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨66433403188, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨5536116955, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨88577870932, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r50741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239430299410 835884417024 :=
  path (face J) hinv route13r50741 (by decide +kernel)

/-- Row (2,12), `t = 50899 + 177147z`: buyer `240175836946 + 835884417024z`. -/
def route13r50899 : Chain :=
  ⟨⟨240175836946, 835884417024⟩, 19,
    [⟨⟨88853684500, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5553355348, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1111925170, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨133280526763, 463856467968⟩, true, 34, 34⟩], 19⟩

theorem row13r50899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240175836946 835884417024 :=
  path (face J) hinv route13r50899 (by decide +kernel)

/-- Row (2,12), `t = 50909 + 177147z`: buyer `240223022866 + 835884417024z`. -/
def route13r50909 : Chain :=
  ⟨⟨240223022866, 835884417024⟩, 19,
    [⟨⟨142354383922, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨92678635, 322486272⟩, true, 14, 14⟩,
     ⟨⟨177742282132, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r50909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240223022866 835884417024 :=
  path (face J) hinv route13r50909 (by decide +kernel)

/-- Row (2,12), `t = 50969 + 177147z`: buyer `240506138386 + 835884417024z`. -/
def route13r50969 : Chain :=
  ⟨⟨240506138386, 835884417024⟩, 19,
    [⟨⟨22243970098, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨150146798347, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨225220197259, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r50969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240506138386 835884417024 :=
  path (face J) hinv route13r50969 (by decide +kernel)

/-- Row (2,12), `t = 50999 + 177147z`: buyer `240647696146 + 835884417024z`. -/
def route13r50999 : Chain :=
  ⟨⟨240647696146, 835884417024⟩, 19,
    [⟨⟨84507284242, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨89028250219, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨89028250066, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r50999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240647696146 835884417024 :=
  path (face J) hinv route13r50999 (by decide +kernel)

/-- Row (2,12), `t = 51043 + 177147z`: buyer `240855314194 + 835884417024z`. -/
def route13r51043 : Chain :=
  ⟨⟨240855314194, 835884417024⟩, 19,
    [⟨⟨225547180363, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨178210117819, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r51043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240855314194 835884417024 :=
  path (face J) hinv route13r51043 (by decide +kernel)

/-- Row (2,12), `t = 51157 + 177147z`: buyer `241393233682 + 835884417024z`. -/
def route13r51157 : Chain :=
  ⟨⟨241393233682, 835884417024⟩, 19,
    [⟨⟨203675540914, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨84769091659, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨11163007954, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨89304063643, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r51157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241393233682 835884417024 :=
  path (face J) hinv route13r51157 (by decide +kernel)

/-- Row (2,12), `t = 51385 + 177147z`: buyer `242469072658 + 835884417024z`. -/
def route13r51385 : Chain :=
  ⟨⟨242469072658, 835884417024⟩, 19,
    [⟨⟨75686124178, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨179404146226, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨75686124187, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r51385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 242469072658 835884417024 :=
  path (face J) hinv route13r51385 (by decide +kernel)

/-- Row (2,12), `t = 51412 + 177147z`: buyer `242596474642 + 835884417024z`. -/
def route13r51412 : Chain :=
  ⟨⟨242596474642, 835884417024⟩, 19,
    [⟨⟨89749205803, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨127787443444, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨19189760203, 66119763456⟩, true, 9, 9⟩,
     ⟨⟨25241964139, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨89749205812, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r51412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 242596474642 835884417024 :=
  path (face J) hinv route13r51412 (by decide +kernel)

/-- Row (2,12), `t = 51510 + 177147z`: buyer `243058896658 + 835884417024z`. -/
def route13r51510 : Chain :=
  ⟨⟨243058896658, 835884417024⟩, 19,
    [⟨⟨216052352587, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨28451338642, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨89920280107, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨179840560114, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r51510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243058896658 835884417024 :=
  path (face J) hinv route13r51510 (by decide +kernel)

/-- Row (2,12), `t = 51566 + 177147z`: buyer `243323137810 + 835884417024z`. -/
def route13r51566 : Chain :=
  ⟨⟨243323137810, 835884417024⟩, 19,
    [⟨⟨180036073531, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨56964538891, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨227858155570, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r51566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243323137810 835884417024 :=
  path (face J) hinv route13r51566 (by decide +kernel)

/-- Row (2,12), `t = 51626 + 177147z`: buyer `243606253330 + 835884417024z`. -/
def route13r51626 : Chain :=
  ⟨⟨243606253330, 835884417024⟩, 19,
    [⟨⟨171092457748, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨180245552203, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r51626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243606253330 835884417024 :=
  path (face J) hinv route13r51626 (by decide +kernel)

/-- Row (2,12), `t = 51779 + 177147z`: buyer `244328197906 + 835884417024z`. -/
def route13r51779 : Chain :=
  ⟨⟨244328197906, 835884417024⟩, 19,
    [⟨⟨206151916978, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨180779722795, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨10724968882, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨180779722804, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r51779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244328197906 835884417024 :=
  path (face J) hinv route13r51779 (by decide +kernel)

/-- Row (2,12), `t = 51862 + 177147z`: buyer `244719841042 + 835884417024z`. -/
def route13r51862 : Chain :=
  ⟨⟨244719841042, 835884417024⟩, 19,
    [⟨⟨181069501627, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r51862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244719841042 835884417024 :=
  path (face J) hinv route13r51862 (by decide +kernel)

/-- Row (2,12), `t = 52022 + 177147z`: buyer `245474815762 + 835884417024z`. -/
def route13r52022 : Chain :=
  ⟨⟨245474815762, 835884417024⟩, 19,
    [⟨⟨207119375794, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨90814055698, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨45407027899, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76624359499, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r52022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245474815762 835884417024 :=
  path (face J) hinv route13r52022 (by decide +kernel)

/-- Row (2,12), `t = 52037 + 177147z`: buyer `245545594642 + 835884417024z`. -/
def route13r52037 : Chain :=
  ⟨⟨245545594642, 835884417024⟩, 19,
    [⟨⟨90840240532, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨86227259572, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r52037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245545594642 835884417024 :=
  path (face J) hinv route13r52037 (by decide +kernel)

/-- Row (2,12), `t = 52052 + 177147z`: buyer `245616373522 + 835884417024z`. -/
def route13r52052 : Chain :=
  ⟨⟨245616373522, 835884417024⟩, 19,
    [⟨⟨72775221778, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨115002819595, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨181732850731, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨181732850740, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r52052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245616373522 835884417024 :=
  path (face J) hinv route13r52052 (by decide +kernel)

/-- Row (2,12), `t = 52061 + 177147z`: buyer `245658840850 + 835884417024z`. -/
def route13r52061 : Chain :=
  ⟨⟨245658840850, 835884417024⟩, 19,
    [⟨⟨97050406258, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨57511351828, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨181764272539, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r52061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245658840850 835884417024 :=
  path (face J) hinv route13r52061 (by decide +kernel)

/-- Row (2,12), `t = 52334 + 177147z`: buyer `246947016466 + 835884417024z`. -/
def route13r52334 : Chain :=
  ⟨⟨246947016466, 835884417024⟩, 19,
    [⟨⟨182717400466, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨102778537492, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨182717400475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r52334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246947016466 835884417024 :=
  path (face J) hinv route13r52334 (by decide +kernel)

/-- Row (2,12), `t = 52602 + 177147z`: buyer `248211599122 + 835884417024z`. -/
def route13r52602 : Chain :=
  ⟨⟨248211599122, 835884417024⟩, 19,
    [⟨⟨209428536754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨58108979764, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨183653071858, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r52602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248211599122 835884417024 :=
  path (face J) hinv route13r52602 (by decide +kernel)

/-- Row (2,12), `t = 52726 + 177147z`: buyer `248796704530 + 835884417024z`. -/
def route13r52726 : Chain :=
  ⟨⟨248796704530, 835884417024⟩, 19,
    [⟨⟨92042997211, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6143128507, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨155322557803, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r52726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248796704530 835884417024 :=
  path (face J) hinv route13r52726 (by decide +kernel)

/-- Row (2,12), `t = 52754 + 177147z`: buyer `248928825106 + 835884417024z`. -/
def route13r52754 : Chain :=
  ⟨⟨248928825106, 835884417024⟩, 19,
    [⟨⟨73756688914, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨207206720011, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨34534453339, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨58276889812, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨92091875572, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r52754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248928825106 835884417024 :=
  path (face J) hinv route13r52754 (by decide +kernel)

/-- Row (2,12), `t = 52922 + 177147z`: buyer `249721548562 + 835884417024z`. -/
def route13r52922 : Chain :=
  ⟨⟨249721548562, 835884417024⟩, 19,
    [⟨⟨25983322228, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨184770291412, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r52922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 249721548562 835884417024 :=
  path (face J) hinv route13r52922 (by decide +kernel)

/-- Row (2,12), `t = 53012 + 177147z`: buyer `250146221842 + 835884417024z`. -/
def route13r53012 : Chain :=
  ⟨⟨250146221842, 835884417024⟩, 19,
    [⟨⟨78082527403, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨9760315924, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨92542254706, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r53012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250146221842 835884417024 :=
  path (face J) hinv route13r53012 (by decide +kernel)

/-- Row (2,12), `t = 53081 + 177147z`: buyer `250471804690 + 835884417024z`. -/
def route13r53081 : Chain :=
  ⟨⟨250471804690, 835884417024⟩, 19,
    [⟨⟨65967882715, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨185325409108, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨23165676235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨58638117970, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r53081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250471804690 835884417024 :=
  path (face J) hinv route13r53081 (by decide +kernel)

/-- Row (2,12), `t = 53102 + 177147z`: buyer `250570895122 + 835884417024z`. -/
def route13r53102 : Chain :=
  ⟨⟨250570895122, 835884417024⟩, 19,
    [⟨⟨211419192754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨46349681851, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r53102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250570895122 835884417024 :=
  path (face J) hinv route13r53102 (by decide +kernel)

/-- Row (2,12), `t = 53167 + 177147z`: buyer `250877603602 + 835884417024z`. -/
def route13r53167 : Chain :=
  ⟨⟨250877603602, 835884417024⟩, 19,
    [⟨⟨104414435218, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨176199359410, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨185625662635, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r53167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250877603602 835884417024 :=
  path (face J) hinv route13r53167 (by decide +kernel)

/-- Row (2,12), `t = 53170 + 177147z`: buyer `250891759378 + 835884417024z`. -/
def route13r53170 : Chain :=
  ⟨⟨250891759378, 835884417024⟩, 19,
    [⟨⟨92818068283, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨234945735346, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r53170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250891759378 835884417024 :=
  path (face J) hinv route13r53170 (by decide +kernel)

/-- Row (2,12), `t = 53204 + 177147z`: buyer `251052191506 + 835884417024z`. -/
def route13r53204 : Chain :=
  ⟨⟨251052191506, 835884417024⟩, 19,
    [⟨⟨37192917259, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨181401211, 603979776⟩, true, 26, 26⟩,
     ⟨⟨46438710292, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨185754841147, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r53204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251052191506 835884417024 :=
  path (face J) hinv route13r53204 (by decide +kernel)

/-- Row (2,12), `t = 53318 + 177147z`: buyer `251590110994 + 835884417024z`. -/
def route13r53318 : Chain :=
  ⟨⟨251590110994, 835884417024⟩, 19,
    [⟨⟨235599701554, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨93076425307, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r53318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251590110994 835884417024 :=
  path (face J) hinv route13r53318 (by decide +kernel)

/-- Row (2,12), `t = 53378 + 177147z`: buyer `251873226514 + 835884417024z`. -/
def route13r53378 : Chain :=
  ⟨⟨251873226514, 835884417024⟩, 19,
    [⟨⟨19655401915, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨139771746964, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨46590582322, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨78621607666, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r53378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251873226514 835884417024 :=
  path (face J) hinv route13r53378 (by decide +kernel)

/-- Row (2,12), `t = 53403 + 177147z`: buyer `251991191314 + 835884417024z`. -/
def route13r53403 : Chain :=
  ⟨⟨251991191314, 835884417024⟩, 19,
    [⟨⟨157316860171, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨186449612059, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r53403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251991191314 835884417024 :=
  path (face J) hinv route13r53403 (by decide +kernel)

/-- Row (2,12), `t = 53477 + 177147z`: buyer `252340367122 + 835884417024z`. -/
def route13r53477 : Chain :=
  ⟨⟨252340367122, 835884417024⟩, 19,
    [⟨⟨186707969074, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1557656587, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨186707969083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r53477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252340367122 835884417024 :=
  path (face J) hinv route13r53477 (by decide +kernel)

/-- Row (2,12), `t = 53546 + 177147z`: buyer `252665949970 + 835884417024z`. -/
def route13r53546 : Chain :=
  ⟨⟨252665949970, 835884417024⟩, 19,
    [⟨⟨133091529202, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨93474434260, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨186948869554, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨46737217387, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252665949970 835884417024 :=
  path (face J) hinv route13r53546 (by decide +kernel)

/-- Row (2,12), `t = 53614 + 177147z`: buyer `252986814226 + 835884417024z`. -/
def route13r53614 : Chain :=
  ⟨⟨252986814226, 835884417024⟩, 19,
    [⟨⟨93593139346, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨66630272059, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r53614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252986814226 835884417024 :=
  path (face J) hinv route13r53614 (by decide +kernel)

/-- Row (2,12), `t = 53831 + 177147z`: buyer `254010748690 + 835884417024z`. -/
def route13r53831 : Chain :=
  ⟨⟨254010748690, 835884417024⟩, 19,
    [⟨⟨214321569202, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨23492986651, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r53831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254010748690 835884417024 :=
  path (face J) hinv route13r53831 (by decide +kernel)

/-- Row (2,12), `t = 53878 + 177147z`: buyer `254232522514 + 835884417024z`. -/
def route13r53878 : Chain :=
  ⟨⟨254232522514, 835884417024⟩, 19,
    [⟨⟨141080988619, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨119037084148, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨47026996210, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254232522514 835884417024 :=
  path (face J) hinv route13r53878 (by decide +kernel)

/-- Row (2,12), `t = 53995 + 177147z`: buyer `254784597778 + 835884417024z`. -/
def route13r53995 : Chain :=
  ⟨⟨254784597778, 835884417024⟩, 19,
    [⟨⟨238591155115, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨44735841586, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨188516468242, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r53995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254784597778 835884417024 :=
  path (face J) hinv route13r53995 (by decide +kernel)

/-- Row (2,12), `t = 54032 + 177147z`: buyer `254959185682 + 835884417024z`. -/
def route13r54032 : Chain :=
  ⟨⟨254959185682, 835884417024⟩, 19,
    [⟨⟨134299488754, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨35371058635, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨23580705844, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r54032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254959185682 835884417024 :=
  path (face J) hinv route13r54032 (by decide +kernel)

/-- Row (2,12), `t = 54060 + 177147z`: buyer `255091306258 + 835884417024z`. -/
def route13r54060 : Chain :=
  ⟨⟨255091306258, 835884417024⟩, 19,
    [⟨⟨159252246667, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨159252246676, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨188743403467, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨89579388754, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r54060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255091306258 835884417024 :=
  path (face J) hinv route13r54060 (by decide +kernel)

/-- Row (2,12), `t = 54236 + 177147z`: buyer `255921778450 + 835884417024z`. -/
def route13r54236 : Chain :=
  ⟨⟨255921778450, 835884417024⟩, 19,
    [⟨⟨119828029780, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨189357874219, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r54236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255921778450 835884417024 :=
  path (face J) hinv route13r54236 (by decide +kernel)

/-- Row (2,12), `t = 54305 + 177147z`: buyer `256247361298 + 835884417024z`. -/
def route13r54305 : Chain :=
  ⟨⟨256247361298, 835884417024⟩, 19,
    [⟨⟨239960949211, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨106649310763, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨3749389867, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23699846836, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r54305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256247361298 835884417024 :=
  path (face J) hinv route13r54305 (by decide +kernel)

/-- Row (2,12), `t = 54509 + 177147z`: buyer `257209954066 + 835884417024z`. -/
def route13r54509 : Chain :=
  ⟨⟨257209954066, 835884417024⟩, 19,
    [⟨⟨90323385787, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨190311002155, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r54509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257209954066 835884417024 :=
  path (face J) hinv route13r54509 (by decide +kernel)

/-- Row (2,12), `t = 54537 + 177147z`: buyer `257342074642 + 835884417024z`. -/
def route13r54537 : Chain :=
  ⟨⟨257342074642, 835884417024⟩, 19,
    [⟨⟨217132375474, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨190408758859, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨627567931, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨190408758868, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r54537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257342074642 835884417024 :=
  path (face J) hinv route13r54537 (by decide +kernel)

/-- Row (2,12), `t = 54560 + 177147z`: buyer `257450602258 + 835884417024z`. -/
def route13r54560 : Chain :=
  ⟨⟨257450602258, 835884417024⟩, 19,
    [⟨⟨190489059019, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r54560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257450602258 835884417024 :=
  path (face J) hinv route13r54560 (by decide +kernel)

/-- Row (2,12), `t = 54704 + 177147z`: buyer `258130079506 + 835884417024z`. -/
def route13r54704 : Chain :=
  ⟨⟨258130079506, 835884417024⟩, 19,
    [⟨⟨217797254578, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨214865783794, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨419659732, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨47747951956, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258130079506 835884417024 :=
  path (face J) hinv route13r54704 (by decide +kernel)

/-- Row (2,12), `t = 54767 + 177147z`: buyer `258427350802 + 835884417024z`. -/
def route13r54767 : Chain :=
  ⟨⟨258427350802, 835884417024⟩, 19,
    [⟨⟨136126341163, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨17926102450, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨95605880212, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r54767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258427350802 835884417024 :=
  path (face J) hinv route13r54767 (by decide +kernel)

/-- Row (2,12), `t = 54785 + 177147z`: buyer `258512285458 + 835884417024z`. -/
def route13r54785 : Chain :=
  ⟨⟨258512285458, 835884417024⟩, 19,
    [⟨⟨218119740850, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨34042770100, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨143455952404, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨95637302011, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r54785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258512285458 835884417024 :=
  path (face J) hinv route13r54785 (by decide +kernel)

/-- Row (2,12), `t = 54866 + 177147z`: buyer `258894491410 + 835884417024z`. -/
def route13r54866 : Chain :=
  ⟨⟨258894491410, 835884417024⟩, 19,
    [⟨⟨191557400212, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨3788122411, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨107751037627, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r54866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258894491410 835884417024 :=
  path (face J) hinv route13r54866 (by decide +kernel)

/-- Row (2,12), `t = 55060 + 177147z`: buyer `259809898258 + 835884417024z`. -/
def route13r55060 : Chain :=
  ⟨⟨259809898258, 835884417024⟩, 19,
    [⟨⟨192234714580, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨96117357268, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨121648530322, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r55060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259809898258 835884417024 :=
  path (face J) hinv route13r55060 (by decide +kernel)

/-- Row (2,12), `t = 55064 + 177147z`: buyer `259828772626 + 835884417024z`. -/
def route13r55064 : Chain :=
  ⟨⟨259828772626, 835884417024⟩, 19,
    [⟨⟨219230526898, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨68432269330, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨60828683698, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨192248679826, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r55064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259828772626 835884417024 :=
  path (face J) hinv route13r55064 (by decide +kernel)

/-- Row (2,12), `t = 55180 + 177147z`: buyer `260376129298 + 835884417024z`. -/
def route13r55180 : Chain :=
  ⟨⟨260376129298, 835884417024⟩, 19,
    [⟨⟨192653671915, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r55180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260376129298 835884417024 :=
  path (face J) hinv route13r55180 (by decide +kernel)

/-- Row (2,12), `t = 55208 + 177147z`: buyer `260508249874 + 835884417024z`. -/
def route13r55208 : Chain :=
  ⟨⟨260508249874, 835884417024⟩, 19,
    [⟨⟨219803835826, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨192751428619, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨192751428628, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r55208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260508249874 835884417024 :=
  path (face J) hinv route13r55208 (by decide +kernel)

/-- Row (2,12), `t = 55298 + 177147z`: buyer `260932923154 + 835884417024z`. -/
def route13r55298 : Chain :=
  ⟨⟨260932923154, 835884417024⟩, 19,
    [⟨⟨137446148818, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨565622011, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2147596075, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨96532823314, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r55298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260932923154 835884417024 :=
  path (face J) hinv route13r55298 (by decide +kernel)

/-- Row (2,12), `t = 55337 + 177147z`: buyer `261116948242 + 835884417024z`. -/
def route13r55337 : Chain :=
  ⟨⟨261116948242, 835884417024⟩, 19,
    [⟨⟨154735969330, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨13584502036, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨424515691, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨193201807762, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r55337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261116948242 835884417024 :=
  path (face J) hinv route13r55337 (by decide +kernel)

/-- Row (2,12), `t = 55415 + 177147z`: buyer `261484998418 + 835884417024z`. -/
def route13r55415 : Chain :=
  ⟨⟨261484998418, 835884417024⟩, 19,
    [⟨⟨96737065012, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨45912317716, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨755758315, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨163243797211, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r55415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261484998418 835884417024 :=
  path (face J) hinv route13r55415 (by decide +kernel)

/-- Row (2,12), `t = 55559 + 177147z`: buyer `262164475666 + 835884417024z`. -/
def route13r55559 : Chain :=
  ⟨⟨262164475666, 835884417024⟩, 19,
    [⟨⟨221201276338, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨184126490443, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨40916997883, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨48494219707, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r55559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262164475666 835884417024 :=
  path (face J) hinv route13r55559 (by decide +kernel)

/-- Row (2,12), `t = 55589 + 177147z`: buyer `262306033426 + 835884417024z`. -/
def route13r55589 : Chain :=
  ⟨⟨262306033426, 835884417024⟩, 19,
    [⟨⟨77720306194, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨72780606802, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨48520404532, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1516262644, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨163756365490, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨72780606811, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r55589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262306033426 835884417024 :=
  path (face J) hinv route13r55589 (by decide +kernel)

/-- Row (2,12), `t = 55652 + 177147z`: buyer `262603304722 + 835884417024z`. -/
def route13r55652 : Chain :=
  ⟨⟨262603304722, 835884417024⟩, 19,
    [⟨⟨122956462738, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨15369557842, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨218589267115, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨194301570763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r55652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262603304722 835884417024 :=
  path (face J) hinv route13r55652 (by decide +kernel)

/-- Row (2,12), `t = 55711 + 177147z`: buyer `262881701650 + 835884417024z`. -/
def route13r55711 : Chain :=
  ⟨⟨262881701650, 835884417024⟩, 19,
    [⟨⟨69236332939, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨145880668594, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨97253779060, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r55711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262881701650 835884417024 :=
  path (face J) hinv route13r55711 (by decide +kernel)

/-- Row (2,12), `t = 55925 + 177147z`: buyer `263891480338 + 835884417024z`. -/
def route13r55925 : Chain :=
  ⟨⟨263891480338, 835884417024⟩, 19,
    [⟨⟨146441024020, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨195254698699, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r55925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263891480338 835884417024 :=
  path (face J) hinv route13r55925 (by decide +kernel)

/-- Row (2,12), `t = 56002 + 177147z`: buyer `264254811922 + 835884417024z`. -/
def route13r56002 : Chain :=
  ⟨⟨264254811922, 835884417024⟩, 19,
    [⟨⟨15466216699, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨97761764818, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨97761764827, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r56002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 264254811922 835884417024 :=
  path (face J) hinv route13r56002 (by decide +kernel)

/-- Row (2,12), `t = 56351 + 177147z`: buyer `265901600530 + 835884417024z`. -/
def route13r56351 : Chain :=
  ⟨⟨265901600530, 835884417024⟩, 19,
    [⟨⟨224354475442, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨196741997227, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨196741997236, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r56351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265901600530 835884417024 :=
  path (face J) hinv route13r56351 (by decide +kernel)

/-- Row (2,12), `t = 56411 + 177147z`: buyer `266184716050 + 835884417024z`. -/
def route13r56411 : Chain :=
  ⟨⟨266184716050, 835884417024⟩, 19,
    [⟨⟨196951475899, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨10386112987, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨93475016884, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r56411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 266184716050 835884417024 :=
  path (face J) hinv route13r56411 (by decide +kernel)

/-- Row (2,12), `t = 56786 + 177147z`: buyer `267954188050 + 835884417024z`. -/
def route13r56786 : Chain :=
  ⟨⟨267954188050, 835884417024⟩, 19,
    [⟨⟨49565179387, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨47048197618, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨55760826772, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨47048197627, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r56786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267954188050 835884417024 :=
  path (face J) hinv route13r56786 (by decide +kernel)

/-- Row (2,12), `t = 57151 + 177147z`: buyer `269676474130 + 835884417024z`. -/
def route13r57151 : Chain :=
  ⟨⟨269676474130, 835884417024⟩, 19,
    [⟨⟨49883761531, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨78031387, 241864704⟩, true, 12, 12⟩,
     ⟨⟨199535046130, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r57151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269676474130 835884417024 :=
  path (face J) hinv route13r57151 (by decide +kernel)

/-- Row (2,12), `t = 57170 + 177147z`: buyer `269766127378 + 835884417024z`. -/
def route13r57170 : Chain :=
  ⟨⟨269766127378, 835884417024⟩, 19,
    [⟨⟨199601381035, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨31577562235, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r57170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269766127378 835884417024 :=
  path (face J) hinv route13r57170 (by decide +kernel)

/-- Row (2,12), `t = 57372 + 177147z`: buyer `270719282962 + 835884417024z`. -/
def route13r57372 : Chain :=
  ⟨⟨270719282962, 835884417024⟩, 19,
    [⟨⟨228419394994, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨100153312939, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨190134805042, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r57372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270719282962 835884417024 :=
  path (face J) hinv route13r57372 (by decide +kernel)

/-- Row (2,12), `t = 57494 + 177147z`: buyer `271294951186 + 835884417024z`. -/
def route13r57494 : Chain :=
  ⟨⟨271294951186, 835884417024⟩, 19,
    [⟨⟨228905115058, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨71452168210, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨6272892667, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨200732565844, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r57494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271294951186 835884417024 :=
  path (face J) hinv route13r57494 (by decide +kernel)

/-- Row (2,12), `t = 57540 + 177147z`: buyer `271512006418 + 835884417024z`. -/
def route13r57540 : Chain :=
  ⟨⟨271512006418, 835884417024⟩, 19,
    [⟨⟨28250601490, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨200893166155, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r57540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271512006418 835884417024 :=
  path (face J) hinv route13r57540 (by decide +kernel)

/-- Row (2,12), `t = 57716 + 177147z`: buyer `272342478610 + 835884417024z`. -/
def route13r57716 : Chain :=
  ⟨⟨272342478610, 835884417024⟩, 19,
    [⟨⟨113348045755, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨113348045746, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨42505517170, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨201507636916, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r57716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272342478610 835884417024 :=
  path (face J) hinv route13r57716 (by decide +kernel)

/-- Row (2,12), `t = 57827 + 177147z`: buyer `272866242322 + 835884417024z`. -/
def route13r57827 : Chain :=
  ⟨⟨272866242322, 835884417024⟩, 19,
    [⟨⟨47910670804, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨71866006228, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨136433121202, 417942208512⟩, true, 18, 18⟩,
     ⟨⟨201895172443, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r57827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272866242322 835884417024 :=
  path (face J) hinv route13r57827 (by decide +kernel)

/-- Row (2,12), `t = 57890 + 177147z`: buyer `273163513618 + 835884417024z`. -/
def route13r57890 : Chain :=
  ⟨⟨273163513618, 835884417024⟩, 19,
    [⟨⟨71944299883, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨101057562523, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r57890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273163513618 835884417024 :=
  path (face J) hinv route13r57890 (by decide +kernel)

/-- Row (2,12), `t = 57938 + 177147z`: buyer `273390006034 + 835884417024z`. -/
def route13r57938 : Chain :=
  ⟨⟨273390006034, 835884417024⟩, 19,
    [⟨⟨48002634802, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨75856015531, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨10125555787, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨202282707979, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r57938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273390006034 835884417024 :=
  path (face J) hinv route13r57938 (by decide +kernel)

/-- Row (2,12), `t = 57989 + 177147z`: buyer `273630654226 + 835884417024z`. -/
def route13r57989 : Chain :=
  ⟨⟨273630654226, 835884417024⟩, 19,
    [⟨⟨202460764843, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r57989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273630654226 835884417024 :=
  path (face J) hinv route13r57989 (by decide +kernel)

/-- Row (2,12), `t = 58683 + 177147z`: buyer `276905357074 + 835884417024z`. -/
def route13r58683 : Chain :=
  ⟨⟨276905357074, 835884417024⟩, 19,
    [⟨⟨204883734763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r58683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276905357074 835884417024 :=
  path (face J) hinv route13r58683 (by decide +kernel)

/-- Row (2,12), `t = 58880 + 177147z`: buyer `277834919698 + 835884417024z`. -/
def route13r58880 : Chain :=
  ⟨⟨277834919698, 835884417024⟩, 19,
    [⟨⟨97566172075, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨4818082555, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨32522057371, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨102785761522, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r58880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277834919698 835884417024 :=
  path (face J) hinv route13r58880 (by decide +kernel)

/-- Row (2,12), `t = 59007 + 177147z`: buyer `278434180882 + 835884417024z`. -/
def route13r59007 : Chain :=
  ⟨⟨278434180882, 835884417024⟩, 19,
    [⟨⟨247497049675, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨206014919563, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r59007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278434180882 835884417024 :=
  path (face J) hinv route13r59007 (by decide +kernel)

/-- Row (2,12), `t = 59062 + 177147z`: buyer `278693703442 + 835884417024z`. -/
def route13r59062 : Chain :=
  ⟨⟨278693703442, 835884417024⟩, 19,
    [⟨⟨235147812274, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨195735495412, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨19331900722, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨51551735419, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r59062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278693703442 835884417024 :=
  path (face J) hinv route13r59062 (by decide +kernel)

/-- Row (2,12), `t = 59072 + 177147z`: buyer `278740889362 + 835884417024z`. -/
def route13r59072 : Chain :=
  ⟨⟨278740889362, 835884417024⟩, 19,
    [⟨⟨82589893138, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨206241854770, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨77340695563, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨14501380402, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨58005521659, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r59072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278740889362 835884417024 :=
  path (face J) hinv route13r59072 (by decide +kernel)

/-- Row (2,12), `t = 59081 + 177147z`: buyer `278783356690 + 835884417024z`. -/
def route13r59081 : Chain :=
  ⟨⟨278783356690, 835884417024⟩, 19,
    [⟨⟨55068317371, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨206273276587, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278783356690 835884417024 :=
  path (face J) hinv route13r59081 (by decide +kernel)

/-- Row (2,12), `t = 59123 + 177147z`: buyer `278981537554 + 835884417024z`. -/
def route13r59123 : Chain :=
  ⟨⟨278981537554, 835884417024⟩, 19,
    [⟨⟨206419911643, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5442712507, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨18369154738, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨38703733435, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r59123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278981537554 835884417024 :=
  path (face J) hinv route13r59123 (by decide +kernel)

/-- Row (2,12), `t = 59153 + 177147z`: buyer `279123095314 + 835884417024z`. -/
def route13r59153 : Chain :=
  ⟨⟨279123095314, 835884417024⟩, 19,
    [⟨⟨103262325490, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r59153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279123095314 835884417024 :=
  path (face J) hinv route13r59153 (by decide +kernel)

/-- Row (2,12), `t = 59234 + 177147z`: buyer `279505301266 + 835884417024z`. -/
def route13r59234 : Chain :=
  ⟨⟨279505301266, 835884417024⟩, 19,
    [⟨⟨29082297259, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨65435168827, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨103403723572, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨206807447188, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279505301266 835884417024 :=
  path (face J) hinv route13r59234 (by decide +kernel)

/-- Row (2,12), `t = 59308 + 177147z`: buyer `279854477074 + 835884417024z`. -/
def route13r59308 : Chain :=
  ⟨⟨279854477074, 835884417024⟩, 19,
    [⟨⟨98275371922, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨38824838290, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨207065804212, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279854477074 835884417024 :=
  path (face J) hinv route13r59308 (by decide +kernel)

/-- Row (2,12), `t = 59317 + 177147z`: buyer `279896944402 + 835884417024z`. -/
def route13r59317 : Chain :=
  ⟨⟨279896944402, 835884417024⟩, 19,
    [⟨⟨236163046834, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨73717713748, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨24572571211, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨207097226011, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r59317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279896944402 835884417024 :=
  path (face J) hinv route13r59317 (by decide +kernel)

/-- Row (2,12), `t = 59375 + 177147z`: buyer `280170622738 + 835884417024z`. -/
def route13r59375 : Chain :=
  ⟨⟨280170622738, 835884417024⟩, 19,
    [⟨⟨236393962930, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨12956232628, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7287880843, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨18447448411, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨233212187314, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r59375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280170622738 835884417024 :=
  path (face J) hinv route13r59375 (by decide +kernel)

/-- Row (2,12), `t = 59519 + 177147z`: buyer `280850099986 + 835884417024z`. -/
def route13r59519 : Chain :=
  ⟨⟨280850099986, 835884417024⟩, 19,
    [⟨⟨133294090420, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨155851853140, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨58444446484, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨131500000468, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨36984375307, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨51950617714, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r59519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280850099986 835884417024 :=
  path (face J) hinv route13r59519 (by decide +kernel)

/-- Row (2,12), `t = 59590 + 177147z`: buyer `281185120018 + 835884417024z`. -/
def route13r59590 : Chain :=
  ⟨⟨281185120018, 835884417024⟩, 19,
    [⟨⟨208050353947, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281185120018 835884417024 :=
  path (face J) hinv route13r59590 (by decide +kernel)

/-- Row (2,12), `t = 59683 + 177147z`: buyer `281623949074 + 835884417024z`. -/
def route13r59683 : Chain :=
  ⟨⟨281623949074, 835884417024⟩, 19,
    [⟨⟨208375045867, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨13907355508, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9767580274, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨263724667444, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r59683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281623949074 835884417024 :=
  path (face J) hinv route13r59683 (by decide +kernel)

/-- Row (2,12), `t = 59791 + 177147z`: buyer `282133557010 + 835884417024z`. -/
def route13r59791 : Chain :=
  ⟨⟨282133557010, 835884417024⟩, 19,
    [⟨⟨264201886027, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨29355765067, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨132100942996, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨5224695499, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨26094013435, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r59791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282133557010 835884417024 :=
  path (face J) hinv route13r59791 (by decide +kernel)

/-- Row (2,12), `t = 59854 + 177147z`: buyer `282430828306 + 835884417024z`. -/
def route13r59854 : Chain :=
  ⟨⟨282430828306, 835884417024⟩, 19,
    [⟨⟨117546783796, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨208972060084, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282430828306 835884417024 :=
  path (face J) hinv route13r59854 (by decide +kernel)

/-- Row (2,12), `t = 59951 + 177147z`: buyer `282888531730 + 835884417024z`. -/
def route13r59951 : Chain :=
  ⟨⟨282888531730, 835884417024⟩, 19,
    [⟨⟨238687198642, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨156983037940, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨209310717259, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r59951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282888531730 835884417024 :=
  path (face J) hinv route13r59951 (by decide +kernel)

/-- Row (2,12), `t = 60127 + 177147z`: buyer `283719003922 + 835884417024z`. -/
def route13r60127 : Chain :=
  ⟨⟨283719003922, 835884417024⟩, 19,
    [⟨⟨26240648500, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨66421641547, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨118082918260, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r60127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283719003922 835884417024 :=
  path (face J) hinv route13r60127 (by decide +kernel)

/-- Row (2,12), `t = 60268 + 177147z`: buyer `284384325394 + 835884417024z`. -/
def route13r60268 : Chain :=
  ⟨⟨284384325394, 835884417024⟩, 19,
    [⟨⟨6241631284, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨105208731442, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r60268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284384325394 835884417024 :=
  path (face J) hinv route13r60268 (by decide +kernel)

/-- Row (2,12), `t = 60356 + 177147z`: buyer `284799561490 + 835884417024z`. -/
def route13r60356 : Chain :=
  ⟨⟨284799561490, 835884417024⟩, 19,
    [⟨⟨150017876011, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨411571675, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨308678770, 905969664⟩, false, 25, 25⟩,
     ⟨⟨4938860116, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨118532642770, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r60356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284799561490 835884417024 :=
  path (face J) hinv route13r60356 (by decide +kernel)

/-- Row (2,12), `t = 60449 + 177147z`: buyer `285238390546 + 835884417024z`. -/
def route13r60449 : Chain :=
  ⟨⟨285238390546, 835884417024⟩, 19,
    [⟨⟨84515078674, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨105524695090, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨880365403, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨50083009588, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r60449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285238390546 835884417024 :=
  path (face J) hinv route13r60449 (by decide +kernel)

/-- Row (2,12), `t = 60451 + 177147z`: buyer `285247827730 + 835884417024z`. -/
def route13r60451 : Chain :=
  ⟨⟨285247827730, 835884417024⟩, 19,
    [⟨⟨240677854642, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨211056372811, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨133559111026, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨211056372820, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r60451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285247827730 835884417024 :=
  path (face J) hinv route13r60451 (by decide +kernel)

/-- Row (2,12), `t = 60659 + 177147z`: buyer `286229294866 + 835884417024z`. -/
def route13r60659 : Chain :=
  ⟨⟨286229294866, 835884417024⟩, 19,
    [⟨⟨241505967538, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨119127693106, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨178691539636, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨79418462059, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨211782565531, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r60659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286229294866 835884417024 :=
  path (face J) hinv route13r60659 (by decide +kernel)

/-- Row (2,12), `t = 60824 + 177147z`: buyer `287007862546 + 835884417024z`. -/
def route13r60824 : Chain :=
  ⟨⟨287007862546, 835884417024⟩, 19,
    [⟨⟨44794398907, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨53089657714, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨89588798002, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨106179315931, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r60824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287007862546 835884417024 :=
  path (face J) hinv route13r60824 (by decide +kernel)

/-- Row (2,12), `t = 61094 + 177147z`: buyer `288281882386 + 835884417024z`. -/
def route13r61094 : Chain :=
  ⟨⟨288281882386, 835884417024⟩, 19,
    [⟨⟨213301285867, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r61094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288281882386 835884417024 :=
  path (face J) hinv route13r61094 (by decide +kernel)

/-- Row (2,12), `t = 61097 + 177147z`: buyer `288296038162 + 835884417024z`. -/
def route13r61097 : Chain :=
  ⟨⟨288296038162, 835884417024⟩, 19,
    [⟨⟨119987864884, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨159983819956, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨106655879899, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r61097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288296038162 835884417024 :=
  path (face J) hinv route13r61097 (by decide +kernel)

/-- Row (2,12), `t = 61178 + 177147z`: buyer `288678244114 + 835884417024z`. -/
def route13r61178 : Chain :=
  ⟨⟨288678244114, 835884417024⟩, 19,
    [⟨⟨85534294546, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨213594555979, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨240293875915, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨50686989364, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r61178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288678244114 835884417024 :=
  path (face J) hinv route13r61178 (by decide +kernel)

/-- Row (2,12), `t = 61321 + 177147z`: buyer `289353002770 + 835884417024z`. -/
def route13r61321 : Chain :=
  ⟨⟨289353002770, 835884417024⟩, 19,
    [⟨⟨28578074347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨114312297394, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨214093813492, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r61321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289353002770 835884417024 :=
  path (face J) hinv route13r61321 (by decide +kernel)

/-- Row (2,12), `t = 61330 + 177147z`: buyer `289395470098 + 835884417024z`. -/
def route13r61330 : Chain :=
  ⟨⟨289395470098, 835884417024⟩, 19,
    [⟨⟨152438766139, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨214125235291, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r61330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289395470098 835884417024 :=
  path (face J) hinv route13r61330 (by decide +kernel)

/-- Row (2,12), `t = 61367 + 177147z`: buyer `289570058002 + 835884417024z`. -/
def route13r61367 : Chain :=
  ⟨⟨289570058002, 835884417024⟩, 19,
    [⟨⟨101687153419, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨214254413803, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r61367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289570058002 835884417024 :=
  path (face J) hinv route13r61367 (by decide +kernel)

/-- Row (2,12), `t = 61432 + 177147z`: buyer `289876766482 + 835884417024z`. -/
def route13r61432 : Chain :=
  ⟨⟨289876766482, 835884417024⟩, 19,
    [⟨⟨26810168626, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1342022068, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨45242159563, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨271452957364, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r61432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289876766482 835884417024 :=
  path (face J) hinv route13r61432 (by decide +kernel)

/-- Row (2,12), `t = 61444 + 177147z`: buyer `289933389586 + 835884417024z`. -/
def route13r61444 : Chain :=
  ⟨⟨289933389586, 835884417024⟩, 19,
    [⟨⟨107261622379, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨90501993883, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r61444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289933389586 835884417024 :=
  path (face J) hinv route13r61444 (by decide +kernel)

/-- Row (2,12), `t = 61485 + 177147z`: buyer `290126851858 + 835884417024z`. -/
def route13r61485 : Chain :=
  ⟨⟨290126851858, 835884417024⟩, 19,
    [⟨⟨135843573979, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨67921787026, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨42981755860, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨107333194258, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r61485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290126851858 835884417024 :=
  path (face J) hinv route13r61485 (by decide +kernel)

/-- Row (2,12), `t = 61640 + 177147z`: buyer `290858233618 + 835884417024z`. -/
def route13r61640 : Chain :=
  ⟨⟨290858233618, 835884417024⟩, 19,
    [⟨⟨114906956491, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨215207541739, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r61640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290858233618 835884417024 :=
  path (face J) hinv route13r61640 (by decide +kernel)

/-- Row (2,12), `t = 61717 + 177147z`: buyer `291221565202 + 835884417024z`. -/
def route13r61717 : Chain :=
  ⟨⟨291221565202, 835884417024⟩, 19,
    [⟨⟨107738186347, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨161607279538, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨242410919284, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r61717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291221565202 835884417024 :=
  path (face J) hinv route13r61717 (by decide +kernel)

/-- Row (2,12), `t = 61793 + 177147z`: buyer `291580178194 + 835884417024z`. -/
def route13r61793 : Chain :=
  ⟨⟨291580178194, 835884417024⟩, 19,
    [⟨⟨273048104683, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨237020923, 679477248⟩, true, 23, 23⟩,
     ⟨⟨215741712340, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r61793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291580178194 835884417024 :=
  path (face J) hinv route13r61793 (by decide +kernel)

/-- Row (2,12), `t = 61876 + 177147z`: buyer `291971821330 + 835884417024z`. -/
def route13r61876 : Chain :=
  ⟨⟨291971821330, 835884417024⟩, 19,
    [⟨⟨216031491163, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨76897928251, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r61876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291971821330 835884417024 :=
  path (face J) hinv route13r61876 (by decide +kernel)

/-- Row (2,12), `t = 61898 + 177147z`: buyer `292075630354 + 835884417024z`. -/
def route13r61898 : Chain :=
  ⟨⟨292075630354, 835884417024⟩, 19,
    [⟨⟨173081855026, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨1688346091, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨81040612555, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨108054150004, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r61898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292075630354 835884417024 :=
  path (face J) hinv route13r61898 (by decide +kernel)

/-- Row (2,12), `t = 61976 + 177147z`: buyer `292443680530 + 835884417024z`. -/
def route13r61976 : Chain :=
  ⟨⟨292443680530, 835884417024⟩, 19,
    [⟨⟨246749355442, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨162285466699, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨216380622322, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨121714100146, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨182571150043, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r61976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292443680530 835884417024 :=
  path (face J) hinv route13r61976 (by decide +kernel)

/-- Row (2,12), `t = 61990 + 177147z`: buyer `292509740818 + 835884417024z`. -/
def route13r61990 : Chain :=
  ⟨⟨292509740818, 835884417024⟩, 19,
    [⟨⟨91306195579, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨108214750315, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r61990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292509740818 835884417024 :=
  path (face J) hinv route13r61990 (by decide +kernel)

/-- Row (2,12), `t = 61996 + 177147z`: buyer `292538052370 + 835884417024z`. -/
def route13r61996 : Chain :=
  ⟨⟨292538052370, 835884417024⟩, 19,
    [⟨⟨54112612123, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r61996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292538052370 835884417024 :=
  path (face J) hinv route13r61996 (by decide +kernel)

/-- Row (2,12), `t = 62233 + 177147z`: buyer `293656358674 + 835884417024z`. -/
def route13r62233 : Chain :=
  ⟨⟨293656358674, 835884417024⟩, 19,
    [⟨⟨244437625387, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨54319472308, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r62233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293656358674 835884417024 :=
  path (face J) hinv route13r62233 (by decide +kernel)

/-- Row (2,12), `t = 62311 + 177147z`: buyer `294024408850 + 835884417024z`. -/
def route13r62311 : Chain :=
  ⟨⟨294024408850, 835884417024⟩, 19,
    [⟨⟨217550211499, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r62311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294024408850 835884417024 :=
  path (face J) hinv route13r62311 (by decide +kernel)

/-- Row (2,12), `t = 62737 + 177147z`: buyer `296034529042 + 835884417024z`. -/
def route13r62737 : Chain :=
  ⟨⟨296034529042, 835884417024⟩, 19,
    [⟨⟨155935883611, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨54759377467, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨219037510036, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r62737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296034529042 835884417024 :=
  path (face J) hinv route13r62737 (by decide +kernel)

/-- Row (2,12), `t = 62786 + 177147z`: buyer `296265740050 + 835884417024z`. -/
def route13r62786 : Chain :=
  ⟨⟨296265740050, 835884417024⟩, 19,
    [⟨⟨156057673771, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨263347324939, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨104038449355, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨109604292139, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r62786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296265740050 835884417024 :=
  path (face J) hinv route13r62786 (by decide +kernel)

/-- Row (2,12), `t = 62936 + 177147z`: buyer `296973528850 + 835884417024z`. -/
def route13r62936 : Chain :=
  ⟨⟨296973528850, 835884417024⟩, 19,
    [⟨⟨117322875595, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨58661437771, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨82399605364, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨219732280948, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r62936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296973528850 835884417024 :=
  path (face J) hinv route13r62936 (by decide +kernel)

/-- Row (2,12), `t = 63029 + 177147z`: buyer `297412357906 + 835884417024z`. -/
def route13r63029 : Chain :=
  ⟨⟨297412357906, 835884417024⟩, 19,
    [⟨⟨156661653547, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨41260682260, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨110028486034, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨55014243220, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r63029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297412357906 835884417024 :=
  path (face J) hinv route13r63029 (by decide +kernel)

/-- Row (2,12), `t = 63065 + 177147z`: buyer `297582227218 + 835884417024z`. -/
def route13r63065 : Chain :=
  ⟨⟨297582227218, 835884417024⟩, 19,
    [⟨⟨55045665019, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r63065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297582227218 835884417024 :=
  path (face J) hinv route13r63065 (by decide +kernel)

/-- Row (2,12), `t = 63334 + 177147z`: buyer `298851528466 + 835884417024z`. -/
def route13r63334 : Chain :=
  ⟨⟨298851528466, 835884417024⟩, 19,
    [⟨⟨252155977138, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨221121822763, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨78709867579, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r63334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298851528466 835884417024 :=
  path (face J) hinv route13r63334 (by decide +kernel)

/-- Row (2,12), `t = 63343 + 177147z`: buyer `298893995794 + 835884417024z`. -/
def route13r63343 : Chain :=
  ⟨⟨298893995794, 835884417024⟩, 19,
    [⟨⟨221153244562, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨20733116635, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨279897075163, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r63343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298893995794 835884417024 :=
  path (face J) hinv route13r63343 (by decide +kernel)

/-- Row (2,12), `t = 63365 + 177147z`: buyer `298997804818 + 835884417024z`. -/
def route13r63365 : Chain :=
  ⟨⟨298997804818, 835884417024⟩, 19,
    [⟨⟨88591942162, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨110615026699, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨110615026708, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r63365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298997804818 835884417024 :=
  path (face J) hinv route13r63365 (by decide +kernel)

/-- Row (2,12), `t = 63408 + 177147z`: buyer `299200704274 + 835884417024z`. -/
def route13r63408 : Chain :=
  ⟨⟨299200704274, 835884417024⟩, 19,
    [⟨⟨265956181579, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨2188939762, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨221380179796, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r63408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299200704274 835884417024 :=
  path (face J) hinv route13r63408 (by decide +kernel)

/-- Row (2,12), `t = 63679 + 177147z`: buyer `300479442706 + 835884417024z`. -/
def route13r63679 : Chain :=
  ⟨⟨300479442706, 835884417024⟩, 19,
    [⟨⟨27790790635, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨70345438804, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r63679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300479442706 835884417024 :=
  path (face J) hinv route13r63679 (by decide +kernel)

/-- Row (2,12), `t = 64091 + 177147z`: buyer `302423502610 + 835884417024z`. -/
def route13r64091 : Chain :=
  ⟨⟨302423502610, 835884417024⟩, 19,
    [⟨⟨167823558955, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨41955889771, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨55941186322, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r64091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302423502610 835884417024 :=
  path (face J) hinv route13r64091 (by decide +kernel)

/-- Row (2,12), `t = 64481 + 177147z`: buyer `304263753490 + 835884417024z`. -/
def route13r64481 : Chain :=
  ⟨⟨304263753490, 835884417024⟩, 19,
    [⟨⟨160270619122, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨297132571, 816293376⟩, false, 9, 9⟩,
     ⟨⟨56281588948, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨28140794578, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r64481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304263753490 835884417024 :=
  path (face J) hinv route13r64481 (by decide +kernel)

/-- Row (2,12), `t = 64523 + 177147z`: buyer `304461934354 + 835884417024z`. -/
def route13r64523 : Chain :=
  ⟨⟨304461934354, 835884417024⟩, 19,
    [⟨⟨190074086740, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨225272991691, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r64523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304461934354 835884417024 :=
  path (face J) hinv route13r64523 (by decide +kernel)

/-- Row (2,12), `t = 64703 + 177147z`: buyer `305311280914 + 835884417024z`. -/
def route13r64703 : Chain :=
  ⟨⟨305311280914, 835884417024⟩, 19,
    [⟨⟨107214935410, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨56475356923, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r64703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305311280914 835884417024 :=
  path (face J) hinv route13r64703 (by decide +kernel)

/-- Row (2,12), `t = 64750 + 177147z`: buyer `305533054738 + 835884417024z`. -/
def route13r64750 : Chain :=
  ⟨⟨305533054738, 835884417024⟩, 19,
    [⟨⟨257793514930, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨71528543218, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨353626219, 967458816⟩, false, 14, 14⟩,
     ⟨⟨21193642324, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨226065519316, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r64750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305533054738 835884417024 :=
  path (face J) hinv route13r64750 (by decide +kernel)

/-- Row (2,12), `t = 64754 + 177147z`: buyer `305551929106 + 835884417024z`. -/
def route13r64754 : Chain :=
  ⟨⟨305551929106, 835884417024⟩, 19,
    [⟨⟨84779806708, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨28259935570, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r64754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305551929106 835884417024 :=
  path (face J) hinv route13r64754 (by decide +kernel)

/-- Row (2,12), `t = 64833 + 177147z`: buyer `305924697874 + 835884417024z`. -/
def route13r64833 : Chain :=
  ⟨⟨305924697874, 835884417024⟩, 19,
    [⟨⟨226355298139, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r64833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305924697874 835884417024 :=
  path (face J) hinv route13r64833 (by decide +kernel)

/-- Row (2,12), `t = 64976 + 177147z`: buyer `306599456530 + 835884417024z`. -/
def route13r64976 : Chain :=
  ⟨⟨306599456530, 835884417024⟩, 19,
    [⟨⟨56713638898, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨80750474155, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨56713638907, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r64976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306599456530 835884417024 :=
  path (face J) hinv route13r64976 (by decide +kernel)

/-- Row (2,12), `t = 65009 + 177147z`: buyer `306755170066 + 835884417024z`. -/
def route13r65009 : Chain :=
  ⟨⟨306755170066, 835884417024⟩, 19,
    [⟨⟨191505742507, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨226969768891, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r65009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306755170066 835884417024 :=
  path (face J) hinv route13r65009 (by decide +kernel)

/-- Row (2,12), `t = 65190 + 177147z`: buyer `307609235218 + 835884417024z`. -/
def route13r65190 : Chain :=
  ⟨⟨307609235218, 835884417024⟩, 19,
    [⟨⟨273430431307, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨16003244251, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨56900424052, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r65190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307609235218 835884417024 :=
  path (face J) hinv route13r65190 (by decide +kernel)

/-- Row (2,12), `t = 65231 + 177147z`: buyer `307802697490 + 835884417024z`. -/
def route13r65231 : Chain :=
  ⟨⟨307802697490, 835884417024⟩, 19,
    [⟨⟨227744839963, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r65231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307802697490 835884417024 :=
  path (face J) hinv route13r65231 (by decide +kernel)

/-- Row (2,12), `t = 65342 + 177147z`: buyer `308326461202 + 835884417024z`. -/
def route13r65342 : Chain :=
  ⟨⟨308326461202, 835884417024⟩, 19,
    [⟨⟨192486691828, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨228132375499, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨72182509435, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r65342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308326461202 835884417024 :=
  path (face J) hinv route13r65342 (by decide +kernel)

/-- Row (2,12), `t = 65432 + 177147z`: buyer `308751134482 + 835884417024z`. -/
def route13r65432 : Chain :=
  ⟨⟨308751134482, 835884417024⟩, 19,
    [⟨⟨108422894962, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨28555824187, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r65432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308751134482 835884417024 :=
  path (face J) hinv route13r65432 (by decide +kernel)

/-- Row (2,12), `t = 65504 + 177147z`: buyer `309090873106 + 835884417024z`. -/
def route13r65504 : Chain :=
  ⟨⟨309090873106, 835884417024⟩, 19,
    [⟨⟨228697967899, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r65504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309090873106 835884417024 :=
  path (face J) hinv route13r65504 (by decide +kernel)

/-- Row (2,12), `t = 65521 + 177147z`: buyer `309171089170 + 835884417024z`. -/
def route13r65521 : Chain :=
  ⟨⟨309171089170, 835884417024⟩, 19,
    [⟨⟨114378660091, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨89459227, 241864704⟩, false, 12, 12⟩,
     ⟨⟨81427776571, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r65521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309171089170 835884417024 :=
  path (face J) hinv route13r65521 (by decide +kernel)

/-- Row (2,12), `t = 65629 + 177147z`: buyer `309680697106 + 835884417024z`. -/
def route13r65629 : Chain :=
  ⟨⟨309680697106, 835884417024⟩, 19,
    [⟨⟨61171495723, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨32222022418, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨64444044907, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨229134381787, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r65629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309680697106 835884417024 :=
  path (face J) hinv route13r65629 (by decide +kernel)

/-- Row (2,12), `t = 65981 + 177147z`: buyer `311341641490 + 835884417024z`. -/
def route13r65981 : Chain :=
  ⟨⟨311341641490, 835884417024⟩, 19,
    [⟨⟨230363323291, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨129579369355, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r65981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311341641490 835884417024 :=
  path (face J) hinv route13r65981 (by decide +kernel)

/-- Row (2,12), `t = 66166 + 177147z`: buyer `312214581010 + 835884417024z`. -/
def route13r66166 : Chain :=
  ⟨⟨312214581010, 835884417024⟩, 19,
    [⟨⟨263431052722, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨231009215851, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨231009215860, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312214581010 835884417024 :=
  path (face J) hinv route13r66166 (by decide +kernel)

/-- Row (2,12), `t = 66170 + 177147z`: buyer `312233455378 + 835884417024z`. -/
def route13r66170 : Chain :=
  ⟨⟨312233455378, 835884417024⟩, 19,
    [⟨⟨64975269682, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨57755795275, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r66170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312233455378 835884417024 :=
  path (face J) hinv route13r66170 (by decide +kernel)

/-- Row (2,12), `t = 66182 + 177147z`: buyer `312290078482 + 835884417024z`. -/
def route13r66182 : Chain :=
  ⟨⟨312290078482, 835884417024⟩, 19,
    [⟨⟨109665651700, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨115532538418, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r66182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312290078482 835884417024 :=
  path (face J) hinv route13r66182 (by decide +kernel)

/-- Row (2,12), `t = 66215 + 177147z`: buyer `312445792018 + 835884417024z`. -/
def route13r66215 : Chain :=
  ⟨⟨312445792018, 835884417024⟩, 19,
    [⟨⟨82290249748, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨54860166514, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨115590145051, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r66215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312445792018 835884417024 :=
  path (face J) hinv route13r66215 (by decide +kernel)

/-- Row (2,12), `t = 66289 + 177147z`: buyer `312794967826 + 835884417024z`. -/
def route13r66289 : Chain :=
  ⟨⟨312794967826, 835884417024⟩, 19,
    [⟨⟨65092119499, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨115719323563, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r66289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312794967826 835884417024 :=
  path (face J) hinv route13r66289 (by decide +kernel)

/-- Row (2,12), `t = 66314 + 177147z`: buyer `312912932626 + 835884417024z`. -/
def route13r66314 : Chain :=
  ⟨⟨312912932626, 835884417024⟩, 19,
    [⟨⟨231525929899, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨24418750420, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨231525929908, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312912932626 835884417024 :=
  path (face J) hinv route13r66314 (by decide +kernel)

/-- Row (2,12), `t = 66365 + 177147z`: buyer `313153580818 + 835884417024z`. -/
def route13r66365 : Chain :=
  ⟨⟨313153580818, 835884417024⟩, 19,
    [⟨⟨146625179131, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨115851993490, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨231703986772, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313153580818 835884417024 :=
  path (face J) hinv route13r66365 (by decide +kernel)

/-- Row (2,12), `t = 66443 + 177147z`: buyer `313521630994 + 835884417024z`. -/
def route13r66443 : Chain :=
  ⟨⟨313521630994, 835884417024⟩, 19,
    [⟨⟨73398754027, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨165147196564, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨43495557931, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨57994077259, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r66443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313521630994 835884417024 :=
  path (face J) hinv route13r66443 (by decide +kernel)

/-- Row (2,12), `t = 66455 + 177147z`: buyer `313578254098 + 835884417024z`. -/
def route13r66455 : Chain :=
  ⟨⟨313578254098, 835884417024⟩, 19,
    [⟨⟨24470670034, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨116009102386, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r66455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313578254098 835884417024 :=
  path (face J) hinv route13r66455 (by decide +kernel)

/-- Row (2,12), `t = 66532 + 177147z`: buyer `313941585682 + 835884417024z`. -/
def route13r66532 : Chain :=
  ⟨⟨313941585682, 835884417024⟩, 19,
    [⟨⟨232287035698, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨58071758923, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨65330729074, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨58071758932, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r66532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313941585682 835884417024 :=
  path (face J) hinv route13r66532 (by decide +kernel)

/-- Row (2,12), `t = 66587 + 177147z`: buyer `314201108242 + 835884417024z`. -/
def route13r66587 : Chain :=
  ⟨⟨314201108242, 835884417024⟩, 19,
    [⟨⟨147115653778, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨18389456722, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨43589823346, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨232479057844, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314201108242 835884417024 :=
  path (face J) hinv route13r66587 (by decide +kernel)

/-- Row (2,12), `t = 66674 + 177147z`: buyer `314611625746 + 835884417024z`. -/
def route13r66674 : Chain :=
  ⟨⟨314611625746, 835884417024⟩, 19,
    [⟨⟨43646775355, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨196410489364, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨116391400948, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨174587101426, 463856467968⟩, true, 34, 34⟩], 19⟩

theorem row13r66674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314611625746 835884417024 :=
  path (face J) hinv route13r66674 (by decide +kernel)

/-- Row (2,12), `t = 66761 + 177147z`: buyer `315022143250 + 835884417024z`. -/
def route13r66761 : Chain :=
  ⟨⟨315022143250, 835884417024⟩, 19,
    [⟨⟨110625059899, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨116543272978, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1944581131, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨768229579, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨116543272987, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r66761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315022143250 835884417024 :=
  path (face J) hinv route13r66761 (by decide +kernel)

/-- Row (2,12), `t = 66763 + 177147z`: buyer `315031580434 + 835884417024z`. -/
def route13r66763 : Chain :=
  ⟨⟨315031580434, 835884417024⟩, 19,
    [⟨⟨265807895986, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨233093528587, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨233093528596, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315031580434 835884417024 :=
  path (face J) hinv route13r66763 (by decide +kernel)

/-- Row (2,12), `t = 66837 + 177147z`: buyer `315380756242 + 835884417024z`. -/
def route13r66837 : Chain :=
  ⟨⟨315380756242, 835884417024⟩, 19,
    [⟨⟨280338449995, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨87506957035, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨233351885620, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r66837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315380756242 835884417024 :=
  path (face J) hinv route13r66837 (by decide +kernel)

/-- Row (2,12), `t = 66971 + 177147z`: buyer `316013047570 + 835884417024z`. -/
def route13r66971 : Chain :=
  ⟨⟨316013047570, 835884417024⟩, 19,
    [⟨⟨266636008882, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨83229773842, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨233819721307, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r66971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316013047570 835884417024 :=
  path (face J) hinv route13r66971 (by decide +kernel)

/-- Row (2,12), `t = 67126 + 177147z`: buyer `316744429330 + 835884417024z`. -/
def route13r67126 : Chain :=
  ⟨⟨316744429330, 835884417024⟩, 19,
    [⟨⟨62566800850, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨281550603826, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨70387650955, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨175770655858, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨117180437266, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r67126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316744429330 835884417024 :=
  path (face J) hinv route13r67126 (by decide +kernel)

/-- Row (2,12), `t = 67244 + 177147z`: buyer `317301223186 + 835884417024z`. -/
def route13r67244 : Chain :=
  ⟨⟨317301223186, 835884417024⟩, 19,
    [⟨⟨188030354482, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨234772849243, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r67244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317301223186 835884417024 :=
  path (face J) hinv route13r67244 (by decide +kernel)

/-- Row (2,12), `t = 67321 + 177147z`: buyer `317664554770 + 835884417024z`. -/
def route13r67321 : Chain :=
  ⟨⟨317664554770, 835884417024⟩, 19,
    [⟨⟨250994216116, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨62748554068, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨58760420050, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r67321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317664554770 835884417024 :=
  path (face J) hinv route13r67321 (by decide +kernel)

/-- Row (2,12), `t = 67508 + 177147z`: buyer `318546931474 + 835884417024z`. -/
def route13r67508 : Chain :=
  ⟨⟨318546931474, 835884417024⟩, 19,
    [⟨⟨235694555371, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨88385458267, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨132578187211, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨235694555380, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r67508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318546931474 835884417024 :=
  path (face J) hinv route13r67508 (by decide +kernel)

/-- Row (2,12), `t = 67682 + 177147z`: buyer `319367966482 + 835884417024z`. -/
def route13r67682 : Chain :=
  ⟨⟨319367966482, 835884417024⟩, 19,
    [⟨⟨118151021755, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r67682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319367966482 835884417024 :=
  path (face J) hinv route13r67682 (by decide +kernel)

/-- Row (2,12), `t = 67721 + 177147z`: buyer `319551991570 + 835884417024z`. -/
def route13r67721 : Chain :=
  ⟨⟨319551991570, 835884417024⟩, 19,
    [⟨⟨269621992882, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨236438204635, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨12468420946, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨56107894258, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨265992980212, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨56107894267, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r67721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319551991570 835884417024 :=
  path (face J) hinv route13r67721 (by decide +kernel)

/-- Row (2,12), `t = 67844 + 177147z`: buyer `320132378386 + 835884417024z`. -/
def route13r67844 : Chain :=
  ⟨⟨320132378386, 835884417024⟩, 19,
    [⟨⟨177650726932, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨59216908978, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r67844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320132378386 835884417024 :=
  path (face J) hinv route13r67844 (by decide +kernel)

/-- Row (2,12), `t = 67874 + 177147z`: buyer `320273936146 + 835884417024z`. -/
def route13r67874 : Chain :=
  ⟨⟨320273936146, 835884417024⟩, 19,
    [⟨⟨56234655451, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨12496590100, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨59243093812, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r67874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320273936146 835884417024 :=
  path (face J) hinv route13r67874 (by decide +kernel)

/-- Row (2,12), `t = 68070 + 177147z`: buyer `321198780178 + 835884417024z`. -/
def route13r68070 : Chain :=
  ⟨⟨321198780178, 835884417024⟩, 19,
    [⟨⟨267363756244, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨28198521172, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨67752867700, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨126893345266, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨118828336114, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r68070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321198780178 835884417024 :=
  path (face J) hinv route13r68070 (by decide +kernel)

/-- Row (2,12), `t = 68105 + 177147z`: buyer `321363930898 + 835884417024z`. -/
def route13r68105 : Chain :=
  ⟨⟨321363930898, 835884417024⟩, 19,
    [⟨⟨271150816690, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨237778868107, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨100312959988, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨37617359995, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r68105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321363930898 835884417024 :=
  path (face J) hinv route13r68105 (by decide +kernel)

/-- Row (2,12), `t = 68147 + 177147z`: buyer `321562111762 + 835884417024z`. -/
def route13r68147 : Chain :=
  ⟨⟨321562111762, 835884417024⟩, 19,
    [⟨⟨271318031794, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨95277662740, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨3528802324, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨59481375796, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r68147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321562111762 835884417024 :=
  path (face J) hinv route13r68147 (by decide +kernel)

/-- Row (2,12), `t = 68164 + 177147z`: buyer `321642327826 + 835884417024z`. -/
def route13r68164 : Chain :=
  ⟨⟨321642327826, 835884417024⟩, 19,
    [⟨⟨271385714098, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨118992427732, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨133866481204, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r68164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321642327826 835884417024 :=
  path (face J) hinv route13r68164 (by decide +kernel)

/-- Row (2,12), `t = 68182 + 177147z`: buyer `321727262482 + 835884417024z`. -/
def route13r68182 : Chain :=
  ⟨⟨321727262482, 835884417024⟩, 19,
    [⟨⟨119023849531, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨44633943595, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨150639559570, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r68182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321727262482 835884417024 :=
  path (face J) hinv route13r68182 (by decide +kernel)

/-- Row (2,12), `t = 68302 + 177147z`: buyer `322293493522 + 835884417024z`. -/
def route13r68302 : Chain :=
  ⟨⟨322293493522, 835884417024⟩, 19,
    [⟨⟨89424996148, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨119233328203, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r68302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322293493522 835884417024 :=
  path (face J) hinv route13r68302 (by decide +kernel)

/-- Row (2,12), `t = 68305 + 177147z`: buyer `322307649298 + 835884417024z`. -/
def route13r68305 : Chain :=
  ⟨⟨322307649298, 835884417024⟩, 19,
    [⟨⟨59619282580, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8383961611, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨150911309044, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r68305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322307649298 835884417024 :=
  path (face J) hinv route13r68305 (by decide +kernel)

/-- Row (2,12), `t = 68308 + 177147z`: buyer `322321805074 + 835884417024z`. -/
def route13r68308 : Chain :=
  ⟨⟨322321805074, 835884417024⟩, 19,
    [⟨⟨28297113202, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨238487604274, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r68308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322321805074 835884417024 :=
  path (face J) hinv route13r68308 (by decide +kernel)

/-- Row (2,12), `t = 68378 + 177147z`: buyer `322652106514 + 835884417024z`. -/
def route13r68378 : Chain :=
  ⟨⟨322652106514, 835884417024⟩, 19,
    [⟨⟨10622291572, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨238731996052, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r68378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322652106514 835884417024 :=
  path (face J) hinv route13r68378 (by decide +kernel)

/-- Row (2,12), `t = 68741 + 177147z`: buyer `324364955410 + 835884417024z`. -/
def route13r68741 : Chain :=
  ⟨⟨324364955410, 835884417024⟩, 19,
    [⟨⟨32036044978, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨134999629867, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨119999670706, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨119999670994, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r68741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324364955410 835884417024 :=
  path (face J) hinv route13r68741 (by decide +kernel)

/-- Row (2,12), `t = 68774 + 177147z`: buyer `324520668946 + 835884417024z`. -/
def route13r68774 : Chain :=
  ⟨⟨324520668946, 835884417024⟩, 19,
    [⟨⟨120057277618, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨240114555307, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨162260334514, 417942208512⟩, true, 18, 18⟩,
     ⟨⟨120057277627, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r68774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324520668946 835884417024 :=
  path (face J) hinv route13r68774 (by decide +kernel)

/-- Row (2,12), `t = 69062 + 177147z`: buyer `325879623442 + 835884417024z`. -/
def route13r69062 : Chain :=
  ⟨⟨325879623442, 835884417024⟩, 19,
    [⟨⟨96556925458, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨120560026420, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨114437837332, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨318241819, 816293376⟩, true, 9, 9⟩,
     ⟨⟨305167566898, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r69062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325879623442 835884417024 :=
  path (face J) hinv route13r69062 (by decide +kernel)

/-- Row (2,12), `t = 69095 + 177147z`: buyer `326035336978 + 835884417024z`. -/
def route13r69095 : Chain :=
  ⟨⟨326035336978, 835884417024⟩, 19,
    [⟨⟨275092315570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨180926449588, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨241235266123, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r69095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326035336978 835884417024 :=
  path (face J) hinv route13r69095 (by decide +kernel)

/-- Row (2,12), `t = 69104 + 177147z`: buyer `326077804306 + 835884417024z`. -/
def route13r69104 : Chain :=
  ⟨⟨326077804306, 835884417024⟩, 19,
    [⟨⟨171761147947, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨60316671979, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r69104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326077804306 835884417024 :=
  path (face J) hinv route13r69104 (by decide +kernel)

/-- Row (2,12), `t = 69132 + 177147z`: buyer `326209924882 + 835884417024z`. -/
def route13r69132 : Chain :=
  ⟨⟨326209924882, 835884417024⟩, 19,
    [⟨⟨152738437618, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨271535000212, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨241364444635, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r69132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326209924882 835884417024 :=
  path (face J) hinv route13r69132 (by decide +kernel)

/-- Row (2,12), `t = 69154 + 177147z`: buyer `326313733906 + 835884417024z`. -/
def route13r69154 : Chain :=
  ⟨⟨326313733906, 835884417024⟩, 19,
    [⟨⟨120720626731, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨120720626740, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r69154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326313733906 835884417024 :=
  path (face J) hinv route13r69154 (by decide +kernel)

/-- Row (2,12), `t = 69322 + 177147z`: buyer `327106457362 + 835884417024z`. -/
def route13r69322 : Chain :=
  ⟨⟨327106457362, 835884417024⟩, 19,
    [⟨⟨68070316987, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨60506948971, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨90760423636, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨242027793748, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r69322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327106457362 835884417024 :=
  path (face J) hinv route13r69322 (by decide +kernel)

/-- Row (2,12), `t = 69567 + 177147z`: buyer `328262512402 + 835884417024z`. -/
def route13r69567 : Chain :=
  ⟨⟨328262512402, 835884417024⟩, 19,
    [⟨⟨38424875707, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨259367911435, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨242883164971, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨153699502834, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r69567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328262512402 835884417024 :=
  path (face J) hinv route13r69567 (by decide +kernel)

/-- Row (2,12), `t = 69572 + 177147z`: buyer `328286105362 + 835884417024z`. -/
def route13r69572 : Chain :=
  ⟨⟨328286105362, 835884417024⟩, 19,
    [⟨⟨242900621515, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨102473699707, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r69572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328286105362 835884417024 :=
  path (face J) hinv route13r69572 (by decide +kernel)

/-- Row (2,12), `t = 69604 + 177147z`: buyer `328437100306 + 835884417024z`. -/
def route13r69604 : Chain :=
  ⟨⟨328437100306, 835884417024⟩, 19,
    [⟨⟨60753085867, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨51260416210, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨11391203602, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨243012343483, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r69604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328437100306 835884417024 :=
  path (face J) hinv route13r69604 (by decide +kernel)

/-- Row (2,12), `t = 69716 + 177147z`: buyer `328965582610 + 835884417024z`. -/
def route13r69716 : Chain :=
  ⟨⟨328965582610, 835884417024⟩, 19,
    [⟨⟨277564710322, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨60850842580, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨902511883, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨77014347643, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r69716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328965582610 835884417024 :=
  path (face J) hinv route13r69716 (by decide +kernel)

/-- Row (2,12), `t = 69718 + 177147z`: buyer `328975019794 + 835884417024z`. -/
def route13r69718 : Chain :=
  ⟨⟨328975019794, 835884417024⟩, 19,
    [⟨⟨154033113970, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6418046386, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨121705176475, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r69718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328975019794 835884417024 :=
  path (face J) hinv route13r69718 (by decide +kernel)

/-- Row (2,12), `t = 69776 + 177147z`: buyer `329248698130 + 835884417024z`. -/
def route13r69776 : Chain :=
  ⟨⟨329248698130, 835884417024⟩, 19,
    [⟨⟨243612848980, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨22838704786, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨68516113780, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r69776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329248698130 835884417024 :=
  path (face J) hinv route13r69776 (by decide +kernel)

/-- Row (2,12), `t = 69950 + 177147z`: buyer `330069733138 + 835884417024z`. -/
def route13r69950 : Chain :=
  ⟨⟨330069733138, 835884417024⟩, 19,
    [⟨⟨45791313211, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨122110168564, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r69950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330069733138 835884417024 :=
  path (face J) hinv route13r69950 (by decide +kernel)

/-- Row (2,12), `t = 69968 + 177147z`: buyer `330154667794 + 835884417024z`. -/
def route13r69968 : Chain :=
  ⟨⟨330154667794, 835884417024⟩, 19,
    [⟨⟨122141590363, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r69968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330154667794 835884417024 :=
  path (face J) hinv route13r69968 (by decide +kernel)

/-- Row (2,12), `t = 70262 + 177147z`: buyer `331541933842 + 835884417024z`. -/
def route13r70262 : Chain :=
  ⟨⟨331541933842, 835884417024⟩, 19,
    [⟨⟨61327406548, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨61327406836, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨116426248372, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r70262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331541933842 835884417024 :=
  path (face J) hinv route13r70262 (by decide +kernel)

/-- Row (2,12), `t = 70321 + 177147z`: buyer `331820330770 + 835884417024z`. -/
def route13r70321 : Chain :=
  ⟨⟨331820330770, 835884417024⟩, 19,
    [⟨⟨174786017851, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨2877136075, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨245515613554, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r70321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331820330770 835884417024 :=
  path (face J) hinv route13r70321 (by decide +kernel)

/-- Row (2,12), `t = 70474 + 177147z`: buyer `332542275346 + 835884417024z`. -/
def route13r70474 : Chain :=
  ⟨⟨332542275346, 835884417024⟩, 19,
    [⟨⟨32843681515, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨131374726066, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨246049784155, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r70474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332542275346 835884417024 :=
  path (face J) hinv route13r70474 (by decide +kernel)

/-- Row (2,12), `t = 70618 + 177147z`: buyer `333221752594 + 835884417024z`. -/
def route13r70618 : Chain :=
  ⟨⟨333221752594, 835884417024⟩, 19,
    [⟨⟨246552532939, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨312043049524, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r70618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333221752594 835884417024 :=
  path (face J) hinv route13r70618 (by decide +kernel)

/-- Row (2,12), `t = 70662 + 177147z`: buyer `333429370642 + 835884417024z`. -/
def route13r70662 : Chain :=
  ⟨⟨333429370642, 835884417024⟩, 19,
    [⟨⟨104079157300, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨123353075323, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r70662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333429370642 835884417024 :=
  path (face J) hinv route13r70662 (by decide +kernel)

/-- Row (2,12), `t = 70775 + 177147z`: buyer `333962571538 + 835884417024z`. -/
def route13r70775 : Chain :=
  ⟨⟨333962571538, 835884417024⟩, 19,
    [⟨⟨247100668786, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨6515349643, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨326135323, 816293376⟩, true, 9, 9⟩,
     ⟨⟨104245594651, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r70775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333962571538 835884417024 :=
  path (face J) hinv route13r70775 (by decide +kernel)

/-- Row (2,12), `t = 70991 + 177147z`: buyer `334981787410 + 835884417024z`. -/
def route13r70991 : Chain :=
  ⟨⟨334981787410, 835884417024⟩, 19,
    [⟨⟨123927395995, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨15490924498, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨69709160251, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r70991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334981787410 835884417024 :=
  path (face J) hinv route13r70991 (by decide +kernel)

/-- Row (2,12), `t = 71060 + 177147z`: buyer `335307370258 + 835884417024z`. -/
def route13r71060 : Chain :=
  ⟨⟨335307370258, 835884417024⟩, 19,
    [⟨⟨58874270770, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨93035884690, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨39249513748, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨124047846235, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r71060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335307370258 835884417024 :=
  path (face J) hinv route13r71060 (by decide +kernel)

/-- Row (2,12), `t = 71265 + 177147z`: buyer `336274681618 + 835884417024z`. -/
def route13r71265 : Chain :=
  ⟨⟨336274681618, 835884417024⟩, 19,
    [⟨⟨298910828107, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨328393243, 816293376⟩, false, 9, 9⟩,
     ⟨⟨52483656916, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨248811411250, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r71265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336274681618 835884417024 :=
  path (face J) hinv route13r71265 (by decide +kernel)

/-- Row (2,12), `t = 71543 + 177147z`: buyer `337586450194 + 835884417024z`. -/
def route13r71543 : Chain :=
  ⟨⟨337586450194, 835884417024⟩, 19,
    [⟨⟨105376779451, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨316130338603, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨140502372715, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨249781995739, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r71543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 337586450194 835884417024 :=
  path (face J) hinv route13r71543 (by decide +kernel)

/-- Row (2,12), `t = 71737 + 177147z`: buyer `338501857042 + 835884417024z`. -/
def route13r71737 : Chain :=
  ⟨⟨338501857042, 835884417024⟩, 19,
    [⟨⟨237740673259, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨169250928562, 417942208512⟩, false, 18, 18⟩,
     ⟨⟨8358070546, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨125229655099, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨250459310098, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r71737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338501857042 835884417024 :=
  path (face J) hinv route13r71737 (by decide +kernel)

/-- Row (2,12), `t = 71807 + 177147z`: buyer `338832158482 + 835884417024z`. -/
def route13r71807 : Chain :=
  ⟨⟨338832158482, 835884417024⟩, 19,
    [⟨⟨70510416148, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨250703701876, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r71807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338832158482 835884417024 :=
  path (face J) hinv route13r71807 (by decide +kernel)

/-- Row (2,12), `t = 72129 + 177147z`: buyer `340351545106 + 835884417024z`. -/
def route13r72129 : Chain :=
  ⟨⟨340351545106, 835884417024⟩, 19,
    [⟨⟨302534706763, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨125913952027, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r72129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340351545106 835884417024 :=
  path (face J) hinv route13r72129 (by decide +kernel)

/-- Row (2,12), `t = 72236 + 177147z`: buyer `340856434450 + 835884417024z`. -/
def route13r72236 : Chain :=
  ⟨⟨340856434450, 835884417024⟩, 19,
    [⟨⟨319192490971, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨1970324011, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨126100737172, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r72236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340856434450 835884417024 :=
  path (face J) hinv route13r72236 (by decide +kernel)

/-- Row (2,12), `t = 72409 + 177147z`: buyer `341672750866 + 835884417024z`. -/
def route13r72409 : Chain :=
  ⟨⟨341672750866, 835884417024⟩, 19,
    [⟨⟨252805471147, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨75927277963, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨16015910194, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨106652308114, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨213304616299, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r72409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341672750866 835884417024 :=
  path (face J) hinv route13r72409 (by decide +kernel)

/-- Row (2,12), `t = 72478 + 177147z`: buyer `341998333714 + 835884417024z`. -/
def route13r72478 : Chain :=
  ⟨⟨341998333714, 835884417024⟩, 19,
    [⟨⟨288561094066, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨320261814091, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨253046371636, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r72478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341998333714 835884417024 :=
  path (face J) hinv route13r72478 (by decide +kernel)

/-- Row (2,12), `t = 72487 + 177147z`: buyer `342040801042 + 835884417024z`. -/
def route13r72487 : Chain :=
  ⟨⟨342040801042, 835884417024⟩, 19,
    [⟨⟨142356258802, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨4222725931, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨76009066930, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨253077793435, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r72487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342040801042 835884417024 :=
  path (face J) hinv route13r72487 (by decide +kernel)

/-- Row (2,12), `t = 72524 + 177147z`: buyer `342215388946 + 835884417024z`. -/
def route13r72524 : Chain :=
  ⟨⟨342215388946, 835884417024⟩, 19,
    [⟨⟨288744234418, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨45065401012, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨253206971947, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r72524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342215388946 835884417024 :=
  path (face J) hinv route13r72524 (by decide +kernel)

/-- Row (2,12), `t = 72677 + 177147z`: buyer `342937333522 + 835884417024z`. -/
def route13r72677 : Chain :=
  ⟨⟨342937333522, 835884417024⟩, 19,
    [⟨⟨289353375154, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨253741142539, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨285458785138, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨253741142548, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r72677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342937333522 835884417024 :=
  path (face J) hinv route13r72677 (by decide +kernel)

/-- Row (2,12), `t = 72688 + 177147z`: buyer `342989238034 + 835884417024z`. -/
def route13r72688 : Chain :=
  ⟨⟨342989238034, 835884417024⟩, 19,
    [⟨⟨71375497579, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨76219830667, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨45167307058, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨31722443371, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r72688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342989238034 835884417024 :=
  path (face J) hinv route13r72688 (by decide +kernel)

/-- Row (2,12), `t = 72811 + 177147z`: buyer `343569624850 + 835884417024z`. -/
def route13r72811 : Chain :=
  ⟨⟨343569624850, 835884417024⟩, 19,
    [⟨⟨254208978226, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨90487473211, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r72811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 343569624850 835884417024 :=
  path (face J) hinv route13r72811 (by decide +kernel)

/-- Row (2,12), `t = 72922 + 177147z`: buyer `344093388562 + 835884417024z`. -/
def route13r72922 : Chain :=
  ⟨⟨344093388562, 835884417024⟩, 19,
    [⟨⟨23868423163, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨67969064404, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨35802634699, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨254596513771, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r72922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344093388562 835884417024 :=
  path (face J) hinv route13r72922 (by decide +kernel)

/-- Row (2,12), `t = 72996 + 177147z`: buyer `344442564370 + 835884417024z`. -/
def route13r72996 : Chain :=
  ⟨⟨344442564370, 835884417024⟩, 19,
    [⟨⟨290623413682, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨181434766411, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨191141153074, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨254854870795, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨215033797234, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r72996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344442564370 835884417024 :=
  path (face J) hinv route13r72996 (by decide +kernel)

/-- Row (2,12), `t = 73033 + 177147z`: buyer `344617152274 + 835884417024z`. -/
def route13r73033 : Chain :=
  ⟨⟨344617152274, 835884417024⟩, 19,
    [⟨⟨254984049307, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r73033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344617152274 835884417024 :=
  path (face J) hinv route13r73033 (by decide +kernel)

/-- Row (2,12), `t = 73040 + 177147z`: buyer `344650182418 + 835884417024z`. -/
def route13r73040 : Chain :=
  ⟨⟨344650182418, 835884417024⟩, 19,
    [⟨⟨13447713259, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨53790853042, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨30257354836, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨127504244242, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r73040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344650182418 835884417024 :=
  path (face J) hinv route13r73040 (by decide +kernel)

/-- Row (2,12), `t = 73079 + 177147z`: buyer `344834207506 + 835884417024z`. -/
def route13r73079 : Chain :=
  ⟨⟨344834207506, 835884417024⟩, 19,
    [⟨⟨290953862578, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨95679243604, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨191358488116, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨20182340539, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨255144649618, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r73079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344834207506 835884417024 :=
  path (face J) hinv route13r73079 (by decide +kernel)

/-- Row (2,12), `t = 73189 + 177147z`: buyer `345353252626 + 835884417024z`. -/
def route13r73189 : Chain :=
  ⟨⟨345353252626, 835884417024⟩, 19,
    [⟨⟨291391806898, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨63882173458, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨99928603, 241864704⟩, false, 12, 12⟩,
     ⟨⟨287469780571, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r73189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345353252626 835884417024 :=
  path (face J) hinv route13r73189 (by decide +kernel)

/-- Row (2,12), `t = 73221 + 177147z`: buyer `345504247570 + 835884417024z`. -/
def route13r73221 : Chain :=
  ⟨⟨345504247570, 835884417024⟩, 19,
    [⟨⟨127820207899, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r73221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345504247570 835884417024 :=
  path (face J) hinv route13r73221 (by decide +kernel)

/-- Row (2,12), `t = 73453 + 177147z`: buyer `346598960914 + 835884417024z`. -/
def route13r73453 : Chain :=
  ⟨⟨346598960914, 835884417024⟩, 19,
    [⟨⟨121713764050, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2003518747, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨81142509682, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨128225199988, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r73453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346598960914 835884417024 :=
  path (face J) hinv route13r73453 (by decide +kernel)

/-- Row (2,12), `t = 73540 + 177147z`: buyer `347009478418 + 835884417024z`. -/
def route13r73540 : Chain :=
  ⟨⟨347009478418, 835884417024⟩, 19,
    [⟨⟨292789247410, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨128377072018, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3008837620, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨91393442875, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r73540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347009478418 835884417024 :=
  path (face J) hinv route13r73540 (by decide +kernel)

/-- Row (2,12), `t = 73551 + 177147z`: buyer `347061382930 + 835884417024z`. -/
def route13r73551 : Chain :=
  ⟨⟨347061382930, 835884417024⟩, 19,
    [⟨⟨308499007051, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨60938075467, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨256792548466, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r73551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347061382930 835884417024 :=
  path (face J) hinv route13r73551 (by decide +kernel)

/-- Row (2,12), `t = 73619 + 177147z`: buyer `347382247186 + 835884417024z`. -/
def route13r73619 : Chain :=
  ⟨⟨347382247186, 835884417024⟩, 19,
    [⟨⟨293103771058, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨121988827540, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨289158702292, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨128514978811, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r73619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347382247186 835884417024 :=
  path (face J) hinv route13r73619 (by decide +kernel)

/-- Row (2,12), `t = 73621 + 177147z`: buyer `347391684370 + 835884417024z`. -/
def route13r73621 : Chain :=
  ⟨⟨347391684370, 835884417024⟩, 19,
    [⟨⟨182988212338, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨16064808715, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨257036940244, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r73621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347391684370 835884417024 :=
  path (face J) hinv route13r73621 (by decide +kernel)

/-- Row (2,12), `t = 73660 + 177147z`: buyer `347575709458 + 835884417024z`. -/
def route13r73660 : Chain :=
  ⟨⟨347575709458, 835884417024⟩, 19,
    [⟨⟨162742353202, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨77239046539, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨40685588299, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨16073318836, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r73660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347575709458 835884417024 :=
  path (face J) hinv route13r73660 (by decide +kernel)

/-- Row (2,12), `t = 73703 + 177147z`: buyer `347778608914 + 835884417024z`. -/
def route13r73703 : Chain :=
  ⟨⟨347778608914, 835884417024⟩, 19,
    [⟨⟨128661613876, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨217116473419, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r73703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347778608914 835884417024 :=
  path (face J) hinv route13r73703 (by decide +kernel)

/-- Row (2,12), `t = 73726 + 177147z`: buyer `347887136530 + 835884417024z`. -/
def route13r73726 : Chain :=
  ⟨⟨347887136530, 835884417024⟩, 19,
    [⟨⟨6787007083, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨301985362, 725594112⟩, false, 12, 12⟩,
     ⟨⟨128701763956, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r73726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347887136530 835884417024 :=
  path (face J) hinv route13r73726 (by decide +kernel)

/-- Row (2,12), `t = 73757 + 177147z`: buyer `348033412882 + 835884417024z`. -/
def route13r73757 : Chain :=
  ⟨⟨348033412882, 835884417024⟩, 19,
    [⟨⟨289700728363, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨72425181844, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨11457890155, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨244434989620, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨32188969819, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r73757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348033412882 835884417024 :=
  path (face J) hinv route13r73757 (by decide +kernel)

/-- Row (2,12), `t = 73847 + 177147z`: buyer `348458086162 + 835884417024z`. -/
def route13r73847 : Chain :=
  ⟨⟨348458086162, 835884417024⟩, 19,
    [⟨⟨61183312795, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨20394437563, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨122366625643, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨34415613451, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨64456494139, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r73847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348458086162 835884417024 :=
  path (face J) hinv route13r73847 (by decide +kernel)

/-- Row (2,12), `t = 73984 + 177147z`: buyer `349104533266 + 835884417024z`. -/
def route13r73984 : Chain :=
  ⟨⟨349104533266, 835884417024⟩, 19,
    [⟨⟨163458181099, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨64576071316, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40864545298, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨129152143090, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r73984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349104533266 835884417024 :=
  path (face J) hinv route13r73984 (by decide +kernel)

/-- Row (2,12), `t = 74167 + 177147z`: buyer `349968035602 + 835884417024z`. -/
def route13r74167 : Chain :=
  ⟨⟨349968035602, 835884417024⟩, 19,
    [⟨⟨295285530034, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨81931245643, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨122896868491, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨8641186066, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨258943196116, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r74167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349968035602 835884417024 :=
  path (face J) hinv route13r74167 (by decide +kernel)

/-- Row (2,12), `t = 74216 + 177147z`: buyer `350199246610 + 835884417024z`. -/
def route13r74216 : Chain :=
  ⟨⟨350199246610, 835884417024⟩, 19,
    [⟨⟨97167851380, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨129557135179, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r74216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350199246610 835884417024 :=
  path (face J) hinv route13r74216 (by decide +kernel)

/-- Row (2,12), `t = 74227 + 177147z`: buyer `350251151122 + 835884417024z`. -/
def route13r74227 : Chain :=
  ⟨⟨350251151122, 835884417024⟩, 19,
    [⟨⟨295524408754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨327990104011, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨1621533106, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨259152674779, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r74227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350251151122 835884417024 :=
  path (face J) hinv route13r74227 (by decide +kernel)

/-- Row (2,12), `t = 74300 + 177147z`: buyer `350595608338 + 835884417024z`. -/
def route13r74300 : Chain :=
  ⟨⟨350595608338, 835884417024⟩, 19,
    [⟨⟨103880180242, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨129703770235, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨311640540715, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨61558625323, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1082085211, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨61558625332, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r74300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350595608338 835884417024 :=
  path (face J) hinv route13r74300 (by decide +kernel)

/-- Row (2,12), `t = 74540 + 177147z`: buyer `351728070418 + 835884417024z`. -/
def route13r74540 : Chain :=
  ⟨⟨351728070418, 835884417024⟩, 19,
    [⟨⟨130122727570, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨15439366603, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨146388068299, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨130122727579, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r74540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351728070418 835884417024 :=
  path (face J) hinv route13r74540 (by decide +kernel)

/-- Row (2,12), `t = 74591 + 177147z`: buyer `351968718610 + 835884417024z`. -/
def route13r74591 : Chain :=
  ⟨⟨351968718610, 835884417024⟩, 19,
    [⟨⟨130211756011, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨219732338098, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨329598507412, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r74591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351968718610 835884417024 :=
  path (face J) hinv route13r74591 (by decide +kernel)

/-- Row (2,12), `t = 74764 + 177147z`: buyer `352785035026 + 835884417024z`. -/
def route13r74764 : Chain :=
  ⟨⟨352785035026, 835884417024⟩, 19,
    [⟨⟨30971525707, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1088842699, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨123886102834, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨261027508852, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r74764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 352785035026 835884417024 :=
  path (face J) hinv route13r74764 (by decide +kernel)

/-- Row (2,12), `t = 74795 + 177147z`: buyer `352931311378 + 835884417024z`. -/
def route13r74795 : Chain :=
  ⟨⟨352931311378, 835884417024⟩, 19,
    [⟨⟨69714826939, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨82624979890, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨130567869748, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r74795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 352931311378 835884417024 :=
  path (face J) hinv route13r74795 (by decide +kernel)

/-- Row (2,12), `t = 74813 + 177147z`: buyer `353016246034 + 835884417024z`. -/
def route13r74813 : Chain :=
  ⟨⟨353016246034, 835884417024⟩, 19,
    [⟨⟨104597406226, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨16324911442, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨130599291547, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r74813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353016246034 835884417024 :=
  path (face J) hinv route13r74813 (by decide +kernel)

/-- Row (2,12), `t = 74963 + 177147z`: buyer `353724034834 + 835884417024z`. -/
def route13r74963 : Chain :=
  ⟨⟨353724034834, 835884417024⟩, 19,
    [⟨⟨93161885716, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨65430570187, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨261722279764, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r74963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353724034834 835884417024 :=
  path (face J) hinv route13r74963 (by decide +kernel)

/-- Row (2,12), `t = 74972 + 177147z`: buyer `353766502162 + 835884417024z`. -/
def route13r74972 : Chain :=
  ⟨⟨353766502162, 835884417024⟩, 19,
    [⟨⟨261753701563, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r74972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353766502162 835884417024 :=
  path (face J) hinv route13r74972 (by decide +kernel)

/-- Row (2,12), `t = 75031 + 177147z`: buyer `354044899090 + 835884417024z`. -/
def route13r75031 : Chain :=
  ⟨⟨354044899090, 835884417024⟩, 19,
    [⟨⟨65489922226, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨294704650036, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r75031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354044899090 835884417024 :=
  path (face J) hinv route13r75031 (by decide +kernel)

/-- Row (2,12), `t = 75068 + 177147z`: buyer `354219486994 + 835884417024z`. -/
def route13r75068 : Chain :=
  ⟨⟨354219486994, 835884417024⟩, 19,
    [⟨⟨131044433707, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1457693362, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨131044433716, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r75068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354219486994 835884417024 :=
  path (face J) hinv route13r75068 (by decide +kernel)

/-- Row (2,12), `t = 75134 + 177147z`: buyer `354530914066 + 835884417024z`. -/
def route13r75134 : Chain :=
  ⟨⟨354530914066, 835884417024⟩, 19,
    [⟨⟨299135458738, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨41499732052, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨262319293963, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354530914066 835884417024 :=
  path (face J) hinv route13r75134 (by decide +kernel)

/-- Row (2,12), `t = 75166 + 177147z`: buyer `354681909010 + 835884417024z`. -/
def route13r75166 : Chain :=
  ⟨⟨354681909010, 835884417024⟩, 19,
    [⟨⟨62276110219, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨262431015922, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354681909010 835884417024 :=
  path (face J) hinv route13r75166 (by decide +kernel)

/-- Row (2,12), `t = 75201 + 177147z`: buyer `354847059730 + 835884417024z`. -/
def route13r75201 : Chain :=
  ⟨⟨354847059730, 835884417024⟩, 19,
    [⟨⟨131276605906, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨649011538, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2920551922, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨147686181643, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨124610215762, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r75201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354847059730 835884417024 :=
  path (face J) hinv route13r75201 (by decide +kernel)

/-- Row (2,12), `t = 75245 + 177147z`: buyer `355054677778 + 835884417024z`. -/
def route13r75245 : Chain :=
  ⟨⟨355054677778, 835884417024⟩, 19,
    [⟨⟨262706829499, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355054677778 835884417024 :=
  path (face J) hinv route13r75245 (by decide +kernel)

/-- Row (2,12), `t = 75407 + 177147z`: buyer `355819089682 + 835884417024z`. -/
def route13r75407 : Chain :=
  ⟨⟨355819089682, 835884417024⟩, 19,
    [⟨⟨168875075764, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨333204158962, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨263272421899, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355819089682 835884417024 :=
  path (face J) hinv route13r75407 (by decide +kernel)

/-- Row (2,12), `t = 75489 + 177147z`: buyer `356206014226 + 835884417024z`. -/
def route13r75489 : Chain :=
  ⟨⟨356206014226, 835884417024⟩, 19,
    [⟨⟨31271858587, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18531471691, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨131779354708, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r75489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356206014226 835884417024 :=
  path (face J) hinv route13r75489 (by decide +kernel)

/-- Row (2,12), `t = 75518 + 177147z`: buyer `356342853394 + 835884417024z`. -/
def route13r75518 : Chain :=
  ⟨⟨356342853394, 835884417024⟩, 19,
    [⟨⟨333694633627, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨263659957435, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356342853394 835884417024 :=
  path (face J) hinv route13r75518 (by decide +kernel)

/-- Row (2,12), `t = 75623 + 177147z`: buyer `356838305554 + 835884417024z`. -/
def route13r75623 : Chain :=
  ⟨⟨356838305554, 835884417024⟩, 19,
    [⟨⟨66006636274, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨83539649044, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨16501659067, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨83539649035, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨334158596146, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r75623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356838305554 835884417024 :=
  path (face J) hinv route13r75623 (by decide +kernel)

/-- Row (2,12), `t = 75683 + 177147z`: buyer `357121421074 + 835884417024z`. -/
def route13r75683 : Chain :=
  ⟨⟨357121421074, 835884417024⟩, 19,
    [⟨⟨334423717579, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨132118011883, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r75683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357121421074 835884417024 :=
  path (face J) hinv route13r75683 (by decide +kernel)

/-- Row (2,12), `t = 75740 + 177147z`: buyer `357390380818 + 835884417024z`. -/
def route13r75740 : Chain :=
  ⟨⟨357390380818, 835884417024⟩, 19,
    [⟨⟨169620825268, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨264435028498, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨111558527659, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨1162067995, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨15687917938, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨62751671803, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r75740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357390380818 835884417024 :=
  path (face J) hinv route13r75740 (by decide +kernel)

/-- Row (2,12), `t = 75962 + 177147z`: buyer `358437908242 + 835884417024z`. -/
def route13r75962 : Chain :=
  ⟨⟨358437908242, 835884417024⟩, 19,
    [⟨⟨302431985074, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨94403399698, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨5244633307, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨265210099570, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r75962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358437908242 835884417024 :=
  path (face J) hinv route13r75962 (by decide +kernel)

/-- Row (2,12), `t = 75997 + 177147z`: buyer `358603058962 + 835884417024z`. -/
def route13r75997 : Chain :=
  ⟨⟨358603058962, 835884417024⟩, 19,
    [⟨⟨70835172139, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨13992132754, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨132666147730, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r75997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358603058962 835884417024 :=
  path (face J) hinv route13r75997 (by decide +kernel)

/-- Row (2,12), `t = 76106 + 177147z`: buyer `359117385490 + 835884417024z`. -/
def route13r76106 : Chain :=
  ⟨⟨359117385490, 835884417024⟩, 19,
    [⟨⟨99642318139, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨265712848372, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r76106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359117385490 835884417024 :=
  path (face J) hinv route13r76106 (by decide +kernel)

/-- Row (2,12), `t = 76349 + 177147z`: buyer `360264003346 + 835884417024z`. -/
def route13r76349 : Chain :=
  ⟨⟨360264003346, 835884417024⟩, 19,
    [⟨⟨303972752818, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨133280618482, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r76349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360264003346 835884417024 :=
  path (face J) hinv route13r76349 (by decide +kernel)

/-- Row (2,12), `t = 76502 + 177147z`: buyer `360985947922 + 835884417024z`. -/
def route13r76502 : Chain :=
  ⟨⟨360985947922, 835884417024⟩, 19,
    [⟨⟨338042625202, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨133547703787, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r76502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360985947922 835884417024 :=
  path (face J) hinv route13r76502 (by decide +kernel)

/-- Row (2,12), `t = 76576 + 177147z`: buyer `361335123730 + 835884417024z`. -/
def route13r76576 : Chain :=
  ⟨⟨361335123730, 835884417024⟩, 19,
    [⟨⟨33419220571, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨200515323538, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨133676882299, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r76576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361335123730 835884417024 :=
  path (face J) hinv route13r76576 (by decide +kernel)

/-- Row (2,12), `t = 76592 + 177147z`: buyer `361410621202 + 835884417024z`. -/
def route13r76592 : Chain :=
  ⟨⟨361410621202, 835884417024⟩, 19,
    [⟨⟨267409625563, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨66852406315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨200557219186, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨50139304795, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r76592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361410621202 835884417024 :=
  path (face J) hinv route13r76592 (by decide +kernel)

/-- Row (2,12), `t = 76661 + 177147z`: buyer `361736204050 + 835884417024z`. -/
def route13r76661 : Chain :=
  ⟨⟨361736204050, 835884417024⟩, 19,
    [⟨⟨127029448882, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨285816260116, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨267650526196, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2352397195, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨267650526043, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r76661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361736204050 835884417024 :=
  path (face J) hinv route13r76661 (by decide +kernel)

/-- Row (2,12), `t = 76800 + 177147z`: buyer `362392088338 + 835884417024z`. -/
def route13r76800 : Chain :=
  ⟨⟨362392088338, 835884417024⟩, 19,
    [⟨⟨322126300747, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨50275465876, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨268135818292, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r76800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362392088338 835884417024 :=
  path (face J) hinv route13r76800 (by decide +kernel)

/-- Row (2,12), `t = 76930 + 177147z`: buyer `363005505298 + 835884417024z`. -/
def route13r76930 : Chain :=
  ⟨⟨363005505298, 835884417024⟩, 19,
    [⟨⟨306285895090, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨268589688724, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨25180283314, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨169966912402, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r76930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363005505298 835884417024 :=
  path (face J) hinv route13r76930 (by decide +kernel)

/-- Row (2,12), `t = 77059 + 177147z`: buyer `363614203666 + 835884417024z`. -/
def route13r77059 : Chain :=
  ⟨⟨363614203666, 835884417024⟩, 19,
    [⟨⟨18916879771, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨269040067867, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r77059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363614203666 835884417024 :=
  path (face J) hinv route13r77059 (by decide +kernel)

/-- Row (2,12), `t = 77081 + 177147z`: buyer `363718012690 + 835884417024z`. -/
def route13r77081 : Chain :=
  ⟨⟨363718012690, 835884417024⟩, 19,
    [⟨⟨107768300050, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨113533682356, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨71845533460, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨134558438356, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r77081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363718012690 835884417024 :=
  path (face J) hinv route13r77081 (by decide +kernel)

/-- Row (2,12), `t = 77159 + 177147z`: buyer `364086062866 + 835884417024z`. -/
def route13r77159 : Chain :=
  ⟨⟨364086062866, 835884417024⟩, 19,
    [⟨⟨307197615538, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨202041899227, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨33673649842, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8418412468, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r77159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364086062866 835884417024 :=
  path (face J) hinv route13r77159 (by decide +kernel)

/-- Row (2,12), `t = 77323 + 177147z`: buyer `364859911954 + 835884417024z`. -/
def route13r77323 : Chain :=
  ⟨⟨364859911954, 835884417024⟩, 19,
    [⟨⟨33745221748, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨162159960916, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨269961774004, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r77323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364859911954 835884417024 :=
  path (face J) hinv route13r77323 (by decide +kernel)

/-- Row (2,12), `t = 77332 + 177147z`: buyer `364902379282 + 835884417024z`. -/
def route13r77332 : Chain :=
  ⟨⟨364902379282, 835884417024⟩, 19,
    [⟨⟨269993195803, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r77332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364902379282 835884417024 :=
  path (face J) hinv route13r77332 (by decide +kernel)

/-- Row (2,12), `t = 77429 + 177147z`: buyer `365360082706 + 835884417024z`. -/
def route13r77429 : Chain :=
  ⟨⟨365360082706, 835884417024⟩, 19,
    [⟨⟨256604063572, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨50687222356, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨270331852978, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨28511562619, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r77429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365360082706 835884417024 :=
  path (face J) hinv route13r77429 (by decide +kernel)

/-- Row (2,12), `t = 77456 + 177147z`: buyer `365487484690 + 835884417024z`. -/
def route13r77456 : Chain :=
  ⟨⟨365487484690, 835884417024⟩, 19,
    [⟨⟨135213059188, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨101409794443, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨202819588786, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r77456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365487484690 835884417024 :=
  path (face J) hinv route13r77456 (by decide +kernel)

/-- Row (2,12), `t = 77475 + 177147z`: buyer `365577137938 + 835884417024z`. -/
def route13r77475 : Chain :=
  ⟨⟨365577137938, 835884417024⟩, 19,
    [⟨⟨152152004971, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨57057001867, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨67623113323, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r77475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365577137938 835884417024 :=
  path (face J) hinv route13r77475 (by decide +kernel)

/-- Row (2,12), `t = 77770 + 177147z`: buyer `366969122578 + 835884417024z`. -/
def route13r77770 : Chain :=
  ⟨⟨366969122578, 835884417024⟩, 19,
    [⟨⟨135761195035, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r77770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366969122578 835884417024 :=
  path (face J) hinv route13r77770 (by decide +kernel)

/-- Row (2,12), `t = 77961 + 177147z`: buyer `367870373650 + 835884417024z`. -/
def route13r77961 : Chain :=
  ⟨⟨367870373650, 835884417024⟩, 19,
    [⟨⟨326995887691, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨51035480596, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨136094615371, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨34023653812, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r77961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367870373650 835884417024 :=
  path (face J) hinv route13r77961 (by decide +kernel)

/-- Row (2,12), `t = 78025 + 177147z`: buyer `368172363538 + 835884417024z`. -/
def route13r78025 : Chain :=
  ⟨⟨368172363538, 835884417024⟩, 19,
    [⟨⟨172386145522, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨359543323, 816293376⟩, false, 9, 9⟩,
     ⟨⟨8512896052, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨136206337204, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r78025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368172363538 835884417024 :=
  path (face J) hinv route13r78025 (by decide +kernel)

/-- Row (2,12), `t = 78100 + 177147z`: buyer `368526257938 + 835884417024z`. -/
def route13r78100 : Chain :=
  ⟨⟨368526257938, 835884417024⟩, 19,
    [⟨⟨310944030130, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨68168630683, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨25563236491, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨230069128564, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r78100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368526257938 835884417024 :=
  path (face J) hinv route13r78100 (by decide +kernel)

/-- Row (2,12), `t = 78193 + 177147z`: buyer `368965086994 + 835884417024z`. -/
def route13r78193 : Chain :=
  ⟨⟨368965086994, 835884417024⟩, 19,
    [⟨⟨16195998331, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨136499607316, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨272999214676, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r78193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368965086994 835884417024 :=
  path (face J) hinv route13r78193 (by decide +kernel)

/-- Row (2,12), `t = 78211 + 177147z`: buyer `369050021650 + 835884417024z`. -/
def route13r78211 : Chain :=
  ⟨⟨369050021650, 835884417024⟩, 19,
    [⟨⟨230396111668, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨136531029106, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨17299219762, 39182082048⟩, true, 13, 13⟩,
     ⟨⟨76798703899, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨76798703890, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r78211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369050021650 835884417024 :=
  path (face J) hinv route13r78211 (by decide +kernel)

/-- Row (2,12), `t = 78293 + 177147z`: buyer `369436946194 + 835884417024z`. -/
def route13r78293 : Chain :=
  ⟨⟨369436946194, 835884417024⟩, 19,
    [⟨⟨311712423346, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨153758444500, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨76879222363, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨72975199348, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨136674172891, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r78293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369436946194 835884417024 :=
  path (face J) hinv route13r78293 (by decide +kernel)

/-- Row (2,12), `t = 78464 + 177147z`: buyer `370243825426 + 835884417024z`. -/
def route13r78464 : Chain :=
  ⟨⟨370243825426, 835884417024⟩, 19,
    [⟨⟨136972679995, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨36567291403, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨36567291412, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4063032379, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨346712095666, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨86678024059, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r78464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370243825426 835884417024 :=
  path (face J) hinv route13r78464 (by decide +kernel)

/-- Row (2,12), `t = 78589 + 177147z`: buyer `370833649426 + 835884417024z`. -/
def route13r78589 : Chain :=
  ⟨⟨370833649426, 835884417024⟩, 19,
    [⟨⟨73251091243, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨137190886939, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r78589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370833649426 835884417024 :=
  path (face J) hinv route13r78589 (by decide +kernel)

/-- Row (2,12), `t = 78617 + 177147z`: buyer `370965770002 + 835884417024z`. -/
def route13r78617 : Chain :=
  ⟨⟨370965770002, 835884417024⟩, 19,
    [⟨⟨308789471899, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨293108756500, 660451885056⟩, false, 25, 25⟩,
     ⟨⟨115796051956, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨137239765291, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r78617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370965770002 835884417024 :=
  path (face J) hinv route13r78617 (by decide +kernel)

/-- Row (2,12), `t = 78665 + 177147z`: buyer `371192262418 + 835884417024z`. -/
def route13r78665 : Chain :=
  ⟨⟨371192262418, 835884417024⟩, 19,
    [⟨⟨219965785138, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨57933375508, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨274647113524, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r78665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371192262418 835884417024 :=
  path (face J) hinv route13r78665 (by decide +kernel)

/-- Row (2,12), `t = 78988 + 177147z`: buyer `372716367634 + 835884417024z`. -/
def route13r78988 : Chain :=
  ⟨⟨372716367634, 835884417024⟩, 19,
    [⟨⟨68943701746, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨87256872523, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨87256872532, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r78988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372716367634 835884417024 :=
  path (face J) hinv route13r78988 (by decide +kernel)

/-- Row (2,12), `t = 79094 + 177147z`: buyer `373216538386 + 835884417024z`. -/
def route13r79094 : Chain :=
  ⟨⟨373216538386, 835884417024⟩, 19,
    [⟨⟨98295713812, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77665748914, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨116498623924, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨138072442996, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r79094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373216538386 835884417024 :=
  path (face J) hinv route13r79094 (by decide +kernel)

/-- Row (2,12), `t = 79117 + 177147z`: buyer `373325066002 + 835884417024z`. -/
def route13r79117 : Chain :=
  ⟨⟨373325066002, 835884417024⟩, 19,
    [⟨⟨138112593067, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨58266250228, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨98324297236, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨174798750610, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r79117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373325066002 835884417024 :=
  path (face J) hinv route13r79117 (by decide +kernel)

/-- Row (2,12), `t = 79345 + 177147z`: buyer `374400904978 + 835884417024z`. -/
def route13r79345 : Chain :=
  ⟨⟨374400904978, 835884417024⟩, 19,
    [⟨⟨175302481339, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨277021205083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r79345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374400904978 835884417024 :=
  path (face J) hinv route13r79345 (by decide +kernel)

/-- Row (2,12), `t = 79367 + 177147z`: buyer `374504714002 + 835884417024z`. -/
def route13r79367 : Chain :=
  ⟨⟨374504714002, 835884417024⟩, 19,
    [⟨⟨221928719410, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨116900724628, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨138549006964, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r79367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374504714002 835884417024 :=
  path (face J) hinv route13r79367 (by decide +kernel)

/-- Row (2,12), `t = 79382 + 177147z`: buyer `374575492882 + 835884417024z`. -/
def route13r79382 : Chain :=
  ⟨⟨374575492882, 835884417024⟩, 19,
    [⟨⟨277150383595, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r79382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374575492882 835884417024 :=
  path (face J) hinv route13r79382 (by decide +kernel)

/-- Row (2,12), `t = 79465 + 177147z`: buyer `374967136018 + 835884417024z`. -/
def route13r79465 : Chain :=
  ⟨⟨374967136018, 835884417024⟩, 19,
    [⟨⟨37033791211, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨69360040603, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r79465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374967136018 835884417024 :=
  path (face J) hinv route13r79465 (by decide +kernel)

/-- Row (2,12), `t = 79581 + 177147z`: buyer `375514492690 + 835884417024z`. -/
def route13r79581 : Chain :=
  ⟨⟨375514492690, 835884417024⟩, 19,
    [⟨⟨333790660171, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨117215924491, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨74175702283, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨166895330068, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨55631776699, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨312575798827, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨277845154507, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r79581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375514492690 835884417024 :=
  path (face J) hinv route13r79581 (by decide +kernel)

/-- Row (2,12), `t = 79673 + 177147z`: buyer `375948603154 + 835884417024z`. -/
def route13r79673 : Chain :=
  ⟨⟨375948603154, 835884417024⟩, 19,
    [⟨⟨111392178706, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨139083177556, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨24753817522, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17385397138, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨352054293211, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r79673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375948603154 835884417024 :=
  path (face J) hinv route13r79673 (by decide +kernel)

/-- Row (2,12), `t = 80038 + 177147z`: buyer `377670889234 + 835884417024z`. -/
def route13r80038 : Chain :=
  ⟨⟨377670889234, 835884417024⟩, 19,
    [⟨⟨298406628532, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨74601657172, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨104790256939, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨139720341844, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r80038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377670889234 835884417024 :=
  path (face J) hinv route13r80038 (by decide +kernel)

/-- Row (2,12), `t = 80039 + 177147z`: buyer `377675607826 + 835884417024z`. -/
def route13r80039 : Chain :=
  ⟨⟨377675607826, 835884417024⟩, 19,
    [⟨⟨198940237867, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨34930521874, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨157187348434, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r80039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377675607826 835884417024 :=
  path (face J) hinv route13r80039 (by decide +kernel)

/-- Row (2,12), `t = 80678 + 177147z`: buyer `380690788114 + 835884417024z`. -/
def route13r80678 : Chain :=
  ⟨⟨380690788114, 835884417024⟩, 19,
    [⟨⟨66842826994, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨105628171051, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨89123769163, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨160603926292, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨281675122804, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r80678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380690788114 835884417024 :=
  path (face J) hinv route13r80678 (by decide +kernel)

/-- Row (2,12), `t = 80687 + 177147z`: buyer `380733255442 + 835884417024z`. -/
def route13r80687 : Chain :=
  ⟨⟨380733255442, 835884417024⟩, 19,
    [⟨⟨316919862676, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨158459931442, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨267401134315, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨281706544603, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r80687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380733255442 835884417024 :=
  path (face J) hinv route13r80687 (by decide +kernel)

/-- Row (2,12), `t = 80849 + 177147z`: buyer `381497667346 + 835884417024z`. -/
def route13r80849 : Chain :=
  ⟨⟨381497667346, 835884417024⟩, 19,
    [⟨⟨66984501259, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨282272137003, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r80849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381497667346 835884417024 :=
  path (face J) hinv route13r80849 (by decide +kernel)

/-- Row (2,12), `t = 80923 + 177147z`: buyer `381846843154 + 835884417024z`. -/
def route13r80923 : Chain :=
  ⟨⟨381846843154, 835884417024⟩, 19,
    [⟨⟨37713268459, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1767809458, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨282530494027, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r80923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381846843154 835884417024 :=
  path (face J) hinv route13r80923 (by decide +kernel)

/-- Row (2,12), `t = 81127 + 177147z`: buyer `382809435922 + 835884417024z`. -/
def route13r81127 : Chain :=
  ⟨⟨382809435922, 835884417024⟩, 19,
    [⟨⟨283242721483, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨85068763570, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨238986045874, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨119493023131, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r81127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382809435922 835884417024 :=
  path (face J) hinv route13r81127 (by decide +kernel)

/-- Row (2,12), `t = 81227 + 177147z`: buyer `383281295122 + 835884417024z`. -/
def route13r81227 : Chain :=
  ⟨⟨383281295122, 835884417024⟩, 19,
    [⟨⟨323393592754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨141795926299, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨44865117307, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r81227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383281295122 835884417024 :=
  path (face J) hinv route13r81227 (by decide +kernel)

/-- Row (2,12), `t = 81560 + 177147z`: buyer `384852586258 + 835884417024z`. -/
def route13r81560 : Chain :=
  ⟨⟨384852586258, 835884417024⟩, 19,
    [⟨⟨324719369650, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨120130787476, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨71188614802, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r81560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384852586258 835884417024 :=
  path (face J) hinv route13r81560 (by decide +kernel)

/-- Row (2,12), `t = 81569 + 177147z`: buyer `384895053586 + 835884417024z`. -/
def route13r81569 : Chain :=
  ⟨⟨384895053586, 835884417024⟩, 19,
    [⟨⟨324755201458, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨142392940498, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨120144043540, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨2815876018, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨160192058068, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r81569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384895053586 835884417024 :=
  path (face J) hinv route13r81569 (by decide +kernel)

/-- Row (2,12), `t = 81622 + 177147z`: buyer `385145138962 + 835884417024z`. -/
def route13r81622 : Chain :=
  ⟨⟨385145138962, 835884417024⟩, 19,
    [⟨⟨324966210994, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨284970920491, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨71242730155, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨284970920500, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r81622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385145138962 835884417024 :=
  path (face J) hinv route13r81622 (by decide +kernel)

/-- Row (2,12), `t = 81631 + 177147z`: buyer `385187606290 + 835884417024z`. -/
def route13r81631 : Chain :=
  ⟨⟨385187606290, 835884417024⟩, 19,
    [⟨⟨35625292786, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨53437939147, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨285002342299, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r81631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385187606290 835884417024 :=
  path (face J) hinv route13r81631 (by decide +kernel)

/-- Row (2,12), `t = 81659 + 177147z`: buyer `385319726866 + 835884417024z`. -/
def route13r81659 : Chain :=
  ⟨⟨385319726866, 835884417024⟩, 19,
    [⟨⟨325113519538, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨285100099003, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨240553208539, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r81659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385319726866 835884417024 :=
  path (face J) hinv route13r81659 (by decide +kernel)

/-- Row (2,12), `t = 81751 + 177147z`: buyer `385753837330 + 835884417024z`. -/
def route13r81751 : Chain :=
  ⟨⟨385753837330, 835884417024⟩, 19,
    [⟨⟨71355324907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨313573204, 679477248⟩, true, 23, 23⟩,
     ⟨⟨214065974836, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨160549481044, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r81751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385753837330 835884417024 :=
  path (face J) hinv route13r81751 (by decide +kernel)

/-- Row (2,12), `t = 81833 + 177147z`: buyer `386140761874 + 835884417024z`. -/
def route13r81833 : Chain :=
  ⟨⟨386140761874, 835884417024⟩, 19,
    [⟨⟨214280690356, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨71426896786, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r81833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386140761874 835884417024 :=
  path (face J) hinv route13r81833 (by decide +kernel)

/-- Row (2,12), `t = 82066 + 177147z`: buyer `387240193810 + 835884417024z`. -/
def route13r82066 : Chain :=
  ⟨⟨387240193810, 835884417024⟩, 19,
    [⟨⟨286521062635, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r82066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387240193810 835884417024 :=
  path (face J) hinv route13r82066 (by decide +kernel)

/-- Row (2,12), `t = 82217 + 177147z`: buyer `387952701202 + 835884417024z`. -/
def route13r82217 : Chain :=
  ⟨⟨387952701202, 835884417024⟩, 19,
    [⟨⟨327335091634, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨121098480724, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5045770027, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨25544210779, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨143524125307, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r82217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387952701202 835884417024 :=
  path (face J) hinv route13r82217 (by decide +kernel)

/-- Row (2,12), `t = 82219 + 177147z`: buyer `387962138386 + 835884417024z`. -/
def route13r82219 : Chain :=
  ⟨⟨387962138386, 835884417024⟩, 19,
    [⟨⟨38317248235, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨25544832139, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨287055233236, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r82219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387962138386 835884417024 :=
  path (face J) hinv route13r82219 (by decide +kernel)

/-- Row (2,12), `t = 82301 + 177147z`: buyer `388349062930 + 835884417024z`. -/
def route13r82301 : Chain :=
  ⟨⟨388349062930, 835884417024⟩, 19,
    [⟨⟨327669521842, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨143670760372, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨15152775508, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨68187489787, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r82301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388349062930 835884417024 :=
  path (face J) hinv route13r82301 (by decide +kernel)

/-- Row (2,12), `t = 82689 + 177147z`: buyer `390179876626 + 835884417024z`. -/
def route13r82689 : Chain :=
  ⟨⟨390179876626, 835884417024⟩, 19,
    [⟨⟨45672633019, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨308290273291, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨144348074731, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨182690532082, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r82689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390179876626 835884417024 :=
  path (face J) hinv route13r82689 (by decide +kernel)

/-- Row (2,12), `t = 82694 + 177147z`: buyer `390203469586 + 835884417024z`. -/
def route13r82694 : Chain :=
  ⟨⟨390203469586, 835884417024⟩, 19,
    [⟨⟨144356803003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨121801052539, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r82694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390203469586 835884417024 :=
  path (face J) hinv route13r82694 (by decide +kernel)

/-- Row (2,12), `t = 82714 + 177147z`: buyer `390297841426 + 835884417024z`. -/
def route13r82714 : Chain :=
  ⟨⟨390297841426, 835884417024⟩, 19,
    [⟨⟨205588986427, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨231287610034, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨288783432244, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r82714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390297841426 835884417024 :=
  path (face J) hinv route13r82714 (by decide +kernel)

/-- Row (2,12), `t = 82718 + 177147z`: buyer `390316715794 + 835884417024z`. -/
def route13r82718 : Chain :=
  ⟨⟨390316715794, 835884417024⟩, 19,
    [⟨⟨329329728946, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨205598928475, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨18049837339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2409362443, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨72199349371, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r82718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390316715794 835884417024 :=
  path (face J) hinv route13r82718 (by decide +kernel)

/-- Row (2,12), `t = 82820 + 177147z`: buyer `390798012178 + 835884417024z`. -/
def route13r82820 : Chain :=
  ⟨⟨390798012178, 835884417024⟩, 19,
    [⟨⟨60993318772, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨289153511218, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r82820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390798012178 835884417024 :=
  path (face J) hinv route13r82820 (by decide +kernel)

/-- Row (2,12), `t = 82973 + 177147z`: buyer `391519956754 + 835884417024z`. -/
def route13r82973 : Chain :=
  ⟨⟨391519956754, 835884417024⟩, 19,
    [⟨⟨289687681819, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r82973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391519956754 835884417024 :=
  path (face J) hinv route13r82973 (by decide +kernel)

/-- Row (2,12), `t = 83048 + 177147z`: buyer `391873851154 + 835884417024z`. -/
def route13r83048 : Chain :=
  ⟨⟨391873851154, 835884417024⟩, 19,
    [⟨⟨116110770706, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨289949530132, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨7645153627, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1209487195, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨68806382644, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r83048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391873851154 835884417024 :=
  path (face J) hinv route13r83048 (by decide +kernel)

/-- Row (2,12), `t = 83362 + 177147z`: buyer `393355489042 + 835884417024z`. -/
def route13r83362 : Chain :=
  ⟨⟨393355489042, 835884417024⟩, 19,
    [⟨⟨291045801835, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4547590642, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨92088710740, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r83362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 393355489042 835884417024 :=
  path (face J) hinv route13r83362 (by decide +kernel)

/-- Row (2,12), `t = 83503 + 177147z`: buyer `394020810514 + 835884417024z`. -/
def route13r83503 : Chain :=
  ⟨⟨394020810514, 835884417024⟩, 19,
    [⟨⟨145769038354, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨87560180146, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨4864454443, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨103775028283, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r83503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394020810514 835884417024 :=
  path (face J) hinv route13r83503 (by decide +kernel)

/-- Row (2,12), `t = 83635 + 177147z`: buyer `394643664658 + 835884417024z`. -/
def route13r83635 : Chain :=
  ⟨⟨394643664658, 835884417024⟩, 19,
    [⟨⟨30796762123, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨291998929780, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r83635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394643664658 835884417024 :=
  path (face J) hinv route13r83635 (by decide +kernel)

/-- Row (2,12), `t = 83720 + 177147z`: buyer `395044744978 + 835884417024z`. -/
def route13r83720 : Chain :=
  ⟨⟨395044744978, 835884417024⟩, 19,
    [⟨⟨333319003570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨328832652619, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨385785883, 816293376⟩, false, 9, 9⟩,
     ⟨⟨27402721003, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨36536961403, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r83720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395044744978 835884417024 :=
  path (face J) hinv route13r83720 (by decide +kernel)

/-- Row (2,12), `t = 83902 + 177147z`: buyer `395903528722 + 835884417024z`. -/
def route13r83902 : Chain :=
  ⟨⟨395903528722, 835884417024⟩, 19,
    [⟨⟨73232777458, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨146465554708, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨329547498580, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r83902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395903528722 835884417024 :=
  path (face J) hinv route13r83902 (by decide +kernel)

/-- Row (2,12), `t = 83957 + 177147z`: buyer `396163051282 + 835884417024z`. -/
def route13r83957 : Chain :=
  ⟨⟨396163051282, 835884417024⟩, 19,
    [⟨⟨334262574514, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨123661321291, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨164881761778, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨146561565979, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r83957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396163051282 835884417024 :=
  path (face J) hinv route13r83957 (by decide +kernel)

/-- Row (2,12), `t = 83993 + 177147z`: buyer `396332920594 + 835884417024z`. -/
def route13r83993 : Chain :=
  ⟨⟨396332920594, 835884417024⟩, 19,
    [⟨⟨36656102395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨156575968660, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨329904921556, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r83993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396332920594 835884417024 :=
  path (face J) hinv route13r83993 (by decide +kernel)

/-- Row (2,12), `t = 84107 + 177147z`: buyer `396870840082 + 835884417024z`. -/
def route13r84107 : Chain :=
  ⟨⟨396870840082, 835884417024⟩, 19,
    [⟨⟨293646828619, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨241957531, 509607936⟩, true, 21, 21⟩,
     ⟨⟨293646828628, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r84107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396870840082 835884417024 :=
  path (face J) hinv route13r84107 (by decide +kernel)

/-- Row (2,12), `t = 84116 + 177147z`: buyer `396913307410 + 835884417024z`. -/
def route13r84116 : Chain :=
  ⟨⟨396913307410, 835884417024⟩, 19,
    [⟨⟨61947755947, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨293678250427, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r84116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396913307410 835884417024 :=
  path (face J) hinv route13r84116 (by decide +kernel)

/-- Row (2,12), `t = 84181 + 177147z`: buyer `397220015890 + 835884417024z`. -/
def route13r84181 : Chain :=
  ⟨⟨397220015890, 835884417024⟩, 19,
    [⟨⟨8718134779, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨82660833460, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨293905185652, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r84181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397220015890 835884417024 :=
  path (face J) hinv route13r84181 (by decide +kernel)

/-- Row (2,12), `t = 84232 + 177147z`: buyer `397460664082 + 835884417024z`. -/
def route13r84232 : Chain :=
  ⟨⟨397460664082, 835884417024⟩, 19,
    [⟨⟨335357435314, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨294083242507, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨104680997947, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r84232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397460664082 835884417024 :=
  path (face J) hinv route13r84232 (by decide +kernel)

/-- Row (2,12), `t = 85063 + 177147z`: buyer `401381814034 + 835884417024z`. -/
def route13r85063 : Chain :=
  ⟨⟨401381814034, 835884417024⟩, 19,
    [⟨⟨83526896827, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨37123065163, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35237909611, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨74246130514, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r85063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401381814034 835884417024 :=
  path (face J) hinv route13r85063 (by decide +kernel)

/-- Row (2,12), `t = 85106 + 177147z`: buyer `401584713490 + 835884417024z`. -/
def route13r85106 : Chain :=
  ⟨⟨401584713490, 835884417024⟩, 19,
    [⟨⟨105767167339, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨74283661972, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨141022889803, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨297134648434, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401584713490 835884417024 :=
  path (face J) hinv route13r85106 (by decide +kernel)

/-- Row (2,12), `t = 85178 + 177147z`: buyer `401924452114 + 835884417024z`. -/
def route13r85178 : Chain :=
  ⟨⟨401924452114, 835884417024⟩, 19,
    [⟨⟨167279637844, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨111519758548, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨148693011508, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18586626427, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r85178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401924452114 835884417024 :=
  path (face J) hinv route13r85178 (by decide +kernel)

/-- Row (2,12), `t = 85296 + 177147z`: buyer `402481245970 + 835884417024z`. -/
def route13r85296 : Chain :=
  ⟨⟨402481245970, 835884417024⟩, 19,
    [⟨⟨297797997547, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402481245970 835884417024 :=
  path (face J) hinv route13r85296 (by decide +kernel)

/-- Row (2,12), `t = 85336 + 177147z`: buyer `402669989650 + 835884417024z`. -/
def route13r85336 : Chain :=
  ⟨⟨402669989650, 835884417024⟩, 19,
    [⟨⟨212106002779, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨125692445908, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨251384892274, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨74484412498, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r85336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402669989650 835884417024 :=
  path (face J) hinv route13r85336 (by decide +kernel)

/-- Row (2,12), `t = 85343 + 177147z`: buyer `402703019794 + 835884417024z`. -/
def route13r85343 : Chain :=
  ⟨⟨402703019794, 835884417024⟩, 19,
    [⟨⟨74490522292, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨94277067211, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨335207350315, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r85343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402703019794 835884417024 :=
  path (face J) hinv route13r85343 (by decide +kernel)

/-- Row (2,12), `t = 85379 + 177147z`: buyer `402872889106 + 835884417024z`. -/
def route13r85379 : Chain :=
  ⟨⟨402872889106, 835884417024⟩, 19,
    [⟨⟨74521944091, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r85379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402872889106 835884417024 :=
  path (face J) hinv route13r85379 (by decide +kernel)

/-- Row (2,12), `t = 85407 + 177147z`: buyer `403005009682 + 835884417024z`. -/
def route13r85407 : Chain :=
  ⟨⟨403005009682, 835884417024⟩, 19,
    [⟨⟨340035476914, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨94347766324, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨298185532939, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨298185533083, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨141521649490, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r85407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403005009682 835884417024 :=
  path (face J) hinv route13r85407 (by decide +kernel)

/-- Row (2,12), `t = 85421 + 177147z`: buyer `403071069970 + 835884417024z`. -/
def route13r85421 : Chain :=
  ⟨⟨403071069970, 835884417024⟩, 19,
    [⟨⟨298234411435, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r85421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403071069970 835884417024 :=
  path (face J) hinv route13r85421 (by decide +kernel)

/-- Row (2,12), `t = 85453 + 177147z`: buyer `403222064914 + 835884417024z`. -/
def route13r85453 : Chain :=
  ⟨⟨403222064914, 835884417024⟩, 19,
    [⟨⟨37293266674, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨111879800011, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨298346133394, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403222064914 835884417024 :=
  path (face J) hinv route13r85453 (by decide +kernel)

/-- Row (2,12), `t = 85493 + 177147z`: buyer `403410808594 + 835884417024z`. -/
def route13r85493 : Chain :=
  ⟨⟨403410808594, 835884417024⟩, 19,
    [⟨⟨340377869746, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨149242892914, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨298485786034, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨125923690900, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r85493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403410808594 835884417024 :=
  path (face J) hinv route13r85493 (by decide +kernel)

/-- Row (2,12), `t = 85531 + 177147z`: buyer `403590115090 + 835884417024z`. -/
def route13r85531 : Chain :=
  ⟨⟨403590115090, 835884417024⟩, 19,
    [⟨⟨149309227819, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨223963841611, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨251959321963, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r85531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403590115090 835884417024 :=
  path (face J) hinv route13r85531 (by decide +kernel)

/-- Row (2,12), `t = 85646 + 177147z`: buyer `404132753170 + 835884417024z`. -/
def route13r85646 : Chain :=
  ⟨⟨404132753170, 835884417024⟩, 19,
    [⟨⟨126149044123, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨149509978219, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r85646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404132753170 835884417024 :=
  path (face J) hinv route13r85646 (by decide +kernel)

/-- Row (2,12), `t = 85694 + 177147z`: buyer `404359245586 + 835884417024z`. -/
def route13r85694 : Chain :=
  ⟨⟨404359245586, 835884417024⟩, 19,
    [⟨⟨299187539371, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404359245586 835884417024 :=
  path (face J) hinv route13r85694 (by decide +kernel)

/-- Row (2,12), `t = 85812 + 177147z`: buyer `404916039442 + 835884417024z`. -/
def route13r85812 : Chain :=
  ⟨⟨404916039442, 835884417024⟩, 19,
    [⟨⟨37449939259, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨42131181682, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨149799757042, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r85812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404916039442 835884417024 :=
  path (face J) hinv route13r85812 (by decide +kernel)

/-- Row (2,12), `t = 85889 + 177147z`: buyer `405279371026 + 835884417024z`. -/
def route13r85889 : Chain :=
  ⟨⟨405279371026, 835884417024⟩, 19,
    [⟨⟨341954469298, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨53370122932, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨47440109611, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨74967086260, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r85889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405279371026 835884417024 :=
  path (face J) hinv route13r85889 (by decide +kernel)

/-- Row (2,12), `t = 85921 + 177147z`: buyer `405430365970 + 835884417024z`. -/
def route13r85921 : Chain :=
  ⟨⟨405430365970, 835884417024⟩, 19,
    [⟨⟨37497508372, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨224985051604, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨299980066996, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405430365970 835884417024 :=
  path (face J) hinv route13r85921 (by decide +kernel)

/-- Row (2,12), `t = 85967 + 177147z`: buyer `405647421202 + 835884417024z`. -/
def route13r85967 : Chain :=
  ⟨⟨405647421202, 835884417024⟩, 19,
    [⟨⟨213674361778, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨160255771435, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨47483191540, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨18758791666, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨300140667307, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r85967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405647421202 835884417024 :=
  path (face J) hinv route13r85967 (by decide +kernel)

/-- Row (2,12), `t = 86118 + 177147z`: buyer `406359928594 + 835884417024z`. -/
def route13r86118 : Chain :=
  ⟨⟨406359928594, 835884417024⟩, 19,
    [⟨⟨169125668596, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨33863327380, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨7927765714, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨150333927643, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨253688502898, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r86118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406359928594 835884417024 :=
  path (face J) hinv route13r86118 (by decide +kernel)

/-- Row (2,12), `t = 86120 + 177147z`: buyer `406369365778 + 835884417024z`. -/
def route13r86120 : Chain :=
  ⟨⟨406369365778, 835884417024⟩, 19,
    [⟨⟨21141199540, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨300674837908, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r86120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406369365778 835884417024 :=
  path (face J) hinv route13r86120 (by decide +kernel)

/-- Row (2,12), `t = 86225 + 177147z`: buyer `406864817938 + 835884417024z`. -/
def route13r86225 : Chain :=
  ⟨⟨406864817938, 835884417024⟩, 19,
    [⟨⟨241105077298, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨2351886130, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨150520712788, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r86225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406864817938 835884417024 :=
  path (face J) hinv route13r86225 (by decide +kernel)

/-- Row (2,12), `t = 86483 + 177147z`: buyer `408082214674 + 835884417024z`. -/
def route13r86483 : Chain :=
  ⟨⟨408082214674, 835884417024⟩, 19,
    [⟨⟨127381858804, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨40304416267, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨150971091922, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r86483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408082214674 835884417024 :=
  path (face J) hinv route13r86483 (by decide +kernel)

/-- Row (2,12), `t = 86527 + 177147z`: buyer `408289832722 + 835884417024z`. -/
def route13r86527 : Chain :=
  ⟨⟨408289832722, 835884417024⟩, 19,
    [⟨⟨80649843499, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨302095801531, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r86527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408289832722 835884417024 :=
  path (face J) hinv route13r86527 (by decide +kernel)

/-- Row (2,12), `t = 86638 + 177147z`: buyer `408813596434 + 835884417024z`. -/
def route13r86638 : Chain :=
  ⟨⟨408813596434, 835884417024⟩, 19,
    [⟨⟨344936471986, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨85073438548, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨23926904587, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨302483337067, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r86638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408813596434 835884417024 :=
  path (face J) hinv route13r86638 (by decide +kernel)

/-- Row (2,12), `t = 86744 + 177147z`: buyer `409313767186 + 835884417024z`. -/
def route13r86744 : Chain :=
  ⟨⟨409313767186, 835884417024⟩, 19,
    [⟨⟨255532569778, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨75713354011, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r86744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409313767186 835884417024 :=
  path (face J) hinv route13r86744 (by decide +kernel)

/-- Row (2,12), `t = 86768 + 177147z`: buyer `409427013394 + 835884417024z`. -/
def route13r86768 : Chain :=
  ⟨⟨409427013394, 835884417024⟩, 19,
    [⟨⟨302937207499, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2527327243, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨10650136276, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3993801076, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨340804358452, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r86768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409427013394 835884417024 :=
  path (face J) hinv route13r86768 (by decide +kernel)

/-- Row (2,12), `t = 86837 + 177147z`: buyer `409752596242 + 835884417024z`. -/
def route13r86837 : Chain :=
  ⟨⟨409752596242, 835884417024⟩, 19,
    [⟨⟨215836758514, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨113691790450, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨39520891, 80621568⟩, true, 12, 12⟩,
     ⟨⟨303178107979, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r86837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409752596242 835884417024 :=
  path (face J) hinv route13r86837 (by decide +kernel)

/-- Row (2,12), `t = 87110 + 177147z`: buyer `411040771858 + 835884417024z`. -/
def route13r87110 : Chain :=
  ⟨⟨411040771858, 835884417024⟩, 19,
    [⟨⟨384916095451, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨108257651956, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨24057255988, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨304131235915, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r87110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411040771858 835884417024 :=
  path (face J) hinv route13r87110 (by decide +kernel)

/-- Row (2,12), `t = 87187 + 177147z`: buyer `411404103442 + 835884417024z`. -/
def route13r87187 : Chain :=
  ⟨⟨411404103442, 835884417024⟩, 19,
    [⟨⟨19025004178, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1904648626, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨152200033435, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r87187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411404103442 835884417024 :=
  path (face J) hinv route13r87187 (by decide +kernel)

/-- Row (2,12), `t = 87212 + 177147z`: buyer `411522068242 + 835884417024z`. -/
def route13r87212 : Chain :=
  ⟨⟨411522068242, 835884417024⟩, 19,
    [⟨⟨304487349652, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨21409266772, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨96341700475, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r87212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411522068242 835884417024 :=
  path (face J) hinv route13r87212 (by decide +kernel)

/-- Row (2,12), `t = 87391 + 177147z`: buyer `412366696210 + 835884417024z`. -/
def route13r87391 : Chain :=
  ⟨⟨412366696210, 835884417024⟩, 19,
    [⟨⟨152556147163, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨91637043634, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨5090946859, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨108606866491, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r87391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412366696210 835884417024 :=
  path (face J) hinv route13r87391 (by decide +kernel)

/-- Row (2,12), `t = 87511 + 177147z`: buyer `412932927250 + 835884417024z`. -/
def route13r87511 : Chain :=
  ⟨⟨412932927250, 835884417024⟩, 19,
    [⟨⟨348412157362, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨343722658123, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨152765625835, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r87511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412932927250 835884417024 :=
  path (face J) hinv route13r87511 (by decide +kernel)

/-- Row (2,12), `t = 87536 + 177147z`: buyer `413050892050 + 835884417024z`. -/
def route13r87536 : Chain :=
  ⟨⟨413050892050, 835884417024⟩, 19,
    [⟨⟨108787066219, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨290098843435, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨27196766578, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨305618534452, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r87536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 413050892050 835884417024 :=
  path (face J) hinv route13r87536 (by decide +kernel)

/-- Row (2,12), `t = 87756 + 177147z`: buyer `414088982290 + 835884417024z`. -/
def route13r87756 : Chain :=
  ⟨⟨414088982290, 835884417024⟩, 19,
    [⟨⟨153193311442, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨145413963595, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨109060472692, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨344684950795, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨172342475380, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r87756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 414088982290 835884417024 :=
  path (face J) hinv route13r87756 (by decide +kernel)

/-- Row (2,12), `t = 88031 + 177147z`: buyer `415386595090 + 835884417024z`. -/
def route13r88031 : Chain :=
  ⟨⟨415386595090, 835884417024⟩, 19,
    [⟨⟨145869641074, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨129661903252, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨307346733451, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r88031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415386595090 835884417024 :=
  path (face J) hinv route13r88031 (by decide +kernel)

/-- Row (2,12), `t = 88094 + 177147z`: buyer `415683866386 + 835884417024z`. -/
def route13r88094 : Chain :=
  ⟨⟨415683866386, 835884417024⟩, 19,
    [⟨⟨97316021755, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨346012521778, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨64877347828, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨129754695700, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨9611458939, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r88094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415683866386 835884417024 :=
  path (face J) hinv route13r88094 (by decide +kernel)

/-- Row (2,12), `t = 88238 + 177147z`: buyer `416363343634 + 835884417024z`. -/
def route13r88238 : Chain :=
  ⟨⟨416363343634, 835884417024⟩, 19,
    [⟨⟨194950189243, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨406604827, 816293376⟩, false, 9, 9⟩,
     ⟨⟨57763018891, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨154034717428, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r88238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416363343634 835884417024 :=
  path (face J) hinv route13r88238 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row13A
