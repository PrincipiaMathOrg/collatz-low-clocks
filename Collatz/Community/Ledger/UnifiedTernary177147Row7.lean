import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,7): 61 new classes

Formalizes the 61 new exact face-price Bottom-helper paths of
n-32716ba9ec on row (2,7) (t mod 177147 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 61 whole ternary progressions only (each 1/177147
of its row parameter, not lifts of the 152 mod-59049 classes,
whose 456 lifts are excluded; parents 1913, 6339, 10683, 22383 mod 59049
have all three lifts paid by separate certificates without a mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row7
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,7), `t = 1913 + 177147z`: buyer `141098770 + 13060694016z`. -/
def route7r1913 : Chain :=
  ⟨⟨141098770, 13060694016⟩, 13,
    [⟨⟨9787474, 905969664⟩, true, 25, 25⟩,
     ⟨⟨104399659, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29362411, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1161307, 107495424⟩, true, 14, 14⟩,
     ⟨⟨132130900, 12230590464⟩, false, 24, 24⟩], 13⟩

theorem row7r1913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141098770 13060694016 :=
  path (face J) hinv route7r1913 (by decide +kernel)

/-- Row (2,7), `t = 2107 + 177147z`: buyer `155402002 + 13060694016z`. -/
def route7r2107 : Chain :=
  ⟨⟨155402002, 13060694016⟩, 13,
    [⟨⟨138135115, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨40928923, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨10779634, 905969664⟩, true, 25, 25⟩,
     ⟨⟨57491380, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r2107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155402002 13060694016 :=
  path (face J) hinv route7r2107 (by decide +kernel)

/-- Row (2,7), `t = 2700 + 177147z`: buyer `199122706 + 13060694016z`. -/
def route7r2700 : Chain :=
  ⟨⟨199122706, 13060694016⟩, 13,
    [⟨⟨186466987, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨36832978, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨7769458, 509607936⟩, true, 21, 21⟩,
     ⟨⟨41437108, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r2700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199122706 13060694016 :=
  path (face J) hinv route7r2700 (by decide +kernel)

/-- Row (2,7), `t = 6339 + 177147z`: buyer `467418898 + 13060694016z`. -/
def route7r6339 : Chain :=
  ⟨⟨467418898, 13060694016⟩, 13,
    [⟨⟨276988978, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨64846036, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨172922644, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨172922923, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨291807316, 8153726976⟩, false, 25, 25⟩], 13⟩

theorem row7r6339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 467418898 13060694016 :=
  path (face J) hinv route7r6339 (by decide +kernel)

/-- Row (2,7), `t = 10683 + 177147z`: buyer `787693330 + 13060694016z`. -/
def route7r10683 : Chain :=
  ⟨⟨787693330, 13060694016⟩, 13,
    [⟨⟨414916651, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨23050900, 382205952⟩, false, 19, 19⟩,
     ⟨⟨291408715, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨81958843, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨327835378, 5435817984⟩, false, 26, 26⟩], 13⟩

theorem row7r10683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787693330 13060694016 :=
  path (face J) hinv route7r10683 (by decide +kernel)

/-- Row (2,7), `t = 12313 + 177147z`: buyer `907869970 + 13060694016z`. -/
def route7r12313 : Chain :=
  ⟨⟨907869970, 13060694016⟩, 13,
    [⟨⟨806995531, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨377852500, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨671737780, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r12313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 907869970 13060694016 :=
  path (face J) hinv route7r12313 (by decide +kernel)

/-- Row (2,7), `t = 18408 + 177147z`: buyer `1357242130 + 13060694016z`. -/
def route7r18408 : Chain :=
  ⟨⟨1357242130, 13060694016⟩, 13,
    [⟨⟨804291634, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨178731442, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨502115275, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1004230603, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1004230612, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r18408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1357242130 13060694016 :=
  path (face J) hinv route7r18408 (by decide +kernel)

/-- Row (2,7), `t = 22383 + 177147z`: buyer `1650310930 + 13060694016z`. -/
def route7r22383 : Chain :=
  ⟨⟨1650310930, 13060694016⟩, 13,
    [⟨⟨1545421483, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1159066171, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨610536907, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨343426996, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r22383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1650310930 13060694016 :=
  path (face J) hinv route7r22383 (by decide +kernel)

/-- Row (2,7), `t = 23322 + 177147z`: buyer `1719541522 + 13060694016z`. -/
def route7r23322 : Chain :=
  ⟨⟨1719541522, 13060694016⟩, 13,
    [⟨⟨1018987570, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨715667572, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨536750740, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨636149035, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1272297844, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r23322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1719541522 13060694016 :=
  path (face J) hinv route7r23322 (by decide +kernel)

/-- Row (2,7), `t = 24414 + 177147z`: buyer `1800052498 + 13060694016z`. -/
def route7r24414 : Chain :=
  ⟨⟨1800052498, 13060694016⟩, 13,
    [⟨⟨711131851, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨506264788, 3673320192⟩, false, 8, 8⟩,
     ⟨⟨998901298, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨249725323, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1331868340, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r24414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1800052498 13060694016 :=
  path (face J) hinv route7r24414 (by decide +kernel)

/-- Row (2,7), `t = 29394 + 177147z`: buyer `2167217938 + 13060694016z`. -/
def route7r29394 : Chain :=
  ⟨⟨2167217938, 13060694016⟩, 13,
    [⟨⟨1141579819, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨801768043, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨300663019, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1603535986, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r29394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2167217938 13060694016 :=
  path (face J) hinv route7r29394 (by decide +kernel)

/-- Row (2,7), `t = 29417 + 177147z`: buyer `2168913682 + 13060694016z`. -/
def route7r29417 : Chain :=
  ⟨⟨2168913682, 13060694016⟩, 13,
    [⟨⟨1142473051, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨56418418, 339738624⟩, true, 22, 22⟩,
     ⟨⟨1604790676, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r29417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2168913682 13060694016 :=
  path (face J) hinv route7r29417 (by decide +kernel)

/-- Row (2,7), `t = 30099 + 177147z`: buyer `2219196178 + 13060694016z`. -/
def route7r30099 : Chain :=
  ⟨⟨2219196178, 13060694016⟩, 13,
    [⟨⟨1847244331, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨32471092, 191102976⟩, true, 18, 18⟩,
     ⟨⟨410498740, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r30099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2219196178 13060694016 :=
  path (face J) hinv route7r30099 (by decide +kernel)

/-- Row (2,7), `t = 32124 + 177147z`: buyer `2368495378 + 13060694016z`. -/
def route7r32124 : Chain :=
  ⟨⟨2368495378, 13060694016⟩, 13,
    [⟨⟨311900626, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1752462226, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r32124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2368495378 13060694016 :=
  path (face J) hinv route7r32124 (by decide +kernel)

/-- Row (2,7), `t = 36042 + 177147z`: buyer `2657361682 + 13060694016z`. -/
def route7r36042 : Chain :=
  ⟨⟨2657361682, 13060694016⟩, 13,
    [⟨⟨699881266, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨491548978, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2211970420, 10871635968⟩, false, 27, 27⟩], 13⟩

theorem row7r36042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2657361682 13060694016 :=
  path (face J) hinv route7r36042 (by decide +kernel)

/-- Row (2,7), `t = 36515 + 177147z`: buyer `2692235026 + 13060694016z`. -/
def route7r36515 : Chain :=
  ⟨⟨2692235026, 13060694016⟩, 13,
    [⟨⟨1680749074, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨140062420, 679477248⟩, true, 23, 23⟩,
     ⟨⟨31124980, 150994944⟩, false, 24, 24⟩,
     ⟨⟨373499794, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1991998900, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r36515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2692235026 13060694016 :=
  path (face J) hinv route7r36515 (by decide +kernel)

/-- Row (2,7), `t = 39144 + 177147z`: buyer `2886065938 + 13060694016z`. -/
def route7r39144 : Chain :=
  ⟨⟨2886065938, 13060694016⟩, 13,
    [⟨⟨1710261298, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1067707540, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2135414827, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨800780788, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1801756756, 8153726976⟩, false, 25, 25⟩], 13⟩

theorem row7r39144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2886065938 13060694016 :=
  path (face J) hinv route7r39144 (by decide +kernel)

/-- Row (2,7), `t = 44794 + 177147z`: buyer `3302629138 + 13060694016z`. -/
def route7r44794 : Chain :=
  ⟨⟨3302629138, 13060694016⟩, 13,
    [⟨⟨2935670347, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨1546361227, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14318155, 56623104⟩, true, 21, 21⟩,
     ⟨⟨193295188, 764411904⟩, false, 20, 20⟩,
     ⟨⟨2443632724, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r44794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3302629138 13060694016 :=
  path (face J) hinv route7r44794 (by decide +kernel)

/-- Row (2,7), `t = 50511 + 177147z`: buyer `3724132114 + 13060694016z`. -/
def route7r50511 : Chain :=
  ⟨⟨3724132114, 13060694016⟩, 13,
    [⟨⟨2206893106, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨258328594, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1377752500, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r50511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3724132114 13060694016 :=
  path (face J) hinv route7r50511 (by decide +kernel)

/-- Row (2,7), `t = 60962 + 177147z`: buyer `4494663442 + 13060694016z`. -/
def route7r60962 : Chain :=
  ⟨⟨4494663442, 13060694016⟩, 13,
    [⟨⟨311777362, 905969664⟩, true, 25, 25⟩,
     ⟨⟨831406267, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2494218898, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨36993115, 107495424⟩, true, 14, 14⟩,
     ⟨⟨4208994388, 12230590464⟩, false, 24, 24⟩], 13⟩

theorem row7r60962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4494663442 13060694016 :=
  path (face J) hinv route7r60962 (by decide +kernel)

/-- Row (2,7), `t = 64605 + 177147z`: buyer `4763254546 + 13060694016z`. -/
def route7r64605 : Chain :=
  ⟨⟨4763254546, 13060694016⟩, 13,
    [⟨⟨2822669362, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1762178491, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨371709460, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨705667348, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨3524357170, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r64605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4763254546 13060694016 :=
  path (face J) hinv route7r64605 (by decide +kernel)

/-- Row (2,7), `t = 65388 + 177147z`: buyer `4820983570 + 13060694016z`. -/
def route7r65388 : Chain :=
  ⟨⟨4820983570, 13060694016⟩, 13,
    [⟨⟨3567071179, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3009716308, 8153726976⟩, false, 25, 25⟩], 13⟩

theorem row7r65388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4820983570 13060694016 :=
  path (face J) hinv route7r65388 (by decide +kernel)

/-- Row (2,7), `t = 69732 + 177147z`: buyer `5141258002 + 13060694016z`. -/
def route7r69732 : Chain :=
  ⟨⟨5141258002, 13060694016⟩, 13,
    [⟨⟨2708152363, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨150452884, 382205952⟩, false, 19, 19⟩,
     ⟨⟨1902021490, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨534943675, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨2139774706, 5435817984⟩, false, 26, 26⟩], 13⟩

theorem row7r69732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5141258002 13060694016 :=
  path (face J) hinv route7r69732 (by decide +kernel)

/-- Row (2,7), `t = 78213 + 177147z`: buyer `5766545170 + 13060694016z`. -/
def route7r78213 : Chain :=
  ⟨⟨5766545170, 13060694016⟩, 13,
    [⟨⟨3417211954, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨4266697195, 9663676416⟩, true, 30, 30⟩], 13⟩

theorem row7r78213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5766545170 13060694016 :=
  path (face J) hinv route7r78213 (by decide +kernel)

/-- Row (2,7), `t = 81432 + 177147z`: buyer `6003875602 + 13060694016z`. -/
def route7r81432 : Chain :=
  ⟨⟨6003875602, 13060694016⟩, 13,
    [⟨⟨5622284971, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3001937842, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨4442299291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1249396660, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r81432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6003875602 13060694016 :=
  path (face J) hinv route7r81432 (by decide +kernel)

/-- Row (2,7), `t = 85584 + 177147z`: buyer `6309994258 + 13060694016z`. -/
def route7r85584 : Chain :=
  ⟨⟨6309994258, 13060694016⟩, 13,
    [⟨⟨830945746, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨984824587, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4668798043, 9663676416⟩, true, 30, 30⟩], 13⟩

theorem row7r85584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6309994258 13060694016 :=
  path (face J) hinv route7r85584 (by decide +kernel)

/-- Row (2,7), `t = 91560 + 177147z`: buyer `6750592786 + 13060694016z`. -/
def route7r91560 : Chain :=
  ⟨⟨6750592786, 13060694016⟩, 13,
    [⟨⟨1580385691, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨49387051, 95551488⟩, true, 17, 17⟩,
     ⟨⟨1873049716, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4994799220, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r91560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6750592786 13060694016 :=
  path (face J) hinv route7r91560 (by decide +kernel)

/-- Row (2,7), `t = 93198 + 177147z`: buyer `6871359250 + 13060694016z`. -/
def route7r93198 : Chain :=
  ⟨⟨6871359250, 13060694016⟩, 13,
    [⟨⟨4071916594, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨508989556, 967458816⟩, false, 14, 14⟩,
     ⟨⟨190871083, 362797056⟩, true, 11, 11⟩,
     ⟨⟨2650987, 5038848⟩, true, 8, 8⟩,
     ⟨⟨5084154964, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r93198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6871359250 13060694016 :=
  path (face J) hinv route7r93198 (by decide +kernel)

/-- Row (2,7), `t = 97632 + 177147z`: buyer `7198269202 + 13060694016z`. -/
def route7r97632 : Chain :=
  ⟨⟨7198269202, 13060694016⟩, 13,
    [⟨⟨3370383019, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5991792139, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨140432626, 254803968⟩, false, 20, 20⟩,
     ⟨⟨5326037362, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r97632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7198269202 13060694016 :=
  path (face J) hinv route7r97632 (by decide +kernel)

/-- Row (2,7), `t = 98915 + 177147z`: buyer `7292862226 + 13060694016z`. -/
def route7r98915 : Chain :=
  ⟨⟨7292862226, 13060694016⟩, 13,
    [⟨⟨3841507675, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1517632660, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2698013620, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r98915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7292862226 13060694016 :=
  path (face J) hinv route7r98915 (by decide +kernel)

/-- Row (2,7), `t = 101142 + 177147z`: buyer `7457054482 + 13060694016z`. -/
def route7r101142 : Chain :=
  ⟨⟨7457054482, 13060694016⟩, 13,
    [⟨⟨2618663851, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨258633460, 452984832⟩, true, 24, 24⟩,
     ⟨⟨3491551828, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2758756978, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r101142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7457054482 13060694016 :=
  path (face J) hinv route7r101142 (by decide +kernel)

/-- Row (2,7), `t = 102000 + 177147z`: buyer `7520313106 + 13060694016z`. -/
def route7r102000 : Chain :=
  ⟨⟨7520313106, 13060694016⟩, 13,
    [⟨⟨4456481842, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1760585419, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨5564319346, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r102000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7520313106 13060694016 :=
  path (face J) hinv route7r102000 (by decide +kernel)

/-- Row (2,7), `t = 102807 + 177147z`: buyer `7579811602 + 13060694016z`. -/
def route7r102807 : Chain :=
  ⟨⟨7579811602, 13060694016⟩, 13,
    [⟨⟨7098058603, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4732038955, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1402085620, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4206256948, 7247757312⟩, false, 28, 28⟩], 13⟩

theorem row7r102807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7579811602 13060694016 :=
  path (face J) hinv route7r102807 (by decide +kernel)

/-- Row (2,7), `t = 106914 + 177147z`: buyer `7882612498 + 13060694016z`. -/
def route7r106914 : Chain :=
  ⟨⟨7882612498, 13060694016⟩, 13,
    [⟨⟨4671177778, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨461350891, 764411904⟩, true, 20, 20⟩,
     ⟨⟨5832386578, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r106914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7882612498 13060694016 :=
  path (face J) hinv route7r106914 (by decide +kernel)

/-- Row (2,7), `t = 115473 + 177147z`: buyer `8513650450 + 13060694016z`. -/
def route7r115473 : Chain :=
  ⟨⟨8513650450, 13060694016⟩, 13,
    [⟨⟨1121139154, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1261281556, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨46714132, 71663616⟩, true, 15, 15⟩,
     ⟨⟨3149647444, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r115473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8513650450 13060694016 :=
  path (face J) hinv route7r115473 (by decide +kernel)

/-- Row (2,7), `t = 117579 + 177147z`: buyer `8668921618 + 13060694016z`. -/
def route7r117579 : Chain :=
  ⟨⟨8668921618, 13060694016⟩, 13,
    [⟨⟨5137138738, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨7215953266, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨150332338, 226492416⟩, true, 23, 23⟩,
     ⟨⟨126842932, 191102976⟩, false, 18, 18⟩,
     ⟨⟨1603545211, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r117579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8668921618 13060694016 :=
  path (face J) hinv route7r117579 (by decide +kernel)

/-- Row (2,7), `t = 117837 + 177147z`: buyer `8687943442 + 13060694016z`. -/
def route7r117837 : Chain :=
  ⟨⟨8687943442, 13060694016⟩, 13,
    [⟨⟨803531899, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1607063698, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨200882962, 301989888⟩, true, 25, 25⟩,
     ⟨⟨7231787092, 10871635968⟩, false, 27, 27⟩], 13⟩

theorem row7r117837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8687943442 13060694016 :=
  path (face J) hinv route7r117837 (by decide +kernel)

/-- Row (2,7), `t = 118611 + 177147z`: buyer `8745008914 + 13060694016z`. -/
def route7r118611 : Chain :=
  ⟨⟨8745008914, 13060694016⟩, 13,
    [⟨⟨8189199019, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨767737387, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨4094599474, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨6470478235, 9663676416⟩, true, 30, 30⟩], 13⟩

theorem row7r118611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8745008914 13060694016 :=
  path (face J) hinv route7r118611 (by decide +kernel)

/-- Row (2,7), `t = 120011 + 177147z`: buyer `8848228114 + 13060694016z`. -/
def route7r120011 : Chain :=
  ⟨⟨8848228114, 13060694016⟩, 13,
    [⟨⟨613767250, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3273425371, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8285857876, 12230590464⟩, false, 24, 24⟩], 13⟩

theorem row7r120011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8848228114 13060694016 :=
  path (face J) hinv route7r120011 (by decide +kernel)

/-- Row (2,7), `t = 120798 + 177147z`: buyer `8906252050 + 13060694016z`. -/
def route7r120798 : Chain :=
  ⟨⟨8906252050, 13060694016⟩, 13,
    [⟨⟨8340193963, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨823722868, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9162811, 13436928⟩, false, 11, 11⟩,
     ⟨⟨1853376436, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r120798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8906252050 13060694016 :=
  path (face J) hinv route7r120798 (by decide +kernel)

/-- Row (2,7), `t = 121222 + 177147z`: buyer `8937512722 + 13060694016z`. -/
def route7r121222 : Chain :=
  ⟨⟨8937512722, 13060694016⟩, 13,
    [⟨⟨7944455755, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨2092366891, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1046183419, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨413307028, 603979776⟩, true, 26, 26⟩,
     ⟨⟨6612912820, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r121222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8937512722 13060694016 :=
  path (face J) hinv route7r121222 (by decide +kernel)

/-- Row (2,7), `t = 122949 + 177147z`: buyer `9064840978 + 13060694016z`. -/
def route7r122949 : Chain :=
  ⟨⟨9064840978, 13060694016⟩, 13,
    [⟨⟨4244351698, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3772757035, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3353561812, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6707123668, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r122949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9064840978 13060694016 :=
  path (face J) hinv route7r122949 (by decide +kernel)

/-- Row (2,7), `t = 123117 + 177147z`: buyer `9077227282 + 13060694016z`. -/
def route7r123117 : Chain :=
  ⟨⟨9077227282, 13060694016⟩, 13,
    [⟨⟨6375226843, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨314826004, 452984832⟩, true, 24, 24⟩,
     ⟨⟨531268948, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1679072203, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3358144180, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r123117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9077227282 13060694016 :=
  path (face J) hinv route7r123117 (by decide +kernel)

/-- Row (2,7), `t = 124437 + 177147z`: buyer `9174548242 + 13060694016z`. -/
def route7r124437 : Chain :=
  ⟨⟨9174548242, 13060694016⟩, 13,
    [⟨⟨5436769330, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨212134258, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1073929771, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨5727625300, 8153726976⟩, false, 25, 25⟩], 13⟩

theorem row7r124437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9174548242 13060694016 :=
  path (face J) hinv route7r124437 (by decide +kernel)

/-- Row (2,7), `t = 125679 + 177147z`: buyer `9266118418 + 13060694016z`. -/
def route7r125679 : Chain :=
  ⟨⟨9266118418, 13060694016⟩, 13,
    [⟨⟨1220229586, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1372758292, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨6856049908, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r125679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9266118418 13060694016 :=
  path (face J) hinv route7r125679 (by decide +kernel)

/-- Row (2,7), `t = 126617 + 177147z`: buyer `9335275282 + 13060694016z`. -/
def route7r126617 : Chain :=
  ⟨⟨9335275282, 13060694016⟩, 13,
    [⟨⟨4917346651, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6907219435, 9663676416⟩, true, 30, 30⟩], 13⟩

theorem row7r126617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9335275282 13060694016 :=
  path (face J) hinv route7r126617 (by decide +kernel)

/-- Row (2,7), `t = 128781 + 177147z`: buyer `9494822674 + 13060694016z`. -/
def route7r128781 : Chain :=
  ⟨⟨9494822674, 13060694016⟩, 13,
    [⟨⟨5001388075, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨277854868, 382205952⟩, false, 19, 19⟩,
     ⟨⟨1756317106, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨987928507, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3951714034, 5435817984⟩, false, 26, 26⟩], 13⟩

theorem row7r128781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9494822674 13060694016 :=
  path (face J) hinv route7r128781 (by decide +kernel)

/-- Row (2,7), `t = 133323 + 177147z`: buyer `9829695250 + 13060694016z`. -/
def route7r133323 : Chain :=
  ⟨⟨9829695250, 13060694016⟩, 13,
    [⟨⟨6903709147, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1363695634, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7273043380, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r133323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9829695250 13060694016 :=
  path (face J) hinv route7r133323 (by decide +kernel)

/-- Row (2,7), `t = 140481 + 177147z`: buyer `10357440274 + 13060694016z`. -/
def route7r140481 : Chain :=
  ⟨⟨10357440274, 13060694016⟩, 13,
    [⟨⟨9699148459, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨119742571, 150994944⟩, true, 24, 24⟩,
     ⟨⟨404131186, 509607936⟩, true, 21, 21⟩,
     ⟨⟨2155366324, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r140481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10357440274 13060694016 :=
  path (face J) hinv route7r140481 (by decide +kernel)

/-- Row (2,7), `t = 142655 + 177147z`: buyer `10517724946 + 13060694016z`. -/
def route7r142655 : Chain :=
  ⟨⟨10517724946, 13060694016⟩, 13,
    [⟨⟨5540200795, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2918295028, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3891060091, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r142655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10517724946 13060694016 :=
  path (face J) hinv route7r142655 (by decide +kernel)

/-- Row (2,7), `t = 142905 + 177147z`: buyer `10536156946 + 13060694016z`. -/
def route7r142905 : Chain :=
  ⟨⟨10536156946, 13060694016⟩, 13,
    [⟨⟨6243648562, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨6577670962, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1560912148, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨3897879058, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r142905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10536156946 13060694016 :=
  path (face J) hinv route7r142905 (by decide +kernel)

/-- Row (2,7), `t = 149365 + 177147z`: buyer `11012439826 + 13060694016z`. -/
def route7r149365 : Chain :=
  ⟨⟨11012439826, 13060694016⟩, 13,
    [⟨⟨9788835403, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨8148162331, 9663676416⟩, true, 30, 30⟩], 13⟩

theorem row7r149365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11012439826 13060694016 :=
  path (face J) hinv route7r149365 (by decide +kernel)

/-- Row (2,7), `t = 150404 + 177147z`: buyer `11089043218 + 13060694016z`. -/
def route7r150404 : Chain :=
  ⟨⟨11089043218, 13060694016⟩, 13,
    [⟨⟨3894094738, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨8204841586, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r150404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11089043218 13060694016 :=
  path (face J) hinv route7r150404 (by decide +kernel)

/-- Row (2,7), `t = 152065 + 177147z`: buyer `11211505426 + 13060694016z`. -/
def route7r152065 : Chain :=
  ⟨⟨11211505426, 13060694016⟩, 13,
    [⟨⟨9965782603, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨369103051, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1166547826, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨54681931, 63700992⟩, true, 18, 18⟩,
     ⟨⟨8295452020, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r152065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11211505426 13060694016 :=
  path (face J) hinv route7r152065 (by decide +kernel)

/-- Row (2,7), `t = 152868 + 177147z`: buyer `11270709010 + 13060694016z`. -/
def route7r152868 : Chain :=
  ⟨⟨11270709010, 13060694016⟩, 13,
    [⟨⟨6678938674, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨65150443, 75497472⟩, false, 23, 23⟩,
     ⟨⟨3127221451, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4169628532, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r152868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11270709010 13060694016 :=
  path (face J) hinv route7r152868 (by decide +kernel)

/-- Row (2,7), `t = 158160 + 177147z`: buyer `11660877586 + 13060694016z`. -/
def route7r158160 : Chain :=
  ⟨⟨11660877586, 13060694016⟩, 13,
    [⟨⟨6910149682, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨606652372, 679477248⟩, true, 23, 23⟩,
     ⟨⟨8627944852, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r158160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11660877586 13060694016 :=
  path (face J) hinv route7r158160 (by decide +kernel)

/-- Row (2,7), `t = 161856 + 177147z`: buyer `11933376274 + 13060694016z`. -/
def route7r161856 : Chain :=
  ⟨⟨11933376274, 13060694016⟩, 13,
    [⟨⟨11174922091, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1103696020, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2483316082, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨6622176052, 7247757312⟩, false, 28, 28⟩], 13⟩

theorem row7r161856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11933376274 13060694016 :=
  path (face J) hinv route7r161856 (by decide +kernel)

/-- Row (2,7), `t = 163074 + 177147z`: buyer `12023176978 + 13060694016z`. -/
def route7r163074 : Chain :=
  ⟨⟨12023176978, 13060694016⟩, 13,
    [⟨⟨7124845618, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1876502548, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8896012084, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r163074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12023176978 13060694016 :=
  path (face J) hinv route7r163074 (by decide +kernel)

/-- Row (2,7), `t = 165804 + 177147z`: buyer `12224454418 + 13060694016z`. -/
def route7r165804 : Chain :=
  ⟨⟨12224454418, 13060694016⟩, 13,
    [⟨⟨3219609394, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨9658828180, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨4522469131, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1695925963, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨9044938324, 9663676416⟩, false, 30, 30⟩], 13⟩

theorem row7r165804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12224454418 13060694016 :=
  path (face J) hinv route7r165804 (by decide +kernel)

/-- Row (2,7), `t = 166857 + 177147z`: buyer `12302090002 + 13060694016z`. -/
def route7r166857 : Chain :=
  ⟨⟨12302090002, 13060694016⟩, 13,
    [⟨⟨8640151003, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨50625883, 53747712⟩, false, 13, 13⟩,
     ⟨⟨7680133963, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4551190642, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4551190651, 4831838208⟩, false, 29, 29⟩], 13⟩

theorem row7r166857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12302090002 13060694016 :=
  path (face J) hinv route7r166857 (by decide +kernel)

/-- Row (2,7), `t = 175311 + 177147z`: buyer `12925386514 + 13060694016z`. -/
def route7r175311 : Chain :=
  ⟨⟨12925386514, 13060694016⟩, 13,
    [⟨⟨10759006891, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2017313812, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨119679508, 120932352⟩, false, 11, 11⟩,
     ⟨⟨6051941515, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2390890420, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r175311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12925386514 13060694016 :=
  path (face J) hinv route7r175311 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row7
