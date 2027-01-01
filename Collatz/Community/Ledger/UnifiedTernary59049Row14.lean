import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,14): 518 new classes

Formalizes the 518 new exact face-price Bottom-helper paths of
n-181b226786 on row (2,14) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 518 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 4059 mod-19683 classes,
whose 12177 lifts are excluded; parents t=14360, 18743 mod 19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,14), `t = 230 + 59049z`: buyer `2172415762 + 557256278016z`. -/
def route14r230 : Chain :=
  ⟨⟨2172415762, 557256278016⟩, 20,
    [⟨⟨169528555, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1205536411, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2172415762 557256278016 :=
  path (face J) hinv route14r230 (by decide +kernel)

/-- Row (2,14), `t = 315 + 59049z`: buyer `2974576402 + 557256278016z`. -/
def route14r315 : Chain :=
  ⟨⟨2974576402, 557256278016⟩, 20,
    [⟨⟨1044570034, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨696379924, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨58031668, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1650678580, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2974576402 557256278016 :=
  path (face J) hinv route14r315 (by decide +kernel)

/-- Row (2,14), `t = 381 + 59049z`: buyer `3597430546 + 557256278016z`. -/
def route14r381 : Chain :=
  ⟨⟨3597430546, 557256278016⟩, 20,
    [⟨⟨284562379, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨124769899, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1263295252, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1122928948, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨947471419, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3597430546 557256278016 :=
  path (face J) hinv route14r381 (by decide +kernel)

/-- Row (2,14), `t = 503 + 59049z`: buyer `4748766994 + 557256278016z`. -/
def route14r503 : Chain :=
  ⟨⟨4748766994, 557256278016⟩, 20,
    [⟨⟨2635228315, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4748766994 557256278016 :=
  path (face J) hinv route14r503 (by decide +kernel)

/-- Row (2,14), `t = 611 + 59049z`: buyer `5767982866 + 557256278016z`. -/
def route14r611 : Chain :=
  ⟨⟨5767982866, 557256278016⟩, 20,
    [⟨⟨3200820715, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5767982866 557256278016 :=
  path (face J) hinv route14r611 (by decide +kernel)

/-- Row (2,14), `t = 827 + 59049z`: buyer `7806414610 + 557256278016z`. -/
def route14r827 : Chain :=
  ⟨⟨7806414610, 557256278016⟩, 20,
    [⟨⟨2741347243, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6939035659, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨578252971, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4332005515, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7806414610 557256278016 :=
  path (face J) hinv route14r827 (by decide +kernel)

/-- Row (2,14), `t = 884 + 59049z`: buyer `8344334098 + 557256278016z`. -/
def route14r884 : Chain :=
  ⟨⟨8344334098, 557256278016⟩, 20,
    [⟨⟨660049867, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨6945768946, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨4630512187, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨8148763, 544195584⟩, true, 10, 10⟩,
     ⟨⟨4630512619, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8344334098 557256278016 :=
  path (face J) hinv route14r884 (by decide +kernel)

/-- Row (2,14), `t = 965 + 59049z`: buyer `9108746002 + 557256278016z`. -/
def route14r965 : Chain :=
  ⟨⟨9108746002, 557256278016⟩, 20,
    [⟨⟨8529817906, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨2132454475, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨2527353460, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9108746002 557256278016 :=
  path (face J) hinv route14r965 (by decide +kernel)

/-- Row (2,14), `t = 986 + 59049z`: buyer `9306926866 + 557256278016z`. -/
def route14r986 : Chain :=
  ⟨⟨9306926866, 557256278016⟩, 20,
    [⟨⟨5515215922, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨1291170763, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5164683220, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9306926866 557256278016 :=
  path (face J) hinv route14r986 (by decide +kernel)

/-- Row (2,14), `t = 1137 + 59049z`: buyer `10731941650 + 557256278016z`. -/
def route14r1137 : Chain :=
  ⟨⟨10731941650, 557256278016⟩, 20,
    [⟨⟨848913355, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨2977732594, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10731941650 557256278016 :=
  path (face J) hinv route14r1137 (by decide +kernel)

/-- Row (2,14), `t = 1238 + 59049z`: buyer `11685097234 + 557256278016z`. -/
def route14r1238 : Chain :=
  ⟨⟨11685097234, 557256278016⟩, 20,
    [⟨⟨3242199412, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨75989044, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4616334388, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨1823737042, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2051704315, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r1238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11685097234 557256278016 :=
  path (face J) hinv route14r1238 (by decide +kernel)

/-- Row (2,14), `t = 1432 + 59049z`: buyer `13515910930 + 557256278016z`. -/
def route14r1432 : Chain :=
  ⟨⟨13515910930, 557256278016⟩, 20,
    [⟨⟨1582109371, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10679238667, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨3750185179, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6328437490, 260919263232⟩, false, 30, 30⟩], 20⟩

theorem row14r1432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13515910930 557256278016 :=
  path (face J) hinv route14r1432 (by decide +kernel)

/-- Row (2,14), `t = 1748 + 59049z`: buyer `16498061074 + 557256278016z`. -/
def route14r1748 : Chain :=
  ⟨⟨16498061074, 557256278016⟩, 20,
    [⟨⟨7724743723, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨3433219435, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨5793557716, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨9155251828, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r1748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16498061074 557256278016 :=
  path (face J) hinv route14r1748 (by decide +kernel)

/-- Row (2,14), `t = 1754 + 59049z`: buyer `16554684178 + 557256278016z`. -/
def route14r1754 : Chain :=
  ⟨⟨16554684178, 557256278016⟩, 20,
    [⟨⟨7857008308, 264479053824⟩, false, 11, 11⟩,
     ⟨⟨10335007828, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨9186673627, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r1754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16554684178 557256278016 :=
  path (face J) hinv route14r1754 (by decide +kernel)

/-- Row (2,14), `t = 2570 + 59049z`: buyer `24255426322 + 557256278016z`. -/
def route14r2570 : Chain :=
  ⟨⟨24255426322, 557256278016⟩, 20,
    [⟨⟨6388260436, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6730019218, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24255426322 557256278016 :=
  path (face J) hinv route14r2570 (by decide +kernel)

/-- Row (2,14), `t = 2609 + 59049z`: buyer `24623476498 + 557256278016z`. -/
def route14r2609 : Chain :=
  ⟨⟨24623476498, 557256278016⟩, 20,
    [⟨⟨1947755467, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨4863896596, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3416070034, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24623476498 557256278016 :=
  path (face J) hinv route14r2609 (by decide +kernel)

/-- Row (2,14), `t = 2700 + 59049z`: buyer `25482260242 + 557256278016z`. -/
def route14r2700 : Chain :=
  ⟨⟨25482260242, 557256278016⟩, 20,
    [⟨⟨2015686603, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨1887574834, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3535211026, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25482260242 557256278016 :=
  path (face J) hinv route14r2700 (by decide +kernel)

/-- Row (2,14), `t = 2865 + 59049z`: buyer `27039395602 + 557256278016z`. -/
def route14r2865 : Chain :=
  ⟨⟨27039395602, 557256278016⟩, 20,
    [⟨⟨6330210580, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨2110069972, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨16023345652, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨7502471803, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27039395602 557256278016 :=
  path (face J) hinv route14r2865 (by decide +kernel)

/-- Row (2,14), `t = 2960 + 59049z`: buyer `27935928082 + 557256278016z`. -/
def route14r2960 : Chain :=
  ⟨⟨27935928082, 557256278016⟩, 20,
    [⟨⟨23570939314, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨5813420788, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1937806930, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27935928082 557256278016 :=
  path (face J) hinv route14r2960 (by decide +kernel)

/-- Row (2,14), `t = 3108 + 59049z`: buyer `29332631314 + 557256278016z`. -/
def route14r3108 : Chain :=
  ⟨⟨29332631314, 557256278016⟩, 20,
    [⟨⟨5794100011, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2289027115, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨9156108754, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨4069381627, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r3108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29332631314 557256278016 :=
  path (face J) hinv route14r3108 (by decide +kernel)

/-- Row (2,14), `t = 3138 + 59049z`: buyer `29615746834 + 557256278016z`. -/
def route14r3138 : Chain :=
  ⟨⟨29615746834, 557256278016⟩, 20,
    [⟨⟨5200021387, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨8217317755, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r3138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29615746834 557256278016 :=
  path (face J) hinv route14r3138 (by decide +kernel)

/-- Row (2,14), `t = 3143 + 59049z`: buyer `29662932754 + 557256278016z`. -/
def route14r3143 : Chain :=
  ⟨⟨29662932754, 557256278016⟩, 20,
    [⟨⟨2346384331, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨4394508562, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2057602546, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24691230514, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r3143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29662932754 557256278016 :=
  path (face J) hinv route14r3143 (by decide +kernel)

/-- Row (2,14), `t = 3176 + 59049z`: buyer `29974359826 + 557256278016z`. -/
def route14r3176 : Chain :=
  ⟨⟨29974359826, 557256278016⟩, 20,
    [⟨⟨25290866098, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨21051950923, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨4678211323, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨16633640242, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r3176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29974359826 557256278016 :=
  path (face J) hinv route14r3176 (by decide +kernel)

/-- Row (2,14), `t = 3199 + 59049z`: buyer `30191415058 + 557256278016z`. -/
def route14r3199 : Chain :=
  ⟨⟨30191415058, 557256278016⟩, 20,
    [⟨⟨26836813387, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨25131135538, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨12737003284, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨4472802235, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4188522619, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r3199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30191415058 557256278016 :=
  path (face J) hinv route14r3199 (by decide +kernel)

/-- Row (2,14), `t = 3267 + 59049z`: buyer `30833143570 + 557256278016z`. -/
def route14r3267 : Chain :=
  ⟨⟨30833143570, 557256278016⟩, 20,
    [⟨⟨3609183700, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17110204210, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r3267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30833143570 557256278016 :=
  path (face J) hinv route14r3267 (by decide +kernel)

/-- Row (2,14), `t = 3363 + 59049z`: buyer `31739113234 + 557256278016z`. -/
def route14r3363 : Chain :=
  ⟨⟨31739113234, 557256278016⟩, 20,
    [⟨⟨9907286068, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨17612953012, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r3363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31739113234 557256278016 :=
  path (face J) hinv route14r3363 (by decide +kernel)

/-- Row (2,14), `t = 3502 + 59049z`: buyer `33050881810 + 557256278016z`. -/
def route14r3502 : Chain :=
  ⟨⟨33050881810, 557256278016⟩, 20,
    [⟨⟨9792853876, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9170445682, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9170445691, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r3502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33050881810 557256278016 :=
  path (face J) hinv route14r3502 (by decide +kernel)

/-- Row (2,14), `t = 3677 + 59049z`: buyer `34702389010 + 557256278016z`. -/
def route14r3677 : Chain :=
  ⟨⟨34702389010, 557256278016⟩, 20,
    [⟨⟨2745013195, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨19257360562, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3610755019, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨10832265307, 173946175488⟩, true, 31, 31⟩], 20⟩

theorem row14r3677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34702389010 557256278016 :=
  path (face J) hinv route14r3677 (by decide +kernel)

/-- Row (2,14), `t = 3752 + 59049z`: buyer `35410177810 + 557256278016z`. -/
def route14r3752 : Chain :=
  ⟨⟨35410177810, 557256278016⟩, 20,
    [⟨⟨9825066523, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r3752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35410177810 557256278016 :=
  path (face J) hinv route14r3752 (by decide +kernel)

/-- Row (2,14), `t = 3843 + 59049z`: buyer `36268961554 + 557256278016z`. -/
def route14r3843 : Chain :=
  ⟨⟨36268961554, 557256278016⟩, 20,
    [⟨⟨10063348498, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨1592053138, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10063348507, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r3843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36268961554 557256278016 :=
  path (face J) hinv route14r3843 (by decide +kernel)

/-- Row (2,14), `t = 4013 + 59049z`: buyer `37873282834 + 557256278016z`. -/
def route14r4013 : Chain :=
  ⟨⟨37873282834, 557256278016⟩, 20,
    [⟨⟨5911026004, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2493714196, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨7881368050, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨10508490676, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37873282834 557256278016 :=
  path (face J) hinv route14r4013 (by decide +kernel)

/-- Row (2,14), `t = 4034 + 59049z`: buyer `38071463698 + 557256278016z`. -/
def route14r4034 : Chain :=
  ⟨⟨38071463698, 557256278016⟩, 20,
    [⟨⟨21126957643, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨21126957652, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r4034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38071463698 557256278016 :=
  path (face J) hinv route14r4034 (by decide +kernel)

/-- Row (2,14), `t = 4040 + 59049z`: buyer `38128086802 + 557256278016z`. -/
def route14r4040 : Chain :=
  ⟨⟨38128086802, 557256278016⟩, 20,
    [⟨⟨21158379442, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨21158379451, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r4040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38128086802 557256278016 :=
  path (face J) hinv route14r4040 (by decide +kernel)

/-- Row (2,14), `t = 4094 + 59049z`: buyer `38637694738 + 557256278016z`. -/
def route14r4094 : Chain :=
  ⟨⟨38637694738, 557256278016⟩, 20,
    [⟨⟨32600554930, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨32161763467, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨2010110194, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨10720587826, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38637694738 557256278016 :=
  path (face J) hinv route14r4094 (by decide +kernel)

/-- Row (2,14), `t = 4148 + 59049z`: buyer `39147302674 + 557256278016z`. -/
def route14r4148 : Chain :=
  ⟨⟨39147302674, 557256278016⟩, 20,
    [⟨⟨3096612811, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨27494401906, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨11599200811, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨30931202260, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨21723971851, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r4148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39147302674 557256278016 :=
  path (face J) hinv route14r4148 (by decide +kernel)

/-- Row (2,14), `t = 4620 + 59049z`: buyer `43601653522 + 557256278016z`. -/
def route14r4620 : Chain :=
  ⟨⟨43601653522, 557256278016⟩, 20,
    [⟨⟨24195820123, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r4620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43601653522 557256278016 :=
  path (face J) hinv route14r4620 (by decide +kernel)

/-- Row (2,14), `t = 4643 + 59049z`: buyer `43818708754 + 557256278016z`. -/
def route14r4643 : Chain :=
  ⟨⟨43818708754, 557256278016⟩, 20,
    [⟨⟨24316270354, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r4643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43818708754 557256278016 :=
  path (face J) hinv route14r4643 (by decide +kernel)

/-- Row (2,14), `t = 4711 + 59049z`: buyer `44460437266 + 557256278016z`. -/
def route14r4711 : Chain :=
  ⟨⟨44460437266, 557256278016⟩, 20,
    [⟨⟨39520388683, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨24672384091, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r4711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44460437266 557256278016 :=
  path (face J) hinv route14r4711 (by decide +kernel)

/-- Row (2,14), `t = 4734 + 59049z`: buyer `44677492498 + 557256278016z`. -/
def route14r4734 : Chain :=
  ⟨⟨44677492498, 557256278016⟩, 20,
    [⟨⟨24792834322, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r4734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44677492498 557256278016 :=
  path (face J) hinv route14r4734 (by decide +kernel)

/-- Row (2,14), `t = 4791 + 59049z`: buyer `45215411986 + 557256278016z`. -/
def route14r4791 : Chain :=
  ⟨⟨45215411986, 557256278016⟩, 20,
    [⟨⟨3576609739, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨42341638699, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨1323176203, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨37637012116, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨25091341426, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r4791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45215411986 557256278016 :=
  path (face J) hinv route14r4791 (by decide +kernel)

/-- Row (2,14), `t = 4882 + 59049z`: buyer `46074195730 + 557256278016z`. -/
def route14r4882 : Chain :=
  ⟨⟨46074195730, 557256278016⟩, 20,
    [⟨⟨38875102642, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨21572920171, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨25567905394, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r4882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46074195730 557256278016 :=
  path (face J) hinv route14r4882 (by decide +kernel)

/-- Row (2,14), `t = 4973 + 59049z`: buyer `46932979474 + 557256278016z`. -/
def route14r4973 : Chain :=
  ⟨⟨46932979474, 557256278016⟩, 20,
    [⟨⟨39599701426, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨21975021019, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨6511117339, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r4973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46932979474 557256278016 :=
  path (face J) hinv route14r4973 (by decide +kernel)

/-- Row (2,14), `t = 5183 + 59049z`: buyer `48914788114 + 557256278016z`. -/
def route14r5183 : Chain :=
  ⟨⟨48914788114, 557256278016⟩, 20,
    [⟨⟨15268630699, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1908578836, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1696514482, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27144232363, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48914788114 557256278016 :=
  path (face J) hinv route14r5183 (by decide +kernel)

/-- Row (2,14), `t = 5222 + 59049z`: buyer `49282838290 + 557256278016z`. -/
def route14r5222 : Chain :=
  ⟨⟨49282838290, 557256278016⟩, 20,
    [⟨⟨30767033323, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨10255677652, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1408402, 15925248⟩, false, 16, 16⟩,
     ⟨⟨6837118516, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r5222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49282838290 557256278016 :=
  path (face J) hinv route14r5222 (by decide +kernel)

/-- Row (2,14), `t = 5255 + 59049z`: buyer `49594265362 + 557256278016z`. -/
def route14r5255 : Chain :=
  ⟨⟨49594265362, 557256278016⟩, 20,
    [⟨⟨3922983883, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨13760646994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6199283179, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨24797132722, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨46442183563, 521838526464⟩, true, 31, 31⟩], 20⟩

theorem row14r5255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49594265362 557256278016 :=
  path (face J) hinv route14r5255 (by decide +kernel)

/-- Row (2,14), `t = 5264 + 59049z`: buyer `49679200018 + 557256278016z`. -/
def route14r5264 : Chain :=
  ⟨⟨49679200018, 557256278016⟩, 20,
    [⟨⟨41916825010, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨15507239995, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨7753620043, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13784213332, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49679200018 557256278016 :=
  path (face J) hinv route14r5264 (by decide +kernel)

/-- Row (2,14), `t = 5274 + 59049z`: buyer `49773571858 + 557256278016z`. -/
def route14r5274 : Chain :=
  ⟨⟨49773571858, 557256278016⟩, 20,
    [⟨⟨17478785179, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨27620796331, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49773571858 557256278016 :=
  path (face J) hinv route14r5274 (by decide +kernel)

/-- Row (2,14), `t = 5355 + 59049z`: buyer `50537983762 + 557256278016z`. -/
def route14r5355 : Chain :=
  ⟨⟨50537983762, 557256278016⟩, 20,
    [⟨⟨42641423794, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨15775307227, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3505623922, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14022495316, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50537983762 557256278016 :=
  path (face J) hinv route14r5355 (by decide +kernel)

/-- Row (2,14), `t = 5376 + 59049z`: buyer `50736164626 + 557256278016z`. -/
def route14r5376 : Chain :=
  ⟨⟨50736164626, 557256278016⟩, 20,
    [⟨⟨10021958443, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨6681305611, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨11274703282, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨6342020596, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨28154966932, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50736164626 557256278016 :=
  path (face J) hinv route14r5376 (by decide +kernel)

/-- Row (2,14), `t = 5467 + 59049z`: buyer `51594948370 + 557256278016z`. -/
def route14r5467 : Chain :=
  ⟨⟨51594948370, 557256278016⟩, 20,
    [⟨⟨45862176331, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨1342102996, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨28631530900, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51594948370 557256278016 :=
  path (face J) hinv route14r5467 (by decide +kernel)

/-- Row (2,14), `t = 5553 + 59049z`: buyer `52406546194 + 557256278016z`. -/
def route14r5553 : Chain :=
  ⟨⟨52406546194, 557256278016⟩, 20,
    [⟨⟨27605094292, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨29081910034, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52406546194 557256278016 :=
  path (face J) hinv route14r5553 (by decide +kernel)

/-- Row (2,14), `t = 5612 + 59049z`: buyer `52963340050 + 557256278016z`. -/
def route14r5612 : Chain :=
  ⟨⟨52963340050, 557256278016⟩, 20,
    [⟨⟨7347722770, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14695445458, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9299461627, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r5612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52963340050 557256278016 :=
  path (face J) hinv route14r5612 (by decide +kernel)

/-- Row (2,14), `t = 5618 + 59049z`: buyer `53019963154 + 557256278016z`. -/
def route14r5618 : Chain :=
  ⟨⟨53019963154, 557256278016⟩, 20,
    [⟨⟨4193961931, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨3538655380, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨16550050996, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨14711156434, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53019963154 557256278016 :=
  path (face J) hinv route14r5618 (by decide +kernel)

/-- Row (2,14), `t = 5644 + 59049z`: buyer `53265329938 + 557256278016z`. -/
def route14r5644 : Chain :=
  ⟨⟨53265329938, 557256278016⟩, 20,
    [⟨⟨18704971828, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨24939962443, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨29558474002, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53265329938 557256278016 :=
  path (face J) hinv route14r5644 (by decide +kernel)

/-- Row (2,14), `t = 5945 + 59049z`: buyer `56105922322 + 557256278016z`. -/
def route14r5945 : Chain :=
  ⟨⟨56105922322, 557256278016⟩, 20,
    [⟨⟨23351100724, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨31134800971, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r5945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56105922322 557256278016 :=
  path (face J) hinv route14r5945 (by decide +kernel)

/-- Row (2,14), `t = 6229 + 59049z`: buyer `58786082578 + 557256278016z`. -/
def route14r6229 : Chain :=
  ⟨⟨58786082578, 557256278016⟩, 20,
    [⟨⟨17418098548, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨4898840212, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨48933149419, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨32622099508, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r6229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58786082578 557256278016 :=
  path (face J) hinv route14r6229 (by decide +kernel)

/-- Row (2,14), `t = 6255 + 59049z`: buyer `59031449362 + 557256278016z`. -/
def route14r6255 : Chain :=
  ⟨⟨59031449362, 557256278016⟩, 20,
    [⟨⟨4669479883, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨16379130331, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨49137390964, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r6255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59031449362 557256278016 :=
  path (face J) hinv route14r6255 (by decide +kernel)

/-- Row (2,14), `t = 6311 + 59049z`: buyer `59559931666 + 557256278016z`. -/
def route14r6311 : Chain :=
  ⟨⟨59559931666, 557256278016⟩, 20,
    [⟨⟨50253692338, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨17647387156, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨16525765387, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨13943614546, 130459631616⟩, false, 29, 29⟩], 20⟩

theorem row14r6311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59559931666 557256278016 :=
  path (face J) hinv route14r6311 (by decide +kernel)

/-- Row (2,14), `t = 6320 + 59049z`: buyer `59644866322 + 557256278016z`. -/
def route14r6320 : Chain :=
  ⟨⟨59644866322, 557256278016⟩, 20,
    [⟨⟨50325355954, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨33098663467, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1309078027, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨33098663476, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r6320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59644866322 557256278016 :=
  path (face J) hinv route14r6320 (by decide +kernel)

/-- Row (2,14), `t = 6326 + 59049z`: buyer `59701489426 + 557256278016z`. -/
def route14r6326 : Chain :=
  ⟨⟨59701489426, 557256278016⟩, 20,
    [⟨⟨33130085266, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨33130085275, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r6326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59701489426 557256278016 :=
  path (face J) hinv route14r6326 (by decide +kernel)

/-- Row (2,14), `t = 6417 + 59049z`: buyer `60560273170 + 557256278016z`. -/
def route14r6417 : Chain :=
  ⟨⟨60560273170, 557256278016⟩, 20,
    [⟨⟨4790412235, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨18903740212, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4200831154, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2362967515, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨33606649243, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r6417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60560273170 557256278016 :=
  path (face J) hinv route14r6417 (by decide +kernel)

/-- Row (2,14), `t = 6809 + 59049z`: buyer `64259649298 + 557256278016z`. -/
def route14r6809 : Chain :=
  ⟨⟨64259649298, 557256278016⟩, 20,
    [⟨⟨19039896082, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨5014622836, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨35659540180, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r6809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64259649298 557256278016 :=
  path (face J) hinv route14r6809 (by decide +kernel)

/-- Row (2,14), `t = 7073 + 59049z`: buyer `66751065874 + 557256278016z`. -/
def route14r7073 : Chain :=
  ⟨⟨66751065874, 557256278016⟩, 20,
    [⟨⟨46881407035, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨18521049691, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66751065874 557256278016 :=
  path (face J) hinv route14r7073 (by decide +kernel)

/-- Row (2,14), `t = 7088 + 59049z`: buyer `66892623634 + 557256278016z`. -/
def route14r7088 : Chain :=
  ⟨⟨66892623634, 557256278016⟩, 20,
    [⟨⟨8808905170, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨37120653883, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r7088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66892623634 557256278016 :=
  path (face J) hinv route14r7088 (by decide +kernel)

/-- Row (2,14), `t = 7164 + 59049z`: buyer `67609849618 + 557256278016z`. -/
def route14r7164 : Chain :=
  ⟨⟨67609849618, 557256278016⟩, 20,
    [⟨⟨57045810610, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨5935569787, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨18759331675, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67609849618 557256278016 :=
  path (face J) hinv route14r7164 (by decide +kernel)

/-- Row (2,14), `t = 7179 + 59049z`: buyer `67751407378 + 557256278016z`. -/
def route14r7179 : Chain :=
  ⟨⟨67751407378, 557256278016⟩, 20,
    [⟨⟨47583978859, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨17843992075, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨37597217851, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r7179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67751407378 557256278016 :=
  path (face J) hinv route14r7179 (by decide +kernel)

/-- Row (2,14), `t = 7316 + 59049z`: buyer `69044301586 + 557256278016z`. -/
def route14r7316 : Chain :=
  ⟨⟨69044301586, 557256278016⟩, 20,
    [⟨⟨5461512139, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨38314682299, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9578670571, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69044301586 557256278016 :=
  path (face J) hinv route14r7316 (by decide +kernel)

/-- Row (2,14), `t = 7407 + 59049z`: buyer `69903085330 + 557256278016z`. -/
def route14r7407 : Chain :=
  ⟨⟨69903085330, 557256278016⟩, 20,
    [⟨⟨5529443275, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨38791246258, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨9697811563, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69903085330 557256278016 :=
  path (face J) hinv route14r7407 (by decide +kernel)

/-- Row (2,14), `t = 7415 + 59049z`: buyer `69978582802 + 557256278016z`. -/
def route14r7415 : Chain :=
  ⟨⟨69978582802, 557256278016⟩, 20,
    [⟨⟨4854142747, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r7415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69978582802 557256278016 :=
  path (face J) hinv route14r7415 (by decide +kernel)

/-- Row (2,14), `t = 7640 + 59049z`: buyer `72101949202 + 557256278016z`. -/
def route14r7640 : Chain :=
  ⟨⟨72101949202, 557256278016⟩, 20,
    [⟨⟨37979627563, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨1406652850, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5001432436, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r7640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72101949202 557256278016 :=
  path (face J) hinv route14r7640 (by decide +kernel)

/-- Row (2,14), `t = 7662 + 59049z`: buyer `72309567250 + 557256278016z`. -/
def route14r7662 : Chain :=
  ⟨⟨72309567250, 557256278016⟩, 20,
    [⟨⟨5719799755, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨15047502292, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33856880212, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨38088990226, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨40126672756, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r7662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72309567250 557256278016 :=
  path (face J) hinv route14r7662 (by decide +kernel)

/-- Row (2,14), `t = 7753 + 59049z`: buyer `73168350994 + 557256278016z`. -/
def route14r7753 : Chain :=
  ⟨⟨73168350994, 557256278016⟩, 20,
    [⟨⟨40603236715, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨225828244, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨40603236724, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r7753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73168350994 557256278016 :=
  path (face J) hinv route14r7753 (by decide +kernel)

/-- Row (2,14), `t = 7799 + 59049z`: buyer `73602461458 + 557256278016z`. -/
def route14r7799 : Chain :=
  ⟨⟨73602461458, 557256278016⟩, 20,
    [⟨⟨5822069707, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨4912371316, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨40844137204, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨40844136763, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨71877403, 544195584⟩, true, 10, 10⟩,
     ⟨⟨12923340283, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r7799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73602461458 557256278016 :=
  path (face J) hinv route14r7799 (by decide +kernel)

/-- Row (2,14), `t = 7901 + 59049z`: buyer `74565054226 + 557256278016z`. -/
def route14r7901 : Chain :=
  ⟨⟨74565054226, 557256278016⟩, 20,
    [⟨⟨41378307787, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r7901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74565054226 557256278016 :=
  path (face J) hinv route14r7901 (by decide +kernel)

/-- Row (2,14), `t = 8051 + 59049z`: buyer `75980631826 + 557256278016z`. -/
def route14r8051 : Chain :=
  ⟨⟨75980631826, 557256278016⟩, 20,
    [⟨⟨22512779794, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨21081926386, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5929291540, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨741161467, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨21081926395, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r8051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75980631826 557256278016 :=
  path (face J) hinv route14r8051 (by decide +kernel)

/-- Row (2,14), `t = 8333 + 59049z`: buyer `78641917714 + 557256278016z`. -/
def route14r8333 : Chain :=
  ⟨⟨78641917714, 557256278016⟩, 20,
    [⟨⟨43640677387, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18410910859, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨43640677396, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r8333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78641917714 557256278016 :=
  path (face J) hinv route14r8333 (by decide +kernel)

/-- Row (2,14), `t = 8510 + 59049z`: buyer `80312299282 + 557256278016z`. -/
def route14r8510 : Chain :=
  ⟨⟨80312299282, 557256278016⟩, 20,
    [⟨⟨67763502514, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨16712857684, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨42304421332, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨44567620498, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r8510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80312299282 557256278016 :=
  path (face J) hinv route14r8510 (by decide +kernel)

/-- Row (2,14), `t = 8720 + 59049z`: buyer `82294107922 + 557256278016z`. -/
def route14r8720 : Chain :=
  ⟨⟨82294107922, 557256278016⟩, 20,
    [⟨⟨51375806452, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨45667383499, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r8720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82294107922 557256278016 :=
  path (face J) hinv route14r8720 (by decide +kernel)

/-- Row (2,14), `t = 8811 + 59049z`: buyer `83152891666 + 557256278016z`. -/
def route14r8811 : Chain :=
  ⟨⟨83152891666, 557256278016⟩, 20,
    [⟨⟨8212631275, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨32850525106, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨46143947467, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r8811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83152891666 557256278016 :=
  path (face J) hinv route14r8811 (by decide +kernel)

/-- Row (2,14), `t = 8834 + 59049z`: buyer `83369946898 + 557256278016z`. -/
def route14r8834 : Chain :=
  ⟨⟨83369946898, 557256278016⟩, 20,
    [⟨⟨6594693067, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨69396596587, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨2315831860, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨23132198548, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨78071171122, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r8834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83369946898 557256278016 :=
  path (face J) hinv route14r8834 (by decide +kernel)

/-- Row (2,14), `t = 9129 + 59049z`: buyer `86153916178 + 557256278016z`. -/
def route14r9129 : Chain :=
  ⟨⟨86153916178, 557256278016⟩, 20,
    [⟨⟨47809302868, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨4482122068, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4482122059, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨47809302706, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨22690743355, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r9129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86153916178 557256278016 :=
  path (face J) hinv route14r9129 (by decide +kernel)

/-- Row (2,14), `t = 9134 + 59049z`: buyer `86201102098 + 557256278016z`. -/
def route14r9134 : Chain :=
  ⟨⟨86201102098, 557256278016⟩, 20,
    [⟨⟨11958871924, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨118245682, 764411904⟩, false, 20, 20⟩,
     ⟨⟨53814923668, 347892350976⟩, false, 32, 32⟩], 20⟩

theorem row14r9134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86201102098 557256278016 :=
  path (face J) hinv route14r9134 (by decide +kernel)

/-- Row (2,14), `t = 9186 + 59049z`: buyer `86691835666 + 557256278016z`. -/
def route14r9186 : Chain :=
  ⟨⟨86691835666, 557256278016⟩, 20,
    [⟨⟨48107809963, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3382580395, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨48107809972, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r9186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86691835666 557256278016 :=
  path (face J) hinv route14r9186 (by decide +kernel)

/-- Row (2,14), `t = 9359 + 59049z`: buyer `88324468498 + 557256278016z`. -/
def route14r9359 : Chain :=
  ⟨⟨88324468498, 557256278016⟩, 20,
    [⟨⟨6986603467, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨24506902612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5815602964, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨24506902603, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88324468498 557256278016 :=
  path (face J) hinv route14r9359 (by decide +kernel)

/-- Row (2,14), `t = 9575 + 59049z`: buyer `90362900242 + 557256278016z`. -/
def route14r9575 : Chain :=
  ⟨⟨90362900242, 557256278016⟩, 20,
    [⟨⟨25072495003, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r9575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90362900242 557256278016 :=
  path (face J) hinv route14r9575 (by decide +kernel)

/-- Row (2,14), `t = 9590 + 59049z`: buyer `90504458002 + 557256278016z`. -/
def route14r9590 : Chain :=
  ⟨⟨90504458002, 557256278016⟩, 20,
    [⟨⟨63564173515, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨50223544507, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r9590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90504458002 557256278016 :=
  path (face J) hinv route14r9590 (by decide +kernel)

/-- Row (2,14), `t = 9666 + 59049z`: buyer `91221683986 + 557256278016z`. -/
def route14r9666 : Chain :=
  ⟨⟨91221683986, 557256278016⟩, 20,
    [⟨⟨85423872331, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨25310776987, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r9666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91221683986 557256278016 :=
  path (face J) hinv route14r9666 (by decide +kernel)

/-- Row (2,14), `t = 9836 + 59049z`: buyer `92826005266 + 557256278016z`. -/
def route14r9836 : Chain :=
  ⟨⟨92826005266, 557256278016⟩, 20,
    [⟨⟨78321941938, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨12224000692, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25755919156, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92826005266 557256278016 :=
  path (face J) hinv route14r9836 (by decide +kernel)

/-- Row (2,14), `t = 10076 + 59049z`: buyer `95090929426 + 557256278016z`. -/
def route14r10076 : Chain :=
  ⟨⟨95090929426, 557256278016⟩, 20,
    [⟨⟨26384355154, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r10076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95090929426 557256278016 :=
  path (face J) hinv route14r10076 (by decide +kernel)

/-- Row (2,14), `t = 10136 + 59049z`: buyer `95657160466 + 557256278016z`. -/
def route14r10136 : Chain :=
  ⟨⟨95657160466, 557256278016⟩, 20,
    [⟨⟨7566630859, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨16795770292, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨98412715, 573308928⟩, false, 18, 18⟩,
     ⟨⟨4976524459, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨53082928315, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r10136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95657160466 557256278016 :=
  path (face J) hinv route14r10136 (by decide +kernel)

/-- Row (2,14), `t = 10238 + 59049z`: buyer `96619753234 + 557256278016z`. -/
def route14r10238 : Chain :=
  ⟨⟨96619753234, 557256278016⟩, 20,
    [⟨⟨28628075026, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨53617098898, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨60319236466, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨40212823924, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨30159618139, 173946175488⟩, true, 31, 31⟩], 20⟩

theorem row14r10238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96619753234 557256278016 :=
  path (face J) hinv route14r10238 (by decide +kernel)

/-- Row (2,14), `t = 10466 + 59049z`: buyer `98771431186 + 557256278016z`. -/
def route14r10466 : Chain :=
  ⟨⟨98771431186, 557256278016⟩, 20,
    [⟨⟨83338395058, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨69370333003, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨54811127314, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r10466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98771431186 557256278016 :=
  path (face J) hinv route14r10466 (by decide +kernel)

/-- Row (2,14), `t = 11087 + 59049z`: buyer `104631922450 + 557256278016z`. -/
def route14r11087 : Chain :=
  ⟨⟨104631922450, 557256278016⟩, 20,
    [⟨⟨8276548555, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨6983337844, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨48990895570, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨58063283668, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29031641812, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104631922450 557256278016 :=
  path (face J) hinv route14r11087 (by decide +kernel)

/-- Row (2,14), `t = 11558 + 59049z`: buyer `109076836114 + 557256278016z`. -/
def route14r11558 : Chain :=
  ⟨⟨109076836114, 557256278016⟩, 20,
    [⟨⟨76608148267, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨3783118411, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨60529895092, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨60529894930, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r11558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109076836114 557256278016 :=
  path (face J) hinv route14r11558 (by decide +kernel)

/-- Row (2,14), `t = 11768 + 59049z`: buyer `111058644754 + 557256278016z`. -/
def route14r11768 : Chain :=
  ⟨⟨111058644754, 557256278016⟩, 20,
    [⟨⟨39000017908, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨61629657931, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r11768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111058644754 557256278016 :=
  path (face J) hinv route14r11768 (by decide +kernel)

/-- Row (2,14), `t = 11805 + 59049z`: buyer `111407820562 + 557256278016z`. -/
def route14r11805 : Chain :=
  ⟨⟨111407820562, 557256278016⟩, 20,
    [⟨⟨34775676946, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨26081757739, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨916936795, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨30911712850, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111407820562 557256278016 :=
  path (face J) hinv route14r11805 (by decide +kernel)

/-- Row (2,14), `t = 11816 + 59049z`: buyer `111511629586 + 557256278016z`. -/
def route14r11816 : Chain :=
  ⟨⟨111511629586, 557256278016⟩, 20,
    [⟨⟨8820744139, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨30940516171, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8702020171, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨104424242059, 521838526464⟩, true, 31, 31⟩], 20⟩

theorem row14r11816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111511629586 557256278016 :=
  path (face J) hinv route14r11816 (by decide +kernel)

/-- Row (2,14), `t = 12047 + 59049z`: buyer `113691619090 + 557256278016z`. -/
def route14r12047 : Chain :=
  ⟨⟨113691619090, 557256278016⟩, 20,
    [⟨⟨29943471700, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨63090771634, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r12047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113691619090 557256278016 :=
  path (face J) hinv route14r12047 (by decide +kernel)

/-- Row (2,14), `t = 12143 + 59049z`: buyer `114597588754 + 557256278016z`. -/
def route14r12143 : Chain :=
  ⟨⟨114597588754, 557256278016⟩, 20,
    [⟨⟨30182080987, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨248412187, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨63593520436, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r12143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114597588754 557256278016 :=
  path (face J) hinv route14r12143 (by decide +kernel)

/-- Row (2,14), `t = 12169 + 59049z`: buyer `114842955538 + 557256278016z`. -/
def route14r12169 : Chain :=
  ⟨⟨114842955538, 557256278016⟩, 20,
    [⟨⟨9084257227, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨12760328395, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨31864840786, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114842955538 557256278016 :=
  path (face J) hinv route14r12169 (by decide +kernel)

/-- Row (2,14), `t = 12240 + 59049z`: buyer `115512995602 + 557256278016z`. -/
def route14r12240 : Chain :=
  ⟨⟨115512995602, 557256278016⟩, 20,
    [⟨⟨64101506203, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r12240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115512995602 557256278016 :=
  path (face J) hinv route14r12240 (by decide +kernel)

/-- Row (2,14), `t = 12621 + 59049z`: buyer `119108562706 + 557256278016z`. -/
def route14r12621 : Chain :=
  ⟨⟨119108562706, 557256278016⟩, 20,
    [⟨⟨94110469300, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨66096790642, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨66096790507, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r12621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119108562706 557256278016 :=
  path (face J) hinv route14r12621 (by decide +kernel)

/-- Row (2,14), `t = 12702 + 59049z`: buyer `119872974610 + 557256278016z`. -/
def route14r12702 : Chain :=
  ⟨⟨119872974610, 557256278016⟩, 20,
    [⟨⟨9482139595, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨106553755252, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨33260492404, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119872974610 557256278016 :=
  path (face J) hinv route14r12702 (by decide +kernel)

/-- Row (2,14), `t = 12793 + 59049z`: buyer `120731758354 + 557256278016z`. -/
def route14r12793 : Chain :=
  ⟨⟨120731758354, 557256278016⟩, 20,
    [⟨⟨107317118539, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨1177691275, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨33498774388, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120731758354 557256278016 :=
  path (face J) hinv route14r12793 (by decide +kernel)

/-- Row (2,14), `t = 12896 + 59049z`: buyer `121703788306 + 557256278016z`. -/
def route14r12896 : Chain :=
  ⟨⟨121703788306, 557256278016⟩, 20,
    [⟨⟨9626959819, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨24040254484, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨25326358642, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33768478171, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121703788306 557256278016 :=
  path (face J) hinv route14r12896 (by decide +kernel)

/-- Row (2,14), `t = 12905 + 59049z`: buyer `121788722962 + 557256278016z`. -/
def route14r12905 : Chain :=
  ⟨⟨121788722962, 557256278016⟩, 20,
    [⟨⟨85536112699, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨28512037396, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨42768056395, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨67584089044, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r12905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121788722962 557256278016 :=
  path (face J) hinv route14r12905 (by decide +kernel)

/-- Row (2,14), `t = 12965 + 59049z`: buyer `122354954002 + 557256278016z`. -/
def route14r12965 : Chain :=
  ⟨⟨122354954002, 557256278016⟩, 20,
    [⟨⟨114578393131, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨61177477042, 278628139008⟩, false, 19, 19⟩,
     ⟨⟨85933794907, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨33949153522, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122354954002 557256278016 :=
  path (face J) hinv route14r12965 (by decide +kernel)

/-- Row (2,14), `t = 13139 + 59049z`: buyer `123997024018 + 557256278016z`. -/
def route14r13139 : Chain :=
  ⟨⟨123997024018, 557256278016⟩, 20,
    [⟨⟨9808358347, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨24493239316, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨43543536562, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨17202384811, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r13139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123997024018 557256278016 :=
  path (face J) hinv route14r13139 (by decide +kernel)

/-- Row (2,14), `t = 13208 + 59049z`: buyer `124648189714 + 557256278016z`. -/
def route14r13208 : Chain :=
  ⟨⟨124648189714, 557256278016⟩, 20,
    [⟨⟨9859866571, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨69170889970, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3242385451, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨116725876786, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r13208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124648189714 557256278016 :=
  path (face J) hinv route14r13208 (by decide +kernel)

/-- Row (2,14), `t = 13571 + 59049z`: buyer `128073887506 + 557256278016z`. -/
def route14r13571 : Chain :=
  ⟨⟨128073887506, 557256278016⟩, 20,
    [⟨⟨108062342578, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨17767977211, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r13571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128073887506 557256278016 :=
  path (face J) hinv route14r13571 (by decide +kernel)

/-- Row (2,14), `t = 13662 + 59049z`: buyer `128932671250 + 557256278016z`. -/
def route14r13662 : Chain :=
  ⟨⟨128932671250, 557256278016⟩, 20,
    [⟨⟨45276767956, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨71548472818, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r13662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128932671250 557256278016 :=
  path (face J) hinv route14r13662 (by decide +kernel)

/-- Row (2,14), `t = 14333 + 59049z`: buyer `135265021714 + 557256278016z`. -/
def route14r14333 : Chain :=
  ⟨⟨135265021714, 557256278016⟩, 20,
    [⟨⟨26719016635, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨42222643570, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨75062477458, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r14333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135265021714 557256278016 :=
  path (face J) hinv route14r14333 (by decide +kernel)

/-- Row (2,14), `t = 14360 + 59049z`: buyer `135519825682 + 557256278016z`. -/
def route14r14360 : Chain :=
  ⟨⟨135519825682, 557256278016⟩, 20,
    [⟨⟨112805813332, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨37601944498, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨37601937748, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23794976251, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r14360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135519825682 557256278016 :=
  path (face J) hinv route14r14360 (by decide +kernel)

/-- Row (2,14), `t = 14489 + 59049z`: buyer `136737222418 + 557256278016z`. -/
def route14r14489 : Chain :=
  ⟨⟨136737222418, 557256278016⟩, 20,
    [⟨⟨10816127947, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨24008730418, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨37939722130, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136737222418 557256278016 :=
  path (face J) hinv route14r14489 (by decide +kernel)

/-- Row (2,14), `t = 14543 + 59049z`: buyer `137246830354 + 557256278016z`. -/
def route14r14543 : Chain :=
  ⟨⟨137246830354, 557256278016⟩, 20,
    [⟨⟨64261890388, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨76162240459, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r14543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137246830354 557256278016 :=
  path (face J) hinv route14r14543 (by decide +kernel)

/-- Row (2,14), `t = 14697 + 59049z`: buyer `138700156690 + 557256278016z`. -/
def route14r14697 : Chain :=
  ⟨⟨138700156690, 557256278016⟩, 20,
    [⟨⟨10971399115, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨9621091666, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r14697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138700156690 557256278016 :=
  path (face J) hinv route14r14697 (by decide +kernel)

/-- Row (2,14), `t = 14784 + 59049z`: buyer `139521191698 + 557256278016z`. -/
def route14r14784 : Chain :=
  ⟨⟨139521191698, 557256278016⟩, 20,
    [⟨⟨73492644187, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨43551196372, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨87102393202, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨38712174715, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139521191698 557256278016 :=
  path (face J) hinv route14r14784 (by decide +kernel)

/-- Row (2,14), `t = 14936 + 59049z`: buyer `140955643666 + 557256278016z`. -/
def route14r14936 : Chain :=
  ⟨⟨140955643666, 557256278016⟩, 20,
    [⟨⟨24749413426, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨435048283, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨19555092091, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r14936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140955643666 557256278016 :=
  path (face J) hinv route14r14936 (by decide +kernel)

/-- Row (2,14), `t = 15015 + 59049z`: buyer `141701181202 + 557256278016z`. -/
def route14r15015 : Chain :=
  ⟨⟨141701181202, 557256278016⟩, 20,
    [⟨⟨78634088731, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r15015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141701181202 557256278016 :=
  path (face J) hinv route14r15015 (by decide +kernel)

/-- Row (2,14), `t = 15023 + 59049z`: buyer `141776678674 + 557256278016z`. -/
def route14r15023 : Chain :=
  ⟨⟨141776678674, 557256278016⟩, 20,
    [⟨⟨11214756811, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨39337992244, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11063810260, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨14751747019, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨88510482523, 347892350976⟩, true, 32, 32⟩], 20⟩

theorem row14r15023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141776678674 557256278016 :=
  path (face J) hinv route14r15023 (by decide +kernel)

/-- Row (2,14), `t = 15106 + 59049z`: buyer `142559964946 + 557256278016z`. -/
def route14r15106 : Chain :=
  ⟨⟨142559964946, 557256278016⟩, 20,
    [⟨⟨126719968843, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨79110652699, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r15106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142559964946 557256278016 :=
  path (face J) hinv route14r15106 (by decide +kernel)

/-- Row (2,14), `t = 15197 + 59049z`: buyer `143418748690 + 557256278016z`. -/
def route14r15197 : Chain :=
  ⟨⟨143418748690, 557256278016⟩, 20,
    [⟨⟨79587216667, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r15197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143418748690 557256278016 :=
  path (face J) hinv route14r15197 (by decide +kernel)

/-- Row (2,14), `t = 15422 + 59049z`: buyer `145542115090 + 557256278016z`. -/
def route14r15422 : Chain :=
  ⟨⟨145542115090, 557256278016⟩, 20,
    [⟨⟨90861225931, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨40382767090, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10095691771, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r15422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145542115090 557256278016 :=
  path (face J) hinv route14r15422 (by decide +kernel)

/-- Row (2,14), `t = 15671 + 59049z`: buyer `147891973906 + 557256278016z`. -/
def route14r15671 : Chain :=
  ⟨⟨147891973906, 557256278016⟩, 20,
    [⟨⟨138492346843, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨41034769435, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r15671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147891973906 557256278016 :=
  path (face J) hinv route14r15671 (by decide +kernel)

/-- Row (2,14), `t = 15737 + 59049z`: buyer `148514828050 + 557256278016z`. -/
def route14r15737 : Chain :=
  ⟨⟨148514828050, 557256278016⟩, 20,
    [⟨⟨46358537995, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨46358538004, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨82415178676, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r15737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148514828050 557256278016 :=
  path (face J) hinv route14r15737 (by decide +kernel)

/-- Row (2,14), `t = 15740 + 59049z`: buyer `148543139602 + 557256278016z`. -/
def route14r15740 : Chain :=
  ⟨⟨148543139602, 557256278016⟩, 20,
    [⟨⟨11749994443, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨41215444795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41215444786, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148543139602 557256278016 :=
  path (face J) hinv route14r15740 (by decide +kernel)

/-- Row (2,14), `t = 15750 + 59049z`: buyer `148637511442 + 557256278016z`. -/
def route14r15750 : Chain :=
  ⟨⟨148637511442, 557256278016⟩, 20,
    [⟨⟨41241629611, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨33030558091, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨5155203700, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨41241629620, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148637511442 557256278016 :=
  path (face J) hinv route14r15750 (by decide +kernel)

/-- Row (2,14), `t = 15771 + 59049z`: buyer `148835692306 + 557256278016z`. -/
def route14r15771 : Chain :=
  ⟨⟨148835692306, 557256278016⟩, 20,
    [⟨⟨11773135819, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨69688042507, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨82593235540, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r15771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148835692306 557256278016 :=
  path (face J) hinv route14r15771 (by decide +kernel)

/-- Row (2,14), `t = 15831 + 59049z`: buyer `149401923346 + 557256278016z`. -/
def route14r15831 : Chain :=
  ⟨⟨149401923346, 557256278016⟩, 20,
    [⟨⟨126057872818, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨8744145490, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨41453726770, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149401923346 557256278016 :=
  path (face J) hinv route14r15831 (by decide +kernel)

/-- Row (2,14), `t = 15862 + 59049z`: buyer `149694476050 + 557256278016z`. -/
def route14r15862 : Chain :=
  ⟨⟨149694476050, 557256278016⟩, 20,
    [⟨⟨133061756491, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨83069799346, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨83069799508, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r15862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149694476050 557256278016 :=
  path (face J) hinv route14r15862 (by decide +kernel)

/-- Row (2,14), `t = 16044 + 59049z`: buyer `151412043538 + 557256278016z`. -/
def route14r16044 : Chain :=
  ⟨⟨151412043538, 557256278016⟩, 20,
    [⟨⟨127753911730, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨84022927435, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨84022927444, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r16044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151412043538 557256278016 :=
  path (face J) hinv route14r16044 (by decide +kernel)

/-- Row (2,14), `t = 16408 + 59049z`: buyer `154847178514 + 557256278016z`. -/
def route14r16408 : Chain :=
  ⟨⟨154847178514, 557256278016⟩, 20,
    [⟨⟨45880645492, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1132855444, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨85929183316, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r16408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154847178514 557256278016 :=
  path (face J) hinv route14r16408 (by decide +kernel)

/-- Row (2,14), `t = 16442 + 59049z`: buyer `155168042770 + 557256278016z`. -/
def route14r16442 : Chain :=
  ⟨⟨155168042770, 557256278016⟩, 20,
    [⟨⟨86107240171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨19396005364, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨10216825867, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨86107240180, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r16442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155168042770 557256278016 :=
  path (face J) hinv route14r16442 (by decide +kernel)

/-- Row (2,14), `t = 16619 + 59049z`: buyer `156838424338 + 557256278016z`. -/
def route14r16619 : Chain :=
  ⟨⟨156838424338, 557256278016⟩, 20,
    [⟨⟨92941288498, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨8159454667, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨23235322132, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨87034183282, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r16619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156838424338 557256278016 :=
  path (face J) hinv route14r16619 (by decide +kernel)

/-- Row (2,14), `t = 16642 + 59049z`: buyer `157055479570 + 557256278016z`. -/
def route14r16642 : Chain :=
  ⟨⟨157055479570, 557256278016⟩, 20,
    [⟨⟨12423333835, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨17450608843, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨98048962738, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨24512240683, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨21788658379, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨55152541522, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r16642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157055479570 557256278016 :=
  path (face J) hinv route14r16642 (by decide +kernel)

/-- Row (2,14), `t = 16649 + 59049z`: buyer `157121539858 + 557256278016z`. -/
def route14r16649 : Chain :=
  ⟨⟨157121539858, 557256278016⟩, 20,
    [⟨⟨43595646139, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r16649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157121539858 557256278016 :=
  path (face J) hinv route14r16649 (by decide +kernel)

/-- Row (2,14), `t = 16721 + 59049z`: buyer `157801017106 + 557256278016z`. -/
def route14r16721 : Chain :=
  ⟨⟨157801017106, 557256278016⟩, 20,
    [⟨⟨87568353883, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r16721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157801017106 557256278016 :=
  path (face J) hinv route14r16721 (by decide +kernel)

/-- Row (2,14), `t = 16741 + 59049z`: buyer `157989760786 + 557256278016z`. -/
def route14r16741 : Chain :=
  ⟨⟨157989760786, 557256278016⟩, 20,
    [⟨⟨18493543099, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨131509639828, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨43836546610, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨73974172402, 260919263232⟩, false, 30, 30⟩], 20⟩

theorem row14r16741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157989760786 557256278016 :=
  path (face J) hinv route14r16741 (by decide +kernel)

/-- Row (2,14), `t = 16797 + 59049z`: buyer `158518243090 + 557256278016z`. -/
def route14r16797 : Chain :=
  ⟨⟨158518243090, 557256278016⟩, 20,
    [⟨⟨133749767602, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨98962158763, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨12370269844, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨43983181675, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158518243090 557256278016 :=
  path (face J) hinv route14r16797 (by decide +kernel)

/-- Row (2,14), `t = 16888 + 59049z`: buyer `159377026834 + 557256278016z`. -/
def route14r16888 : Chain :=
  ⟨⟨159377026834, 557256278016⟩, 20,
    [⟨⟨37311859963, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨44221463659, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159377026834 557256278016 :=
  path (face J) hinv route14r16888 (by decide +kernel)

/-- Row (2,14), `t = 16892 + 59049z`: buyer `159414775570 + 557256278016z`. -/
def route14r16892 : Chain :=
  ⟨⟨159414775570, 557256278016⟩, 20,
    [⟨⟨22115968795, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r16892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159414775570 557256278016 :=
  path (face J) hinv route14r16892 (by decide +kernel)

/-- Row (2,14), `t = 16959 + 59049z`: buyer `160047066898 + 557256278016z`. -/
def route14r16959 : Chain :=
  ⟨⟨160047066898, 557256278016⟩, 20,
    [⟨⟨31614235435, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨156295963, 544195584⟩, false, 10, 10⟩,
     ⟨⟨49958297812, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨22203687988, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160047066898 557256278016 :=
  path (face J) hinv route14r16959 (by decide +kernel)

/-- Row (2,14), `t = 17050 + 59049z`: buyer `160905850642 + 557256278016z`. -/
def route14r17050 : Chain :=
  ⟨⟨160905850642, 557256278016⟩, 20,
    [⟨⟨143027422795, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨37669773970, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨22322828980, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160905850642 557256278016 :=
  path (face J) hinv route14r17050 (by decide +kernel)

/-- Row (2,14), `t = 17102 + 59049z`: buyer `161396584210 + 557256278016z`. -/
def route14r17102 : Chain :=
  ⟨⟨161396584210, 557256278016⟩, 20,
    [⟨⟨11195454772, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12594886642, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨89563638187, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r17102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161396584210 557256278016 :=
  path (face J) hinv route14r17102 (by decide +kernel)

/-- Row (2,14), `t = 17183 + 59049z`: buyer `162160996114 + 557256278016z`. -/
def route14r17183 : Chain :=
  ⟨⟨162160996114, 557256278016⟩, 20,
    [⟨⟨12827188171, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨72071553835, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨151854467275, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨395454322, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3910132, 13436928⟩, true, 11, 11⟩,
     ⟨⟨44993916244, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r17183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162160996114 557256278016 :=
  path (face J) hinv route14r17183 (by decide +kernel)

/-- Row (2,14), `t = 17204 + 59049z`: buyer `162359176978 + 557256278016z`. -/
def route14r17204 : Chain :=
  ⟨⟨162359176978, 557256278016⟩, 20,
    [⟨⟨12842864587, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨85522529458, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨4509977140, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨90097808788, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r17204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162359176978 557256278016 :=
  path (face J) hinv route14r17204 (by decide +kernel)

/-- Row (2,14), `t = 17381 + 59049z`: buyer `164029558546 + 557256278016z`. -/
def route14r17381 : Chain :=
  ⟨⟨164029558546, 557256278016⟩, 20,
    [⟨⟨129603601810, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨91024751890, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r17381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164029558546 557256278016 :=
  path (face J) hinv route14r17381 (by decide +kernel)

/-- Row (2,14), `t = 17559 + 59049z`: buyer `165709377298 + 557256278016z`. -/
def route14r17559 : Chain :=
  ⟨⟨165709377298, 557256278016⟩, 20,
    [⟨⟨11494616491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨45978465979, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r17559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165709377298 557256278016 :=
  path (face J) hinv route14r17559 (by decide +kernel)

/-- Row (2,14), `t = 17972 + 59049z`: buyer `169606934290 + 557256278016z`. -/
def route14r17972 : Chain :=
  ⟨⟨169606934290, 557256278016⟩, 20,
    [⟨⟨94119799195, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r17972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169606934290 557256278016 :=
  path (face J) hinv route14r17972 (by decide +kernel)

/-- Row (2,14), `t = 18057 + 59049z`: buyer `170409094930 + 557256278016z`. -/
def route14r18057 : Chain :=
  ⟨⟨170409094930, 557256278016⟩, 20,
    [⟨⟨143782673842, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨39894584635, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨591698251, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨94564941364, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r18057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170409094930 557256278016 :=
  path (face J) hinv route14r18057 (by decide +kernel)

/-- Row (2,14), `t = 18068 + 59049z`: buyer `170512903954 + 557256278016z`. -/
def route14r18068 : Chain :=
  ⟨⟨170512903954, 557256278016⟩, 20,
    [⟨⟨94622547988, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨29939165650, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨141933821995, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r18068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170512903954 557256278016 :=
  path (face J) hinv route14r18068 (by decide +kernel)

/-- Row (2,14), `t = 18080 + 59049z`: buyer `170626150162 + 557256278016z`. -/
def route14r18080 : Chain :=
  ⟨⟨170626150162, 557256278016⟩, 20,
    [⟨⟨13496795083, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨33703930900, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3328783291, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨94685391595, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r18080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170626150162 557256278016 :=
  path (face J) hinv route14r18080 (by decide +kernel)

/-- Row (2,14), `t = 18245 + 59049z`: buyer `172183285522 + 557256278016z`. -/
def route14r18245 : Chain :=
  ⟨⟨172183285522, 557256278016⟩, 20,
    [⟨⟨68023026379, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨95549491099, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r18245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172183285522 557256278016 :=
  path (face J) hinv route14r18245 (by decide +kernel)

/-- Row (2,14), `t = 18446 + 59049z`: buyer `174080159506 + 557256278016z`. -/
def route14r18446 : Chain :=
  ⟨⟨174080159506, 557256278016⟩, 20,
    [⟨⟨30565514971, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨5731034059, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6037632532, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨48301060699, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r18446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174080159506 557256278016 :=
  path (face J) hinv route14r18446 (by decide +kernel)

/-- Row (2,14), `t = 18575 + 59049z`: buyer `175297556242 + 557256278016z`. -/
def route14r18575 : Chain :=
  ⟨⟨175297556242, 557256278016⟩, 20,
    [⟨⟨30779269138, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨97277690098, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r18575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175297556242 557256278016 :=
  path (face J) hinv route14r18575 (by decide +kernel)

/-- Row (2,14), `t = 18674 + 59049z`: buyer `176231837458 + 557256278016z`. -/
def route14r18674 : Chain :=
  ⟨⟨176231837458, 557256278016⟩, 20,
    [⟨⟨148695612850, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨48898074898, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r18674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176231837458 557256278016 :=
  path (face J) hinv route14r18674 (by decide +kernel)

/-- Row (2,14), `t = 18728 + 59049z`: buyer `176741445394 + 557256278016z`. -/
def route14r18728 : Chain :=
  ⟨⟨176741445394, 557256278016⟩, 20,
    [⟨⟨98078945995, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨24519736459, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨98078946004, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r18728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176741445394 557256278016 :=
  path (face J) hinv route14r18728 (by decide +kernel)

/-- Row (2,14), `t = 18734 + 59049z`: buyer `176798068498 + 557256278016z`. -/
def route14r18734 : Chain :=
  ⟨⟨176798068498, 557256278016⟩, 20,
    [⟨⟨98110367803, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨31042733563, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r18734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176798068498 557256278016 :=
  path (face J) hinv route14r18734 (by decide +kernel)

/-- Row (2,14), `t = 18743 + 59049z`: buyer `176883003154 + 557256278016z`. -/
def route14r18743 : Chain :=
  ⟨⟨176883003154, 557256278016⟩, 20,
    [⟨⟨49078750258, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12269687563, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨31057646644, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r18743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176883003154 557256278016 :=
  path (face J) hinv route14r18743 (by decide +kernel)

/-- Row (2,14), `t = 18788 + 59049z`: buyer `177307676434 + 557256278016z`. -/
def route14r18788 : Chain :=
  ⟨⟨177307676434, 557256278016⟩, 20,
    [⟨⟨35023738555, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨49196581876, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4925213236, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨49196582011, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨49196582002, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r18788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177307676434 557256278016 :=
  path (face J) hinv route14r18788 (by decide +kernel)

/-- Row (2,14), `t = 19007 + 59049z`: buyer `179374419730 + 557256278016z`. -/
def route14r19007 : Chain :=
  ⟨⟨179374419730, 557256278016⟩, 20,
    [⟨⟨99540059698, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨23621322763, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨99540059707, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r19007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179374419730 557256278016 :=
  path (face J) hinv route14r19007 (by decide +kernel)

/-- Row (2,14), `t = 19223 + 59049z`: buyer `181412851474 + 557256278016z`. -/
def route14r19223 : Chain :=
  ⟨⟨181412851474, 557256278016⟩, 20,
    [⟨⟨153067093426, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨42470681275, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨9437929138, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨100671244507, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r19223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181412851474 557256278016 :=
  path (face J) hinv route14r19223 (by decide +kernel)

/-- Row (2,14), `t = 19314 + 59049z`: buyer `182271635218 + 557256278016z`. -/
def route14r19314 : Chain :=
  ⟨⟨182271635218, 557256278016⟩, 20,
    [⟨⟨14417971147, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨32003798779, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨22783954411, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨91135817650, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨101147808475, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r19314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182271635218 557256278016 :=
  path (face J) hinv route14r19314 (by decide +kernel)

/-- Row (2,14), `t = 19581 + 59049z`: buyer `184791363346 + 557256278016z`. -/
def route14r19581 : Chain :=
  ⟨⟨184791363346, 557256278016⟩, 20,
    [⟨⟨155917712818, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨43261626898, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨38454779467, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨102546078580, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r19581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184791363346 557256278016 :=
  path (face J) hinv route14r19581 (by decide +kernel)

/-- Row (2,14), `t = 19667 + 59049z`: buyer `185602961170 + 557256278016z`. -/
def route14r19667 : Chain :=
  ⟨⟨185602961170, 557256278016⟩, 20,
    [⟨⟨14681484235, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨82490204971, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨104401665748, 313456656384⟩, true, 16, 16⟩,
     ⟨⟨102996457714, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r19667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185602961170 557256278016 :=
  path (face J) hinv route14r19667 (by decide +kernel)

/-- Row (2,14), `t = 19754 + 59049z`: buyer `186423996178 + 557256278016z`. -/
def route14r19754 : Chain :=
  ⟨⟨186423996178, 557256278016⟩, 20,
    [⟨⟨14746429387, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨77589055378, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨65465765524, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨51726036907, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r19754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186423996178 557256278016 :=
  path (face J) hinv route14r19754 (by decide +kernel)

/-- Row (2,14), `t = 19877 + 59049z`: buyer `187584769810 + 557256278016z`. -/
def route14r19877 : Chain :=
  ⟨⟨187584769810, 557256278016⟩, 20,
    [⟨⟨43915593115, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3087815131, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨32936694859, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨104096220715, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r19877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187584769810 557256278016 :=
  path (face J) hinv route14r19877 (by decide +kernel)

/-- Row (2,14), `t = 19916 + 59049z`: buyer `187952819986 + 557256278016z`. -/
def route14r19916 : Chain :=
  ⟨⟨187952819986, 557256278016⟩, 20,
    [⟨⟨29334505051, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨52150231252, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26075115604, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r19916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187952819986 557256278016 :=
  path (face J) hinv route14r19916 (by decide +kernel)

/-- Row (2,14), `t = 19958 + 59049z`: buyer `188349181714 + 557256278016z`. -/
def route14r19958 : Chain :=
  ⟨⟨188349181714, 557256278016⟩, 20,
    [⟨⟨55807164946, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨52260207499, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16535456308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨52260207508, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r19958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188349181714 557256278016 :=
  path (face J) hinv route14r19958 (by decide +kernel)

/-- Row (2,14), `t = 19970 + 59049z`: buyer `188462427922 + 557256278016z`. -/
def route14r19970 : Chain :=
  ⟨⟨188462427922, 557256278016⟩, 20,
    [⟨⟨52291629307, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r19970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188462427922 557256278016 :=
  path (face J) hinv route14r19970 (by decide +kernel)

/-- Row (2,14), `t = 19979 + 59049z`: buyer `188547362578 + 557256278016z`. -/
def route14r19979 : Chain :=
  ⟨⟨188547362578, 557256278016⟩, 20,
    [⟨⟨104630391307, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5517618292, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨104630391316, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r19979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188547362578 557256278016 :=
  path (face J) hinv route14r19979 (by decide +kernel)

/-- Row (2,14), `t = 20403 + 59049z`: buyer `192548728594 + 557256278016z`. -/
def route14r20403 : Chain :=
  ⟨⟨192548728594, 557256278016⟩, 20,
    [⟨⟨4226035195, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨53425432594, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r20403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192548728594 557256278016 :=
  path (face J) hinv route14r20403 (by decide +kernel)

/-- Row (2,14), `t = 20429 + 59049z`: buyer `192794095378 + 557256278016z`. -/
def route14r20429 : Chain :=
  ⟨⟨192794095378, 557256278016⟩, 20,
    [⟨⟨15250314187, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨38082784276, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13373378290, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r20429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192794095378 557256278016 :=
  path (face J) hinv route14r20429 (by decide +kernel)

/-- Row (2,14), `t = 20442 + 59049z`: buyer `192916778770 + 557256278016z`. -/
def route14r20442 : Chain :=
  ⟨⟨192916778770, 557256278016⟩, 20,
    [⟨⟨80291330164, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨26763776722, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r20442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192916778770 557256278016 :=
  path (face J) hinv route14r20442 (by decide +kernel)

/-- Row (2,14), `t = 20516 + 59049z`: buyer `193615130386 + 557256278016z`. -/
def route14r20516 : Chain :=
  ⟨⟨193615130386, 557256278016⟩, 20,
    [⟨⟨101986570738, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨53721321211, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r20516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193615130386 557256278016 :=
  path (face J) hinv route14r20516 (by decide +kernel)

/-- Row (2,14), `t = 20533 + 59049z`: buyer `193775562514 + 557256278016z`. -/
def route14r20533 : Chain :=
  ⟨⟨193775562514, 557256278016⟩, 20,
    [⟨⟨26882917714, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r20533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193775562514 557256278016 :=
  path (face J) hinv route14r20533 (by decide +kernel)

/-- Row (2,14), `t = 20607 + 59049z`: buyer `194473914130 + 557256278016z`. -/
def route14r20607 : Chain :=
  ⟨⟨194473914130, 557256278016⟩, 20,
    [⟨⟨53959603186, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨53959603195, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r20607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194473914130 557256278016 :=
  path (face J) hinv route14r20607 (by decide +kernel)

/-- Row (2,14), `t = 20759 + 59049z`: buyer `195908366098 + 557256278016z`. -/
def route14r20759 : Chain :=
  ⟨⟨195908366098, 557256278016⟩, 20,
    [⟨⟨103194530290, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨97954183090, 278628139008⟩, false, 19, 19⟩,
     ⟨⟨24488545771, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨27178806331, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r20759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195908366098 557256278016 :=
  path (face J) hinv route14r20759 (by decide +kernel)

/-- Row (2,14), `t = 21005 + 59049z`: buyer `198229913362 + 557256278016z`. -/
def route14r21005 : Chain :=
  ⟨⟨198229913362, 557256278016⟩, 20,
    [⟨⟨167256489394, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨61876979506, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨82502639380, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨55001759563, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r21005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198229913362 557256278016 :=
  path (face J) hinv route14r21005 (by decide +kernel)

/-- Row (2,14), `t = 21009 + 59049z`: buyer `198267662098 + 557256278016z`. -/
def route14r21009 : Chain :=
  ⟨⟨198267662098, 557256278016⟩, 20,
    [⟨⟨39163982635, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13753058347, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨69624858034, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨110024466994, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198267662098 557256278016 :=
  path (face J) hinv route14r21009 (by decide +kernel)

/-- Row (2,14), `t = 21014 + 59049z`: buyer `198314848018 + 557256278016z`. -/
def route14r21014 : Chain :=
  ⟨⟨198314848018, 557256278016⟩, 20,
    [⟨⟨167328153010, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨26115535540, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨110050651828, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198314848018 557256278016 :=
  path (face J) hinv route14r21014 (by decide +kernel)

/-- Row (2,14), `t = 21020 + 59049z`: buyer `198371471122 + 557256278016z`. -/
def route14r21020 : Chain :=
  ⟨⟨198371471122, 557256278016⟩, 20,
    [⟨⟨117553464370, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨110082073627, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r21020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198371471122 557256278016 :=
  path (face J) hinv route14r21020 (by decide +kernel)

/-- Row (2,14), `t = 21096 + 59049z`: buyer `199088697106 + 557256278016z`. -/
def route14r21096 : Chain :=
  ⟨⟨199088697106, 557256278016⟩, 20,
    [⟨⟨167981088178, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨41995272043, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨186435140212, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨921706930, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨55240041547, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r21096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199088697106 557256278016 :=
  path (face J) hinv route14r21096 (by decide +kernel)

/-- Row (2,14), `t = 21100 + 59049z`: buyer `199126445842 + 557256278016z`. -/
def route14r21100 : Chain :=
  ⟨⟨199126445842, 557256278016⟩, 20,
    [⟨⟨23308811218, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨110501030962, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199126445842 557256278016 :=
  path (face J) hinv route14r21100 (by decide +kernel)

/-- Row (2,14), `t = 21492 + 59049z`: buyer `202825821970 + 557256278016z`. -/
def route14r21492 : Chain :=
  ⟨⟨202825821970, 557256278016⟩, 20,
    [⟨⟨106838293051, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨112553921899, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202825821970 557256278016 :=
  path (face J) hinv route14r21492 (by decide +kernel)

/-- Row (2,14), `t = 21563 + 59049z`: buyer `203495862034 + 557256278016z`. -/
def route14r21563 : Chain :=
  ⟨⟨203495862034, 557256278016⟩, 20,
    [⟨⟨169388619787, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨112925746324, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨56462873266, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r21563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203495862034 557256278016 :=
  path (face J) hinv route14r21563 (by decide +kernel)

/-- Row (2,14), `t = 21573 + 59049z`: buyer `203590233874 + 557256278016z`. -/
def route14r21573 : Chain :=
  ⟨⟨203590233874, 557256278016⟩, 20,
    [⟨⟨11915660692, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨56489058100, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r21573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203590233874 557256278016 :=
  path (face J) hinv route14r21573 (by decide +kernel)

/-- Row (2,14), `t = 21664 + 59049z`: buyer `204449017618 + 557256278016z`. -/
def route14r21664 : Chain :=
  ⟨⟨204449017618, 557256278016⟩, 20,
    [⟨⟨16172236747, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨22716557515, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨71795539819, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨170182020331, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨86251929364, 235092492288⟩, true, 14, 14⟩,
     ⟨⟨60577486795, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨56727340084, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r21664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204449017618 557256278016 :=
  path (face J) hinv route14r21664 (by decide +kernel)

/-- Row (2,14), `t = 21776 + 59049z`: buyer `205505982226 + 557256278016z`. -/
def route14r21776 : Chain :=
  ⟨⟨205505982226, 557256278016⟩, 20,
    [⟨⟨121781322802, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨28510305076, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨114041220436, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205505982226 557256278016 :=
  path (face J) hinv route14r21776 (by decide +kernel)

/-- Row (2,14), `t = 21873 + 59049z`: buyer `206421389074 + 557256278016z`. -/
def route14r21873 : Chain :=
  ⟨⟨206421389074, 557256278016⟩, 20,
    [⟨⟨114549206194, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨28637301547, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨59728411, 161243136⟩, false, 13, 13⟩,
     ⟨⟨114549206203, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206421389074 557256278016 :=
  path (face J) hinv route14r21873 (by decide +kernel)

/-- Row (2,14), `t = 21964 + 59049z`: buyer `207280172818 + 557256278016z`. -/
def route14r21964 : Chain :=
  ⟨⟨207280172818, 557256278016⟩, 20,
    [⟨⟨16396185547, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨129403991467, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨115025770171, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r21964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207280172818 557256278016 :=
  path (face J) hinv route14r21964 (by decide +kernel)

/-- Row (2,14), `t = 21983 + 59049z`: buyer `207459479314 + 557256278016z`. -/
def route14r21983 : Chain :=
  ⟨⟨207459479314, 557256278016⟩, 20,
    [⟨⟨145705423051, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨57562636267, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r21983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207459479314 557256278016 :=
  path (face J) hinv route14r21983 (by decide +kernel)

/-- Row (2,14), `t = 22379 + 59049z`: buyer `211196604178 + 557256278016z`. -/
def route14r22379 : Chain :=
  ⟨⟨211196604178, 557256278016⟩, 20,
    [⟨⟨14649888916, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7324944427, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨37082531323, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r22379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211196604178 557256278016 :=
  path (face J) hinv route14r22379 (by decide +kernel)

/-- Row (2,14), `t = 22442 + 59049z`: buyer `211791146770 + 557256278016z`. -/
def route14r22442 : Chain :=
  ⟨⟨211791146770, 557256278016⟩, 20,
    [⟨⟨62752932370, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨176293560340, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨117529040242, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r22442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211791146770 557256278016 :=
  path (face J) hinv route14r22442 (by decide +kernel)

/-- Row (2,14), `t = 22635 + 59049z`: buyer `213612523282 + 557256278016z`. -/
def route14r22635 : Chain :=
  ⟨⟨213612523282, 557256278016⟩, 20,
    [⟨⟨101382506164, 264479053824⟩, false, 11, 11⟩,
     ⟨⟨56260088434, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨118539774811, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r22635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213612523282 557256278016 :=
  path (face J) hinv route14r22635 (by decide +kernel)

/-- Row (2,14), `t = 23027 + 59049z`: buyer `217311899410 + 557256278016z`. -/
def route14r23027 : Chain :=
  ⟨⟨217311899410, 557256278016⟩, 20,
    [⟨⟨67833374482, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3577150603, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨20959867, 53747712⟩, true, 13, 13⟩,
     ⟨⟨120592665748, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217311899410 557256278016 :=
  path (face J) hinv route14r23027 (by decide +kernel)

/-- Row (2,14), `t = 23030 + 59049z`: buyer `217340210962 + 557256278016z`. -/
def route14r23030 : Chain :=
  ⟨⟨217340210962, 557256278016⟩, 20,
    [⟨⟨17191950283, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨60304188331, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨135684423730, 347892350976⟩, false, 32, 32⟩], 20⟩

theorem row14r23030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217340210962 557256278016 :=
  path (face J) hinv route14r23030 (by decide +kernel)

/-- Row (2,14), `t = 23165 + 59049z`: buyer `218614230802 + 557256278016z`. -/
def route14r23165 : Chain :=
  ⟨⟨218614230802, 557256278016⟩, 20,
    [⟨⟨184455757234, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨60657683572, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨21591529003, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨45493262731, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨90986525362, 231928233984⟩, false, 33, 33⟩], 20⟩

theorem row14r23165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218614230802 557256278016 :=
  path (face J) hinv route14r23165 (by decide +kernel)

/-- Row (2,14), `t = 23295 + 59049z`: buyer `219841064722 + 557256278016z`. -/
def route14r23295 : Chain :=
  ⟨⟨219841064722, 557256278016⟩, 20,
    [⟨⟨12866783851, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨51467135410, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨28950263668, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨121996172818, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219841064722 557256278016 :=
  path (face J) hinv route14r23295 (by decide +kernel)

/-- Row (2,14), `t = 23386 + 59049z`: buyer `220699848466 + 557256278016z`. -/
def route14r23386 : Chain :=
  ⟨⟨220699848466, 557256278016⟩, 20,
    [⟨⟨196177643083, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨215527195, 544195584⟩, false, 10, 10⟩,
     ⟨⟨137781828244, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨61236368443, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨122472736786, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220699848466 557256278016 :=
  path (face J) hinv route14r23386 (by decide +kernel)

/-- Row (2,14), `t = 23399 + 59049z`: buyer `220822531858 + 557256278016z`. -/
def route14r23399 : Chain :=
  ⟨⟨220822531858, 557256278016⟩, 20,
    [⟨⟨17467407307, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨206787629323, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨65428898347, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨137858419531, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨30635204338, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r23399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220822531858 557256278016 :=
  path (face J) hinv route14r23399 (by decide +kernel)

/-- Row (2,14), `t = 23687 + 59049z`: buyer `223540440850 + 557256278016z`. -/
def route14r23687 : Chain :=
  ⟨⟨223540440850, 557256278016⟩, 20,
    [⟨⟨139555196722, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨124049063755, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223540440850 557256278016 :=
  path (face J) hinv route14r23687 (by decide +kernel)

/-- Row (2,14), `t = 23807 + 59049z`: buyer `224672902930 + 557256278016z`. -/
def route14r23807 : Chain :=
  ⟨⟨224672902930, 557256278016⟩, 20,
    [⟨⟨187016249620, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨124677499762, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨52598320210, 130459631616⟩, false, 29, 29⟩], 20⟩

theorem row14r23807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224672902930 557256278016 :=
  path (face J) hinv route14r23807 (by decide +kernel)

/-- Row (2,14), `t = 23886 + 59049z`: buyer `225418440466 + 557256278016z`. -/
def route14r23886 : Chain :=
  ⟨⟨225418440466, 557256278016⟩, 20,
    [⟨⟨125091220114, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨31272804820, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨125091220123, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r23886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225418440466 557256278016 :=
  path (face J) hinv route14r23886 (by decide +kernel)

/-- Row (2,14), `t = 23932 + 59049z`: buyer `225852550930 + 557256278016z`. -/
def route14r23932 : Chain :=
  ⟨⟨225852550930, 557256278016⟩, 20,
    [⟨⟨17865289675, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨79311732571, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨22306424788, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨125332120594, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225852550930 557256278016 :=
  path (face J) hinv route14r23932 (by decide +kernel)

/-- Row (2,14), `t = 23966 + 59049z`: buyer `226173415186 + 557256278016z`. -/
def route14r23966 : Chain :=
  ⟨⟨226173415186, 557256278016⟩, 20,
    [⟨⟨17890670539, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨39712204594, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨125510177458, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226173415186 557256278016 :=
  path (face J) hinv route14r23966 (by decide +kernel)

/-- Row (2,14), `t = 23971 + 59049z`: buyer `226220601106 + 557256278016z`. -/
def route14r23971 : Chain :=
  ⟨⟨226220601106, 557256278016⟩, 20,
    [⟨⟨201084978763, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨735564619, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨125536362292, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r23971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226220601106 557256278016 :=
  path (face J) hinv route14r23971 (by decide +kernel)

/-- Row (2,14), `t = 24020 + 59049z`: buyer `226683023122 + 557256278016z`. -/
def route14r24020 : Chain :=
  ⟨⟨226683023122, 557256278016⟩, 20,
    [⟨⟨17930981323, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨159206732299, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨53068910770, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨15724121707, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r24020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226683023122 557256278016 :=
  path (face J) hinv route14r24020 (by decide +kernel)

/-- Row (2,14), `t = 24449 + 59049z`: buyer `230731575058 + 557256278016z`. -/
def route14r24449 : Chain :=
  ⟨⟨230731575058, 557256278016⟩, 20,
    [⟨⟨128039632363, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r24449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230731575058 557256278016 :=
  path (face J) hinv route14r24449 (by decide +kernel)

/-- Row (2,14), `t = 24530 + 59049z`: buyer `231495986962 + 557256278016z`. -/
def route14r24530 : Chain :=
  ⟨⟨231495986962, 557256278016⟩, 20,
    [⟨⟨7621267060, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨64231913332, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r24530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231495986962 557256278016 :=
  path (face J) hinv route14r24530 (by decide +kernel)

/-- Row (2,14), `t = 24551 + 59049z`: buyer `231694167826 + 557256278016z`. -/
def route14r24551 : Chain :=
  ⟨⟨231694167826, 557256278016⟩, 20,
    [⟨⟨122044664530, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨3013448491, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨128573802964, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r24551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231694167826 557256278016 :=
  path (face J) hinv route14r24551 (by decide +kernel)

/-- Row (2,14), `t = 24642 + 59049z`: buyer `232552951570 + 557256278016z`. -/
def route14r24642 : Chain :=
  ⟨⟨232552951570, 557256278016⟩, 20,
    [⟨⟨145181662795, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨96787775188, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨129050366932, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r24642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232552951570 557256278016 :=
  path (face J) hinv route14r24642 (by decide +kernel)

/-- Row (2,14), `t = 24668 + 59049z`: buyer `232798318354 + 557256278016z`. -/
def route14r24668 : Chain :=
  ⟨⟨232798318354, 557256278016⟩, 20,
    [⟨⟨193779792091, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨4541713867, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8074158004, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r24668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232798318354 557256278016 :=
  path (face J) hinv route14r24668 (by decide +kernel)

/-- Row (2,14), `t = 24702 + 59049z`: buyer `233119182610 + 557256278016z`. -/
def route14r24702 : Chain :=
  ⟨⟨233119182610, 557256278016⟩, 20,
    [⟨⟨18440091595, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨64682292475, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨218302737076, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r24702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233119182610 557256278016 :=
  path (face J) hinv route14r24702 (by decide +kernel)

/-- Row (2,14), `t = 24884 + 59049z`: buyer `234836750098 + 557256278016z`. -/
def route14r24884 : Chain :=
  ⟨⟨234836750098, 557256278016⟩, 20,
    [⟨⟨82466677675, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨9162964171, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨15462502066, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨65158856434, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r24884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234836750098 557256278016 :=
  path (face J) hinv route14r24884 (by decide +kernel)

/-- Row (2,14), `t = 25046 + 59049z`: buyer `236365573906 + 557256278016z`. -/
def route14r25046 : Chain :=
  ⟨⟨236365573906, 557256278016⟩, 20,
    [⟨⟨18696886219, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨46689496084, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4098940651, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨131166101467, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r25046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236365573906 557256278016 :=
  path (face J) hinv route14r25046 (by decide +kernel)

/-- Row (2,14), `t = 25154 + 59049z`: buyer `237384789778 + 557256278016z`. -/
def route14r25154 : Chain :=
  ⟨⟨237384789778, 557256278016⟩, 20,
    [⟨⟨18777507787, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨197597540827, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨131731693714, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨131731693867, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r25154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237384789778 557256278016 :=
  path (face J) hinv route14r25154 (by decide +kernel)

/-- Row (2,14), `t = 25313 + 59049z`: buyer `238885302034 + 557256278016z`. -/
def route14r25313 : Chain :=
  ⟨⟨238885302034, 557256278016⟩, 20,
    [⟨⟨31458146770, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨74567459026, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨132564371572, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r25313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238885302034 557256278016 :=
  path (face J) hinv route14r25313 (by decide +kernel)

/-- Row (2,14), `t = 25404 + 59049z`: buyer `239744085778 + 557256278016z`. -/
def route14r25404 : Chain :=
  ⟨⟨239744085778, 557256278016⟩, 20,
    [⟨⟨18964131787, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨224506578763, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨133040935540, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r25404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239744085778 557256278016 :=
  path (face J) hinv route14r25404 (by decide +kernel)

/-- Row (2,14), `t = 25490 + 59049z`: buyer `240555683602 + 557256278016z`. -/
def route14r25490 : Chain :=
  ⟨⟨240555683602, 557256278016⟩, 20,
    [⟨⟨202968858034, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨33372828667, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨133491314674, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r25490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240555683602 557256278016 :=
  path (face J) hinv route14r25490 (by decide +kernel)

/-- Row (2,14), `t = 26135 + 59049z`: buyer `246642667282 + 557256278016z`. -/
def route14r26135 : Chain :=
  ⟨⟨246642667282, 557256278016⟩, 20,
    [⟨⟨208104750514, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨64959385618, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨136869157810, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨68434579090, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r26135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246642667282 557256278016 :=
  path (face J) hinv route14r26135 (by decide +kernel)

/-- Row (2,14), `t = 26226 + 59049z`: buyer `247501451026 + 557256278016z`. -/
def route14r26226 : Chain :=
  ⟨⟨247501451026, 557256278016⟩, 20,
    [⟨⟨24444587755, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨97778351026, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨68672861074, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r26226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247501451026 557256278016 :=
  path (face J) hinv route14r26226 (by decide +kernel)

/-- Row (2,14), `t = 26753 + 59049z`: buyer `252474846994 + 557256278016z`. -/
def route14r26753 : Chain :=
  ⟨⟨252474846994, 557256278016⟩, 20,
    [⟨⟨19971154891, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨16850661940, 37192366944⟩, false, 5, 5⟩,
     ⟨⟨140105603602, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨157618804123, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨14776762843, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨44330288635, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r26753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252474846994 557256278016 :=
  path (face J) hinv route14r26753 (by decide +kernel)

/-- Row (2,14), `t = 26828 + 59049z`: buyer `253182635794 + 557256278016z`. -/
def route14r26828 : Chain :=
  ⟨⟨253182635794, 557256278016⟩, 20,
    [⟨⟨20027142091, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨50011384852, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨79030336555, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨70249188043, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r26828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253182635794 557256278016 :=
  path (face J) hinv route14r26828 (by decide +kernel)

/-- Row (2,14), `t = 26934 + 59049z`: buyer `254182977298 + 557256278016z`. -/
def route14r26934 : Chain :=
  ⟨⟨254182977298, 557256278016⟩, 20,
    [⟨⟨133890621787, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨141053494555, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r26934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254182977298 557256278016 :=
  path (face J) hinv route14r26934 (by decide +kernel)

/-- Row (2,14), `t = 27110 + 59049z`: buyer `255843921682 + 557256278016z`. -/
def route14r27110 : Chain :=
  ⟨⟨255843921682, 557256278016⟩, 20,
    [⟨⟨20237653963, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨119791575595, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨141975200692, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r27110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255843921682 557256278016 :=
  path (face J) hinv route14r27110 (by decide +kernel)

/-- Row (2,14), `t = 27116 + 59049z`: buyer `255900544786 + 557256278016z`. -/
def route14r27116 : Chain :=
  ⟨⟨255900544786, 557256278016⟩, 20,
    [⟨⟨142006622491, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r27116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255900544786 557256278016 :=
  path (face J) hinv route14r27116 (by decide +kernel)

/-- Row (2,14), `t = 27341 + 59049z`: buyer `258023911186 + 557256278016z`. -/
def route14r27341 : Chain :=
  ⟨⟨258023911186, 557256278016⟩, 20,
    [⟨⟨20410094539, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨71592470002, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17898117499, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r27341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258023911186 557256278016 :=
  path (face J) hinv route14r27341 (by decide +kernel)

/-- Row (2,14), `t = 27408 + 59049z`: buyer `258656202514 + 557256278016z`. -/
def route14r27408 : Chain :=
  ⟨⟨258656202514, 557256278016⟩, 20,
    [⟨⟨71767908379, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r27408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258656202514 557256278016 :=
  path (face J) hinv route14r27408 (by decide +kernel)

/-- Row (2,14), `t = 27497 + 59049z`: buyer `259496111890 + 557256278016z`. -/
def route14r27497 : Chain :=
  ⟨⟨259496111890, 557256278016⟩, 20,
    [⟨⟨121501608859, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨144001906795, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r27497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259496111890 557256278016 :=
  path (face J) hinv route14r27497 (by decide +kernel)

/-- Row (2,14), `t = 27499 + 59049z`: buyer `259514986258 + 557256278016z`. -/
def route14r27499 : Chain :=
  ⟨⟨259514986258, 557256278016⟩, 20,
    [⟨⟨230679987787, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨72006190363, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r27499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259514986258 557256278016 :=
  path (face J) hinv route14r27499 (by decide +kernel)

/-- Row (2,14), `t = 27578 + 59049z`: buyer `260260523794 + 557256278016z`. -/
def route14r27578 : Chain :=
  ⟨⟨260260523794, 557256278016⟩, 20,
    [⟨⟨91394642098, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨9026631316, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨72213050548, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r27578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260260523794 557256278016 :=
  path (face J) hinv route14r27578 (by decide +kernel)

/-- Row (2,14), `t = 27606 + 59049z`: buyer `260524764946 + 557256278016z`. -/
def route14r27606 : Chain :=
  ⟨⟨260524764946, 557256278016⟩, 20,
    [⟨⟨20607915979, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨144572736187, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨137231151922, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨216859104244, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r27606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260524764946 557256278016 :=
  path (face J) hinv route14r27606 (by decide +kernel)

/-- Row (2,14), `t = 27690 + 59049z`: buyer `261317488402 + 557256278016z`. -/
def route14r27690 : Chain :=
  ⟨⟨261317488402, 557256278016⟩, 20,
    [⟨⟨145012641355, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨226838098, 483729408⟩, false, 13, 13⟩,
     ⟨⟨145012641364, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r27690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261317488402 557256278016 :=
  path (face J) hinv route14r27690 (by decide +kernel)

/-- Row (2,14), `t = 27697 + 59049z`: buyer `261383548690 + 557256278016z`. -/
def route14r27697 : Chain :=
  ⟨⟨261383548690, 557256278016⟩, 20,
    [⟨⟨20675847115, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨68841757684, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨145049300146, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨217573950196, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r27697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261383548690 557256278016 :=
  path (face J) hinv route14r27697 (by decide +kernel)

/-- Row (2,14), `t = 27840 + 59049z`: buyer `262733066002 + 557256278016z`. -/
def route14r27840 : Chain :=
  ⟨⟨262733066002, 557256278016⟩, 20,
    [⟨⟨221681024434, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨72899093179, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨69197186107, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r27840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262733066002 557256278016 :=
  path (face J) hinv route14r27840 (by decide +kernel)

/-- Row (2,14), `t = 27863 + 59049z`: buyer `262950121234 + 557256278016z`. -/
def route14r27863 : Chain :=
  ⟨⟨262950121234, 557256278016⟩, 20,
    [⟨⟨246237699250, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨72959318299, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r27863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262950121234 557256278016 :=
  path (face J) hinv route14r27863 (by decide +kernel)

/-- Row (2,14), `t = 28083 + 59049z`: buyer `265026301714 + 557256278016z`. -/
def route14r28083 : Chain :=
  ⟨⟨265026301714, 557256278016⟩, 20,
    [⟨⟨223615942066, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨36767692315, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69801165883, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r28083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265026301714 557256278016 :=
  path (face J) hinv route14r28083 (by decide +kernel)

/-- Row (2,14), `t = 28145 + 59049z`: buyer `265611407122 + 557256278016z`. -/
def route14r28145 : Chain :=
  ⟨⟨265611407122, 557256278016⟩, 20,
    [⟨⟨147395461195, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨110546596018, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨165819893851, 347892350976⟩, true, 32, 32⟩], 20⟩

theorem row14r28145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265611407122 557256278016 :=
  path (face J) hinv route14r28145 (by decide +kernel)

/-- Row (2,14), `t = 28306 + 59049z`: buyer `267130793746 + 557256278016z`. -/
def route14r28306 : Chain :=
  ⟨⟨267130793746, 557256278016⟩, 20,
    [⟨⟨21130463179, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨93807247195, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨112695803668, 235092492288⟩, true, 14, 14⟩,
     ⟨⟨79149864907, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨74119306420, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨93807247186, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r28306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267130793746 557256278016 :=
  path (face J) hinv route14r28306 (by decide +kernel)

/-- Row (2,14), `t = 28313 + 59049z`: buyer `267196854034 + 557256278016z`. -/
def route14r28313 : Chain :=
  ⟨⟨267196854034, 557256278016⟩, 20,
    [⟨⟨21135688651, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨125107260427, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨9267204475, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r28313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267196854034 557256278016 :=
  path (face J) hinv route14r28313 (by decide +kernel)

/-- Row (2,14), `t = 28361 + 59049z`: buyer `267649838866 + 557256278016z`. -/
def route14r28361 : Chain :=
  ⟨⟨267649838866, 557256278016⟩, 20,
    [⟨⟨21171520459, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨46994759092, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨148526646004, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r28361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267649838866 557256278016 :=
  path (face J) hinv route14r28361 (by decide +kernel)

/-- Row (2,14), `t = 28458 + 59049z`: buyer `268565245714 + 557256278016z`. -/
def route14r28458 : Chain :=
  ⟨⟨268565245714, 557256278016⟩, 20,
    [⟨⟨149034631771, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r28458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268565245714 557256278016 :=
  path (face J) hinv route14r28458 (by decide +kernel)

/-- Row (2,14), `t = 28538 + 59049z`: buyer `269320220434 + 557256278016z`. -/
def route14r28538 : Chain :=
  ⟨⟨269320220434, 557256278016⟩, 20,
    [⟨⟨141864149035, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨37363397275, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r28538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269320220434 557256278016 :=
  path (face J) hinv route14r28538 (by decide +kernel)

/-- Row (2,14), `t = 28625 + 59049z`: buyer `270141255442 + 557256278016z`. -/
def route14r28625 : Chain :=
  ⟨⟨270141255442, 557256278016⟩, 20,
    [⟨⟨63242945947, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨74954602603, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r28625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270141255442 557256278016 :=
  path (face J) hinv route14r28625 (by decide +kernel)

/-- Row (2,14), `t = 28629 + 59049z`: buyer `270179004178 + 557256278016z`. -/
def route14r28629 : Chain :=
  ⟨⟨270179004178, 557256278016⟩, 20,
    [⟨⟨149930153074, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2635490971, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨37482538267, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r28629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270179004178 557256278016 :=
  path (face J) hinv route14r28629 (by decide +kernel)

/-- Row (2,14), `t = 28787 + 59049z`: buyer `271670079250 + 557256278016z`. -/
def route14r28787 : Chain :=
  ⟨⟨271670079250, 557256278016⟩, 20,
    [⟨⟨47700644914, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨838487899, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨169602293170, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨37689398452, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r28787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271670079250 557256278016 :=
  path (face J) hinv route14r28787 (by decide +kernel)

/-- Row (2,14), `t = 28839 + 59049z`: buyer `272160812818 + 557256278016z`. -/
def route14r28839 : Chain :=
  ⟨⟨272160812818, 557256278016⟩, 20,
    [⟨⟨21528345547, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨127431491698, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨151029916210, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨151029916075, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r28839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272160812818 557256278016 :=
  path (face J) hinv route14r28839 (by decide +kernel)

/-- Row (2,14), `t = 28920 + 59049z`: buyer `272925224722 + 557256278016z`. -/
def route14r28920 : Chain :=
  ⟨⟨272925224722, 557256278016⟩, 20,
    [⟨⟨230280658354, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨85192937083, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨23398939, 47775744⟩, true, 16, 16⟩,
     ⟨⟨75727055188, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r28920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272925224722 557256278016 :=
  path (face J) hinv route14r28920 (by decide +kernel)

/-- Row (2,14), `t = 29011 + 59049z`: buyer `273784008466 + 557256278016z`. -/
def route14r29011 : Chain :=
  ⟨⟨273784008466, 557256278016⟩, 20,
    [⟨⟨243363563083, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨75965336875, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨75965337172, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r29011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273784008466 557256278016 :=
  path (face J) hinv route14r29011 (by decide +kernel)

/-- Row (2,14), `t = 29115 + 59049z`: buyer `274765475602 + 557256278016z`. -/
def route14r29115 : Chain :=
  ⟨⟨274765475602, 557256278016⟩, 20,
    [⟨⟨21734378443, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨76237659451, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1272062386, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨228712978315, 463856467968⟩, true, 34, 34⟩], 20⟩

theorem row14r29115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274765475602 557256278016 :=
  path (face J) hinv route14r29115 (by decide +kernel)

/-- Row (2,14), `t = 29123 + 59049z`: buyer `274840973074 + 557256278016z`. -/
def route14r29123 : Chain :=
  ⟨⟨274840973074, 557256278016⟩, 20,
    [⟨⟨21740350411, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨193029599755, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨85790933236, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨152517214612, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r29123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274840973074 557256278016 :=
  path (face J) hinv route14r29123 (by decide +kernel)

/-- Row (2,14), `t = 29312 + 59049z`: buyer `276624600850 + 557256278016z`. -/
def route14r29312 : Chain :=
  ⟨⟨276624600850, 557256278016⟩, 20,
    [⟨⟨21881438155, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨38376750331, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨34578075115, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨138312300466, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨259043064715, 521838526464⟩, true, 31, 31⟩], 20⟩

theorem row14r29312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276624600850 557256278016 :=
  path (face J) hinv route14r29312 (by decide +kernel)

/-- Row (2,14), `t = 29601 + 59049z`: buyer `279351947026 + 557256278016z`. -/
def route14r29601 : Chain :=
  ⟨⟨279351947026, 557256278016⟩, 20,
    [⟨⟨155020484692, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨155020484683, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r29601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279351947026 557256278016 :=
  path (face J) hinv route14r29601 (by decide +kernel)

/-- Row (2,14), `t = 29709 + 59049z`: buyer `280371162898 + 557256278016z`. -/
def route14r29709 : Chain :=
  ⟨⟨280371162898, 557256278016⟩, 20,
    [⟨⟨27690979051, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨155586077083, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r29709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280371162898 557256278016 :=
  path (face J) hinv route14r29709 (by decide +kernel)

/-- Row (2,14), `t = 29729 + 59049z`: buyer `280559906578 + 557256278016z`. -/
def route14r29729 : Chain :=
  ⟨⟨280559906578, 557256278016⟩, 20,
    [⟨⟨73892321074, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨77845408219, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨233536224628, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r29729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280559906578 557256278016 :=
  path (face J) hinv route14r29729 (by decide +kernel)

/-- Row (2,14), `t = 29885 + 59049z`: buyer `282032107282 + 557256278016z`. -/
def route14r29885 : Chain :=
  ⟨⟨282032107282, 557256278016⟩, 20,
    [⟨⟨55710045883, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨9285007627, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨2611408402, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨156507783220, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r29885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282032107282 557256278016 :=
  path (face J) hinv route14r29885 (by decide +kernel)

/-- Row (2,14), `t = 29921 + 59049z`: buyer `282371845906 + 557256278016z`. -/
def route14r29921 : Chain :=
  ⟨⟨282371845906, 557256278016⟩, 20,
    [⟨⟨83665732114, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨78348157003, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨58761117460, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨88141676635, 173946175488⟩, true, 31, 31⟩], 20⟩

theorem row14r29921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282371845906 557256278016 :=
  path (face J) hinv route14r29921 (by decide +kernel)

/-- Row (2,14), `t = 29982 + 59049z`: buyer `282947514130 + 557256278016z`. -/
def route14r29982 : Chain :=
  ⟨⟨282947514130, 557256278016⟩, 20,
    [⟨⟨19626971122, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44160685003, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨157015768987, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r29982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282947514130 557256278016 :=
  path (face J) hinv route14r29982 (by decide +kernel)

/-- Row (2,14), `t = 30073 + 59049z`: buyer `283806297874 + 557256278016z`. -/
def route14r30073 : Chain :=
  ⟨⟨283806297874, 557256278016⟩, 20,
    [⟨⟨157492332955, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283806297874 557256278016 :=
  path (face J) hinv route14r30073 (by decide +kernel)

/-- Row (2,14), `t = 30272 + 59049z`: buyer `285684297490 + 557256278016z`. -/
def route14r30272 : Chain :=
  ⟨⟨285684297490, 557256278016⟩, 20,
    [⟨⟨158534489323, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285684297490 557256278016 :=
  path (face J) hinv route14r30272 (by decide +kernel)

/-- Row (2,14), `t = 30353 + 59049z`: buyer `286448709394 + 557256278016z`. -/
def route14r30353 : Chain :=
  ⟨⟨286448709394, 557256278016⟩, 20,
    [⟨⟨100591041979, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨37721640754, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨79479341812, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r30353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286448709394 557256278016 :=
  path (face J) hinv route14r30353 (by decide +kernel)

/-- Row (2,14), `t = 30365 + 59049z`: buyer `286561955602 + 557256278016z`. -/
def route14r30365 : Chain :=
  ⟨⟨286561955602, 557256278016⟩, 20,
    [⟨⟨201261620395, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨79510763611, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r30365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286561955602 557256278016 :=
  path (face J) hinv route14r30365 (by decide +kernel)

/-- Row (2,14), `t = 30374 + 59049z`: buyer `286646890258 + 557256278016z`. -/
def route14r30374 : Chain :=
  ⟨⟨286646890258, 557256278016⟩, 20,
    [⟨⟨75495477268, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨79534329778, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨159068659924, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286646890258 557256278016 :=
  path (face J) hinv route14r30374 (by decide +kernel)

/-- Row (2,14), `t = 30465 + 59049z`: buyer `287505674002 + 557256278016z`. -/
def route14r30465 : Chain :=
  ⟨⟨287505674002, 557256278016⟩, 20,
    [⟨⟨179488376875, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1331044786, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨159545223892, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287505674002 557256278016 :=
  path (face J) hinv route14r30465 (by decide +kernel)

/-- Row (2,14), `t = 30488 + 59049z`: buyer `287722729234 + 557256278016z`. -/
def route14r30488 : Chain :=
  ⟨⟨287722729234, 557256278016⟩, 20,
    [⟨⟨67358956267, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨159665674123, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r30488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287722729234 557256278016 :=
  path (face J) hinv route14r30488 (by decide +kernel)

/-- Row (2,14), `t = 30581 + 59049z`: buyer `288600387346 + 557256278016z`. -/
def route14r30581 : Chain :=
  ⟨⟨288600387346, 557256278016⟩, 20,
    [⟨⟨80076356011, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r30581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288600387346 557256278016 :=
  path (face J) hinv route14r30581 (by decide +kernel)

/-- Row (2,14), `t = 30707 + 59049z`: buyer `289789472530 + 557256278016z`. -/
def route14r30707 : Chain :=
  ⟨⟨289789472530, 557256278016⟩, 20,
    [⟨⟨244509867442, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨241218854731, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨80406284923, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨80406284914, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r30707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289789472530 557256278016 :=
  path (face J) hinv route14r30707 (by decide +kernel)

/-- Row (2,14), `t = 30744 + 59049z`: buyer `290138648338 + 557256278016z`. -/
def route14r30744 : Chain :=
  ⟨⟨290138648338, 557256278016⟩, 20,
    [⟨⟨161006337586, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨14327834482, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨161006337595, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290138648338 557256278016 :=
  path (face J) hinv route14r30744 (by decide +kernel)

/-- Row (2,14), `t = 30835 + 59049z`: buyer `290997432082 + 557256278016z`. -/
def route14r30835 : Chain :=
  ⟨⟨290997432082, 557256278016⟩, 20,
    [⟨⟨51094199323, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨161482901563, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r30835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290997432082 557256278016 :=
  path (face J) hinv route14r30835 (by decide +kernel)

/-- Row (2,14), `t = 30932 + 59049z`: buyer `291912838930 + 557256278016z`. -/
def route14r30932 : Chain :=
  ⟨⟨291912838930, 557256278016⟩, 20,
    [⟨⟨23090761675, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨161990887339, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨1201287403, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨91119874123, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r30932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291912838930 557256278016 :=
  path (face J) hinv route14r30932 (by decide +kernel)

/-- Row (2,14), `t = 31400 + 59049z`: buyer `296329441042 + 557256278016z`. -/
def route14r31400 : Chain :=
  ⟨⟨296329441042, 557256278016⟩, 20,
    [⟨⟨23440121803, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨156091228219, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨37041180139, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨148164720562, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨39022807051, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨82220893867, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r31400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296329441042 557256278016 :=
  path (face J) hinv route14r31400 (by decide +kernel)

/-- Row (2,14), `t = 31409 + 59049z`: buyer `296414375698 + 557256278016z`. -/
def route14r31409 : Chain :=
  ⟨⟨296414375698, 557256278016⟩, 20,
    [⟨⟨52045322482, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨61683345163, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨123366690388, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨164488920436, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r31409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296414375698 557256278016 :=
  path (face J) hinv route14r31409 (by decide +kernel)

/-- Row (2,14), `t = 31472 + 59049z`: buyer `297008918290 + 557256278016z`. -/
def route14r31472 : Chain :=
  ⟨⟨297008918290, 557256278016⟩, 20,
    [⟨⟨250601274802, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨164818849330, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r31472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297008918290 557256278016 :=
  path (face J) hinv route14r31472 (by decide +kernel)

/-- Row (2,14), `t = 31562 + 59049z`: buyer `297858264850 + 557256278016z`. -/
def route14r31562 : Chain :=
  ⟨⟨297858264850, 557256278016⟩, 20,
    [⟨⟨185951448370, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨61983815986, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨41322544084, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r31562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297858264850 557256278016 :=
  path (face J) hinv route14r31562 (by decide +kernel)

/-- Row (2,14), `t = 31653 + 59049z`: buyer `298717048594 + 557256278016z`. -/
def route14r31653 : Chain :=
  ⟨⟨298717048594, 557256278016⟩, 20,
    [⟨⟨186487582834, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨647526331, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨41441685076, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r31653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298717048594 557256278016 :=
  path (face J) hinv route14r31653 (by decide +kernel)

/-- Row (2,14), `t = 31707 + 59049z`: buyer `299226656530 + 557256278016z`. -/
def route14r31707 : Chain :=
  ⟨⟨299226656530, 557256278016⟩, 20,
    [⟨⟨83024768251, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r31707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299226656530 557256278016 :=
  path (face J) hinv route14r31707 (by decide +kernel)

/-- Row (2,14), `t = 31728 + 59049z`: buyer `299424837394 + 557256278016z`. -/
def route14r31728 : Chain :=
  ⟨⟨299424837394, 557256278016⟩, 20,
    [⟨⟨23684972491, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨166159512820, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3696602932, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨86639131, 161243136⟩, false, 13, 13⟩,
     ⟨⟨78860862523, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r31728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299424837394 557256278016 :=
  path (face J) hinv route14r31728 (by decide +kernel)

/-- Row (2,14), `t = 31796 + 59049z`: buyer `300066565906 + 557256278016z`. -/
def route14r31796 : Chain :=
  ⟨⟨300066565906, 557256278016⟩, 20,
    [⟨⟨23735734219, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨70248779956, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨308710459, 573308928⟩, true, 18, 18⟩,
     ⟨⟨166515626539, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r31796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300066565906 557256278016 :=
  path (face J) hinv route14r31796 (by decide +kernel)

/-- Row (2,14), `t = 31877 + 59049z`: buyer `300830977810 + 557256278016z`. -/
def route14r31877 : Chain :=
  ⟨⟨300830977810, 557256278016⟩, 20,
    [⟨⟨23796200395, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨125204865643, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨89135104555, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨105641605396, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨83469910420, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r31877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300830977810 557256278016 :=
  path (face J) hinv route14r31877 (by decide +kernel)

/-- Row (2,14), `t = 32075 + 59049z`: buyer `302699540242 + 557256278016z`. -/
def route14r32075 : Chain :=
  ⟨⟨302699540242, 557256278016⟩, 20,
    [⟨⟨79723335700, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨167976740242, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r32075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302699540242 557256278016 :=
  path (face J) hinv route14r32075 (by decide +kernel)

/-- Row (2,14), `t = 32166 + 59049z`: buyer `303558323986 + 557256278016z`. -/
def route14r32166 : Chain :=
  ⟨⟨303558323986, 557256278016⟩, 20,
    [⟨⟨71066237707, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨168453304210, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r32166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303558323986 557256278016 :=
  path (face J) hinv route14r32166 (by decide +kernel)

/-- Row (2,14), `t = 32270 + 59049z`: buyer `304539791122 + 557256278016z`. -/
def route14r32270 : Chain :=
  ⟨⟨304539791122, 557256278016⟩, 20,
    [⟨⟨24089573323, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨160416021682, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨8459438644, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨253496923156, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨40104005419, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨42249487186, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r32270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304539791122 557256278016 :=
  path (face J) hinv route14r32270 (by decide +kernel)

/-- Row (2,14), `t = 32435 + 59049z`: buyer `306096926482 + 557256278016z`. -/
def route14r32435 : Chain :=
  ⟨⟨306096926482, 557256278016⟩, 20,
    [⟨⟨258269281714, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨40309060276, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨26872706827, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨84931024123, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r32435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306096926482 557256278016 :=
  path (face J) hinv route14r32435 (by decide +kernel)

/-- Row (2,14), `t = 32757 + 59049z`: buyer `309135699730 + 557256278016z`. -/
def route14r32757 : Chain :=
  ⟨⟨309135699730, 557256278016⟩, 20,
    [⟨⟨171548351515, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r32757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309135699730 557256278016 :=
  path (face J) hinv route14r32757 (by decide +kernel)

/-- Row (2,14), `t = 32842 + 59049z`: buyer `309937860370 + 557256278016z`. -/
def route14r32842 : Chain :=
  ⟨⟨309937860370, 557256278016⟩, 20,
    [⟨⟨27209908180, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨122444586955, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨145119510388, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨171993493684, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r32842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309937860370 557256278016 :=
  path (face J) hinv route14r32842 (by decide +kernel)

/-- Row (2,14), `t = 32891 + 59049z`: buyer `310400282386 + 557256278016z`. -/
def route14r32891 : Chain :=
  ⟨⟨310400282386, 557256278016⟩, 20,
    [⟨⟨24553147339, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨86125052530, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨72668013067, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨290672052274, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r32891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 310400282386 557256278016 :=
  path (face J) hinv route14r32891 (by decide +kernel)

/-- Row (2,14), `t = 33155 + 59049z`: buyer `312891698962 + 557256278016z`. -/
def route14r33155 : Chain :=
  ⟨⟨312891698962, 557256278016⟩, 20,
    [⟨⟨173632664251, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r33155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312891698962 557256278016 :=
  path (face J) hinv route14r33155 (by decide +kernel)

/-- Row (2,14), `t = 33246 + 59049z`: buyer `313750482706 + 557256278016z`. -/
def route14r33246 : Chain :=
  ⟨⟨313750482706, 557256278016⟩, 20,
    [⟨⟨174109228210, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨174109228219, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r33246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313750482706 557256278016 :=
  path (face J) hinv route14r33246 (by decide +kernel)

/-- Row (2,14), `t = 33320 + 59049z`: buyer `314448834322 + 557256278016z`. -/
def route14r33320 : Chain :=
  ⟨⟨314448834322, 557256278016⟩, 20,
    [⟨⟨24873394123, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨139755037483, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨196308859186, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨174496763755, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r33320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314448834322 557256278016 :=
  path (face J) hinv route14r33320 (by decide +kernel)

/-- Row (2,14), `t = 33422 + 59049z`: buyer `315411427090 + 557256278016z`. -/
def route14r33422 : Chain :=
  ⟨⟨315411427090, 557256278016⟩, 20,
    [⟨⟨124606983538, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨32818300219, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨175030934356, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r33422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315411427090 557256278016 :=
  path (face J) hinv route14r33422 (by decide +kernel)

/-- Row (2,14), `t = 33513 + 59049z`: buyer `316270210834 + 557256278016z`. -/
def route14r33513 : Chain :=
  ⟨⟨316270210834, 557256278016⟩, 20,
    [⟨⟨175507498315, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨16453827883, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨49361483476, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨175507498324, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r33513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316270210834 557256278016 :=
  path (face J) hinv route14r33513 (by decide +kernel)

/-- Row (2,14), `t = 33701 + 59049z`: buyer `318044401426 + 557256278016z`. -/
def route14r33701 : Chain :=
  ⟨⟨318044401426, 557256278016⟩, 20,
    [⟨⟨111686374162, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨176492048059, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r33701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318044401426 557256278016 :=
  path (face J) hinv route14r33701 (by decide +kernel)

/-- Row (2,14), `t = 33732 + 59049z`: buyer `318336954130 + 557256278016z`. -/
def route14r33732 : Chain :=
  ⟨⟨318336954130, 557256278016⟩, 20,
    [⟨⟨88327197010, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r33732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318336954130 557256278016 :=
  path (face J) hinv route14r33732 (by decide +kernel)

/-- Row (2,14), `t = 33809 + 59049z`: buyer `319063617298 + 557256278016z`. -/
def route14r33809 : Chain :=
  ⟨⟨319063617298, 557256278016⟩, 20,
    [⟨⟨94537368082, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨132793230331, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨28011072043, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨177057640459, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r33809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319063617298 557256278016 :=
  path (face J) hinv route14r33809 (by decide +kernel)

/-- Row (2,14), `t = 33902 + 59049z`: buyer `319941275410 + 557256278016z`. -/
def route14r33902 : Chain :=
  ⟨⟨319941275410, 557256278016⟩, 20,
    [⟨⟨88772339179, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r33902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319941275410 557256278016 :=
  path (face J) hinv route14r33902 (by decide +kernel)

/-- Row (2,14), `t = 34043 + 59049z`: buyer `321271918354 + 557256278016z`. -/
def route14r34043 : Chain :=
  ⟨⟨321271918354, 557256278016⟩, 20,
    [⟨⟨267424635988, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨5571346708, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨66856158676, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨66856158667, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨56409884155, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r34043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321271918354 557256278016 :=
  path (face J) hinv route14r34043 (by decide +kernel)

/-- Row (2,14), `t = 34064 + 59049z`: buyer `321470099218 + 557256278016z`. -/
def route14r34064 : Chain :=
  ⟨⟨321470099218, 557256278016⟩, 20,
    [⟨⟨44598266740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨75259575154, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨2976574987, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨200692200331, 347892350976⟩, true, 32, 32⟩], 20⟩

theorem row14r34064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321470099218 557256278016 :=
  path (face J) hinv route14r34064 (by decide +kernel)

/-- Row (2,14), `t = 34190 + 59049z`: buyer `322659184402 + 557256278016z`. -/
def route14r34190 : Chain :=
  ⟨⟨322659184402, 557256278016⟩, 20,
    [⟨⟨179052924763, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r34190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322659184402 557256278016 :=
  path (face J) hinv route14r34190 (by decide +kernel)

/-- Row (2,14), `t = 34361 + 59049z`: buyer `324272942866 + 557256278016z`. -/
def route14r34361 : Chain :=
  ⟨⟨324272942866, 557256278016⟩, 20,
    [⟨⟨113873626027, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨44987111515, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r34361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324272942866 557256278016 :=
  path (face J) hinv route14r34361 (by decide +kernel)

/-- Row (2,14), `t = 34401 + 59049z`: buyer `324650430226 + 557256278016z`. -/
def route14r34401 : Chain :=
  ⟨⟨324650430226, 557256278016⟩, 20,
    [⟨⟨25680356299, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨180157924756, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨93938203, 161243136⟩, false, 13, 13⟩,
     ⟨⟨85504640059, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r34401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324650430226 557256278016 :=
  path (face J) hinv route14r34401 (by decide +kernel)

/-- Row (2,14), `t = 34463 + 59049z`: buyer `325235535634 + 557256278016z`. -/
def route14r34463 : Chain :=
  ⟨⟨325235535634, 557256278016⟩, 20,
    [⟨⟨25726639051, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨144549126955, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨137208741652, 235092492288⟩, true, 14, 14⟩,
     ⟨⟨101521471627, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨180482616667, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r34463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325235535634 557256278016 :=
  path (face J) hinv route14r34463 (by decide +kernel)

/-- Row (2,14), `t = 34610 + 59049z`: buyer `326622801682 + 557256278016z`. -/
def route14r34610 : Chain :=
  ⟨⟨326622801682, 557256278016⟩, 20,
    [⟨⟨172048224754, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨114698816434, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨3024285202, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨45313112692, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r34610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326622801682 557256278016 :=
  path (face J) hinv route14r34610 (by decide +kernel)

/-- Row (2,14), `t = 34946 + 59049z`: buyer `329793695506 + 557256278016z`. -/
def route14r34946 : Chain :=
  ⟨⟨329793695506, 557256278016⟩, 20,
    [⟨⟨102944290258, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨91506035476, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨183012071572, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r34946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329793695506 557256278016 :=
  path (face J) hinv route14r34946 (by decide +kernel)

/-- Row (2,14), `t = 34947 + 59049z`: buyer `329803132690 + 557256278016z`. -/
def route14r34947 : Chain :=
  ⟨⟨329803132690, 557256278016⟩, 20,
    [⟨⟨26087943115, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨183017308555, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨41225391595, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨164901566386, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨137262981403, 231928233984⟩, true, 33, 33⟩], 20⟩

theorem row14r34947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329803132690 557256278016 :=
  path (face J) hinv route14r34947 (by decide +kernel)

/-- Row (2,14), `t = 35045 + 59049z`: buyer `330727976722 + 557256278016z`. -/
def route14r35045 : Chain :=
  ⟨⟨330727976722, 557256278016⟩, 20,
    [⟨⟨137647898452, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨45882632827, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨154853885908, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨45882632818, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r35045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330727976722 557256278016 :=
  path (face J) hinv route14r35045 (by decide +kernel)

/-- Row (2,14), `t = 35078 + 59049z`: buyer `331039403794 + 557256278016z`. -/
def route14r35078 : Chain :=
  ⟨⟨331039403794, 557256278016⟩, 20,
    [⟨⟨183703351186, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨77499851275, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨309999405106, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r35078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331039403794 557256278016 :=
  path (face J) hinv route14r35078 (by decide +kernel)

/-- Row (2,14), `t = 35214 + 59049z`: buyer `332322860818 + 557256278016z`. -/
def route14r35214 : Chain :=
  ⟨⟨332322860818, 557256278016⟩, 20,
    [⟨⟨58350241675, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨184415578642, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332322860818 557256278016 :=
  path (face J) hinv route14r35214 (by decide +kernel)

/-- Row (2,14), `t = 35301 + 59049z`: buyer `333143895826 + 557256278016z`. -/
def route14r35301 : Chain :=
  ⟨⟨333143895826, 557256278016⟩, 20,
    [⟨⟨26352202699, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨116988802930, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨92435597371, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r35301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333143895826 557256278016 :=
  path (face J) hinv route14r35301 (by decide +kernel)

/-- Row (2,14), `t = 35333 + 59049z`: buyer `333445885714 + 557256278016z`. -/
def route14r35333 : Chain :=
  ⟨⟨333445885714, 557256278016⟩, 20,
    [⟨⟨52042156219, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨166722942898, 278628139008⟩, false, 19, 19⟩,
     ⟨⟨41680735723, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨185038777675, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333445885714 557256278016 :=
  path (face J) hinv route14r35333 (by decide +kernel)

/-- Row (2,14), `t = 35424 + 59049z`: buyer `334304669458 + 557256278016z`. -/
def route14r35424 : Chain :=
  ⟨⟨334304669458, 557256278016⟩, 20,
    [⟨⟨208704759346, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5797354411, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨185515341643, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334304669458 557256278016 :=
  path (face J) hinv route14r35424 (by decide +kernel)

/-- Row (2,14), `t = 35612 + 59049z`: buyer `336078860050 + 557256278016z`. -/
def route14r35612 : Chain :=
  ⟨⟨336078860050, 557256278016⟩, 20,
    [⟨⟨283566538162, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨88514596882, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨52453094347, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨186499891378, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336078860050 557256278016 :=
  path (face J) hinv route14r35612 (by decide +kernel)

/-- Row (2,14), `t = 35703 + 59049z`: buyer `336937643794 + 557256278016z`. -/
def route14r35703 : Chain :=
  ⟨⟨336937643794, 557256278016⟩, 20,
    [⟨⟨33277791979, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨315522768628, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨186976455346, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336937643794 557256278016 :=
  path (face J) hinv route14r35703 (by decide +kernel)

/-- Row (2,14), `t = 35708 + 59049z`: buyer `336984829714 + 557256278016z`. -/
def route14r35708 : Chain :=
  ⟨⟨336984829714, 557256278016⟩, 20,
    [⟨⟨11094150772, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨187002640180, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r35708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336984829714 557256278016 :=
  path (face J) hinv route14r35708 (by decide +kernel)

/-- Row (2,14), `t = 35714 + 59049z`: buyer `337041452818 + 557256278016z`. -/
def route14r35714 : Chain :=
  ⟨⟨337041452818, 557256278016⟩, 20,
    [⟨⟨88768119259, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨187034061979, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r35714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 337041452818 557256278016 :=
  path (face J) hinv route14r35714 (by decide +kernel)

/-- Row (2,14), `t = 35873 + 59049z`: buyer `338541965074 + 557256278016z`. -/
def route14r35873 : Chain :=
  ⟨⟨338541965074, 557256278016⟩, 20,
    [⟨⟨285644783026, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨187866739675, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨317025123211, 521838526464⟩, true, 31, 31⟩], 20⟩

theorem row14r35873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338541965074 557256278016 :=
  path (face J) hinv route14r35873 (by decide +kernel)

/-- Row (2,14), `t = 35909 + 59049z`: buyer `338881703698 + 557256278016z`. -/
def route14r35909 : Chain :=
  ⟨⟨338881703698, 557256278016⟩, 20,
    [⟨⟨47013817618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨141041452843, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨142965718804, 235092492288⟩, true, 14, 14⟩,
     ⟨⟨17630181595, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨211562179291, 347892350976⟩, true, 32, 32⟩], 20⟩

theorem row14r35909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338881703698 557256278016 :=
  path (face J) hinv route14r35909 (by decide +kernel)

/-- Row (2,14), `t = 35913 + 59049z`: buyer `338919452434 + 557256278016z`. -/
def route14r35913 : Chain :=
  ⟨⟨338919452434, 557256278016⟩, 20,
    [⟨⟨66947052331, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨188076218347, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r35913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338919452434 557256278016 :=
  path (face J) hinv route14r35913 (by decide +kernel)

/-- Row (2,14), `t = 36004 + 59049z`: buyer `339778236178 + 557256278016z`. -/
def route14r36004 : Chain :=
  ⟨⟨339778236178, 557256278016⟩, 20,
    [⟨⟨302025098827, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨188552782315, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r36004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339778236178 557256278016 :=
  path (face J) hinv route14r36004 (by decide +kernel)

/-- Row (2,14), `t = 36449 + 59049z`: buyer `343977783058 + 557256278016z`. -/
def route14r36449 : Chain :=
  ⟨⟨343977783058, 557256278016⟩, 20,
    [⟨⟨90594971668, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨95441615794, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨286324849108, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨95441616244, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r36449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 343977783058 557256278016 :=
  path (face J) hinv route14r36449 (by decide +kernel)

/-- Row (2,14), `t = 36470 + 59049z`: buyer `344175963922 + 557256278016z`. -/
def route14r36470 : Chain :=
  ⟨⟨344175963922, 557256278016⟩, 20,
    [⟨⟨135970751179, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨47748302164, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨95496609556, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨190993208788, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r36470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344175963922 557256278016 :=
  path (face J) hinv route14r36470 (by decide +kernel)

/-- Row (2,14), `t = 36530 + 59049z`: buyer `344742194962 + 557256278016z`. -/
def route14r36530 : Chain :=
  ⟨⟨344742194962, 557256278016⟩, 20,
    [⟨⟨322831282699, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨322831281556, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨47826856468, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨95653713394, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r36530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344742194962 557256278016 :=
  path (face J) hinv route14r36530 (by decide +kernel)

/-- Row (2,14), `t = 36621 + 59049z`: buyer `345600978706 + 557256278016z`. -/
def route14r36621 : Chain :=
  ⟨⟨345600978706, 557256278016⟩, 20,
    [⟨⟨23972998843, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨95891995378, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r36621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345600978706 557256278016 :=
  path (face J) hinv route14r36621 (by decide +kernel)

/-- Row (2,14), `t = 37223 + 59049z`: buyer `351282163474 + 557256278016z`. -/
def route14r37223 : Chain :=
  ⟨⟨351282163474, 557256278016⟩, 20,
    [⟨⟨27786968011, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨164477793970, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨97468322347, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r37223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351282163474 557256278016 :=
  path (face J) hinv route14r37223 (by decide +kernel)

/-- Row (2,14), `t = 37409 + 59049z`: buyer `353037479698 + 557256278016z`. -/
def route14r37409 : Chain :=
  ⟨⟨353037479698, 557256278016⟩, 20,
    [⟨⟨11622633076, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨41324917618, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨52301848852, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨195910720498, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r37409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353037479698 557256278016 :=
  path (face J) hinv route14r37409 (by decide +kernel)

/-- Row (2,14), `t = 37898 + 59049z`: buyer `357652262674 + 557256278016z`. -/
def route14r37898 : Chain :=
  ⟨⟨357652262674, 557256278016⟩, 20,
    [⟨⟨111640273426, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨198471597202, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r37898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357652262674 557256278016 :=
  path (face J) hinv route14r37898 (by decide +kernel)

/-- Row (2,14), `t = 38046 + 59049z`: buyer `359048965906 + 557256278016z`. -/
def route14r38046 : Chain :=
  ⟨⟨359048965906, 557256278016⟩, 20,
    [⟨⟨49811667067, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨94564336690, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨199246667707, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨94564336699, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r38046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359048965906 557256278016 :=
  path (face J) hinv route14r38046 (by decide +kernel)

/-- Row (2,14), `t = 38171 + 59049z`: buyer `360228613906 + 557256278016z`. -/
def route14r38171 : Chain :=
  ⟨⟨360228613906, 557256278016⟩, 20,
    [⟨⟨28111118779, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨199901289106, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨112444475122, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r38171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360228613906 557256278016 :=
  path (face J) hinv route14r38171 (by decide +kernel)

/-- Row (2,14), `t = 38426 + 59049z`: buyer `362635095826 + 557256278016z`. -/
def route14r38426 : Chain :=
  ⟨⟨362635095826, 557256278016⟩, 20,
    [⟨⟨107447435794, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨201236715595, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨201236715883, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨63672554548, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r38426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362635095826 557256278016 :=
  path (face J) hinv route14r38426 (by decide +kernel)

/-- Row (2,14), `t = 38501 + 59049z`: buyer `363342884626 + 557256278016z`. -/
def route14r38501 : Chain :=
  ⟨⟨363342884626, 557256278016⟩, 20,
    [⟨⟨191390490667, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨3544268338, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨302444232283, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨50407372027, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r38501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363342884626 557256278016 :=
  path (face J) hinv route14r38501 (by decide +kernel)

/-- Row (2,14), `t = 38592 + 59049z`: buyer `364201668370 + 557256278016z`. -/
def route14r38592 : Chain :=
  ⟨⟨364201668370, 557256278016⟩, 20,
    [⟨⟨303159078091, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨50526513019, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r38592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364201668370 557256278016 :=
  path (face J) hinv route14r38592 (by decide +kernel)

/-- Row (2,14), `t = 38600 + 59049z`: buyer `364277165842 + 557256278016z`. -/
def route14r38600 : Chain :=
  ⟨⟨364277165842, 557256278016⟩, 20,
    [⟨⟨28814893003, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨341124661972, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨12634246738, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r38600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364277165842 557256278016 :=
  path (face J) hinv route14r38600 (by decide +kernel)

/-- Row (2,14), `t = 38660 + 59049z`: buyer `364843396882 + 557256278016z`. -/
def route14r38660 : Chain :=
  ⟨⟨364843396882, 557256278016⟩, 20,
    [⟨⟨307836616114, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨128120589298, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨50615541451, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨202462165810, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r38660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364843396882 557256278016 :=
  path (face J) hinv route14r38660 (by decide +kernel)

/-- Row (2,14), `t = 38762 + 59049z`: buyer `365805989650 + 557256278016z`. -/
def route14r38762 : Chain :=
  ⟨⟨365805989650, 557256278016⟩, 20,
    [⟨⟨202996336411, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r38762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365805989650 557256278016 :=
  path (face J) hinv route14r38762 (by decide +kernel)

/-- Row (2,14), `t = 38853 + 59049z`: buyer `366664773394 + 557256278016z`. -/
def route14r38853 : Chain :=
  ⟨⟨366664773394, 557256278016⟩, 20,
    [⟨⟨203472900379, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r38853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366664773394 557256278016 :=
  path (face J) hinv route14r38853 (by decide +kernel)

/-- Row (2,14), `t = 38966 + 59049z`: buyer `367731175186 + 557256278016z`. -/
def route14r38966 : Chain :=
  ⟨⟨367731175186, 557256278016⟩, 20,
    [⟨⟨108957385234, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨204064677595, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38262127051, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨153048508210, 231928233984⟩, false, 33, 33⟩], 20⟩

theorem row14r38966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367731175186 557256278016 :=
  path (face J) hinv route14r38966 (by decide +kernel)

/-- Row (2,14), `t = 38978 + 59049z`: buyer `367844421394 + 557256278016z`. -/
def route14r38978 : Chain :=
  ⟨⟨367844421394, 557256278016⟩, 20,
    [⟨⟨204127521211, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r38978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367844421394 557256278016 :=
  path (face J) hinv route14r38978 (by decide +kernel)

/-- Row (2,14), `t = 39078 + 59049z`: buyer `368788139794 + 557256278016z`. -/
def route14r39078 : Chain :=
  ⟨⟨368788139794, 557256278016⟩, 20,
    [⟨⟨29171718091, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨102325608946, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨25581402235, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r39078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368788139794 557256278016 :=
  path (face J) hinv route14r39078 (by decide +kernel)

/-- Row (2,14), `t = 39086 + 59049z`: buyer `368863637266 + 557256278016z`. -/
def route14r39086 : Chain :=
  ⟨⟨368863637266, 557256278016⟩, 20,
    [⟨⟨29177690059, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨307039670443, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨204693113458, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨28784969074, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨204693113611, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r39086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368863637266 557256278016 :=
  path (face J) hinv route14r39086 (by decide +kernel)

/-- Row (2,14), `t = 39234 + 59049z`: buyer `370260340498 + 557256278016z`. -/
def route14r39234 : Chain :=
  ⟨⟨370260340498, 557256278016⟩, 20,
    [⟨⟨73137845035, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨205468184683, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r39234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370260340498 557256278016 :=
  path (face J) hinv route14r39234 (by decide +kernel)

/-- Row (2,14), `t = 39236 + 59049z`: buyer `370279214866 + 557256278016z`. -/
def route14r39236 : Chain :=
  ⟨⟨370279214866, 557256278016⟩, 20,
    [⟨⟨109712359954, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨102739329298, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨4815905995, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨38527248331, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨102739329307, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r39236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370279214866 557256278016 :=
  path (face J) hinv route14r39236 (by decide +kernel)

/-- Row (2,14), `t = 39315 + 59049z`: buyer `371024752402 + 557256278016z`. -/
def route14r39315 : Chain :=
  ⟨⟨371024752402, 557256278016⟩, 20,
    [⟨⟨16286408884, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨102946189492, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r39315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371024752402 557256278016 :=
  path (face J) hinv route14r39315 (by decide +kernel)

/-- Row (2,14), `t = 39406 + 59049z`: buyer `371883536146 + 557256278016z`. -/
def route14r39406 : Chain :=
  ⟨⟨371883536146, 557256278016⟩, 20,
    [⟨⟨330563143243, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨103184471179, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨103184471476, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r39406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371883536146 557256278016 :=
  path (face J) hinv route14r39406 (by decide +kernel)

/-- Row (2,14), `t = 39452 + 59049z`: buyer `372317646610 + 557256278016z`. -/
def route14r39452 : Chain :=
  ⟨⟨372317646610, 557256278016⟩, 20,
    [⟨⟨103304921707, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨87163527691, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨348654110770, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r39452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372317646610 557256278016 :=
  path (face J) hinv route14r39452 (by decide +kernel)

/-- Row (2,14), `t = 39464 + 59049z`: buyer `372430892818 + 557256278016z`. -/
def route14r39464 : Chain :=
  ⟨⟨372430892818, 557256278016⟩, 20,
    [⟨⟨130785059755, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3448434187, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨157119282964, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨6130549675, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨103336343506, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r39464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372430892818 557256278016 :=
  path (face J) hinv route14r39464 (by decide +kernel)

/-- Row (2,14), `t = 39524 + 59049z`: buyer `372997123858 + 557256278016z`. -/
def route14r39524 : Chain :=
  ⟨⟨372997123858, 557256278016⟩, 20,
    [⟨⟨73678444219, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨206986905019, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r39524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372997123858 557256278016 :=
  path (face J) hinv route14r39524 (by decide +kernel)

/-- Row (2,14), `t = 39588 + 59049z`: buyer `373601103634 + 557256278016z`. -/
def route14r39588 : Chain :=
  ⟨⟨373601103634, 557256278016⟩, 20,
    [⟨⟨65597998987, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨19436444146, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨103661035444, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r39588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373601103634 557256278016 :=
  path (face J) hinv route14r39588 (by decide +kernel)

/-- Row (2,14), `t = 39782 + 59049z`: buyer `375431917330 + 557256278016z`. -/
def route14r39782 : Chain :=
  ⟨⟨375431917330, 557256278016⟩, 20,
    [⟨⟨104169021211, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r39782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375431917330 557256278016 :=
  path (face J) hinv route14r39782 (by decide +kernel)

/-- Row (2,14), `t = 39952 + 59049z`: buyer `377036238610 + 557256278016z`. -/
def route14r39952 : Chain :=
  ⟨⟨377036238610, 557256278016⟩, 20,
    [⟨⟨111714441076, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨83785830868, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨19615155634, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨104614163380, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r39952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377036238610 557256278016 :=
  path (face J) hinv route14r39952 (by decide +kernel)

/-- Row (2,14), `t = 40098 + 59049z`: buyer `378414067474 + 557256278016z`. -/
def route14r40098 : Chain :=
  ⟨⟨378414067474, 557256278016⟩, 20,
    [⟨⟨78747346459, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7382563723, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨209992923892, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378414067474 557256278016 :=
  path (face J) hinv route14r40098 (by decide +kernel)

/-- Row (2,14), `t = 40104 + 59049z`: buyer `378470690578 + 557256278016z`. -/
def route14r40104 : Chain :=
  ⟨⟨378470690578, 557256278016⟩, 20,
    [⟨⟨29937622987, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨74759642587, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨47308836331, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨189235345330, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨210024345691, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r40104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378470690578 557256278016 :=
  path (face J) hinv route14r40104 (by decide +kernel)

/-- Row (2,14), `t = 40121 + 59049z`: buyer `378631122706 + 557256278016z`. -/
def route14r40121 : Chain :=
  ⟨⟨378631122706, 557256278016⟩, 20,
    [⟨⟨210113374123, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r40121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378631122706 557256278016 :=
  path (face J) hinv route14r40121 (by decide +kernel)

/-- Row (2,14), `t = 40127 + 59049z`: buyer `378687745810 + 557256278016z`. -/
def route14r40127 : Chain :=
  ⟨⟨378687745810, 557256278016⟩, 20,
    [⟨⟨210144795922, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r40127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378687745810 557256278016 :=
  path (face J) hinv route14r40127 (by decide +kernel)

/-- Row (2,14), `t = 40184 + 59049z`: buyer `379225665298 + 557256278016z`. -/
def route14r40184 : Chain :=
  ⟨⟨379225665298, 557256278016⟩, 20,
    [⟨⟨99878364523, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨370337563, 544195584⟩, false, 10, 10⟩,
     ⟨⟨157832476948, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨133171152715, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨210443303026, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 379225665298 557256278016 :=
  path (face J) hinv route14r40184 (by decide +kernel)

/-- Row (2,14), `t = 40189 + 59049z`: buyer `379272851218 + 557256278016z`. -/
def route14r40189 : Chain :=
  ⟨⟨379272851218, 557256278016⟩, 20,
    [⟨⟨88791815188, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨210469487860, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 379272851218 557256278016 :=
  path (face J) hinv route14r40189 (by decide +kernel)

/-- Row (2,14), `t = 40275 + 59049z`: buyer `380084449042 + 557256278016z`. -/
def route14r40275 : Chain :=
  ⟨⟨380084449042, 557256278016⟩, 20,
    [⟨⟨30065273803, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨266945456683, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨210919866994, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380084449042 557256278016 :=
  path (face J) hinv route14r40275 (by decide +kernel)

/-- Row (2,14), `t = 40544 + 59049z`: buyer `382623051538 + 557256278016z`. -/
def route14r40544 : Chain :=
  ⟨⟨382623051538, 557256278016⟩, 20,
    [⟨⟨30266081227, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨89576132788, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨59717421874, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨106164305515, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r40544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382623051538 557256278016 :=
  path (face J) hinv route14r40544 (by decide +kernel)

/-- Row (2,14), `t = 40667 + 59049z`: buyer `383783825170 + 557256278016z`. -/
def route14r40667 : Chain :=
  ⟨⟨383783825170, 557256278016⟩, 20,
    [⟨⟨26621594740, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨239594352562, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨212972757931, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383783825170 557256278016 :=
  path (face J) hinv route14r40667 (by decide +kernel)

/-- Row (2,14), `t = 40706 + 59049z`: buyer `384151875346 + 557256278016z`. -/
def route14r40706 : Chain :=
  ⟨⟨384151875346, 557256278016⟩, 20,
    [⟨⟨239824124587, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨159882749236, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨12646975339, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨53294249908, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r40706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384151875346 557256278016 :=
  path (face J) hinv route14r40706 (by decide +kernel)

/-- Row (2,14), `t = 40748 + 59049z`: buyer `384548237074 + 557256278016z`. -/
def route14r40748 : Chain :=
  ⟨⟨384548237074, 557256278016⟩, 20,
    [⟨⟨113940218386, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨106698476107, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨202560388498, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨106698476116, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r40748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384548237074 557256278016 :=
  path (face J) hinv route14r40748 (by decide +kernel)

/-- Row (2,14), `t = 40769 + 59049z`: buyer `384746417938 + 557256278016z`. -/
def route14r40769 : Chain :=
  ⟨⟨384746417938, 557256278016⟩, 20,
    [⟨⟨30434042827, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨120097647307, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨160130196370, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨20016274555, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨213506928532, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384746417938 557256278016 :=
  path (face J) hinv route14r40769 (by decide +kernel)

/-- Row (2,14), `t = 40860 + 59049z`: buyer `385605201682 + 557256278016z`. -/
def route14r40860 : Chain :=
  ⟨⟨385605201682, 557256278016⟩, 20,
    [⟨⟨25389642907, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨85690044811, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨18075243826, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨106991746219, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨213983492500, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385605201682 557256278016 :=
  path (face J) hinv route14r40860 (by decide +kernel)

/-- Row (2,14), `t = 40868 + 59049z`: buyer `385680699154 + 557256278016z`. -/
def route14r40868 : Chain :=
  ⟨⟨385680699154, 557256278016⟩, 20,
    [⟨⟨160519041172, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨53506347058, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r40868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385680699154 557256278016 :=
  path (face J) hinv route14r40868 (by decide +kernel)

/-- Row (2,14), `t = 40946 + 59049z`: buyer `386416799506 + 557256278016z`. -/
def route14r40946 : Chain :=
  ⟨⟨386416799506, 557256278016⟩, 20,
    [⟨⟨57246933259, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨214433871634, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r40946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386416799506 557256278016 :=
  path (face J) hinv route14r40946 (by decide +kernel)

/-- Row (2,14), `t = 41037 + 59049z`: buyer `387275583250 + 557256278016z`. -/
def route14r41037 : Chain :=
  ⟨⟨387275583250, 557256278016⟩, 20,
    [⟨⟨203997015028, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨163381886740, 235092492288⟩, true, 14, 14⟩,
     ⟨⟨3357975547, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨214910435602, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r41037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387275583250 557256278016 :=
  path (face J) hinv route14r41037 (by decide +kernel)

/-- Row (2,14), `t = 41102 + 59049z`: buyer `387889000210 + 557256278016z`. -/
def route14r41102 : Chain :=
  ⟨⟨387889000210, 557256278016⟩, 20,
    [⟨⟨30682625995, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨121078596628, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨181617894955, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨107625419218, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r41102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387889000210 557256278016 :=
  path (face J) hinv route14r41102 (by decide +kernel)

/-- Row (2,14), `t = 41429 + 59049z`: buyer `390974959378 + 557256278016z`. -/
def route14r41429 : Chain :=
  ⟨⟨390974959378, 557256278016⟩, 20,
    [⟨⟨30510467794, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨216963326539, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r41429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390974959378 557256278016 :=
  path (face J) hinv route14r41429 (by decide +kernel)

/-- Row (2,14), `t = 41435 + 59049z`: buyer `391031582482 + 557256278016z`. -/
def route14r41435 : Chain :=
  ⟨⟨391031582482, 557256278016⟩, 20,
    [⟨⟨329932897714, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨54248687083, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r41435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391031582482 557256278016 :=
  path (face J) hinv route14r41435 (by decide +kernel)

/-- Row (2,14), `t = 41622 + 59049z`: buyer `392796335890 + 557256278016z`. -/
def route14r41622 : Chain :=
  ⟨⟨392796335890, 557256278016⟩, 20,
    [⟨⟨5747362939, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨340969042, 483729408⟩, false, 13, 13⟩,
     ⟨⟨217974061108, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r41622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392796335890 557256278016 :=
  path (face J) hinv route14r41622 (by decide +kernel)

/-- Row (2,14), `t = 41633 + 59049z`: buyer `392900144914 + 557256278016z`. -/
def route14r41633 : Chain :=
  ⟨⟨392900144914, 557256278016⟩, 20,
    [⟨⟨218031667732, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨538957675, 764411904⟩, true, 20, 20⟩,
     ⟨⟨327047501611, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r41633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392900144914 557256278016 :=
  path (face J) hinv route14r41633 (by decide +kernel)

/-- Row (2,14), `t = 41810 + 59049z`: buyer `394570526482 + 557256278016z`. -/
def route14r41810 : Chain :=
  ⟨⟨394570526482, 557256278016⟩, 20,
    [⟨⟨218958610843, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r41810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394570526482 557256278016 :=
  path (face J) hinv route14r41810 (by decide +kernel)

/-- Row (2,14), `t = 41895 + 59049z`: buyer `395372687122 + 557256278016z`. -/
def route14r41895 : Chain :=
  ⟨⟨395372687122, 557256278016⟩, 20,
    [⟨⟨219403753003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9762288571, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨219403753291, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨219403753012, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r41895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395372687122 557256278016 :=
  path (face J) hinv route14r41895 (by decide +kernel)

/-- Row (2,14), `t = 41934 + 59049z`: buyer `395740737298 + 557256278016z`. -/
def route14r41934 : Chain :=
  ⟨⟨395740737298, 557256278016⟩, 20,
    [⟨⟨333906247090, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨54901998676, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨109803997396, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨87942386098, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨4885688107, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨104228013115, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r41934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395740737298 557256278016 :=
  path (face J) hinv route14r41934 (by decide +kernel)

/-- Row (2,14), `t = 42011 + 59049z`: buyer `396467400466 + 557256278016z`. -/
def route14r42011 : Chain :=
  ⟨⟨396467400466, 557256278016⟩, 20,
    [⟨⟨110005620571, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r42011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396467400466 557256278016 :=
  path (face J) hinv route14r42011 (by decide +kernel)

/-- Row (2,14), `t = 42102 + 59049z`: buyer `397326184210 + 557256278016z`. -/
def route14r42102 : Chain :=
  ⟨⟨397326184210, 557256278016⟩, 20,
    [⟨⟨39242092267, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨110243902555, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r42102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397326184210 557256278016 :=
  path (face J) hinv route14r42102 (by decide +kernel)

/-- Row (2,14), `t = 42191 + 59049z`: buyer `398166093586 + 557256278016z`. -/
def route14r42191 : Chain :=
  ⟨⟨398166093586, 557256278016⟩, 20,
    [⟨⟨31495560139, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨331430842738, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨82857710539, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨220953895147, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r42191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398166093586 557256278016 :=
  path (face J) hinv route14r42191 (by decide +kernel)

/-- Row (2,14), `t = 42259 + 59049z`: buyer `398807822098 + 557256278016z`. -/
def route14r42259 : Chain :=
  ⟨⟨398807822098, 557256278016⟩, 20,
    [⟨⟨354495841867, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨55327502098, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨140047739092, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨221310008884, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r42259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398807822098 557256278016 :=
  path (face J) hinv route14r42259 (by decide +kernel)

/-- Row (2,14), `t = 42272 + 59049z`: buyer `398930505490 + 557256278016z`. -/
def route14r42272 : Chain :=
  ⟨⟨398930505490, 557256278016⟩, 20,
    [⟨⟨336597614002, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨373575525931, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨110689044715, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨373575525940, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨110689044724, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r42272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398930505490 557256278016 :=
  path (face J) hinv route14r42272 (by decide +kernel)

/-- Row (2,14), `t = 42353 + 59049z`: buyer `399694917394 + 557256278016z`. -/
def route14r42353 : Chain :=
  ⟨⟨399694917394, 557256278016⟩, 20,
    [⟨⟨374291353819, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨140359257748, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨110901141874, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r42353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 399694917394 557256278016 :=
  path (face J) hinv route14r42353 (by decide +kernel)

/-- Row (2,14), `t = 42557 + 59049z`: buyer `401620102930 + 557256278016z`. -/
def route14r42557 : Chain :=
  ⟨⟨401620102930, 557256278016⟩, 20,
    [⟨⟨118998549010, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨111435312466, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨27858828043, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨392207131, 544195584⟩, true, 10, 10⟩,
     ⟨⟨111435312475, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r42557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401620102930 557256278016 :=
  path (face J) hinv route14r42557 (by decide +kernel)

/-- Row (2,14), `t = 42572 + 59049z`: buyer `401761660690 + 557256278016z`. -/
def route14r42572 : Chain :=
  ⟨⟨401761660690, 557256278016⟩, 20,
    [⟨⟨39680164018, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨222949179451, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r42572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401761660690 557256278016 :=
  path (face J) hinv route14r42572 (by decide +kernel)

/-- Row (2,14), `t = 43124 + 59049z`: buyer `406970986258 + 557256278016z`. -/
def route14r43124 : Chain :=
  ⟨⟨406970986258, 557256278016⟩, 20,
    [⟨⟨127034991595, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨112919992084, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨169379991892, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨47638122715, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨28229998132, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r43124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406970986258 557256278016 :=
  path (face J) hinv route14r43124 (by decide +kernel)

/-- Row (2,14), `t = 43146 + 59049z`: buyer `407178604306 + 557256278016z`. -/
def route14r43146 : Chain :=
  ⟨⟨407178604306, 557256278016⟩, 20,
    [⟨⟨32208463819, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨30161378098, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨42366599668, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6702528466, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨225955198324, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r43146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407178604306 557256278016 :=
  path (face J) hinv route14r43146 (by decide +kernel)

/-- Row (2,14), `t = 43323 + 59049z`: buyer `408848985874 + 557256278016z`. -/
def route14r43323 : Chain :=
  ⟨⟨408848985874, 557256278016⟩, 20,
    [⟨⟨143573855122, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨226882141426, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r43323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408848985874 557256278016 :=
  path (face J) hinv route14r43323 (by decide +kernel)

/-- Row (2,14), `t = 43523 + 59049z`: buyer `410736422674 + 557256278016z`. -/
def route14r43523 : Chain :=
  ⟨⟨410736422674, 557256278016⟩, 20,
    [⟨⟨288473317435, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨96157772308, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨144236658763, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨113964767380, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r43523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410736422674 557256278016 :=
  path (face J) hinv route14r43523 (by decide +kernel)

/-- Row (2,14), `t = 43533 + 59049z`: buyer `410830794514 + 557256278016z`. -/
def route14r43533 : Chain :=
  ⟨⟨410830794514, 557256278016⟩, 20,
    [⟨⟨8014988827, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨227981904427, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r43533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410830794514 557256278016 :=
  path (face J) hinv route14r43533 (by decide +kernel)

/-- Row (2,14), `t = 43614 + 59049z`: buyer `411595206418 + 557256278016z`. -/
def route14r43614 : Chain :=
  ⟨⟨411595206418, 557256278016⟩, 20,
    [⟨⟨8029901908, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨114203049364, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r43614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411595206418 557256278016 :=
  path (face J) hinv route14r43614 (by decide +kernel)

/-- Row (2,14), `t = 43968 + 59049z`: buyer `414935969554 + 557256278016z`. -/
def route14r43968 : Chain :=
  ⟨⟨414935969554, 557256278016⟩, 20,
    [⟨⟨345389977387, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨81962660692, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨115129992466, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r43968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 414935969554 557256278016 :=
  path (face J) hinv route14r43968 (by decide +kernel)

/-- Row (2,14), `t = 43994 + 59049z`: buyer `415181336338 + 557256278016z`. -/
def route14r43994 : Chain :=
  ⟨⟨415181336338, 557256278016⟩, 20,
    [⟨⟨218696341771, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨43199277355, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨230396146066, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r43994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415181336338 557256278016 :=
  path (face J) hinv route14r43994 (by decide +kernel)

/-- Row (2,14), `t = 44059 + 59049z`: buyer `415794753298 + 557256278016z`. -/
def route14r44059 : Chain :=
  ⟨⟨415794753298, 557256278016⟩, 20,
    [⟨⟨369595336267, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨207897376690, 278628139008⟩, false, 19, 19⟩,
     ⟨⟨51974344171, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨115368274450, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r44059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415794753298 557256278016 :=
  path (face J) hinv route14r44059 (by decide +kernel)

/-- Row (2,14), `t = 44172 + 59049z`: buyer `416861155090 + 557256278016z`. -/
def route14r44172 : Chain :=
  ⟨⟨416861155090, 557256278016⟩, 20,
    [⟨⟨247028832658, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨52107644395, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨208430577586, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨115664163067, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r44172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416861155090 557256278016 :=
  path (face J) hinv route14r44172 (by decide +kernel)

/-- Row (2,14), `t = 44204 + 59049z`: buyer `417163144978 + 557256278016z`. -/
def route14r44204 : Chain :=
  ⟨⟨417163144978, 557256278016⟩, 20,
    [⟨⟨146493504955, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨231495909067, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r44204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417163144978 557256278016 :=
  path (face J) hinv route14r44204 (by decide +kernel)

/-- Row (2,14), `t = 44324 + 59049z`: buyer `418295607058 + 557256278016z`. -/
def route14r44324 : Chain :=
  ⟨⟨418295607058, 557256278016⟩, 20,
    [⟨⟨33087836107, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨82626292756, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨27542097586, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨58031086267, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r44324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 418295607058 557256278016 :=
  path (face J) hinv route14r44324 (by decide +kernel)

/-- Row (2,14), `t = 44670 + 59049z`: buyer `421560872722 + 557256278016z`. -/
def route14r44670 : Chain :=
  ⟨⟨421560872722, 557256278016⟩, 20,
    [⟨⟨233936335531, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨233936335540, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r44670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 421560872722 557256278016 :=
  path (face J) hinv route14r44670 (by decide +kernel)

/-- Row (2,14), `t = 44852 + 59049z`: buyer `423278440210 + 557256278016z`. -/
def route14r44852 : Chain :=
  ⟨⟨423278440210, 557256278016⟩, 20,
    [⟨⟨111480741451, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨33031330804, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨44041774411, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨234889463476, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r44852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423278440210 557256278016 :=
  path (face J) hinv route14r44852 (by decide +kernel)

/-- Row (2,14), `t = 44858 + 59049z`: buyer `423335063314 + 557256278016z`. -/
def route14r44858 : Chain :=
  ⟨⟨423335063314, 557256278016⟩, 20,
    [⟨⟨234920885275, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r44858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423335063314 557256278016 :=
  path (face J) hinv route14r44858 (by decide +kernel)

/-- Row (2,14), `t = 44978 + 59049z`: buyer `424467525394 + 557256278016z`. -/
def route14r44978 : Chain :=
  ⟨⟨424467525394, 557256278016⟩, 20,
    [⟨⟨33576044491, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨235549321300, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨149058554644, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨414519067, 544195584⟩, true, 10, 10⟩,
     ⟨⟨74529277435, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r44978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424467525394 557256278016 :=
  path (face J) hinv route14r44978 (by decide +kernel)

/-- Row (2,14), `t = 45059 + 59049z`: buyer `425231937298 + 557256278016z`. -/
def route14r45059 : Chain :=
  ⟨⟨425231937298, 557256278016⟩, 20,
    [⟨⟨223990485490, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨117986757787, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r45059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425231937298 557256278016 :=
  path (face J) hinv route14r45059 (by decide +kernel)

/-- Row (2,14), `t = 45320 + 59049z`: buyer `427695042322 + 557256278016z`. -/
def route14r45320 : Chain :=
  ⟨⟨427695042322, 557256278016⟩, 20,
    [⟨⟨253448913970, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨165005803, 214990848⟩, true, 15, 15⟩,
     ⟨⟨118670181940, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r45320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427695042322 557256278016 :=
  path (face J) hinv route14r45320 (by decide +kernel)

/-- Row (2,14), `t = 45341 + 59049z`: buyer `427893223186 + 557256278016z`. -/
def route14r45341 : Chain :=
  ⟨⟨427893223186, 557256278016⟩, 20,
    [⟨⟨237450340171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨237450340180, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r45341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427893223186 557256278016 :=
  path (face J) hinv route14r45341 (by decide +kernel)

/-- Row (2,14), `t = 45639 + 59049z`: buyer `430705504018 + 557256278016z`. -/
def route14r45639 : Chain :=
  ⟨⟨430705504018, 557256278016⟩, 20,
    [⟨⟨119505478123, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r45639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 430705504018 557256278016 :=
  path (face J) hinv route14r45639 (by decide +kernel)

/-- Row (2,14), `t = 45802 + 59049z`: buyer `432243765010 + 557256278016z`. -/
def route14r45802 : Chain :=
  ⟨⟨432243765010, 557256278016⟩, 20,
    [⟨⟨239864581819, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨151789305682, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r45802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 432243765010 557256278016 :=
  path (face J) hinv route14r45802 (by decide +kernel)

/-- Row (2,14), `t = 45944 + 59049z`: buyer `433583845138 + 557256278016z`. -/
def route14r45944 : Chain :=
  ⟨⟨433583845138, 557256278016⟩, 20,
    [⟨⟨240608231083, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r45944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433583845138 557256278016 :=
  path (face J) hinv route14r45944 (by decide +kernel)

/-- Row (2,14), `t = 46098 + 59049z`: buyer `435037171474 + 557256278016z`. -/
def route14r46098 : Chain :=
  ⟨⟨435037171474, 557256278016⟩, 20,
    [⟨⟨152770254994, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨19096281874, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨241414723954, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 435037171474 557256278016 :=
  path (face J) hinv route14r46098 (by decide +kernel)

/-- Row (2,14), `t = 46200 + 59049z`: buyer `435999764242 + 557256278016z`. -/
def route14r46200 : Chain :=
  ⟨⟨435999764242, 557256278016⟩, 20,
    [⟨⟨86123410219, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨241948894555, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 435999764242 557256278016 :=
  path (face J) hinv route14r46200 (by decide +kernel)

/-- Row (2,14), `t = 46291 + 59049z`: buyer `436858547986 + 557256278016z`. -/
def route14r46291 : Chain :=
  ⟨⟨436858547986, 557256278016⟩, 20,
    [⟨⟨242425458523, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 436858547986 557256278016 :=
  path (face J) hinv route14r46291 (by decide +kernel)

/-- Row (2,14), `t = 46308 + 59049z`: buyer `437018980114 + 557256278016z`. -/
def route14r46308 : Chain :=
  ⟨⟨437018980114, 557256278016⟩, 20,
    [⟨⟨242514486955, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨115099649083, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r46308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 437018980114 557256278016 :=
  path (face J) hinv route14r46308 (by decide +kernel)

/-- Row (2,14), `t = 46490 + 59049z`: buyer `438736547602 + 557256278016z`. -/
def route14r46490 : Chain :=
  ⟨⟨438736547602, 557256278016⟩, 20,
    [⟨⟨86664009403, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨243467614891, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438736547602 557256278016 :=
  path (face J) hinv route14r46490 (by decide +kernel)

/-- Row (2,14), `t = 46529 + 59049z`: buyer `439104597778 + 557256278016z`. -/
def route14r46529 : Chain :=
  ⟨⟨439104597778, 557256278016⟩, 20,
    [⟨⟨370494504370, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨57824473780, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨60917964148, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r46529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439104597778 557256278016 :=
  path (face J) hinv route14r46529 (by decide +kernel)

/-- Row (2,14), `t = 46571 + 59049z`: buyer `439500959506 + 557256278016z`. -/
def route14r46571 : Chain :=
  ⟨⟨439500959506, 557256278016⟩, 20,
    [⟨⟨86815004347, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨91459428283, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨121945904596, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r46571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439500959506 557256278016 :=
  path (face J) hinv route14r46571 (by decide +kernel)

/-- Row (2,14), `t = 46592 + 59049z`: buyer `439699140370 + 557256278016z`. -/
def route14r46592 : Chain :=
  ⟨⟨439699140370, 557256278016⟩, 20,
    [⟨⟨77203689940, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨122000892850, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨244001785492, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439699140370 557256278016 :=
  path (face J) hinv route14r46592 (by decide +kernel)

/-- Row (2,14), `t = 46683 + 59049z`: buyer `440557924114 + 557256278016z`. -/
def route14r46683 : Chain :=
  ⟨⟨440557924114, 557256278016⟩, 20,
    [⟨⟨137519071570, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨275038142770, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨87023787508, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨244478349460, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r46683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440557924114 557256278016 :=
  path (face J) hinv route14r46683 (by decide +kernel)

/-- Row (2,14), `t = 47451 + 59049z`: buyer `447805681426 + 557256278016z`. -/
def route14r47451 : Chain :=
  ⟨⟨447805681426, 557256278016⟩, 20,
    [⟨⟨248500339867, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r47451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447805681426 557256278016 :=
  path (face J) hinv route14r47451 (by decide +kernel)

/-- Row (2,14), `t = 47542 + 59049z`: buyer `448664465170 + 557256278016z`. -/
def route14r47542 : Chain :=
  ⟨⟨448664465170, 557256278016⟩, 20,
    [⟨⟨398812857931, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨248976903835, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r47542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448664465170 557256278016 :=
  path (face J) hinv route14r47542 (by decide +kernel)

/-- Row (2,14), `t = 47627 + 59049z`: buyer `449466625810 + 557256278016z`. -/
def route14r47627 : Chain :=
  ⟨⟨449466625810, 557256278016⟩, 20,
    [⟨⟨118378041364, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨93533267314, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨249422046004, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r47627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449466625810 557256278016 :=
  path (face J) hinv route14r47627 (by decide +kernel)

/-- Row (2,14), `t = 47633 + 59049z`: buyer `449523248914 + 557256278016z`. -/
def route14r47633 : Chain :=
  ⟨⟨449523248914, 557256278016⟩, 20,
    [⟨⟨249453467794, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨249453467803, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r47633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449523248914 557256278016 :=
  path (face J) hinv route14r47633 (by decide +kernel)

/-- Row (2,14), `t = 47684 + 59049z`: buyer `450004545298 + 557256278016z`. -/
def route14r47684 : Chain :=
  ⟨⟨450004545298, 557256278016⟩, 20,
    [⟨⟨35596062667, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨140467811131, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨249720553108, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨35116952779, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨421403433364, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r47684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 450004545298 557256278016 :=
  path (face J) hinv route14r47684 (by decide +kernel)

/-- Row (2,14), `t = 47766 + 59049z`: buyer `450778394386 + 557256278016z`. -/
def route14r47766 : Chain :=
  ⟨⟨450778394386, 557256278016⟩, 20,
    [⟨⟨35657275339, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨125074992187, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨118723527739, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r47766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 450778394386 557256278016 :=
  path (face J) hinv route14r47766 (by decide +kernel)

/-- Row (2,14), `t = 47980 + 59049z`: buyer `452797951762 + 557256278016z`. -/
def route14r47980 : Chain :=
  ⟨⟨452797951762, 557256278016⟩, 20,
    [⟨⟨188453021428, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨251270695243, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨282679532146, 347892350976⟩, false, 32, 32⟩], 20⟩

theorem row14r47980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452797951762 557256278016 :=
  path (face J) hinv route14r47980 (by decide +kernel)

/-- Row (2,14), `t = 48014 + 59049z`: buyer `453118816018 + 557256278016z`. -/
def route14r48014 : Chain :=
  ⟨⟨453118816018, 557256278016⟩, 20,
    [⟨⟨251448752107, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r48014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453118816018 557256278016 :=
  path (face J) hinv route14r48014 (by decide +kernel)

/-- Row (2,14), `t = 48105 + 59049z`: buyer `453977599762 + 557256278016z`. -/
def route14r48105 : Chain :=
  ⟨⟨453977599762, 557256278016⟩, 20,
    [⟨⟨251925316075, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r48105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453977599762 557256278016 :=
  path (face J) hinv route14r48105 (by decide +kernel)

/-- Row (2,14), `t = 48186 + 59049z`: buyer `454742011666 + 557256278016z`. -/
def route14r48186 : Chain :=
  ⟨⟨454742011666, 557256278016⟩, 20,
    [⟨⟨126174755179, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨101053780363, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨89825582548, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨15771844468, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨126174755188, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r48186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454742011666 557256278016 :=
  path (face J) hinv route14r48186 (by decide +kernel)

/-- Row (2,14), `t = 48207 + 59049z`: buyer `454940192530 + 557256278016z`. -/
def route14r48207 : Chain :=
  ⟨⟨454940192530, 557256278016⟩, 20,
    [⟨⟨119819639179, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨106506345970, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨252459486676, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r48207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454940192530 557256278016 :=
  path (face J) hinv route14r48207 (by decide +kernel)

/-- Row (2,14), `t = 48298 + 59049z`: buyer `455798976274 + 557256278016z`. -/
def route14r48298 : Chain :=
  ⟨⟨455798976274, 557256278016⟩, 20,
    [⟨⟨405154645579, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨126468025012, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨47425509307, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨252936050644, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r48298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 455798976274 557256278016 :=
  path (face J) hinv route14r48298 (by decide +kernel)

/-- Row (2,14), `t = 48449 + 59049z`: buyer `457223991058 + 557256278016z`. -/
def route14r48449 : Chain :=
  ⟨⟨457223991058, 557256278016⟩, 20,
    [⟨⟨31715854075, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨190295124427, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨40140377812, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨126863416306, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r48449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457223991058 557256278016 :=
  path (face J) hinv route14r48449 (by decide +kernel)

/-- Row (2,14), `t = 48495 + 59049z`: buyer `457658101522 + 557256278016z`. -/
def route14r48495 : Chain :=
  ⟨⟨457658101522, 557256278016⟩, 20,
    [⟨⟨36201470923, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨406807201396, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨126983866555, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨132424219, 161243136⟩, false, 13, 13⟩,
     ⟨⟨120535467067, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r48495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457658101522 557256278016 :=
  path (face J) hinv route14r48495 (by decide +kernel)

/-- Row (2,14), `t = 48623 + 59049z`: buyer `458866061074 + 557256278016z`. -/
def route14r48623 : Chain :=
  ⟨⟨458866061074, 557256278016⟩, 20,
    [⟨⟨36297022411, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨254638064818, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨17904238930, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨214850866699, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨80569075195, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r48623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 458866061074 557256278016 :=
  path (face J) hinv route14r48623 (by decide +kernel)

/-- Row (2,14), `t = 48725 + 59049z`: buyer `459828653842 + 557256278016z`. -/
def route14r48725 : Chain :=
  ⟨⟨459828653842, 557256278016⟩, 20,
    [⟨⟨387980426674, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨31896529426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨255172235572, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨255172235410, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r48725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 459828653842 557256278016 :=
  path (face J) hinv route14r48725 (by decide +kernel)

/-- Row (2,14), `t = 48765 + 59049z`: buyer `460206141202 + 557256278016z`. -/
def route14r48765 : Chain :=
  ⟨⟨460206141202, 557256278016⟩, 20,
    [⟨⟨36403024843, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨255381714091, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨133161499, 161243136⟩, false, 13, 13⟩,
     ⟨⟨143652214171, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r48765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 460206141202 557256278016 :=
  path (face J) hinv route14r48765 (by decide +kernel)

/-- Row (2,14), `t = 48969 + 59049z`: buyer `462131326738 + 557256278016z`. -/
def route14r48969 : Chain :=
  ⟨⟨462131326738, 557256278016⟩, 20,
    [⟨⟨36555310027, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨96168770740, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨16028128459, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨256450055284, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r48969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462131326738 557256278016 :=
  path (face J) hinv route14r48969 (by decide +kernel)

/-- Row (2,14), `t = 48995 + 59049z`: buyer `462376693522 + 557256278016z`. -/
def route14r48995 : Chain :=
  ⟨⟨462376693522, 557256278016⟩, 20,
    [⟨⟨32073277051, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨64146554155, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨128293108210, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨432989240203, 521838526464⟩, true, 31, 31⟩], 20⟩

theorem row14r48995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462376693522 557256278016 :=
  path (face J) hinv route14r48995 (by decide +kernel)

/-- Row (2,14), `t = 49055 + 59049z`: buyer `462942924562 + 557256278016z`. -/
def route14r49055 : Chain :=
  ⟨⟨462942924562, 557256278016⟩, 20,
    [⟨⟨390608092594, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨64225108603, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨256900434418, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r49055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462942924562 557256278016 :=
  path (face J) hinv route14r49055 (by decide +kernel)

/-- Row (2,14), `t = 49060 + 59049z`: buyer `462990110482 + 557256278016z`. -/
def route14r49060 : Chain :=
  ⟨⟨462990110482, 557256278016⟩, 20,
    [⟨⟨36623241163, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨96347482228, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨102886691284, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨256926619252, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r49060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462990110482 557256278016 :=
  path (face J) hinv route14r49060 (by decide +kernel)

/-- Row (2,14), `t = 49146 + 59049z`: buyer `463801708306 + 557256278016z`. -/
def route14r49146 : Chain :=
  ⟨⟨463801708306, 557256278016⟩, 20,
    [⟨⟨36687439819, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨34355682100, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨40717845451, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨257376998386, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r49146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463801708306 557256278016 :=
  path (face J) hinv route14r49146 (by decide +kernel)

/-- Row (2,14), `t = 49157 + 59049z`: buyer `463905517330 + 557256278016z`. -/
def route14r49157 : Chain :=
  ⟨⟨463905517330, 557256278016⟩, 20,
    [⟨⟨289613930635, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨1909076203, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨257434605019, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r49157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463905517330 557256278016 :=
  path (face J) hinv route14r49157 (by decide +kernel)

/-- Row (2,14), `t = 49265 + 59049z`: buyer `464924733202 + 557256278016z`. -/
def route14r49265 : Chain :=
  ⟨⟨464924733202, 557256278016⟩, 20,
    [⟨⟨36776272843, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨91836984340, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨258000197707, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨258000197419, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r49265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 464924733202 557256278016 :=
  path (face J) hinv route14r49265 (by decide +kernel)

/-- Row (2,14), `t = 49346 + 59049z`: buyer `465689145106 + 557256278016z`. -/
def route14r49346 : Chain :=
  ⟨⟨465689145106, 557256278016⟩, 20,
    [⟨⟨36836739019, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨91987979284, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨96909147595, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨129212195860, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r49346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 465689145106 557256278016 :=
  path (face J) hinv route14r49346 (by decide +kernel)

/-- Row (2,14), `t = 49447 + 59049z`: buyer `466642300690 + 557256278016z`. -/
def route14r49447 : Chain :=
  ⟨⟨466642300690, 557256278016⟩, 20,
    [⟨⟨36912135115, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨51849144523, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨58330287595, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨233321150386, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨258953325355, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨163868901202, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r49447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 466642300690 557256278016 :=
  path (face J) hinv route14r49447 (by decide +kernel)

/-- Row (2,14), `t = 50177 + 59049z`: buyer `473531445010 + 557256278016z`. -/
def route14r50177 : Chain :=
  ⟨⟨473531445010, 557256278016⟩, 20,
    [⟨⟨166288134322, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨110858756212, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨131388155515, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r50177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 473531445010 557256278016 :=
  path (face J) hinv route14r50177 (by decide +kernel)

/-- Row (2,14), `t = 50579 + 59049z`: buyer `477325192978 + 557256278016z`. -/
def route14r50579 : Chain :=
  ⟨⟨477325192978, 557256278016⟩, 20,
    [⟨⟨37757168587, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨297991768114, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨377145831538, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨74497942027, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨264881571634, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r50579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477325192978 557256278016 :=
  path (face J) hinv route14r50579 (by decide +kernel)

/-- Row (2,14), `t = 50584 + 59049z`: buyer `477372378898 + 557256278016z`. -/
def route14r50584 : Chain :=
  ⟨⟨477372378898, 557256278016⟩, 20,
    [⟨⟨424331003467, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨149010613012, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨264907756468, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r50584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477372378898 557256278016 :=
  path (face J) hinv route14r50584 (by decide +kernel)

/-- Row (2,14), `t = 50681 + 59049z`: buyer `478287785746 + 557256278016z`. -/
def route14r50681 : Chain :=
  ⟨⟨478287785746, 557256278016⟩, 20,
    [⟨⟨265415742235, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r50681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 478287785746 557256278016 :=
  path (face J) hinv route14r50681 (by decide +kernel)

/-- Row (2,14), `t = 50682 + 59049z`: buyer `478297222930 + 557256278016z`. -/
def route14r50682 : Chain :=
  ⟨⟨478297222930, 557256278016⟩, 20,
    [⟨⟨37834057675, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨265420979218, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨138396187, 161243136⟩, false, 13, 13⟩,
     ⟨⟨125971285051, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r50682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 478297222930 557256278016 :=
  path (face J) hinv route14r50682 (by decide +kernel)

/-- Row (2,14), `t = 50714 + 59049z`: buyer `478599212818 + 557256278016z`. -/
def route14r50714 : Chain :=
  ⟨⟨478599212818, 557256278016⟩, 20,
    [⟨⟨403818085810, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨66397140532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1167137236, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1313029387, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨112045174651, 130459631616⟩, false, 29, 29⟩], 20⟩

theorem row14r50714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 478599212818 557256278016 :=
  path (face J) hinv route14r50714 (by decide +kernel)

/-- Row (2,14), `t = 50766 + 59049z`: buyer `479089946386 + 557256278016z`. -/
def route14r50766 : Chain :=
  ⟨⟨479089946386, 557256278016⟩, 20,
    [⟨⟨149546747476, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨252360136468, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨265860884404, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r50766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 479089946386 557256278016 :=
  path (face J) hinv route14r50766 (by decide +kernel)

/-- Row (2,14), `t = 50905 + 59049z`: buyer `480401714962 + 557256278016z`. -/
def route14r50905 : Chain :=
  ⟨⟨480401714962, 557256278016⟩, 20,
    [⟨⟨405338946994, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨112467159604, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨133294411387, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨168700739410, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r50905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480401714962 557256278016 :=
  path (face J) hinv route14r50905 (by decide +kernel)

/-- Row (2,14), `t = 51130 + 59049z`: buyer `482525081362 + 557256278016z`. -/
def route14r51130 : Chain :=
  ⟨⟨482525081362, 557256278016⟩, 20,
    [⟨⟨142970394484, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨271420358356, 313456656384⟩, false, 16, 16⟩,
     ⟨⟨169446393460, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨267767140276, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r51130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 482525081362 557256278016 :=
  path (face J) hinv route14r51130 (by decide +kernel)

/-- Row (2,14), `t = 51224 + 59049z`: buyer `483412176658 + 557256278016z`. -/
def route14r51224 : Chain :=
  ⟨⟨483412176658, 557256278016⟩, 20,
    [⟨⟨56585970379, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨63659216683, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨134129707570, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r51224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 483412176658 557256278016 :=
  path (face J) hinv route14r51224 (by decide +kernel)

/-- Row (2,14), `t = 51234 + 59049z`: buyer `483506548498 + 557256278016z`. -/
def route14r51234 : Chain :=
  ⟨⟨483506548498, 557256278016⟩, 20,
    [⟨⟨254686576987, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨16769486539, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨134155892404, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r51234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 483506548498 557256278016 :=
  path (face J) hinv route14r51234 (by decide +kernel)

/-- Row (2,14), `t = 51255 + 59049z`: buyer `483704729362 + 557256278016z`. -/
def route14r51255 : Chain :=
  ⟨⟨483704729362, 557256278016⟩, 20,
    [⟨⟨47773306603, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨31848871051, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨268421761108, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r51255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 483704729362 557256278016 :=
  path (face J) hinv route14r51255 (by decide +kernel)

/-- Row (2,14), `t = 51398 + 59049z`: buyer `485054246674 + 557256278016z`. -/
def route14r51398 : Chain :=
  ⟨⟨485054246674, 557256278016⟩, 20,
    [⟨⟨269170647355, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1577171755, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨67292661835, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r51398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485054246674 557256278016 :=
  path (face J) hinv route14r51398 (by decide +kernel)

/-- Row (2,14), `t = 51443 + 59049z`: buyer `485478919954 + 557256278016z`. -/
def route14r51443 : Chain :=
  ⟨⟨485478919954, 557256278016⟩, 20,
    [⟨⟨151541049844, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨303082099732, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨340967361970, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨269406310843, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r51443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485478919954 557256278016 :=
  path (face J) hinv route14r51443 (by decide +kernel)

/-- Row (2,14), `t = 51519 + 59049z`: buyer `486196145938 + 557256278016z`. -/
def route14r51519 : Chain :=
  ⟨⟨486196145938, 557256278016⟩, 20,
    [⟨⟨134902160155, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r51519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 486196145938 557256278016 :=
  path (face J) hinv route14r51519 (by decide +kernel)

/-- Row (2,14), `t = 51634 + 59049z`: buyer `487281422098 + 557256278016z`. -/
def route14r51634 : Chain :=
  ⟨⟨487281422098, 557256278016⟩, 20,
    [⟨⟨304207392907, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨304207392916, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨33800821435, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨171116658514, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r51634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 487281422098 557256278016 :=
  path (face J) hinv route14r51634 (by decide +kernel)

/-- Row (2,14), `t = 51733 + 59049z`: buyer `488215703314 + 557256278016z`. -/
def route14r51733 : Chain :=
  ⟨⟨488215703314, 557256278016⟩, 20,
    [⟨⟨57148248763, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨385750679563, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨270925031179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨228592995058, 260919263232⟩, false, 30, 30⟩], 20⟩

theorem row14r51733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 488215703314 557256278016 :=
  path (face J) hinv route14r51733 (by decide +kernel)

/-- Row (2,14), `t = 51897 + 59049z`: buyer `489763401490 + 557256278016z`. -/
def route14r51897 : Chain :=
  ⟨⟨489763401490, 557256278016⟩, 20,
    [⟨⟨67945973428, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21498530635, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨128991183931, 146767085568⟩, false, 26, 26⟩], 20⟩

theorem row14r51897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 489763401490 557256278016 :=
  path (face J) hinv route14r51897 (by decide +kernel)

/-- Row (2,14), `t = 51926 + 59049z`: buyer `490037079826 + 557256278016z`. -/
def route14r51926 : Chain :=
  ⟨⟨490037079826, 557256278016⟩, 20,
    [⟨⟨413468786098, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨114722901172, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨271935765748, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r51926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 490037079826 557256278016 :=
  path (face J) hinv route14r51926 (by decide +kernel)

/-- Row (2,14), `t = 52058 + 59049z`: buyer `491282788114 + 557256278016z`. -/
def route14r52058 : Chain :=
  ⟨⟨491282788114, 557256278016⟩, 20,
    [⟨⟨272627045362, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨97043513707, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨204470283988, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨460058139028, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r52058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 491282788114 557256278016 :=
  path (face J) hinv route14r52058 (by decide +kernel)

/-- Row (2,14), `t = 52190 + 59049z`: buyer `492528496402 + 557256278016z`. -/
def route14r52190 : Chain :=
  ⟨⟨492528496402, 557256278016⟩, 20,
    [⟨⟨38959773643, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨136659162484, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76870778932, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨136659162475, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 492528496402 557256278016 :=
  path (face J) hinv route14r52190 (by decide +kernel)

/-- Row (2,14), `t = 52281 + 59049z`: buyer `493387280146 + 557256278016z`. -/
def route14r52281 : Chain :=
  ⟨⟨493387280146, 557256278016⟩, 20,
    [⟨⟨32486405275, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨86630414068, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨136897444459, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 493387280146 557256278016 :=
  path (face J) hinv route14r52281 (by decide +kernel)

/-- Row (2,14), `t = 52352 + 59049z`: buyer `494057320210 + 557256278016z`. -/
def route14r52352 : Chain :=
  ⟨⟨494057320210, 557256278016⟩, 20,
    [⟨⟨260244185131, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2033157691, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨25703129332, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨68541678388, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r52352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 494057320210 557256278016 :=
  path (face J) hinv route14r52352 (by decide +kernel)

/-- Row (2,14), `t = 52443 + 59049z`: buyer `494916103954 + 557256278016z`. -/
def route14r52443 : Chain :=
  ⟨⟨494916103954, 557256278016⟩, 20,
    [⟨⟨308973687211, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨347595398290, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨12873903634, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨68660819380, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r52443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 494916103954 557256278016 :=
  path (face J) hinv route14r52443 (by decide +kernel)

/-- Row (2,14), `t = 52667 + 59049z`: buyer `497030033170 + 557256278016z`. -/
def route14r52667 : Chain :=
  ⟨⟨497030033170, 557256278016⟩, 20,
    [⟨⟨39315852235, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨98178771988, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨77573351476, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨137908179028, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 497030033170 557256278016 :=
  path (face J) hinv route14r52667 (by decide +kernel)

/-- Row (2,14), `t = 52786 + 59049z`: buyer `498153058066 + 557256278016z`. -/
def route14r52786 : Chain :=
  ⟨⟨498153058066, 557256278016⟩, 20,
    [⟨⟨39404685259, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨55350339787, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨69109889275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨310994501707, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨414659335636, 463856467968⟩, false, 34, 34⟩], 20⟩

theorem row14r52786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498153058066 557256278016 :=
  path (face J) hinv route14r52786 (by decide +kernel)

/-- Row (2,14), `t = 52839 + 59049z`: buyer `498653228818 + 557256278016z`. -/
def route14r52839 : Chain :=
  ⟨⟨498653228818, 557256278016⟩, 20,
    [⟨⟨39444249547, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨36937276210, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨138358558162, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498653228818 557256278016 :=
  path (face J) hinv route14r52839 (by decide +kernel)

/-- Row (2,14), `t = 52865 + 59049z`: buyer `498898595602 + 557256278016z`. -/
def route14r52865 : Chain :=
  ⟨⟨498898595602, 557256278016⟩, 20,
    [⟨⟨29199369106, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨77864984308, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨276853277458, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r52865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498898595602 557256278016 :=
  path (face J) hinv route14r52865 (by decide +kernel)

/-- Row (2,14), `t = 52930 + 59049z`: buyer `499512012562 + 557256278016z`. -/
def route14r52930 : Chain :=
  ⟨⟨499512012562, 557256278016⟩, 20,
    [⟨⟨39512180683, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨55501334731, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨155921445172, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨277193680372, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨138596840146, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499512012562 557256278016 :=
  path (face J) hinv route14r52930 (by decide +kernel)

/-- Row (2,14), `t = 52952 + 59049z`: buyer `499719630610 + 557256278016z`. -/
def route14r52952 : Chain :=
  ⟨⟨499719630610, 557256278016⟩, 20,
    [⟨⟨175484534203, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨138654446779, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r52952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499719630610 557256278016 :=
  path (face J) hinv route14r52952 (by decide +kernel)

/-- Row (2,14), `t = 53133 + 59049z`: buyer `501427760914 + 557256278016z`. -/
def route14r53133 : Chain :=
  ⟨⟨501427760914, 557256278016⟩, 20,
    [⟨⟨139128392251, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨469558323892, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r53133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501427760914 557256278016 :=
  path (face J) hinv route14r53133 (by decide +kernel)

/-- Row (2,14), `t = 53166 + 59049z`: buyer `501739187986 + 557256278016z`. -/
def route14r53166 : Chain :=
  ⟨⟨501739187986, 557256278016⟩, 20,
    [⟨⟨22024216756, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨278429604427, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r53166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501739187986 557256278016 :=
  path (face J) hinv route14r53166 (by decide +kernel)

/-- Row (2,14), `t = 53257 + 59049z`: buyer `502597971730 + 557256278016z`. -/
def route14r53257 : Chain :=
  ⟨⟨502597971730, 557256278016⟩, 20,
    [⟨⟨424067038642, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨209179626292, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨278906168395, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r53257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 502597971730 557256278016 :=
  path (face J) hinv route14r53257 (by decide +kernel)

/-- Row (2,14), `t = 53726 + 59049z`: buyer `507024011026 + 557256278016z`. -/
def route14r53726 : Chain :=
  ⟨⟨507024011026, 557256278016⟩, 20,
    [⟨⟨35170288219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨89024792059, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r53726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 507024011026 557256278016 :=
  path (face J) hinv route14r53726 (by decide +kernel)

/-- Row (2,14), `t = 53837 + 59049z`: buyer `508071538450 + 557256278016z`. -/
def route14r53837 : Chain :=
  ⟨⟨508071538450, 557256278016⟩, 20,
    [⟨⟨428685360562, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨133813080082, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨29736239986, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨281943609067, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r53837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 508071538450 557256278016 :=
  path (face J) hinv route14r53837 (by decide +kernel)

/-- Row (2,14), `t = 53918 + 59049z`: buyer `508835950354 + 557256278016z`. -/
def route14r53918 : Chain :=
  ⟨⟨508835950354, 557256278016⟩, 20,
    [⟨⟨476495668171, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨141183901684, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r53918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 508835950354 557256278016 :=
  path (face J) hinv route14r53918 (by decide +kernel)

/-- Row (2,14), `t = 53928 + 59049z`: buyer `508930322194 + 557256278016z`. -/
def route14r53928 : Chain :=
  ⟨⟨508930322194, 557256278016⟩, 20,
    [⟨⟨50264723179, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨282420173035, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r53928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 508930322194 557256278016 :=
  path (face J) hinv route14r53928 (by decide +kernel)

/-- Row (2,14), `t = 54009 + 59049z`: buyer `509694734098 + 557256278016z`. -/
def route14r54009 : Chain :=
  ⟨⟨509694734098, 557256278016⟩, 20,
    [⟨⟨11186715700, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨141422183668, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r54009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 509694734098 557256278016 :=
  path (face J) hinv route14r54009 (by decide +kernel)

/-- Row (2,14), `t = 54053 + 59049z`: buyer `510109970194 + 557256278016z`. -/
def route14r54053 : Chain :=
  ⟨⟨510109970194, 557256278016⟩, 20,
    [⟨⟨59711089330, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨283074793867, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r54053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 510109970194 557256278016 :=
  path (face J) hinv route14r54053 (by decide +kernel)

/-- Row (2,14), `t = 54144 + 59049z`: buyer `510968753938 + 557256278016z`. -/
def route14r54144 : Chain :=
  ⟨⟨510968753938, 557256278016⟩, 20,
    [⟨⟨40418426827, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨425327036779, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨63871094251, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨255484377010, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨283551357835, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r54144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 510968753938 557256278016 :=
  path (face J) hinv route14r54144 (by decide +kernel)

/-- Row (2,14), `t = 54425 + 59049z`: buyer `513620602642 + 557256278016z`. -/
def route14r54425 : Chain :=
  ⟨⟨513620602642, 557256278016⟩, 20,
    [⟨⟨135274562011, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨427534417684, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨71255736370, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨120244055122, 130459631616⟩, false, 29, 29⟩], 20⟩

theorem row14r54425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 513620602642 557256278016 :=
  path (face J) hinv route14r54425 (by decide +kernel)

/-- Row (2,14), `t = 54719 + 59049z`: buyer `516395134738 + 557256278016z`. -/
def route14r54719 : Chain :=
  ⟨⟨516395134738, 557256278016⟩, 20,
    [⟨⟨40847662027, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨286562613691, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨71640653419, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r54719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516395134738 557256278016 :=
  path (face J) hinv route14r54719 (by decide +kernel)

/-- Row (2,14), `t = 54974 + 59049z`: buyer `518801616658 + 557256278016z`. -/
def route14r54974 : Chain :=
  ⟨⟨518801616658, 557256278016⟩, 20,
    [⟨⟨41038018507, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨121456985707, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨102479331691, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨80971323787, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨287898040180, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r54974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 518801616658 557256278016 :=
  path (face J) hinv route14r54974 (by decide +kernel)

/-- Row (2,14), `t = 55043 + 59049z`: buyer `519452782354 + 557256278016z`. -/
def route14r55043 : Chain :=
  ⟨⟨519452782354, 557256278016⟩, 20,
    [⟨⟨41089526731, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨162145907380, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨30402357643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨36032423860, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r55043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 519452782354 557256278016 :=
  path (face J) hinv route14r55043 (by decide +kernel)

/-- Row (2,14), `t = 55592 + 59049z`: buyer `524633796370 + 557256278016z`. -/
def route14r55592 : Chain :=
  ⟨⟨524633796370, 557256278016⟩, 20,
    [⟨⟨41499353035, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨245644722226, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨291134485675, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨218350864306, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨327526296283, 347892350976⟩, true, 32, 32⟩], 20⟩

theorem row14r55592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 524633796370 557256278016 :=
  path (face J) hinv route14r55592 (by decide +kernel)

/-- Row (2,14), `t = 55731 + 59049z`: buyer `525945564946 + 557256278016z`. -/
def route14r55731 : Chain :=
  ⟨⟨525945564946, 557256278016⟩, 20,
    [⟨⟨109448408980, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨291862423954, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r55731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 525945564946 557256278016 :=
  path (face J) hinv route14r55731 (by decide +kernel)

/-- Row (2,14), `t = 55796 + 59049z`: buyer `526558981906 + 557256278016z`. -/
def route14r55796 : Chain :=
  ⟨⟨526558981906, 557256278016⟩, 20,
    [⟨⟨312034952242, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨9131338315, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨78008738068, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨146101413394, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r55796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 526558981906 557256278016 :=
  path (face J) hinv route14r55796 (by decide +kernel)

/-- Row (2,14), `t = 55822 + 59049z`: buyer `526804348690 + 557256278016z`. -/
def route14r55822 : Chain :=
  ⟨⟨526804348690, 557256278016⟩, 20,
    [⟨⟨468270532171, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨36542373490, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17343353044, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨292338987922, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r55822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 526804348690 557256278016 :=
  path (face J) hinv route14r55822 (by decide +kernel)

/-- Row (2,14), `t = 55926 + 59049z`: buyer `527785815826 + 557256278016z`. -/
def route14r55926 : Chain :=
  ⟨⟨527785815826, 557256278016⟩, 20,
    [⟨⟨41748682699, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨139005317755, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨73220908114, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r55926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 527785815826 557256278016 :=
  path (face J) hinv route14r55926 (by decide +kernel)

/-- Row (2,14), `t = 56000 + 59049z`: buyer `528484167442 + 557256278016z`. -/
def route14r56000 : Chain :=
  ⟨⟨528484167442, 557256278016⟩, 20,
    [⟨⟨41803923403, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨234881852203, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨297272344276, 313456656384⟩, true, 16, 16⟩,
     ⟨⟨146635583995, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r56000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 528484167442 557256278016 :=
  path (face J) hinv route14r56000 (by decide +kernel)

/-- Row (2,14), `t = 56123 + 59049z`: buyer `529644941074 + 557256278016z`. -/
def route14r56123 : Chain :=
  ⟨⟨529644941074, 557256278016⟩, 20,
    [⟨⟨41895742411, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨440872972372, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨278989927858, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨66205617652, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨293915314891, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529644941074 557256278016 :=
  path (face J) hinv route14r56123 (by decide +kernel)

/-- Row (2,14), `t = 56339 + 59049z`: buyer `531683372818 + 557256278016z`. -/
def route14r56339 : Chain :=
  ⟨⟨531683372818, 557256278016⟩, 20,
    [⟨⟨295046499691, 309237645312⟩, true, 35, 35⟩], 20⟩

theorem row14r56339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 531683372818 557256278016 :=
  path (face J) hinv route14r56339 (by decide +kernel)

/-- Row (2,14), `t = 56402 + 59049z`: buyer `532277915410 + 557256278016z`. -/
def route14r56402 : Chain :=
  ⟨⟨532277915410, 557256278016⟩, 20,
    [⟨⟨449109491122, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨124611930811, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨147688214194, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨280376844436, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨295376428594, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 532277915410 557256278016 :=
  path (face J) hinv route14r56402 (by decide +kernel)

/-- Row (2,14), `t = 56489 + 59049z`: buyer `533098950418 + 557256278016z`. -/
def route14r56489 : Chain :=
  ⟨⟨533098950418, 557256278016⟩, 20,
    [⟨⟨20800690642, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨147916022347, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r56489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 533098950418 557256278016 :=
  path (face J) hinv route14r56489 (by decide +kernel)

/-- Row (2,14), `t = 56493 + 59049z`: buyer `533136699154 + 557256278016z`. -/
def route14r56493 : Chain :=
  ⟨⟨533136699154, 557256278016⟩, 20,
    [⟨⟨42171945931, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨93609735931, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨295852992571, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨23402433979, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨295852992562, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 533136699154 557256278016 :=
  path (face J) hinv route14r56493 (by decide +kernel)

/-- Row (2,14), `t = 56498 + 59049z`: buyer `533183885074 + 557256278016z`. -/
def route14r56498 : Chain :=
  ⟨⟨533183885074, 557256278016⟩, 20,
    [⟨⟨315960820786, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨73969794388, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨295879177396, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 533183885074 557256278016 :=
  path (face J) hinv route14r56498 (by decide +kernel)

/-- Row (2,14), `t = 56595 + 59049z`: buyer `534099291922 + 557256278016z`. -/
def route14r56595 : Chain :=
  ⟨⟨534099291922, 557256278016⟩, 20,
    [⟨⟨296387163163, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 534099291922 557256278016 :=
  path (face J) hinv route14r56595 (by decide +kernel)

/-- Row (2,14), `t = 56885 + 59049z`: buyer `536836075282 + 557256278016z`. -/
def route14r56885 : Chain :=
  ⟨⟨536836075282, 557256278016⟩, 20,
    [⟨⟨452955438514, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨188518566898, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨297905883499, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r56885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 536836075282 557256278016 :=
  path (face J) hinv route14r56885 (by decide +kernel)

/-- Row (2,14), `t = 56966 + 59049z`: buyer `537600487186 + 557256278016z`. -/
def route14r56966 : Chain :=
  ⟨⟨537600487186, 557256278016⟩, 20,
    [⟨⟨149165038891, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10488166795, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨377574005044, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨149165038900, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r56966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537600487186 557256278016 :=
  path (face J) hinv route14r56966 (by decide +kernel)

/-- Row (2,14), `t = 56978 + 59049z`: buyer `537713733394 + 557256278016z`. -/
def route14r56978 : Chain :=
  ⟨⟨537713733394, 557256278016⟩, 20,
    [⟨⟨503538054859, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨149196460699, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r56978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537713733394 557256278016 :=
  path (face J) hinv route14r56978 (by decide +kernel)

/-- Row (2,14), `t = 57057 + 59049z`: buyer `538459270930 + 557256278016z`. -/
def route14r57057 : Chain :=
  ⟨⟨538459270930, 557256278016⟩, 20,
    [⟨⟨252118103986, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨14006561428, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨149403320884, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r57057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 538459270930 557256278016 :=
  path (face J) hinv route14r57057 (by decide +kernel)

/-- Row (2,14), `t = 57078 + 59049z`: buyer `538657451794 + 557256278016z`. -/
def route14r57078 : Chain :=
  ⟨⟨538657451794, 557256278016⟩, 20,
    [⟨⟨42608646091, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨39900551986, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨84070298827, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨53200736020, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨298916618068, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 538657451794 557256278016 :=
  path (face J) hinv route14r57078 (by decide +kernel)

/-- Row (2,14), `t = 57169 + 59049z`: buyer `539516235538 + 557256278016z`. -/
def route14r57169 : Chain :=
  ⟨⟨539516235538, 557256278016⟩, 20,
    [⟨⟨299393182027, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨31576624660, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨126306498772, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨299393182036, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 539516235538 557256278016 :=
  path (face J) hinv route14r57169 (by decide +kernel)

/-- Row (2,14), `t = 57266 + 59049z`: buyer `540431642386 + 557256278016z`. -/
def route14r57266 : Chain :=
  ⟨⟨540431642386, 557256278016⟩, 20,
    [⟨⟨299901167794, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9371911474, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨299901167803, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540431642386 557256278016 :=
  path (face J) hinv route14r57266 (by decide +kernel)

/-- Row (2,14), `t = 57357 + 59049z`: buyer `541290426130 + 557256278016z`. -/
def route14r57357 : Chain :=
  ⟨⟨541290426130, 557256278016⟩, 20,
    [⟨⟨75094432939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨150188865931, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2505974194, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨300377731771, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 541290426130 557256278016 :=
  path (face J) hinv route14r57357 (by decide +kernel)

/-- Row (2,14), `t = 57374 + 59049z`: buyer `541450858258 + 557256278016z`. -/
def route14r57374 : Chain :=
  ⟨⟨541450858258, 557256278016⟩, 20,
    [⟨⟨95069560843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨300466760203, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 541450858258 557256278016 :=
  path (face J) hinv route14r57374 (by decide +kernel)

/-- Row (2,14), `t = 57465 + 59049z`: buyer `542309642002 + 557256278016z`. -/
def route14r57465 : Chain :=
  ⟨⟨542309642002, 557256278016⟩, 20,
    [⟨⟨150471662068, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨300943324171, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 542309642002 557256278016 :=
  path (face J) hinv route14r57465 (by decide +kernel)

/-- Row (2,14), `t = 57749 + 59049z`: buyer `544989802258 + 557256278016z`. -/
def route14r57749 : Chain :=
  ⟨⟨544989802258, 557256278016⟩, 20,
    [⟨⟨107652306619, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨75607655563, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15138605620, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨47845469611, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨302430622708, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r57749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 544989802258 557256278016 :=
  path (face J) hinv route14r57749 (by decide +kernel)

/-- Row (2,14), `t = 57854 + 59049z`: buyer `545980706578 + 557256278016z`. -/
def route14r57854 : Chain :=
  ⟨⟨545980706578, 557256278016⟩, 20,
    [⟨⟨42606633403, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨113617689076, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨151490252107, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨170426533618, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r57854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 545980706578 557256278016 :=
  path (face J) hinv route14r57854 (by decide +kernel)

/-- Row (2,14), `t = 58013 + 59049z`: buyer `547481218834 + 557256278016z`. -/
def route14r58013 : Chain :=
  ⟨⟨547481218834, 557256278016⟩, 20,
    [⟨⟨461937278386, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨341789829643, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨151906590955, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r58013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547481218834 557256278016 :=
  path (face J) hinv route14r58013 (by decide +kernel)

/-- Row (2,14), `t = 58028 + 59049z`: buyer `547622776594 + 557256278016z`. -/
def route14r58028 : Chain :=
  ⟨⟨547622776594, 557256278016⟩, 20,
    [⟨⟨303891736411, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r58028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547622776594 557256278016 :=
  path (face J) hinv route14r58028 (by decide +kernel)

/-- Row (2,14), `t = 58104 + 59049z`: buyer `548340002578 + 557256278016z`. -/
def route14r58104 : Chain :=
  ⟨⟨548340002578, 557256278016⟩, 20,
    [⟨⟨462661877170, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨342325964107, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨152144872939, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r58104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548340002578 557256278016 :=
  path (face J) hinv route14r58104 (by decide +kernel)

/-- Row (2,14), `t = 58109 + 59049z`: buyer `548387188498 + 557256278016z`. -/
def route14r58109 : Chain :=
  ⟨⟨548387188498, 557256278016⟩, 20,
    [⟨⟨162485092882, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨76078982674, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1692553051, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨96287462452, 97844723712⟩, false, 27, 27⟩], 20⟩

theorem row14r58109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548387188498 557256278016 :=
  path (face J) hinv route14r58109 (by decide +kernel)

/-- Row (2,14), `t = 58195 + 59049z`: buyer `549198786322 + 557256278016z`. -/
def route14r58195 : Chain :=
  ⟨⟨549198786322, 557256278016⟩, 20,
    [⟨⟨43442482123, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨61022087371, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨68649848299, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨274599393202, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨152383154923, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨192859930450, 195689447424⟩, false, 28, 28⟩], 20⟩

theorem row14r58195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 549198786322 557256278016 :=
  path (face J) hinv route14r58195 (by decide +kernel)

/-- Row (2,14), `t = 58266 + 59049z`: buyer `549868826386 + 557256278016z`. -/
def route14r58266 : Chain :=
  ⟨⟨549868826386, 557256278016⟩, 20,
    [⟨⟨43495483339, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨40731024178, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨152569067275, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨76284533620, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r58266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 549868826386 557256278016 :=
  path (face J) hinv route14r58266 (by decide +kernel)

/-- Row (2,14), `t = 58409 + 59049z`: buyer `551218343698 + 557256278016z`. -/
def route14r58409 : Chain :=
  ⟨⟨551218343698, 557256278016⟩, 20,
    [⟨⟨145176847723, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨305887020715, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r58409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551218343698 557256278016 :=
  path (face J) hinv route14r58409 (by decide +kernel)

/-- Row (2,14), `t = 58490 + 59049z`: buyer `551982755602 + 557256278016z`. -/
def route14r58490 : Chain :=
  ⟨⟨551982755602, 557256278016⟩, 20,
    [⟨⟨465735450034, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨172300058443, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨153155607499, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨54516815380, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨153155607508, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r58490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551982755602 557256278016 :=
  path (face J) hinv route14r58490 (by decide +kernel)

/-- Row (2,14), `t = 58619 + 59049z`: buyer `553200152338 + 557256278016z`. -/
def route14r58619 : Chain :=
  ⟨⟨553200152338, 557256278016⟩, 20,
    [⟨⟨306986783707, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨57560021947, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨518040197524, 521838526464⟩, false, 31, 31⟩], 20⟩

theorem row14r58619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 553200152338 557256278016 :=
  path (face J) hinv route14r58619 (by decide +kernel)

/-- Row (2,14), `t = 58649 + 59049z`: buyer `553483267858 + 557256278016z`. -/
def route14r58649 : Chain :=
  ⟨⟨553483267858, 557256278016⟩, 20,
    [⟨⟨467001507250, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨153571946356, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨230357919538, 231928233984⟩, false, 33, 33⟩], 20⟩

theorem row14r58649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 553483267858 557256278016 :=
  path (face J) hinv route14r58649 (by decide +kernel)

/-- Row (2,14), `t = 58779 + 59049z`: buyer `554710101778 + 557256278016z`. -/
def route14r58779 : Chain :=
  ⟨⟨554710101778, 557256278016⟩, 20,
    [⟨⟨43878435787, 44079842304⟩, true, 10, 10⟩,
     ⟨⟨41089637170, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3043676827, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨307824698386, 309237645312⟩, false, 35, 35⟩], 20⟩

theorem row14r58779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 554710101778 557256278016 :=
  path (face J) hinv route14r58779 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row14
