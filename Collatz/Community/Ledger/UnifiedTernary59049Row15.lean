import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,15): 492 new classes

Formalizes the 492 new exact face-price Bottom-helper paths of
n-c0a4c753d3 on row (2,15) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 492 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 4173 mod-19683 classes,
whose 12519 lifts are excluded; no parent mod 19683 has all three lifts paid
by separate certificates without a mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,15), `t = 38 + 59049z`: buyer `723808018 + 1114512556032z`. -/
def route15r38 : Chain :=
  ⟨⟨723808018, 1114512556032⟩, 21,
    [⟨⟨401662036, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨401662027, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r38_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 723808018 1114512556032 :=
  path (face J) hinv route15r38 (by decide +kernel)

/-- Row (2,15), `t = 92 + 59049z`: buyer `1743023890 + 1114512556032z`. -/
def route15r92 : Chain :=
  ⟨⟨1743023890, 1114512556032⟩, 21,
    [⟨⟨172150507, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨967254427, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r92_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1743023890 1114512556032 :=
  path (face J) hinv route15r92 (by decide +kernel)

/-- Row (2,15), `t = 102 + 59049z`: buyer `1931767570 + 1114512556032z`. -/
def route15r102 : Chain :=
  ⟨⟨1931767570, 1114512556032⟩, 21,
    [⟨⟨508778290, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨535996891, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1607990644, 927712935936⟩, false, 35, 35⟩], 21⟩

theorem row15r102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1931767570 1114512556032 :=
  path (face J) hinv route15r102 (by decide +kernel)

/-- Row (2,15), `t = 180 + 59049z`: buyer `3403968274 + 1114512556032z`. -/
def route15r180 : Chain :=
  ⟨⟨3403968274, 1114512556032⟩, 21,
    [⟨⟨672388795, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨31518226, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1888960564, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3403968274 1114512556032 :=
  path (face J) hinv route15r180 (by decide +kernel)

/-- Row (2,15), `t = 274 + 59049z`: buyer `5178158866 + 1114512556032z`. -/
def route15r274 : Chain :=
  ⟨⟨5178158866, 1114512556032⟩, 21,
    [⟨⟨2873510299, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5178158866 1114512556032 :=
  path (face J) hinv route15r274 (by decide +kernel)

/-- Row (2,15), `t = 414 + 59049z`: buyer `7820570386 + 1114512556032z`. -/
def route15r414 : Chain :=
  ⟨⟨7820570386, 1114512556032⟩, 21,
    [⟨⟨2746318267, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨3661757362, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨2169930484, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7820570386 1114512556032 :=
  path (face J) hinv route15r414 (by decide +kernel)

/-- Row (2,15), `t = 420 + 59049z`: buyer `7933816594 + 1114512556032z`. -/
def route15r420 : Chain :=
  ⟨⟨7933816594, 1114512556032⟩, 21,
    [⟨⟨5572172971, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨2201352283, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7933816594 1114512556032 :=
  path (face J) hinv route15r420 (by decide +kernel)

/-- Row (2,15), `t = 470 + 59049z`: buyer `8877534994 + 1114512556032z`. -/
def route15r470 : Chain :=
  ⟨⟨8877534994, 1114512556032⟩, 21,
    [⟨⟨5542201387, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨2463200434, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨4926401236, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8877534994 1114512556032 :=
  path (face J) hinv route15r470 (by decide +kernel)

/-- Row (2,15), `t = 528 + 59049z`: buyer `9972248338 + 1114512556032z`. -/
def route15r528 : Chain :=
  ⟨⟨9972248338, 1114512556032⟩, 21,
    [⟨⟨2766944683, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9972248338 1114512556032 :=
  path (face J) hinv route15r528 (by decide +kernel)

/-- Row (2,15), `t = 591 + 59049z`: buyer `11161333522 + 1114512556032z`. -/
def route15r591 : Chain :=
  ⟨⟨11161333522, 1114512556032⟩, 21,
    [⟨⟨9417375154, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨9290620747, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨3096873595, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨3096873586, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11161333522 1114512556032 :=
  path (face J) hinv route15r591 (by decide +kernel)

/-- Row (2,15), `t = 655 + 59049z`: buyer `12369293074 + 1114512556032z`. -/
def route15r655 : Chain :=
  ⟨⟨12369293074, 1114512556032⟩, 21,
    [⟨⟨2171837467, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6864078907, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12369293074 1114512556032 :=
  path (face J) hinv route15r655 (by decide +kernel)

/-- Row (2,15), `t = 942 + 59049z`: buyer `17786236690 + 1114512556032z`. -/
def route15r942 : Chain :=
  ⟨⟨17786236690, 1114512556032⟩, 21,
    [⟨⟨3122960626, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3701286667, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨7402573396, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨9870097780, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17786236690 1114512556032 :=
  path (face J) hinv route15r942 (by decide +kernel)

/-- Row (2,15), `t = 1064 + 59049z`: buyer `20088909586 + 1114512556032z`. -/
def route15r1064 : Chain :=
  ⟨⟨20088909586, 1114512556032⟩, 21,
    [⟨⟨12541407346, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨43546555, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2786979412, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r1064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20088909586 1114512556032 :=
  path (face J) hinv route15r1064 (by decide +kernel)

/-- Row (2,15), `t = 1091 + 59049z`: buyer `20598517522 + 1114512556032z`. -/
def route15r1091 : Chain :=
  ⟨⟨20598517522, 1114512556032⟩, 21,
    [⟨⟨5715356923, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r1091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20598517522 1114512556032 :=
  path (face J) hinv route15r1091 (by decide +kernel)

/-- Row (2,15), `t = 1176 + 59049z`: buyer `22202838802 + 1114512556032z`. -/
def route15r1176 : Chain :=
  ⟨⟨22202838802, 1114512556032⟩, 21,
    [⟨⟨1756279243, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨9240748651, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨6578618923, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨7796881684, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6160499092, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22202838802 1114512556032 :=
  path (face J) hinv route15r1176 (by decide +kernel)

/-- Row (2,15), `t = 1275 + 59049z`: buyer `24071401234 + 1114512556032z`. -/
def route15r1275 : Chain :=
  ⟨⟨24071401234, 1114512556032⟩, 21,
    [⟨⟨6339792916, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨13357917586, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r1275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24071401234 1114512556032 :=
  path (face J) hinv route15r1275 (by decide +kernel)

/-- Row (2,15), `t = 1455 + 59049z`: buyer `27468787474 + 1114512556032z`. -/
def route15r1455 : Chain :=
  ⟨⟨27468787474, 1114512556032⟩, 21,
    [⟨⟨23176789426, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨3617288884, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6430735819, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨7621612795, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27468787474 1114512556032 :=
  path (face J) hinv route15r1455 (by decide +kernel)

/-- Row (2,15), `t = 1616 + 59049z`: buyer `30507560722 + 1114512556032z`. -/
def route15r1616 : Chain :=
  ⟨⟨30507560722, 1114512556032⟩, 21,
    [⟨⟨16929528859, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r1616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30507560722 1114512556032 :=
  path (face J) hinv route15r1616 (by decide +kernel)

/-- Row (2,15), `t = 1656 + 59049z`: buyer `31262535442 + 1114512556032z`. -/
def route15r1656 : Chain :=
  ⟨⟨31262535442, 1114512556032⟩, 21,
    [⟨⟨2472915403, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨3907816939, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨15631267762, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨7318892683, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨17348486194, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r1656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31262535442 1114512556032 :=
  path (face J) hinv route15r1656 (by decide +kernel)

/-- Row (2,15), `t = 1815 + 59049z`: buyer `34263559954 + 1114512556032z`. -/
def route15r1815 : Chain :=
  ⟨⟨34263559954, 1114512556032⟩, 21,
    [⟨⟨19013841595, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r1815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34263559954 1114512556032 :=
  path (face J) hinv route15r1815 (by decide +kernel)

/-- Row (2,15), `t = 1938 + 59049z`: buyer `36585107218 + 1114512556032z`. -/
def route15r1938 : Chain :=
  ⟨⟨36585107218, 1114512556032⟩, 21,
    [⟨⟨2893939147, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨4573138411, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨18292553650, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨2854987723, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7613300980, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨12847445515, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨10151067700, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r1938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36585107218 1114512556032 :=
  path (face J) hinv route15r1938 (by decide +kernel)

/-- Row (2,15), `t = 1994 + 59049z`: buyer `37642071826 + 1114512556032z`. -/
def route15r1994 : Chain :=
  ⟨⟨37642071826, 1114512556032⟩, 21,
    [⟨⟨20888675659, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨31333012660, 927712935936⟩, false, 35, 35⟩,
     ⟨⟨5874939604, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨20888675668, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r1994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37642071826 1114512556032 :=
  path (face J) hinv route15r1994 (by decide +kernel)

/-- Row (2,15), `t = 2088 + 59049z`: buyer `39416262418 + 1114512556032z`. -/
def route15r2088 : Chain :=
  ⟨⟨39416262418, 1114512556032⟩, 21,
    [⟨⟨13841650450, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨21873225403, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r2088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39416262418 1114512556032 :=
  path (face J) hinv route15r2088 (by decide +kernel)

/-- Row (2,15), `t = 2142 + 59049z`: buyer `40435478290 + 1114512556032z`. -/
def route15r2142 : Chain :=
  ⟨⟨40435478290, 1114512556032⟩, 21,
    [⟨⟨11980882450, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨16829113339, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨15974509780, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨16829113483, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨22438817803, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r2142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40435478290 1114512556032 :=
  path (face J) hinv route15r2142 (by decide +kernel)

/-- Row (2,15), `t = 2418 + 59049z`: buyer `45644803858 + 1114512556032z`. -/
def route15r2418 : Chain :=
  ⟨⟨45644803858, 1114512556032⟩, 21,
    [⟨⟨16028902315, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6332405851, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r2418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45644803858 1114512556032 :=
  path (face J) hinv route15r2418 (by decide +kernel)

/-- Row (2,15), `t = 2469 + 59049z`: buyer `46607396626 + 1114512556032z`. -/
def route15r2469 : Chain :=
  ⟨⟨46607396626, 1114512556032⟩, 21,
    [⟨⟨3686717899, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨20714398507, 495338913792⟩, false, 23, 23⟩,
     ⟨⟨19662495508, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨25863794011, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r2469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46607396626 1114512556032 :=
  path (face J) hinv route15r2469 (by decide +kernel)

/-- Row (2,15), `t = 2760 + 59049z`: buyer `52099837714 + 1114512556032z`. -/
def route15r2760 : Chain :=
  ⟨⟨52099837714, 1114512556032⟩, 21,
    [⟨⟨21683781460, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨7227927163, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨48788508466, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨7227927154, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r2760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52099837714 1114512556032 :=
  path (face J) hinv route15r2760 (by decide +kernel)

/-- Row (2,15), `t = 2805 + 59049z`: buyer `52949184274 + 1114512556032z`. -/
def route15r2805 : Chain :=
  ⟨⟨52949184274, 1114512556032⟩, 21,
    [⟨⟨4188363211, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨7345758907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1743183028, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1836439723, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨44074553428, 927712935936⟩, false, 35, 35⟩], 21⟩

theorem row15r2805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52949184274 1114512556032 :=
  path (face J) hinv route15r2805 (by decide +kernel)

/-- Row (2,15), `t = 2888 + 59049z`: buyer `54515756818 + 1114512556032z`. -/
def route15r2888 : Chain :=
  ⟨⟨54515756818, 1114512556032⟩, 21,
    [⟨⟨4312281547, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨19144079218, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨15126186043, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r2888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54515756818 1114512556032 :=
  path (face J) hinv route15r2888 (by decide +kernel)

/-- Row (2,15), `t = 2904 + 59049z`: buyer `54817746706 + 1114512556032z`. -/
def route15r2904 : Chain :=
  ⟨⟨54817746706, 1114512556032⟩, 21,
    [⟨⟨4336169419, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨10828196884, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨3609398962, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨30419955019, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r2904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54817746706 1114512556032 :=
  path (face J) hinv route15r2904 (by decide +kernel)

/-- Row (2,15), `t = 3089 + 59049z`: buyer `58309504786 + 1114512556032z`. -/
def route15r3089 : Chain :=
  ⟨⟨58309504786, 1114512556032⟩, 21,
    [⟨⟨5758963435, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨54603505396, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨32357632690, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r3089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58309504786 1114512556032 :=
  path (face J) hinv route15r3089 (by decide +kernel)

/-- Row (2,15), `t = 3194 + 59049z`: buyer `60291313426 + 1114512556032z`. -/
def route15r3194 : Chain :=
  ⟨⟨60291313426, 1114512556032⟩, 21,
    [⟨⟨11909395243, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨33457395691, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r3194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60291313426 1114512556032 :=
  path (face J) hinv route15r3194 (by decide +kernel)

/-- Row (2,15), `t = 3462 + 59049z`: buyer `65349644050 + 1114512556032z`. -/
def route15r3462 : Chain :=
  ⟨⟨65349644050, 1114512556032⟩, 21,
    [⟨⟨17211428884, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨4533051250, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18132204916, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65349644050 1114512556032 :=
  path (face J) hinv route15r3462 (by decide +kernel)

/-- Row (2,15), `t = 3548 + 59049z`: buyer `66972839698 + 1114512556032z`. -/
def route15r3548 : Chain :=
  ⟨⟨66972839698, 1114512556032⟩, 21,
    [⟨⟨4645646011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18582584050, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66972839698 1114512556032 :=
  path (face J) hinv route15r3548 (by decide +kernel)

/-- Row (2,15), `t = 3849 + 59049z`: buyer `72654024466 + 1114512556032z`. -/
def route15r3849 : Chain :=
  ⟨⟨72654024466, 1114512556032⟩, 21,
    [⟨⟨5747046859, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨34018162354, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨20158911019, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r3849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72654024466 1114512556032 :=
  path (face J) hinv route15r3849 (by decide +kernel)

/-- Row (2,15), `t = 3942 + 59049z`: buyer `74409340690 + 1114512556032z`. -/
def route15r3942 : Chain :=
  ⟨⟨74409340690, 1114512556032⟩, 21,
    [⟨⟨44094424114, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨31391440660, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨19597521835, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨41291897842, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r3942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74409340690 1114512556032 :=
  path (face J) hinv route15r3942 (by decide +kernel)

/-- Row (2,15), `t = 4323 + 59049z`: buyer `81600474898 + 1114512556032z`. -/
def route15r4323 : Chain :=
  ⟨⟨81600474898, 1114512556032⟩, 21,
    [⟨⟨6367846843, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨45282466450, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨25471387378, 347892350976⟩, false, 32, 32⟩], 21⟩

theorem row15r4323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81600474898 1114512556032 :=
  path (face J) hinv route15r4323 (by decide +kernel)

/-- Row (2,15), `t = 4412 + 59049z`: buyer `83280293650 + 1114512556032z`. -/
def route15r4412 : Chain :=
  ⟨⟨83280293650, 1114512556032⟩, 21,
    [⟨⟨6587601355, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨10410036715, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨3084455323, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨10410036724, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨23107323259, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83280293650 1114512556032 :=
  path (face J) hinv route15r4412 (by decide +kernel)

/-- Row (2,15), `t = 4488 + 59049z`: buyer `84714745618 + 1114512556032z`. -/
def route15r4488 : Chain :=
  ⟨⟨84714745618, 1114512556032⟩, 21,
    [⟨⟨44623405099, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨70515998299, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨11752666363, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r4488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84714745618 1114512556032 :=
  path (face J) hinv route15r4488 (by decide +kernel)

/-- Row (2,15), `t = 4664 + 59049z`: buyer `88036634386 + 1114512556032z`. -/
def route15r4664 : Chain :=
  ⟨⟨88036634386, 1114512556032⟩, 21,
    [⟨⟨48854077723, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r4664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88036634386 1114512556032 :=
  path (face J) hinv route15r4664 (by decide +kernel)

/-- Row (2,15), `t = 4895 + 59049z`: buyer `92396613394 + 1114512556032z`. -/
def route15r4895 : Chain :=
  ⟨⟨92396613394, 1114512556032⟩, 21,
    [⟨⟨4055818420, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨25636778164, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r4895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92396613394 1114512556032 :=
  path (face J) hinv route15r4895 (by decide +kernel)

/-- Row (2,15), `t = 5244 + 59049z`: buyer `98983767826 + 1114512556032z`. -/
def route15r5244 : Chain :=
  ⟨⟨98983767826, 1114512556032⟩, 21,
    [⟨⟨7829770699, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨12372970987, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨49491883954, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨54928959067, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r5244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98983767826 1114512556032 :=
  path (face J) hinv route15r5244 (by decide +kernel)

/-- Row (2,15), `t = 5298 + 59049z`: buyer `100002983698 + 1114512556032z`. -/
def route15r5298 : Chain :=
  ⟨⟨100002983698, 1114512556032⟩, 21,
    [⟨⟨55494551467, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r5298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100002983698 1114512556032 :=
  path (face J) hinv route15r5298 (by decide +kernel)

/-- Row (2,15), `t = 5301 + 59049z`: buyer `100059606802 + 1114512556032z`. -/
def route15r5301 : Chain :=
  ⟨⟨100059606802, 1114512556032⟩, 21,
    [⟨⟨55525973266, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r5301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100059606802 1114512556032 :=
  path (face J) hinv route15r5301 (by decide +kernel)

/-- Row (2,15), `t = 5332 + 59049z`: buyer `100644712210 + 1114512556032z`. -/
def route15r5332 : Chain :=
  ⟨⟨100644712210, 1114512556032⟩, 21,
    [⟨⟨23561999380, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨55850665204, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100644712210 1114512556032 :=
  path (face J) hinv route15r5332 (by decide +kernel)

/-- Row (2,15), `t = 5375 + 59049z`: buyer `101456310034 + 1114512556032z`. -/
def route15r5375 : Chain :=
  ⟨⟨101456310034, 1114512556032⟩, 21,
    [⟨⟨8025352651, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨71256009259, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨56301044338, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101456310034 1114512556032 :=
  path (face J) hinv route15r5375 (by decide +kernel)

/-- Row (2,15), `t = 5571 + 59049z`: buyer `105155686162 + 1114512556032z`. -/
def route15r5571 : Chain :=
  ⟨⟨105155686162, 1114512556032⟩, 21,
    [⟨⟨7294241908, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9231774859, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨58353935275, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105155686162 1114512556032 :=
  path (face J) hinv route15r5571 (by decide +kernel)

/-- Row (2,15), `t = 5622 + 59049z`: buyer `106118278930 + 1114512556032z`. -/
def route15r5622 : Chain :=
  ⟨⟨106118278930, 1114512556032⟩, 21,
    [⟨⟨8394121675, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨33124559563, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨44166079378, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨5520759931, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨58888105876, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106118278930 1114512556032 :=
  path (face J) hinv route15r5622 (by decide +kernel)

/-- Row (2,15), `t = 5756 + 59049z`: buyer `108647444242 + 1114512556032z`. -/
def route15r5756 : Chain :=
  ⟨⟨108647444242, 1114512556032⟩, 21,
    [⟨⟨57229929460, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨45835640596, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨60291612946, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108647444242 1114512556032 :=
  path (face J) hinv route15r5756 (by decide +kernel)

/-- Row (2,15), `t = 5952 + 59049z`: buyer `112346820370 + 1114512556032z`. -/
def route15r5952 : Chain :=
  ⟨⟨112346820370, 1114512556032⟩, 21,
    [⟨⟨8767195858, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨62344503883, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r5952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112346820370 1114512556032 :=
  path (face J) hinv route15r5952 (by decide +kernel)

/-- Row (2,15), `t = 5955 + 59049z`: buyer `112403443474 + 1114512556032z`. -/
def route15r5955 : Chain :=
  ⟨⟨112403443474, 1114512556032⟩, 21,
    [⟨⟨94840405426, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨15593981419, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r5955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112403443474 1114512556032 :=
  path (face J) hinv route15r5955 (by decide +kernel)

/-- Row (2,15), `t = 6185 + 59049z`: buyer `116744548114 + 1114512556032z`. -/
def route15r6185 : Chain :=
  ⟨⟨116744548114, 1114512556032⟩, 21,
    [⟨⟨64784930347, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2882581435, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨64784930635, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨64784930356, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r6185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116744548114 1114512556032 :=
  path (face J) hinv route15r6185 (by decide +kernel)

/-- Row (2,15), `t = 6243 + 59049z`: buyer `117839261458 + 1114512556032z`. -/
def route15r6243 : Chain :=
  ⟨⟨117839261458, 1114512556032⟩, 21,
    [⟨⟨32696209243, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r6243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117839261458 1114512556032 :=
  path (face J) hinv route15r6243 (by decide +kernel)

/-- Row (2,15), `t = 6333 + 59049z`: buyer `119537954578 + 1114512556032z`. -/
def route15r6333 : Chain :=
  ⟨⟨119537954578, 1114512556032⟩, 21,
    [⟨⟨62966494612, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨24875652043, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨66335072491, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r6333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119537954578 1114512556032 :=
  path (face J) hinv route15r6333 (by decide +kernel)

/-- Row (2,15), `t = 6367 + 59049z`: buyer `120179683090 + 1114512556032z`. -/
def route15r6367 : Chain :=
  ⟨⟨120179683090, 1114512556032⟩, 21,
    [⟨⟨106826384971, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨50018389579, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨781537339, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨66691186228, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r6367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120179683090 1114512556032 :=
  path (face J) hinv route15r6367 (by decide +kernel)

/-- Row (2,15), `t = 6414 + 59049z`: buyer `121066778386 + 1114512556032z`. -/
def route15r6414 : Chain :=
  ⟨⟨121066778386, 1114512556032⟩, 21,
    [⟨⟨9576571339, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨15133347307, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨60533389234, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨15942950164, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨33591730546, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121066778386 1114512556032 :=
  path (face J) hinv route15r6414 (by decide +kernel)

/-- Row (2,15), `t = 6516 + 59049z`: buyer `122991963922 + 1114512556032z`. -/
def route15r6516 : Chain :=
  ⟨⟨122991963922, 1114512556032⟩, 21,
    [⟨⟨36442063378, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨34125901138, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨19195819156, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34125901147, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122991963922 1114512556032 :=
  path (face J) hinv route15r6516 (by decide +kernel)

/-- Row (2,15), `t = 6899 + 59049z`: buyer `130220846866 + 1114512556032z`. -/
def route15r6899 : Chain :=
  ⟨⟨130220846866, 1114512556032⟩, 21,
    [⟨⟨45729131410, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨72263318770, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r6899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130220846866 1114512556032 :=
  path (face J) hinv route15r6899 (by decide +kernel)

/-- Row (2,15), `t = 6999 + 59049z`: buyer `132108283666 + 1114512556032z`. -/
def route15r6999 : Chain :=
  ⟨⟨132108283666, 1114512556032⟩, 21,
    [⟨⟨92783870011, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨46391935051, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨36655356052, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r6999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132108283666 1114512556032 :=
  path (face J) hinv route15r6999 (by decide +kernel)

/-- Row (2,15), `t = 7004 + 59049z`: buyer `132202655506 + 1114512556032z`. -/
def route15r7004 : Chain :=
  ⟨⟨132202655506, 1114512556032⟩, 21,
    [⟨⟨2579170843, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨73363081771, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r7004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132202655506 1114512556032 :=
  path (face J) hinv route15r7004 (by decide +kernel)

/-- Row (2,15), `t = 7267 + 59049z`: buyer `137166614290 + 1114512556032z`. -/
def route15r7267 : Chain :=
  ⟨⟨137166614290, 1114512556032⟩, 21,
    [⟨⟨121925879371, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨57867165460, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨28933582708, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨54189279730, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨38058863122, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r7267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137166614290 1114512556032 :=
  path (face J) hinv route15r7267 (by decide +kernel)

/-- Row (2,15), `t = 7527 + 59049z`: buyer `142073949970 + 1114512556032z`. -/
def route15r7527 : Chain :=
  ⟨⟨142073949970, 1114512556032⟩, 21,
    [⟨⟨11238271435, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨17759243755, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨71036975026, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨22174016779, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨78840948916, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r7527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142073949970 1114512556032 :=
  path (face J) hinv route15r7527 (by decide +kernel)

/-- Row (2,15), `t = 7767 + 59049z`: buyer `146603798290 + 1114512556032z`. -/
def route15r7767 : Chain :=
  ⟨⟨146603798290, 1114512556032⟩, 21,
    [⟨⟨77223399922, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨40677346459, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r7767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146603798290 1114512556032 :=
  path (face J) hinv route15r7767 (by decide +kernel)

/-- Row (2,15), `t = 7908 + 59049z`: buyer `149265084178 + 1114512556032z`. -/
def route15r7908 : Chain :=
  ⟨⟨149265084178, 1114512556032⟩, 21,
    [⟨⟨82831517515, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨82831517524, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r7908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149265084178 1114512556032 :=
  path (face J) hinv route15r7908 (by decide +kernel)

/-- Row (2,15), `t = 8057 + 59049z`: buyer `152077365010 + 1114512556032z`. -/
def route15r8057 : Chain :=
  ⟨⟨152077365010, 1114512556032⟩, 21,
    [⟨⟨42196066795, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r8057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152077365010 1114512556032 :=
  path (face J) hinv route15r8057 (by decide +kernel)

/-- Row (2,15), `t = 8241 + 59049z`: buyer `155550248722 + 1114512556032z`. -/
def route15r8241 : Chain :=
  ⟨⟨155550248722, 1114512556032⟩, 21,
    [⟨⟨12304267723, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨19443781099, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨77775124402, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨32369751442, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨86319337330, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r8241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155550248722 1114512556032 :=
  path (face J) hinv route15r8241 (by decide +kernel)

/-- Row (2,15), `t = 8383 + 59049z`: buyer `158230408978 + 1114512556032z`. -/
def route15r8383 : Chain :=
  ⟨⟨158230408978, 1114512556032⟩, 21,
    [⟨⟨87806635867, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r8383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158230408978 1114512556032 :=
  path (face J) hinv route15r8383 (by decide +kernel)

/-- Row (2,15), `t = 8502 + 59049z`: buyer `160476458770 + 1114512556032z`. -/
def route15r8502 : Chain :=
  ⟨⟨160476458770, 1114512556032⟩, 21,
    [⟨⟨135402012082, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨21132702388, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨22263258484, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r8502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160476458770 1114512556032 :=
  path (face J) hinv route15r8502 (by decide +kernel)

/-- Row (2,15), `t = 8523 + 59049z`: buyer `160872820498 + 1114512556032z`. -/
def route15r8523 : Chain :=
  ⟨⟨160872820498, 1114512556032⟩, 21,
    [⟨⟨31777347259, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨33477369787, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨44636493268, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r8523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160872820498 1114512556032 :=
  path (face J) hinv route15r8523 (by decide +kernel)

/-- Row (2,15), `t = 8579 + 59049z`: buyer `161929785106 + 1114512556032z`. -/
def route15r8579 : Chain :=
  ⟨⟨161929785106, 1114512556032⟩, 21,
    [⟨⟨50545983826, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨31986130420, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨89859526804, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r8579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161929785106 1114512556032 :=
  path (face J) hinv route15r8579 (by decide +kernel)

/-- Row (2,15), `t = 8963 + 59049z`: buyer `169177542418 + 1114512556032z`. -/
def route15r8963 : Chain :=
  ⟨⟨169177542418, 1114512556032⟩, 21,
    [⟨⟨93881517211, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r8963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169177542418 1114512556032 :=
  path (face J) hinv route15r8963 (by decide +kernel)

/-- Row (2,15), `t = 9051 + 59049z`: buyer `170838486802 + 1114512556032z`. -/
def route15r9051 : Chain :=
  ⟨⟨170838486802, 1114512556032⟩, 21,
    [⟨⟨59992664788, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨94803223348, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170838486802 1114512556032 :=
  path (face J) hinv route15r9051 (by decide +kernel)

/-- Row (2,15), `t = 9054 + 59049z`: buyer `170895109906 + 1114512556032z`. -/
def route15r9054 : Chain :=
  ⟨⟨170895109906, 1114512556032⟩, 21,
    [⟨⟨94834645138, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨94834645147, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170895109906 1114512556032 :=
  path (face J) hinv route15r9054 (by decide +kernel)

/-- Row (2,15), `t = 9285 + 59049z`: buyer `175255088914 + 1114512556032z`. -/
def route15r9285 : Chain :=
  ⟨⟨175255088914, 1114512556032⟩, 21,
    [⟨⟨13862951371, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨21906886123, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨87627544498, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨82058166955, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨48627061876, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175255088914 1114512556032 :=
  path (face J) hinv route15r9285 (by decide +kernel)

/-- Row (2,15), `t = 9290 + 59049z`: buyer `175349460754 + 1114512556032z`. -/
def route15r9290 : Chain :=
  ⟨⟨175349460754, 1114512556032⟩, 21,
    [⟨⟨97306493419, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175349460754 1114512556032 :=
  path (face J) hinv route15r9290 (by decide +kernel)

/-- Row (2,15), `t = 9341 + 59049z`: buyer `176312053522 + 1114512556032z`. -/
def route15r9341 : Chain :=
  ⟨⟨176312053522, 1114512556032⟩, 21,
    [⟨⟨46436096395, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨41276530162, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨97840664020, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176312053522 1114512556032 :=
  path (face J) hinv route15r9341 (by decide +kernel)

/-- Row (2,15), `t = 9462 + 59049z`: buyer `178595852050 + 1114512556032z`. -/
def route15r9462 : Chain :=
  ⟨⟨178595852050, 1114512556032⟩, 21,
    [⟨⟨12388501243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35278193035, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨31358393812, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨49554004978, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r9462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178595852050 1114512556032 :=
  path (face J) hinv route15r9462 (by decide +kernel)

/-- Row (2,15), `t = 9600 + 59049z`: buyer `181200514834 + 1114512556032z`. -/
def route15r9600 : Chain :=
  ⟨⟨181200514834, 1114512556032⟩, 21,
    [⟨⟨152887934386, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨12569176594, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨28280647243, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨100553412754, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r9600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181200514834 1114512556032 :=
  path (face J) hinv route15r9600 (by decide +kernel)

/-- Row (2,15), `t = 9722 + 59049z`: buyer `183503187730 + 1114512556032z`. -/
def route15r9722 : Chain :=
  ⟨⟨183503187730, 1114512556032⟩, 21,
    [⟨⟨14515388875, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨38186712244, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨6364452043, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨101831232628, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183503187730 1114512556032 :=
  path (face J) hinv route15r9722 (by decide +kernel)

/-- Row (2,15), `t = 9765 + 59049z`: buyer `184314785554 + 1114512556032z`. -/
def route15r9765 : Chain :=
  ⟨⟨184314785554, 1114512556032⟩, 21,
    [⟨⟨155515600306, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨25570402939, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨102281611762, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184314785554 1114512556032 :=
  path (face J) hinv route15r9765 (by decide +kernel)

/-- Row (2,15), `t = 9816 + 59049z`: buyer `185277378322 + 1114512556032z`. -/
def route15r9816 : Chain :=
  ⟨⟨185277378322, 1114512556032⟩, 21,
    [⟨⟨115667755147, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨762458347, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨102815782363, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185277378322 1114512556032 :=
  path (face J) hinv route15r9816 (by decide +kernel)

/-- Row (2,15), `t = 9870 + 59049z`: buyer `186296594194 + 1114512556032z`. -/
def route15r9870 : Chain :=
  ⟨⟨186296594194, 1114512556032⟩, 21,
    [⟨⟨14736351691, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨36799327252, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨25845343732, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨103381374763, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r9870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186296594194 1114512556032 :=
  path (face J) hinv route15r9870 (by decide +kernel)

/-- Row (2,15), `t = 9961 + 59049z`: buyer `188014161682 + 1114512556032z`. -/
def route15r9961 : Chain :=
  ⟨⟨188014161682, 1114512556032⟩, 21,
    [⟨⟨14872213963, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨66024177499, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨79318474516, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨104334502699, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨66024177490, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r9961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188014161682 1114512556032 :=
  path (face J) hinv route15r9961 (by decide +kernel)

/-- Row (2,15), `t = 10326 + 59049z`: buyer `194903306002 + 1114512556032z`. -/
def route15r10326 : Chain :=
  ⟨⟨194903306002, 1114512556032⟩, 21,
    [⟨⟨68443410610, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨45628940404, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨54078744187, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194903306002 1114512556032 :=
  path (face J) hinv route15r10326 (by decide +kernel)

/-- Row (2,15), `t = 10527 + 59049z`: buyer `198697053970 + 1114512556032z`. -/
def route15r10527 : Chain :=
  ⟨⟨198697053970, 1114512556032⟩, 21,
    [⟨⟨15717247435, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨24837131755, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨99348527026, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨10337132683, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨110262748978, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r10527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198697053970 1114512556032 :=
  path (face J) hinv route15r10527 (by decide +kernel)

/-- Row (2,15), `t = 10578 + 59049z`: buyer `199659646738 + 1114512556032z`. -/
def route15r10578 : Chain :=
  ⟨⟨199659646738, 1114512556032⟩, 21,
    [⟨⟨110796919579, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r10578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199659646738 1114512556032 :=
  path (face J) hinv route15r10578 (by decide +kernel)

/-- Row (2,15), `t = 10690 + 59049z`: buyer `201773575954 + 1114512556032z`. -/
def route15r10690 : Chain :=
  ⟨⟨201773575954, 1114512556032⟩, 21,
    [⟨⟨170246454706, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨47237343796, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨55985000059, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨70856015698, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r10690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201773575954 1114512556032 :=
  path (face J) hinv route15r10690 (by decide +kernel)

/-- Row (2,15), `t = 10865 + 59049z`: buyer `205076590354 + 1114512556032z`. -/
def route15r10865 : Chain :=
  ⟨⟨205076590354, 1114512556032⟩, 21,
    [⟨⟨20254478059, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13502985355, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨113802938452, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r10865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205076590354 1114512556032 :=
  path (face J) hinv route15r10865 (by decide +kernel)

/-- Row (2,15), `t = 10959 + 59049z`: buyer `206850780946 + 1114512556032z`. -/
def route15r10959 : Chain :=
  ⟨⟨206850780946, 1114512556032⟩, 21,
    [⟨⟨64567962100, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨129135924244, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨145277914546, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨114787488187, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r10959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206850780946 1114512556032 :=
  path (face J) hinv route15r10959 (by decide +kernel)

/-- Row (2,15), `t = 10997 + 59049z`: buyer `207568006930 + 1114512556032z`. -/
def route15r10997 : Chain :=
  ⟨⟨207568006930, 1114512556032⟩, 21,
    [⟨⟨57592748827, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r10997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207568006930 1114512556032 :=
  path (face J) hinv route15r10997 (by decide +kernel)

/-- Row (2,15), `t = 11104 + 59049z`: buyer `209587564306 + 1114512556032z`. -/
def route15r11104 : Chain :=
  ⟨⟨209587564306, 1114512556032⟩, 21,
    [⟨⟨24533340859, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨9200002834, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨116306208523, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨98133363442, 521838526464⟩, false, 31, 31⟩], 21⟩

theorem row15r11104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209587564306 1114512556032 :=
  path (face J) hinv route15r11104 (by decide +kernel)

/-- Row (2,15), `t = 11378 + 59049z`: buyer `214759141138 + 1114512556032z`. -/
def route15r11378 : Chain :=
  ⟨⟨214759141138, 1114512556032⟩, 21,
    [⟨⟨14140519579, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨37708052212, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨59588033131, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214759141138 1114512556032 :=
  path (face J) hinv route15r11378 (by decide +kernel)

/-- Row (2,15), `t = 11459 + 59049z`: buyer `216287964946 + 1114512556032z`. -/
def route15r11459 : Chain :=
  ⟨⟨216287964946, 1114512556032⟩, 21,
    [⟨⟨135027511723, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨151905950866, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨5626146322, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨30006113716, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r11459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216287964946 1114512556032 :=
  path (face J) hinv route15r11459 (by decide +kernel)

/-- Row (2,15), `t = 11571 + 59049z`: buyer `218401894162 + 1114512556032z`. -/
def route15r11571 : Chain :=
  ⟨⟨218401894162, 1114512556032⟩, 21,
    [⟨⟨17275931083, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨43141114900, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨34086807604, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨60598767700, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218401894162 1114512556032 :=
  path (face J) hinv route15r11571 (by decide +kernel)

/-- Row (2,15), `t = 11657 + 59049z`: buyer `220025089810 + 1114512556032z`. -/
def route15r11657 : Chain :=
  ⟨⟨220025089810, 1114512556032⟩, 21,
    [⟨⟨17404328395, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨16298154802, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨61049146834, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r11657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220025089810 1114512556032 :=
  path (face J) hinv route15r11657 (by decide +kernel)

/-- Row (2,15), `t = 11670 + 59049z`: buyer `220270456594 + 1114512556032z`. -/
def route15r11670 : Chain :=
  ⟨⟨220270456594, 1114512556032⟩, 21,
    [⟨⟨12891915154, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨34378440436, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨122234454802, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r11670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220270456594 1114512556032 :=
  path (face J) hinv route15r11670 (by decide +kernel)

/-- Row (2,15), `t = 11866 + 59049z`: buyer `223969832722 + 1114512556032z`. -/
def route15r11866 : Chain :=
  ⟨⟨223969832722, 1114512556032⟩, 21,
    [⟨⟨188974546354, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨93215509300, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨124287345739, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r11866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223969832722 1114512556032 :=
  path (face J) hinv route15r11866 (by decide +kernel)

/-- Row (2,15), `t = 12156 + 59049z`: buyer `229443399442 + 1114512556032z`. -/
def route15r12156 : Chain :=
  ⟨⟨229443399442, 1114512556032⟩, 21,
    [⟨⟨193592868274, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨60429537298, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨31831196491, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨127324786411, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r12156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229443399442 1114512556032 :=
  path (face J) hinv route15r12156 (by decide +kernel)

/-- Row (2,15), `t = 12242 + 59049z`: buyer `231066595090 + 1114512556032z`. -/
def route15r12242 : Chain :=
  ⟨⟨231066595090, 1114512556032⟩, 21,
    [⟨⟨5071420468, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨64112772340, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r12242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231066595090 1114512556032 :=
  path (face J) hinv route15r12242 (by decide +kernel)

/-- Row (2,15), `t = 12264 + 59049z`: buyer `231481831186 + 1114512556032z`. -/
def route15r12264 : Chain :=
  ⟨⟨231481831186, 1114512556032⟩, 21,
    [⟨⟨27096181426, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨128455971211, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r12264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231481831186 1114512556032 :=
  path (face J) hinv route15r12264 (by decide +kernel)

/-- Row (2,15), `t = 12450 + 59049z`: buyer `234992463634 + 1114512556032z`. -/
def route15r12450 : Chain :=
  ⟨⟨234992463634, 1114512556032⟩, 21,
    [⟨⟨61891019227, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨195606183700, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨32601030706, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨55014239314, 260919263232⟩, false, 30, 30⟩], 21⟩

theorem row15r12450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234992463634 1114512556032 :=
  path (face J) hinv route15r12450 (by decide +kernel)

/-- Row (2,15), `t = 12597 + 59049z`: buyer `237766995730 + 1114512556032z`. -/
def route15r12597 : Chain :=
  ⟨⟨237766995730, 1114512556032⟩, 21,
    [⟨⟨18807740875, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨131943791035, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨32985947755, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r12597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237766995730 1114512556032 :=
  path (face J) hinv route15r12597 (by decide +kernel)

/-- Row (2,15), `t = 12759 + 59049z`: buyer `240824643346 + 1114512556032z`. -/
def route15r12759 : Chain :=
  ⟨⟨240824643346, 1114512556032⟩, 21,
    [⟨⟨19049605579, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨75172819636, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨33410142100, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16705071028, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r12759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240824643346 1114512556032 :=
  path (face J) hinv route15r12759 (by decide +kernel)

/-- Row (2,15), `t = 12768 + 59049z`: buyer `240994512658 + 1114512556032z`. -/
def route15r12768 : Chain :=
  ⟨⟨240994512658, 1114512556032⟩, 21,
    [⟨⟨19063042507, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨30124314091, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨120497256370, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨66867416884, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨150451687828, 695784701952⟩, false, 33, 33⟩], 21⟩

theorem row15r12768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240994512658 1114512556032 :=
  path (face J) hinv route15r12768 (by decide +kernel)

/-- Row (2,15), `t = 13103 + 59049z`: buyer `247317425938 + 1114512556032z`. -/
def route15r13103 : Chain :=
  ⟨⟨247317425938, 1114512556032⟩, 21,
    [⟨⟨51466350484, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨137243601298, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247317425938 1114512556032 :=
  path (face J) hinv route15r13103 (by decide +kernel)

/-- Row (2,15), `t = 13299 + 59049z`: buyer `251016802066 + 1114512556032z`. -/
def route15r13299 : Chain :=
  ⟨⟨251016802066, 1114512556032⟩, 21,
    [⟨⟨19855821259, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨208944738388, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨132222842290, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨31377100276, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨139296492235, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251016802066 1114512556032 :=
  path (face J) hinv route15r13299 (by decide +kernel)

/-- Row (2,15), `t = 13407 + 59049z`: buyer `253055233810 + 1114512556032z`. -/
def route15r13407 : Chain :=
  ⟨⟨253055233810, 1114512556032⟩, 21,
    [⟨⟨140427677035, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r13407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253055233810 1114512556032 :=
  path (face J) hinv route15r13407 (by decide +kernel)

/-- Row (2,15), `t = 13482 + 59049z`: buyer `254470811410 + 1114512556032z`. -/
def route15r13482 : Chain :=
  ⟨⟨254470811410, 1114512556032⟩, 21,
    [⟨⟨9929054674, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨70606611019, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r13482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254470811410 1114512556032 :=
  path (face J) hinv route15r13482 (by decide +kernel)

/-- Row (2,15), `t = 13484 + 59049z`: buyer `254508560146 + 1114512556032z`. -/
def route15r13484 : Chain :=
  ⟨⟨254508560146, 1114512556032⟩, 21,
    [⟨⟨20132024779, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨31813570027, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨9426242971, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨31813570036, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨141234169906, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254508560146 1114512556032 :=
  path (face J) hinv route15r13484 (by decide +kernel)

/-- Row (2,15), `t = 13535 + 59049z`: buyer `255471152914 + 1114512556032z`. -/
def route15r13535 : Chain :=
  ⟨⟨255471152914, 1114512556032⟩, 21,
    [⟨⟨141768340507, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255471152914 1114512556032 :=
  path (face J) hinv route15r13535 (by decide +kernel)

/-- Row (2,15), `t = 13680 + 59049z`: buyer `258207936274 + 1114512556032z`. -/
def route15r13680 : Chain :=
  ⟨⟨258207936274, 1114512556032⟩, 21,
    [⟨⟨217862946226, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨90673843186, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨143287060843, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258207936274 1114512556032 :=
  path (face J) hinv route15r13680 (by decide +kernel)

/-- Row (2,15), `t = 13766 + 59049z`: buyer `259831131922 + 1114512556032z`. -/
def route15r13766 : Chain :=
  ⟨⟨259831131922, 1114512556032⟩, 21,
    [⟨⟨121658472370, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨6758804116, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨72093909556, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r13766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259831131922 1114512556032 :=
  path (face J) hinv route15r13766 (by decide +kernel)

/-- Row (2,15), `t = 13822 + 59049z`: buyer `260888096530 + 1114512556032z`. -/
def route15r13822 : Chain :=
  ⟨⟨260888096530, 1114512556032⟩, 21,
    [⟨⟨144774359371, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨77300176843, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨61076682964, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨144774359380, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260888096530 1114512556032 :=
  path (face J) hinv route15r13822 (by decide +kernel)

/-- Row (2,15), `t = 13916 + 59049z`: buyer `262662287122 + 1114512556032z`. -/
def route15r13916 : Chain :=
  ⟨⟨262662287122, 1114512556032⟩, 21,
    [⟨⟨36439727284, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15373009972, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨145758909115, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262662287122 1114512556032 :=
  path (face J) hinv route15r13916 (by decide +kernel)

/-- Row (2,15), `t = 13970 + 59049z`: buyer `263681502994 + 1114512556032z`. -/
def route15r13970 : Chain :=
  ⟨⟨263681502994, 1114512556032⟩, 21,
    [⟨⟨73162250740, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨146324501515, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r13970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263681502994 1114512556032 :=
  path (face J) hinv route15r13970 (by decide +kernel)

/-- Row (2,15), `t = 14112 + 59049z`: buyer `266361663250 + 1114512556032z`. -/
def route15r14112 : Chain :=
  ⟨⟨266361663250, 1114512556032⟩, 21,
    [⟨⟨52614649531, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨36952949899, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7398935092, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨23384288683, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨147811800052, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r14112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 266361663250 1114512556032 :=
  path (face J) hinv route15r14112 (by decide +kernel)

/-- Row (2,15), `t = 14244 + 59049z`: buyer `268853079826 + 1114512556032z`. -/
def route15r14244 : Chain :=
  ⟨⟨268853079826, 1114512556032⟩, 21,
    [⟨⟨226844786098, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨167843654155, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨74597179627, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r14244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268853079826 1114512556032 :=
  path (face J) hinv route15r14244 (by decide +kernel)

/-- Row (2,15), `t = 14335 + 59049z`: buyer `270570647314 + 1114512556032z`. -/
def route15r14335 : Chain :=
  ⟨⟨270570647314, 1114512556032⟩, 21,
    [⟨⟨21402560971, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨95015206747, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨114146991892, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨75073743595, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨95015206738, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r14335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270570647314 1114512556032 :=
  path (face J) hinv route15r14335 (by decide +kernel)

/-- Row (2,15), `t = 14442 + 59049z`: buyer `272590204690 + 1114512556032z`. -/
def route15r14442 : Chain :=
  ⟨⟨272590204690, 1114512556032⟩, 21,
    [⟨⟨71793304939, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨151268198059, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r14442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272590204690 1114512556032 :=
  path (face J) hinv route15r14442 (by decide +kernel)

/-- Row (2,15), `t = 14460 + 59049z`: buyer `272929943314 + 1114512556032z`. -/
def route15r14460 : Chain :=
  ⟨⟨272929943314, 1114512556032⟩, 21,
    [⟨⟨21589184971, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨34116242923, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨136464971698, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨75728364427, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r14460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272929943314 1114512556032 :=
  path (face J) hinv route15r14460 (by decide +kernel)

/-- Row (2,15), `t = 14627 + 59049z`: buyer `276081962770 + 1114512556032z`. -/
def route15r14627 : Chain :=
  ⟨⟨276081962770, 1114512556032⟩, 21,
    [⟨⟨96950593234, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨32316864427, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1514853019, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨153205875730, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r14627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276081962770 1114512556032 :=
  path (face J) hinv route15r14627 (by decide +kernel)

/-- Row (2,15), `t = 14877 + 59049z`: buyer `280800554770 + 1114512556032z`. -/
def route15r14877 : Chain :=
  ⟨⟨280800554770, 1114512556032⟩, 21,
    [⟨⟨21912800491, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨155824359067, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r14877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280800554770 1114512556032 :=
  path (face J) hinv route15r14877 (by decide +kernel)

/-- Row (2,15), `t = 15204 + 59049z`: buyer `286972473106 + 1114512556032z`. -/
def route15r15204 : Chain :=
  ⟨⟨286972473106, 1114512556032⟩, 21,
    [⟨⟨22699971019, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨238874002930, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨39812333707, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨159249335275, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r15204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286972473106 1114512556032 :=
  path (face J) hinv route15r15204 (by decide +kernel)

/-- Row (2,15), `t = 15255 + 59049z`: buyer `287935065874 + 1114512556032z`. -/
def route15r15255 : Chain :=
  ⟨⟨287935065874, 1114512556032⟩, 21,
    [⟨⟨170628187186, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨39945876427, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨159783505876, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r15255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287935065874 1114512556032 :=
  path (face J) hinv route15r15255 (by decide +kernel)

/-- Row (2,15), `t = 15478 + 59049z`: buyer `292144049938 + 1114512556032z`. -/
def route15r15478 : Chain :=
  ⟨⟨292144049938, 1114512556032⟩, 21,
    [⟨⟨34197017275, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨12823881490, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨81059596507, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨136788069106, 521838526464⟩, false, 31, 31⟩], 21⟩

theorem row15r15478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292144049938 1114512556032 :=
  path (face J) hinv route15r15478 (by decide +kernel)

/-- Row (2,15), `t = 15636 + 59049z`: buyer `295126200082 + 1114512556032z`. -/
def route15r15636 : Chain :=
  ⟨⟨295126200082, 1114512556032⟩, 21,
    [⟨⟨138184375339, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨61415277931, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨25909570324, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨163774074484, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r15636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 295126200082 1114512556032 :=
  path (face J) hinv route15r15636 (by decide +kernel)

/-- Row (2,15), `t = 15639 + 59049z`: buyer `295182823186 + 1114512556032z`. -/
def route15r15639 : Chain :=
  ⟨⟨295182823186, 1114512556032⟩, 21,
    [⟨⟨140096535220, 528958107648⟩, false, 12, 12⟩,
     ⟨⟨184281183316, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨163805496283, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r15639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 295182823186 1114512556032 :=
  path (face J) hinv route15r15639 (by decide +kernel)

/-- Row (2,15), `t = 16047 + 59049z`: buyer `302883565330 + 1114512556032z`. -/
def route15r16047 : Chain :=
  ⟨⟨302883565330, 1114512556032⟩, 21,
    [⟨⟨79771803220, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨84039430546, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302883565330 1114512556032 :=
  path (face J) hinv route15r16047 (by decide +kernel)

/-- Row (2,15), `t = 16112 + 59049z`: buyer `304110399250 + 1114512556032z`. -/
def route15r16112 : Chain :=
  ⟨⟨304110399250, 1114512556032⟩, 21,
    [⟨⟨24055607755, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨22526696242, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨42189916690, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304110399250 1114512556032 :=
  path (face J) hinv route15r16112 (by decide +kernel)

/-- Row (2,15), `t = 16242 + 59049z`: buyer `306564067090 + 1114512556032z`. -/
def route15r16242 : Chain :=
  ⟨⟨306564067090, 1114512556032⟩, 21,
    [⟨⟨258663431602, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨63795479284, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨21265159762, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r16242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306564067090 1114512556032 :=
  path (face J) hinv route15r16242 (by decide +kernel)

/-- Row (2,15), `t = 16316 + 59049z`: buyer `307960770322 + 1114512556032z`. -/
def route15r16316 : Chain :=
  ⟨⟨307960770322, 1114512556032⟩, 21,
    [⟨⟨60831757099, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨68435726770, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨42724087291, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r16316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307960770322 1114512556032 :=
  path (face J) hinv route15r16316 (by decide +kernel)

/-- Row (2,15), `t = 16331 + 59049z`: buyer `308243885842 + 1114512556032z`. -/
def route15r16331 : Chain :=
  ⟨⟨308243885842, 1114512556032⟩, 21,
    [⟨⟨54122383243, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨85526729083, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308243885842 1114512556032 :=
  path (face J) hinv route15r16331 (by decide +kernel)

/-- Row (2,15), `t = 16350 + 59049z`: buyer `308602498834 + 1114512556032z`. -/
def route15r16350 : Chain :=
  ⟨⟨308602498834, 1114512556032⟩, 21,
    [⟨⟨260383358386, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨216741398347, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨48164755195, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨171252462898, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r16350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308602498834 1114512556032 :=
  path (face J) hinv route15r16350 (by decide +kernel)

/-- Row (2,15), `t = 16401 + 59049z`: buyer `309565091602 + 1114512556032z`. -/
def route15r16401 : Chain :=
  ⟨⟨309565091602, 1114512556032⟩, 21,
    [⟨⟨24487082443, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨38695636459, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨154782545842, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨171786633499, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r16401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309565091602 1114512556032 :=
  path (face J) hinv route15r16401 (by decide +kernel)

/-- Row (2,15), `t = 16513 + 59049z`: buyer `311679020818 + 1114512556032z`. -/
def route15r16513 : Chain :=
  ⟨⟨311679020818, 1114512556032⟩, 21,
    [⟨⟨92349339508, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨48644919604, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨86479857019, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311679020818 1114512556032 :=
  path (face J) hinv route15r16513 (by decide +kernel)

/-- Row (2,15), `t = 16638 + 59049z`: buyer `314038316818 + 1114512556032z`. -/
def route15r16638 : Chain :=
  ⟨⟨314038316818, 1114512556032⟩, 21,
    [⟨⟨87134477851, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r16638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314038316818 1114512556032 :=
  path (face J) hinv route15r16638 (by decide +kernel)

/-- Row (2,15), `t = 16779 + 59049z`: buyer `316699602706 + 1114512556032z`. -/
def route15r16779 : Chain :=
  ⟨⟨316699602706, 1114512556032⟩, 21,
    [⟨⟨175745780299, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨175745780308, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r16779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316699602706 1114512556032 :=
  path (face J) hinv route15r16779 (by decide +kernel)

/-- Row (2,15), `t = 16782 + 59049z`: buyer `316756225810 + 1114512556032z`. -/
def route15r16782 : Chain :=
  ⟨⟨316756225810, 1114512556032⟩, 21,
    [⟨⟨175777202098, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨175777202107, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r16782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316756225810 1114512556032 :=
  path (face J) hinv route15r16782 (by decide +kernel)

/-- Row (2,15), `t = 16809 + 59049z`: buyer `317265833746 + 1114512556032z`. -/
def route15r16809 : Chain :=
  ⟨⟨317265833746, 1114512556032⟩, 21,
    [⟨⟨25096223179, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨39658229227, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨158632916914, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨44014999483, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨88029999154, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r16809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317265833746 1114512556032 :=
  path (face J) hinv route15r16809 (by decide +kernel)

/-- Row (2,15), `t = 16836 + 59049z`: buyer `317775441682 + 1114512556032z`. -/
def route15r16836 : Chain :=
  ⟨⟨317775441682, 1114512556032⟩, 21,
    [⟨⟨25136533963, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨62770457620, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨132257096011, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨176342794507, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r16836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317775441682 1114512556032 :=
  path (face J) hinv route15r16836 (by decide +kernel)

/-- Row (2,15), `t = 17072 + 59049z`: buyer `322229792530 + 1114512556032z`. -/
def route15r17072 : Chain :=
  ⟨⟨322229792530, 1114512556032⟩, 21,
    [⟨⟨178814642779, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r17072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322229792530 1114512556032 :=
  path (face J) hinv route15r17072 (by decide +kernel)

/-- Row (2,15), `t = 17129 + 59049z`: buyer `323305631506 + 1114512556032z`. -/
def route15r17129 : Chain :=
  ⟨⟨323305631506, 1114512556032⟩, 21,
    [⟨⟨179411656978, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r17129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323305631506 1114512556032 :=
  path (face J) hinv route15r17129 (by decide +kernel)

/-- Row (2,15), `t = 17163 + 59049z`: buyer `323947360018 + 1114512556032z`. -/
def route15r17163 : Chain :=
  ⟨⟨323947360018, 1114512556032⟩, 21,
    [⟨⟨25624742347, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨40493420011, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨161973680050, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨95984402932, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨191968805908, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨179767770715, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323947360018 1114512556032 :=
  path (face J) hinv route15r17163 (by decide +kernel)

/-- Row (2,15), `t = 17203 + 59049z`: buyer `324702334738 + 1114512556032z`. -/
def route15r17203 : Chain :=
  ⟨⟨324702334738, 1114512556032⟩, 21,
    [⟨⟨273967594930, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨152032551787, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨180186728050, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324702334738 1114512556032 :=
  path (face J) hinv route15r17203 (by decide +kernel)

/-- Row (2,15), `t = 17373 + 59049z`: buyer `327910977298 + 1114512556032z`. -/
def route15r17373 : Chain :=
  ⟨⟨327910977298, 1114512556032⟩, 21,
    [⟨⟨204713208811, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨68237736148, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨9371026, 31850496⟩, false, 17, 17⟩,
     ⟨⟨45491824180, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r17373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327910977298 1114512556032 :=
  path (face J) hinv route15r17373 (by decide +kernel)

/-- Row (2,15), `t = 17394 + 59049z`: buyer `328307339026 + 1114512556032z`. -/
def route15r17394 : Chain :=
  ⟨⟨328307339026, 1114512556032⟩, 21,
    [⟨⟨277009317298, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨102480327739, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨129701664532, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨91093624660, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328307339026 1114512556032 :=
  path (face J) hinv route15r17394 (by decide +kernel)

/-- Row (2,15), `t = 17399 + 59049z`: buyer `328401710866 + 1114512556032z`. -/
def route15r17399 : Chain :=
  ⟨⟨328401710866, 1114512556032⟩, 21,
    [⟨⟨115323508891, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨182239618987, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328401710866 1114512556032 :=
  path (face J) hinv route15r17399 (by decide +kernel)

/-- Row (2,15), `t = 17450 + 59049z`: buyer `329364303634 + 1114512556032z`. -/
def route15r17450 : Chain :=
  ⟨⟨329364303634, 1114512556032⟩, 21,
    [⟨⟨65059615531, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨73192067506, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨41170537972, 139314069504⟩, false, 18, 18⟩,
     ⟨⟨182773789588, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329364303634 1114512556032 :=
  path (face J) hinv route15r17450 (by decide +kernel)

/-- Row (2,15), `t = 17571 + 59049z`: buyer `331648102162 + 1114512556032z`. -/
def route15r17571 : Chain :=
  ⟨⟨331648102162, 1114512556032⟩, 21,
    [⟨⟨26233883083, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨41456012779, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨165824051122, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨46010283787, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨92020567762, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331648102162 1114512556032 :=
  path (face J) hinv route15r17571 (by decide +kernel)

/-- Row (2,15), `t = 17584 + 59049z`: buyer `331893468946 + 1114512556032z`. -/
def route15r17584 : Chain :=
  ⟨⟨331893468946, 1114512556032⟩, 21,
    [⟨⟨116549695540, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨155399594059, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨184177296658, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331893468946 1114512556032 :=
  path (face J) hinv route15r17584 (by decide +kernel)

/-- Row (2,15), `t = 17673 + 59049z`: buyer `333573287698 + 1114512556032z`. -/
def route15r17673 : Chain :=
  ⟨⟨333573287698, 1114512556032⟩, 21,
    [⟨⟨26386168267, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨41696660971, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨23138684596, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨208248161428, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨92554738363, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333573287698 1114512556032 :=
  path (face J) hinv route15r17673 (by decide +kernel)

/-- Row (2,15), `t = 17781 + 59049z`: buyer `335611719442 + 1114512556032z`. -/
def route15r17781 : Chain :=
  ⟨⟨335611719442, 1114512556032⟩, 21,
    [⟨⟨26547411403, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨41951464939, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨167805859762, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨23280082651, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨93120330763, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r17781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335611719442 1114512556032 :=
  path (face J) hinv route15r17781 (by decide +kernel)

/-- Row (2,15), `t = 17922 + 59049z`: buyer `338273005330 + 1114512556032z`. -/
def route15r17922 : Chain :=
  ⟨⟨338273005330, 1114512556032⟩, 21,
    [⟨⟨285417848242, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨187717486123, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨7424373259, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨187717486132, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338273005330 1114512556032 :=
  path (face J) hinv route15r17922 (by decide +kernel)

/-- Row (2,15), `t = 17925 + 59049z`: buyer `338329628434 + 1114512556032z`. -/
def route15r17925 : Chain :=
  ⟨⟨338329628434, 1114512556032⟩, 21,
    [⟨⟨187748907922, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨187748907931, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r17925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338329628434 1114512556032 :=
  path (face J) hinv route15r17925 (by decide +kernel)

/-- Row (2,15), `t = 18306 + 59049z`: buyer `345520762642 + 1114512556032z`. -/
def route15r18306 : Chain :=
  ⟨⟨345520762642, 1114512556032⟩, 21,
    [⟨⟨45500676562, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨191739476539, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r18306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345520762642 1114512556032 :=
  path (face J) hinv route15r18306 (by decide +kernel)

/-- Row (2,15), `t = 18344 + 59049z`: buyer `346237988626 + 1114512556032z`. -/
def route15r18344 : Chain :=
  ⟨⟨346237988626, 1114512556032⟩, 21,
    [⟨⟨292138302898, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨30396750715, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨96068743003, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r18344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346237988626 1114512556032 :=
  path (face J) hinv route15r18344 (by decide +kernel)

/-- Row (2,15), `t = 18420 + 59049z`: buyer `347672440594 + 1114512556032z`. -/
def route15r18420 : Chain :=
  ⟨⟨347672440594, 1114512556032⟩, 21,
    [⟨⟨27501433291, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨192933504955, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨48233376235, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r18420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347672440594 1114512556032 :=
  path (face J) hinv route15r18420 (by decide +kernel)

/-- Row (2,15), `t = 18582 + 59049z`: buyer `350730088210 + 1114512556032z`. -/
def route15r18582 : Chain :=
  ⟨⟨350730088210, 1114512556032⟩, 21,
    [⟨⟨184746713131, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨6842470834, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨24328785268, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r18582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350730088210 1114512556032 :=
  path (face J) hinv route15r18582 (by decide +kernel)

/-- Row (2,15), `t = 18593 + 59049z`: buyer `350937706258 + 1114512556032z`. -/
def route15r18593 : Chain :=
  ⟨⟨350937706258, 1114512556032⟩, 21,
    [⟨⟨27759720907, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨73029560788, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨219088682452, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨43867213300, 139314069504⟩, false, 18, 18⟩,
     ⟨⟨194745495412, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r18593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350937706258 1114512556032 :=
  path (face J) hinv route15r18593 (by decide +kernel)

/-- Row (2,15), `t = 19017 + 59049z`: buyer `358940438290 + 1114512556032z`. -/
def route15r19017 : Chain :=
  ⟨⟨358940438290, 1114512556032⟩, 21,
    [⟨⟨302855994802, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨74694916180, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨189071506900, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨199186443154, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r19017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358940438290 1114512556032 :=
  path (face J) hinv route15r19017 (by decide +kernel)

/-- Row (2,15), `t = 19095 + 59049z`: buyer `360412638994 + 1114512556032z`. -/
def route15r19095 : Chain :=
  ⟨⟨360412638994, 1114512556032⟩, 21,
    [⟨⟨28509202891, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨63282328939, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨253129315771, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨75001278772, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨100001704978, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360412638994 1114512556032 :=
  path (face J) hinv route15r19095 (by decide +kernel)

/-- Row (2,15), `t = 19122 + 59049z`: buyer `360922246930 + 1114512556032z`. -/
def route15r19122 : Chain :=
  ⟨⟨360922246930, 1114512556032⟩, 21,
    [⟨⟨225321981940, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨200286206155, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r19122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360922246930 1114512556032 :=
  path (face J) hinv route15r19122 (by decide +kernel)

/-- Row (2,15), `t = 19355 + 59049z`: buyer `365319974674 + 1114512556032z`. -/
def route15r19355 : Chain :=
  ⟨⟨365319974674, 1114512556032⟩, 21,
    [⟨⟨202726632619, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨14254216363, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨202726632628, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r19355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365319974674 1114512556032 :=
  path (face J) hinv route15r19355 (by decide +kernel)

/-- Row (2,15), `t = 19557 + 59049z`: buyer `369132597010 + 1114512556032z`. -/
def route15r19557 : Chain :=
  ⟨⟨369132597010, 1114512556032⟩, 21,
    [⟨⟨259253620939, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨204842367163, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r19557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369132597010 1114512556032 :=
  path (face J) hinv route15r19557 (by decide +kernel)

/-- Row (2,15), `t = 19595 + 59049z`: buyer `369849822994 + 1114512556032z`. -/
def route15r19595 : Chain :=
  ⟨⟨369849822994, 1114512556032⟩, 21,
    [⟨⟨346343135563, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨102620188315, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r19595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369849822994 1114512556032 :=
  path (face J) hinv route15r19595 (by decide +kernel)

/-- Row (2,15), `t = 19680 + 59049z`: buyer `371454144274 + 1114512556032z`. -/
def route15r19680 : Chain :=
  ⟨⟨371454144274, 1114512556032⟩, 21,
    [⟨⟨313414434226, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨48915772084, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨103065330484, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r19680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371454144274 1114512556032 :=
  path (face J) hinv route15r19680 (by decide +kernel)

/-- Row (2,15), `t = 19800 + 59049z`: buyer `373719068434 + 1114512556032z`. -/
def route15r19800 : Chain :=
  ⟨⟨373719068434, 1114512556032⟩, 21,
    [⟨⟨103693766482, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r19800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373719068434 1114512556032 :=
  path (face J) hinv route15r19800 (by decide +kernel)

/-- Row (2,15), `t = 19830 + 59049z`: buyer `374285299474 + 1114512556032z`. -/
def route15r19830 : Chain :=
  ⟨⟨374285299474, 1114512556032⟩, 21,
    [⟨⟨29606552011, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨166349021995, 495338913792⟩, false, 23, 23⟩,
     ⟨⟨157901610772, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨207701750971, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r19830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374285299474 1114512556032 :=
  path (face J) hinv route15r19830 (by decide +kernel)

/-- Row (2,15), `t = 19995 + 59049z`: buyer `377399570194 + 1114512556032z`. -/
def route15r19995 : Chain :=
  ⟨⟨377399570194, 1114512556032⟩, 21,
    [⟨⟨318430887346, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨265059780427, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨209429949970, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r19995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377399570194 1114512556032 :=
  path (face J) hinv route15r19995 (by decide +kernel)

/-- Row (2,15), `t = 20265 + 59049z`: buyer `382495649554 + 1114512556032z`. -/
def route15r20265 : Chain :=
  ⟨⟨382495649554, 1114512556032⟩, 21,
    [⟨⟨30256003531, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨47811956203, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨238790151028, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨45384005332, 132239526912⟩, false, 10, 10⟩,
     ⟨⟨95623912468, 278628139008⟩, true, 19, 19⟩,
     ⟨⟨212257911979, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r20265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382495649554 1114512556032 :=
  path (face J) hinv route15r20265 (by decide +kernel)

/-- Row (2,15), `t = 20541 + 59049z`: buyer `387704975122 + 1114512556032z`. -/
def route15r20541 : Chain :=
  ⟨⟨387704975122, 1114512556032⟩, 21,
    [⟨⟨272297595691, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨172313322418, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨28718887060, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨215148717586, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r20541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387704975122 1114512556032 :=
  path (face J) hinv route15r20541 (by decide +kernel)

/-- Row (2,15), `t = 20646 + 59049z`: buyer `389686783762 + 1114512556032z`. -/
def route15r20646 : Chain :=
  ⟨⟨389686783762, 1114512556032⟩, 21,
    [⟨⟨136844741620, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨216248480587, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r20646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 389686783762 1114512556032 :=
  path (face J) hinv route15r20646 (by decide +kernel)

/-- Row (2,15), `t = 20882 + 59049z`: buyer `394141134610 + 1114512556032z`. -/
def route15r20882 : Chain :=
  ⟨⟨394141134610, 1114512556032⟩, 21,
    [⟨⟨218720328859, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r20882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394141134610 1114512556032 :=
  path (face J) hinv route15r20882 (by decide +kernel)

/-- Row (2,15), `t = 20936 + 59049z`: buyer `395160350482 + 1114512556032z`. -/
def route15r20936 : Chain :=
  ⟨⟨395160350482, 1114512556032⟩, 21,
    [⟨⟨31257801163, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨49395043819, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨197580175282, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨219285921259, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r20936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395160350482 1114512556032 :=
  path (face J) hinv route15r20936 (by decide +kernel)

/-- Row (2,15), `t = 21113 + 59049z`: buyer `398501113618 + 1114512556032z`. -/
def route15r21113 : Chain :=
  ⟨⟨398501113618, 1114512556032⟩, 21,
    [⟨⟨31522060747, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨354223212148, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨110569903732, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r21113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398501113618 1114512556032 :=
  path (face J) hinv route15r21113 (by decide +kernel)

/-- Row (2,15), `t = 21210 + 59049z`: buyer `400331927314 + 1114512556032z`. -/
def route15r21210 : Chain :=
  ⟨⟨400331927314, 1114512556032⟩, 21,
    [⟨⟨31666880971, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨79077911572, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨83308417138, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨111077889499, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r21210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400331927314 1114512556032 :=
  path (face J) hinv route15r21210 (by decide +kernel)

/-- Row (2,15), `t = 21593 + 59049z`: buyer `407560810258 + 1114512556032z`. -/
def route15r21593 : Chain :=
  ⟨⟨407560810258, 1114512556032⟩, 21,
    [⟨⟨143121491668, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨226167295474, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r21593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407560810258 1114512556032 :=
  path (face J) hinv route15r21593 (by decide +kernel)

/-- Row (2,15), `t = 22154 + 59049z`: buyer `418149330706 + 1114512556032z`. -/
def route15r22154 : Chain :=
  ⟨⟨418149330706, 1114512556032⟩, 21,
    [⟨⟨220259729755, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨220259729908, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨247792196116, 660451885056⟩, false, 25, 25⟩,
     ⟨⟨116021586043, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r22154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 418149330706 1114512556032 :=
  path (face J) hinv route15r22154 (by decide +kernel)

/-- Row (2,15), `t = 22230 + 59049z`: buyer `419583782674 + 1114512556032z`. -/
def route15r22230 : Chain :=
  ⟨⟨419583782674, 1114512556032⟩, 21,
    [⟨⟨73671775282, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1295011675, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨58209797755, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r22230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 419583782674 1114512556032 :=
  path (face J) hinv route15r22230 (by decide +kernel)

/-- Row (2,15), `t = 22315 + 59049z`: buyer `421188103954 + 1114512556032z`. -/
def route15r22315 : Chain :=
  ⟨⟨421188103954, 1114512556032⟩, 21,
    [⟨⟨374389425739, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨233729475355, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r22315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 421188103954 1114512556032 :=
  path (face J) hinv route15r22315 (by decide +kernel)

/-- Row (2,15), `t = 22473 + 59049z`: buyer `424170254098 + 1114512556032z`. -/
def route15r22473 : Chain :=
  ⟨⟨424170254098, 1114512556032⟩, 21,
    [⟨⟨264807401419, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨117692178418, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨29423044603, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r22473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424170254098 1114512556032 :=
  path (face J) hinv route15r22473 (by decide +kernel)

/-- Row (2,15), `t = 22632 + 59049z`: buyer `427171278610 + 1114512556032z`. -/
def route15r22632 : Chain :=
  ⟨⟨427171278610, 1114512556032⟩, 21,
    [⟨⟨33789915595, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨118524856123, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨118524856114, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r22632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427171278610 1114512556032 :=
  path (face J) hinv route15r22632 (by decide +kernel)

/-- Row (2,15), `t = 22637 + 59049z`: buyer `427265650450 + 1114512556032z`. -/
def route15r22637 : Chain :=
  ⟨⟨427265650450, 1114512556032⟩, 21,
    [⟨⟨118551040939, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨94947922315, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨14818880116, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨118551040948, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r22637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427265650450 1114512556032 :=
  path (face J) hinv route15r22637 (by decide +kernel)

/-- Row (2,15), `t = 22693 + 59049z`: buyer `428322615058 + 1114512556032z`. -/
def route15r22693 : Chain :=
  ⟨⟨428322615058, 1114512556032⟩, 21,
    [⟨⟨380731213387, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨133699850002, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨237688622164, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r22693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 428322615058 1114512556032 :=
  path (face J) hinv route15r22693 (by decide +kernel)

/-- Row (2,15), `t = 22784 + 59049z`: buyer `430040182546 + 1114512556032z`. -/
def route15r22784 : Chain :=
  ⟨⟨430040182546, 1114512556032⟩, 21,
    [⟨⟨362846404018, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨238641750091, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨238641750100, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r22784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 430040182546 1114512556032 :=
  path (face J) hinv route15r22784 (by decide +kernel)

/-- Row (2,15), `t = 22966 + 59049z`: buyer `433475317522 + 1114512556032z`. -/
def route15r22966 : Chain :=
  ⟨⟨433475317522, 1114512556032⟩, 21,
    [⟨⟨128437131124, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨3171287188, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨240548005972, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r22966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433475317522 1114512556032 :=
  path (face J) hinv route15r22966 (by decide +kernel)

/-- Row (2,15), `t = 22983 + 59049z`: buyer `433796181778 + 1114512556032z`. -/
def route15r22983 : Chain :=
  ⟨⟨433796181778, 1114512556032⟩, 21,
    [⟨⟨240726062827, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨67704205204, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨240726062836, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r22983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433796181778 1114512556032 :=
  path (face J) hinv route15r22983 (by decide +kernel)

/-- Row (2,15), `t = 23083 + 59049z`: buyer `435683618578 + 1114512556032z`. -/
def route15r23083 : Chain :=
  ⟨⟨435683618578, 1114512556032⟩, 21,
    [⟨⟨34463254987, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨48409290955, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨271995138226, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨67998784555, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨60443364043, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨152997265234, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r23083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 435683618578 1114512556032 :=
  path (face J) hinv route15r23083 (by decide +kernel)

/-- Row (2,15), `t = 23206 + 59049z`: buyer `438005165842 + 1114512556032z`. -/
def route15r23206 : Chain :=
  ⟨⟨438005165842, 1114512556032⟩, 21,
    [⟨⟨102541675771, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨121530874987, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r23206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438005165842 1114512556032 :=
  path (face J) hinv route15r23206 (by decide +kernel)

/-- Row (2,15), `t = 23208 + 59049z`: buyer `438042914578 + 1114512556032z`. -/
def route15r23208 : Chain :=
  ⟨⟨438042914578, 1114512556032⟩, 21,
    [⟨⟨60770674459, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r23208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438042914578 1114512556032 :=
  path (face J) hinv route15r23208 (by decide +kernel)

/-- Row (2,15), `t = 23287 + 59049z`: buyer `439533989650 + 1114512556032z`. -/
def route15r23287 : Chain :=
  ⟨⟨439533989650, 1114512556032⟩, 21,
    [⟨⟨390696879691, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨347286115531, 880602513408⟩, true, 27, 27⟩,
     ⟨⟨60977534644, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r23287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439533989650 1114512556032 :=
  path (face J) hinv route15r23287 (by decide +kernel)

/-- Row (2,15), `t = 23313 + 59049z`: buyer `440024723218 + 1114512556032z`. -/
def route15r23313 : Chain :=
  ⟨⟨440024723218, 1114512556032⟩, 21,
    [⟨⟨30522807604, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨154521713611, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨244182460843, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r23313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440024723218 1114512556032 :=
  path (face J) hinv route15r23313 (by decide +kernel)

/-- Row (2,15), `t = 23364 + 59049z`: buyer `440987315986 + 1114512556032z`. -/
def route15r23364 : Chain :=
  ⟨⟨440987315986, 1114512556032⟩, 21,
    [⟨⟨34882785739, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨137653105195, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨34413276331, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨244716631444, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r23364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440987315986 1114512556032 :=
  path (face J) hinv route15r23364 (by decide +kernel)

/-- Row (2,15), `t = 23496 + 59049z`: buyer `443478732562 + 1114512556032z`. -/
def route15r23496 : Chain :=
  ⟨⟨443478732562, 1114512556032⟩, 21,
    [⟨⟨35079860683, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨55434841579, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨221739366322, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨87600737323, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨123049595323, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r23496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 443478732562 1114512556032 :=
  path (face J) hinv route15r23496 (by decide +kernel)

/-- Row (2,15), `t = 23748 + 59049z`: buyer `448235073298 + 1114512556032z`. -/
def route15r23748 : Chain :=
  ⟨⟨448235073298, 1114512556032⟩, 21,
    [⟨⟨248738621851, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r23748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448235073298 1114512556032 :=
  path (face J) hinv route15r23748 (by decide +kernel)

/-- Row (2,15), `t = 23802 + 59049z`: buyer `449254289170 + 1114512556032z`. -/
def route15r23802 : Chain :=
  ⟨⟨449254289170, 1114512556032⟩, 21,
    [⟨⟨35536716235, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨88741587988, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨124652106955, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨249304214251, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r23802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449254289170 1114512556032 :=
  path (face J) hinv route15r23802 (by decide +kernel)

/-- Row (2,15), `t = 23985 + 59049z`: buyer `452708298514 + 1114512556032z`. -/
def route15r23985 : Chain :=
  ⟨⟨452708298514, 1114512556032⟩, 21,
    [⟨⟨79487876827, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨376831416052, 927712935936⟩, false, 35, 35⟩,
     ⟨⟨357695445835, 880602513408⟩, true, 27, 27⟩,
     ⟨⟨125610472027, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r23985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452708298514 1114512556032 :=
  path (face J) hinv route15r23985 (by decide +kernel)

/-- Row (2,15), `t = 24099 + 59049z`: buyer `454859976466 + 1114512556032z`. -/
def route15r24099 : Chain :=
  ⟨⟨454859976466, 1114512556032⟩, 21,
    [⟨⟨383788105138, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨126207486226, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r24099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454859976466 1114512556032 :=
  path (face J) hinv route15r24099 (by decide +kernel)

/-- Row (2,15), `t = 24126 + 59049z`: buyer `455369584402 + 1114512556032z`. -/
def route15r24126 : Chain :=
  ⟨⟨455369584402, 1114512556032⟩, 21,
    [⟨⟨252697768651, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨63174442123, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨252697768660, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r24126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 455369584402 1114512556032 :=
  path (face J) hinv route15r24126 (by decide +kernel)

/-- Row (2,15), `t = 24156 + 59049z`: buyer `455935815442 + 1114512556032z`. -/
def route15r24156 : Chain :=
  ⟨⟨455935815442, 1114512556032⟩, 21,
    [⟨⟨90061395643, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨63252996571, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12664883764, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨126505993339, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨126505993330, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r24156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 455935815442 1114512556032 :=
  path (face J) hinv route15r24156 (by decide +kernel)

/-- Row (2,15), `t = 24419 + 59049z`: buyer `460899774226 + 1114512556032z`. -/
def route15r24419 : Chain :=
  ⟨⟨460899774226, 1114512556032⟩, 21,
    [⟨⟨36457892299, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨57612471787, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨230449887154, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨255766631131, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r24419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 460899774226 1114512556032 :=
  path (face J) hinv route15r24419 (by decide +kernel)

/-- Row (2,15), `t = 24639 + 59049z`: buyer `465052135186 + 1114512556032z`. -/
def route15r24639 : Chain :=
  ⟨⟨465052135186, 1114512556032⟩, 21,
    [⟨⟨36786350539, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨193553172370, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨163310489236, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨129035448235, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r24639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 465052135186 1114512556032 :=
  path (face J) hinv route15r24639 (by decide +kernel)

/-- Row (2,15), `t = 24720 + 59049z`: buyer `466580958994 + 1114512556032z`. -/
def route15r24720 : Chain :=
  ⟨⟨466580958994, 1114512556032⟩, 21,
    [⟨⟨72821048923, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨129459642580, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨64729821268, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r24720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 466580958994 1114512556032 :=
  path (face J) hinv route15r24720 (by decide +kernel)

/-- Row (2,15), `t = 24741 + 59049z`: buyer `466977320722 + 1114512556032z`. -/
def route15r24741 : Chain :=
  ⟨⟨466977320722, 1114512556032⟩, 21,
    [⟨⟨138363650578, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨129569618827, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨218648731762, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨4049050546, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨129569618836, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r24741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 466977320722 1114512556032 :=
  path (face J) hinv route15r24741 (by decide +kernel)

/-- Row (2,15), `t = 24747 + 59049z`: buyer `467090566930 + 1114512556032z`. -/
def route15r24747 : Chain :=
  ⟨⟨467090566930, 1114512556032⟩, 21,
    [⟨⟨129601040635, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r24747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 467090566930 1114512556032 :=
  path (face J) hinv route15r24747 (by decide +kernel)

/-- Row (2,15), `t = 24983 + 59049z`: buyer `471544917778 + 1114512556032z`. -/
def route15r24983 : Chain :=
  ⟨⟨471544917778, 1114512556032⟩, 21,
    [⟨⟨196255447156, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨65418482386, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r24983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 471544917778 1114512556032 :=
  path (face J) hinv route15r24983 (by decide +kernel)

/-- Row (2,15), `t = 25020 + 59049z`: buyer `472243269394 + 1114512556032z`. -/
def route15r25020 : Chain :=
  ⟨⟨472243269394, 1114512556032⟩, 21,
    [⟨⟨248753656306, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨131030732539, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r25020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 472243269394 1114512556032 :=
  path (face J) hinv route15r25020 (by decide +kernel)

/-- Row (2,15), `t = 25269 + 59049z`: buyer `476942987026 + 1114512556032z`. -/
def route15r25269 : Chain :=
  ⟨⟨476942987026, 1114512556032⟩, 21,
    [⟨⟨402420645298, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨62807306932, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨264669474484, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 476942987026 1114512556032 :=
  path (face J) hinv route15r25269 (by decide +kernel)

/-- Row (2,15), `t = 25272 + 59049z`: buyer `476999610130 + 1114512556032z`. -/
def route15r25272 : Chain :=
  ⟨⟨476999610130, 1114512556032⟩, 21,
    [⟨⟨282666435634, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨264700896283, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r25272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 476999610130 1114512556032 :=
  path (face J) hinv route15r25272 (by decide +kernel)

/-- Row (2,15), `t = 25310 + 59049z`: buyer `477716836114 + 1114512556032z`. -/
def route15r25310 : Chain :=
  ⟨⟨477716836114, 1114512556032⟩, 21,
    [⟨⟨37788148171, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨59714604523, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨238858418098, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨2211652018, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨132549452875, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r25310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477716836114 1114512556032 :=
  path (face J) hinv route15r25310 (by decide +kernel)

/-- Row (2,15), `t = 25312 + 59049z`: buyer `477754584850 + 1114512556032z`. -/
def route15r25312 : Chain :=
  ⟨⟨477754584850, 1114512556032⟩, 21,
    [⟨⟨55923719122, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨265119853618, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477754584850 1114512556032 :=
  path (face J) hinv route15r25312 (by decide +kernel)

/-- Row (2,15), `t = 25508 + 59049z`: buyer `481453960978 + 1114512556032z`. -/
def route15r25508 : Chain :=
  ⟨⟨481453960978, 1114512556032⟩, 21,
    [⟨⟨253605378619, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨267172744555, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 481453960978 1114512556032 :=
  path (face J) hinv route15r25508 (by decide +kernel)

/-- Row (2,15), `t = 25594 + 59049z`: buyer `483077156626 + 1114512556032z`. -/
def route15r25594 : Chain :=
  ⟨⟨483077156626, 1114512556032⟩, 21,
    [⟨⟨38212157899, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨60384644587, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨241538578354, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨143133972427, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨134036751412, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r25594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 483077156626 1114512556032 :=
  path (face J) hinv route15r25594 (by decide +kernel)

/-- Row (2,15), `t = 25650 + 59049z`: buyer `484134121234 + 1114512556032z`. -/
def route15r25650 : Chain :=
  ⟨⟨484134121234, 1114512556032⟩, 21,
    [⟨⟨286894294066, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨67165010740, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨268660043092, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484134121234 1114512556032 :=
  path (face J) hinv route15r25650 (by decide +kernel)

/-- Row (2,15), `t = 25744 + 59049z`: buyer `485908311826 + 1114512556032z`. -/
def route15r25744 : Chain :=
  ⟨⟨485908311826, 1114512556032⟩, 21,
    [⟨⟨38436106699, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨303350166955, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨269644592827, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485908311826 1114512556032 :=
  path (face J) hinv route15r25744 (by decide +kernel)

/-- Row (2,15), `t = 25983 + 59049z`: buyer `490419285778 + 1114512556032z`. -/
def route15r25983 : Chain :=
  ⟨⟨490419285778, 1114512556032⟩, 21,
    [⟨⟨38792931787, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨61302410731, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨245209642930, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨229624759531, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨272147862898, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r25983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 490419285778 1114512556032 :=
  path (face J) hinv route15r25983 (by decide +kernel)

/-- Row (2,15), `t = 26034 + 59049z`: buyer `491381878546 + 1114512556032z`. -/
def route15r26034 : Chain :=
  ⟨⟨491381878546, 1114512556032⟩, 21,
    [⟨⟨38869074379, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨61422734827, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨245690939314, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨12781970290, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨272682033499, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r26034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 491381878546 1114512556032 :=
  path (face J) hinv route15r26034 (by decide +kernel)

/-- Row (2,15), `t = 26455 + 59049z`: buyer `499327987474 + 1114512556032z`. -/
def route15r26455 : Chain :=
  ⟨⟨499327987474, 1114512556032⟩, 21,
    [⟨⟨443847099979, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨73974516724, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨138545779762, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨277091559442, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r26455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499327987474 1114512556032 :=
  path (face J) hinv route15r26455 (by decide +kernel)

/-- Row (2,15), `t = 26529 + 59049z`: buyer `500724690706 + 1114512556032z`. -/
def route15r26529 : Chain :=
  ⟨⟨500724690706, 1114512556032⟩, 21,
    [⟨⟨39608105419, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨62590586347, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨250362345394, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨29306246203, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨138933315307, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨69466657627, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r26529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 500724690706 1114512556032 :=
  path (face J) hinv route15r26529 (by decide +kernel)

/-- Row (2,15), `t = 26546 + 59049z`: buyer `501045554962 + 1114512556032z`. -/
def route15r26546 : Chain :=
  ⟨⟨501045554962, 1114512556032⟩, 21,
    [⟨⟨39633486283, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨62630694379, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨263925230635, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨62630694388, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨278044687378, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r26546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501045554962 1114512556032 :=
  path (face J) hinv route15r26546 (by decide +kernel)

/-- Row (2,15), `t = 26705 + 59049z`: buyer `504046579474 + 1114512556032z`. -/
def route15r26705 : Chain :=
  ⟨⟨504046579474, 1114512556032⟩, 21,
    [⟨⟨39334224763, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨78668449291, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨279710042779, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r26705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504046579474 1114512556032 :=
  path (face J) hinv route15r26705 (by decide +kernel)

/-- Row (2,15), `t = 26728 + 59049z`: buyer `504480689938 + 1114512556032z`. -/
def route15r26728 : Chain :=
  ⟨⟨504480689938, 1114512556032⟩, 21,
    [⟨⟨39905210827, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨177156456283, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨49825253332, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨279950943250, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r26728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504480689938 1114512556032 :=
  path (face J) hinv route15r26728 (by decide +kernel)

/-- Row (2,15), `t = 26745 + 59049z`: buyer `504801554194 + 1114512556032z`. -/
def route15r26745 : Chain :=
  ⟨⟨504801554194, 1114512556032⟩, 21,
    [⟨⟨39930591691, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨88634566450, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨280129000114, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r26745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504801554194 1114512556032 :=
  path (face J) hinv route15r26745 (by decide +kernel)

/-- Row (2,15), `t = 26772 + 59049z`: buyer `505311162130 + 1114512556032z`. -/
def route15r26772 : Chain :=
  ⟨⟨505311162130, 1114512556032⟩, 21,
    [⟨⟨39970902475, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨354896179723, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨118298726578, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨35051474539, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r26772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 505311162130 1114512556032 :=
  path (face J) hinv route15r26772 (by decide +kernel)

/-- Row (2,15), `t = 26850 + 59049z`: buyer `506783362834 + 1114512556032z`. -/
def route15r26850 : Chain :=
  ⟨⟨506783362834, 1114512556032⟩, 21,
    [⟨⟨40087355851, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨63347920363, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨253391681458, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨281228763115, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r26850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 506783362834 1114512556032 :=
  path (face J) hinv route15r26850 (by decide +kernel)

/-- Row (2,15), `t = 27027 + 59049z`: buyer `510124125970 + 1114512556032z`. -/
def route15r27027 : Chain :=
  ⟨⟨510124125970, 1114512556032⟩, 21,
    [⟨⟨16794209908, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨141541324660, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r27027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 510124125970 1114512556032 :=
  path (face J) hinv route15r27027 (by decide +kernel)

/-- Row (2,15), `t = 27083 + 59049z`: buyer `511181090578 + 1114512556032z`. -/
def route15r27083 : Chain :=
  ⟨⟨511181090578, 1114512556032⟩, 21,
    [⟨⟨319127838283, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨212751892180, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨283669189588, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r27083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 511181090578 1114512556032 :=
  path (face J) hinv route15r27083 (by decide +kernel)

/-- Row (2,15), `t = 27096 + 59049z`: buyer `511426457362 + 1114512556032z`. -/
def route15r27096 : Chain :=
  ⟨⟨511426457362, 1114512556032⟩, 21,
    [⟨⟨40454631883, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨63928307179, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨255713228722, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨9977531851, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨17737834420, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r27096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 511426457362 1114512556032 :=
  path (face J) hinv route15r27096 (by decide +kernel)

/-- Row (2,15), `t = 27204 + 59049z`: buyer `513464889106 + 1114512556032z`. -/
def route15r27204 : Chain :=
  ⟨⟨513464889106, 1114512556032⟩, 21,
    [⟨⟨180311401387, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨20034600139, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨33808387762, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨142468267762, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r27204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 513464889106 1114512556032 :=
  path (face J) hinv route15r27204 (by decide +kernel)

/-- Row (2,15), `t = 27285 + 59049z`: buyer `514993712914 + 1114512556032z`. -/
def route15r27285 : Chain :=
  ⟨⟨514993712914, 1114512556032⟩, 21,
    [⟨⟨40736807371, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨101727153172, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨8930778859, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨285784924123, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r27285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514993712914 1114512556032 :=
  path (face J) hinv route15r27285 (by decide +kernel)

/-- Row (2,15), `t = 27339 + 59049z`: buyer `516012928786 + 1114512556032z`. -/
def route15r27339 : Chain :=
  ⟨⟨516012928786, 1114512556032⟩, 21,
    [⟨⟨40817428939, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨429525774811, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨286350516370, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨286350516523, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r27339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516012928786 1114512556032 :=
  path (face J) hinv route15r27339 (by decide +kernel)

/-- Row (2,15), `t = 27464 + 59049z`: buyer `518372224786 + 1114512556032z`. -/
def route15r27464 : Chain :=
  ⟨⟨518372224786, 1114512556032⟩, 21,
    [⟨⟨41004052939, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨485425841995, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨287659758196, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r27464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 518372224786 1114512556032 :=
  path (face J) hinv route15r27464 (by decide +kernel)

/-- Row (2,15), `t = 27507 + 59049z`: buyer `519183822610 + 1114512556032z`. -/
def route15r27507 : Chain :=
  ⟨⟨519183822610, 1114512556032⟩, 21,
    [⟨⟨438061350322, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨72027534331, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨288110137330, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r27507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 519183822610 1114512556032 :=
  path (face J) hinv route15r27507 (by decide +kernel)

/-- Row (2,15), `t = 27875 + 59049z`: buyer `526129590034 + 1114512556032z`. -/
def route15r27875 : Chain :=
  ⟨⟨526129590034, 1114512556032⟩, 21,
    [⟨⟨51963416299, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨207853665202, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨145982272402, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r27875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 526129590034 1114512556032 :=
  path (face J) hinv route15r27875 (by decide +kernel)

/-- Row (2,15), `t = 28176 + 59049z`: buyer `531810774802 + 1114512556032z`. -/
def route15r28176 : Chain :=
  ⟨⟨531810774802, 1114512556032⟩, 21,
    [⟨⟨42067063243, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨105049041940, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨166003424299, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨147558599371, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r28176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 531810774802 1114512556032 :=
  path (face J) hinv route15r28176 (by decide +kernel)

/-- Row (2,15), `t = 28229 + 59049z`: buyer `532811116306 + 1114512556032z`. -/
def route15r28229 : Chain :=
  ⟨⟨532811116306, 1114512556032⟩, 21,
    [⟨⟨280657707355, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨295672317211, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r28229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 532811116306 1114512556032 :=
  path (face J) hinv route15r28229 (by decide +kernel)

/-- Row (2,15), `t = 28317 + 59049z`: buyer `534472060690 + 1114512556032z`. -/
def route15r28317 : Chain :=
  ⟨⟨534472060690, 1114512556032⟩, 21,
    [⟨⟨42277575115, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨250251207211, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨296594023348, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r28317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 534472060690 1114512556032 :=
  path (face J) hinv route15r28317 (by decide +kernel)

/-- Row (2,15), `t = 28320 + 59049z`: buyer `534528683794 + 1114512556032z`. -/
def route15r28320 : Chain :=
  ⟨⟨534528683794, 1114512556032⟩, 21,
    [⟨⟨296625445147, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r28320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 534528683794 1114512556032 :=
  path (face J) hinv route15r28320 (by decide +kernel)

/-- Row (2,15), `t = 28466 + 59049z`: buyer `537284341522 + 1114512556032z`. -/
def route15r28466 : Chain :=
  ⟨⟨537284341522, 1114512556032⟩, 21,
    [⟨⟨149077319707, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r28466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537284341522 1114512556032 :=
  path (face J) hinv route15r28466 (by decide +kernel)

/-- Row (2,15), `t = 28551 + 59049z`: buyer `538888662802 + 1114512556032z`. -/
def route15r28551 : Chain :=
  ⟨⟨538888662802, 1114512556032⟩, 21,
    [⟨⟨189239365810, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨18690307732, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨149522461876, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r28551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 538888662802 1114512556032 :=
  path (face J) hinv route15r28551 (by decide +kernel)

/-- Row (2,15), `t = 28607 + 59049z`: buyer `539945627410 + 1114512556032z`. -/
def route15r28607 : Chain :=
  ⟨⟨539945627410, 1114512556032⟩, 21,
    [⟨⟨299631464011, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨468702802, 967458816⟩, false, 14, 14⟩,
     ⟨⟨299631464020, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r28607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 539945627410 1114512556032 :=
  path (face J) hinv route15r28607 (by decide +kernel)

/-- Row (2,15), `t = 28915 + 59049z`: buyer `545758932754 + 1114512556032z`. -/
def route15r28915 : Chain :=
  ⟨⟨545758932754, 1114512556032⟩, 21,
    [⟨⟨43170384331, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨191651970907, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨53902116820, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨151428717748, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨191651970898, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r28915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 545758932754 1114512556032 :=
  path (face J) hinv route15r28915 (by decide +kernel)

/-- Row (2,15), `t = 28991 + 59049z`: buyer `547193384722 + 1114512556032z`. -/
def route15r28991 : Chain :=
  ⟨⟨547193384722, 1114512556032⟩, 21,
    [⟨⟨303653454427, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r28991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547193384722 1114512556032 :=
  path (face J) hinv route15r28991 (by decide +kernel)

/-- Row (2,15), `t = 29031 + 59049z`: buyer `547948359442 + 1114512556032z`. -/
def route15r29031 : Chain :=
  ⟨⟨547948359442, 1114512556032⟩, 21,
    [⟨⟨288631234603, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨76018102939, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r29031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547948359442 1114512556032 :=
  path (face J) hinv route15r29031 (by decide +kernel)

/-- Row (2,15), `t = 29222 + 59049z`: buyer `551553363730 + 1114512556032z`. -/
def route15r29222 : Chain :=
  ⟨⟨551553363730, 1114512556032⟩, 21,
    [⟨⟨465373150642, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨172166024827, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨47286811, 95551488⟩, true, 17, 17⟩,
     ⟨⟨153036466516, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r29222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551553363730 1114512556032 :=
  path (face J) hinv route15r29222 (by decide +kernel)

/-- Row (2,15), `t = 29753 + 59049z`: buyer `561575653138 + 1114512556032z`. -/
def route15r29753 : Chain :=
  ⟨⟨561575653138, 1114512556032⟩, 21,
    [⟨⟨38954323954, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29215742923, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨311634591643, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r29753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 561575653138 1114512556032 :=
  path (face J) hinv route15r29753 (by decide +kernel)

/-- Row (2,15), `t = 29898 + 59049z`: buyer `564312436498 + 1114512556032z`. -/
def route15r29898 : Chain :=
  ⟨⟨564312436498, 1114512556032⟩, 21,
    [⟨⟨313153311979, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r29898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 564312436498 1114512556032 :=
  path (face J) hinv route15r29898 (by decide +kernel)

/-- Row (2,15), `t = 29949 + 59049z`: buyer `565275029266 + 1114512556032z`. -/
def route15r29949 : Chain :=
  ⟨⟨565275029266, 1114512556032⟩, 21,
    [⟨⟨313687482571, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨132336906580, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨313687482580, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r29949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 565275029266 1114512556032 :=
  path (face J) hinv route15r29949 (by decide +kernel)

/-- Row (2,15), `t = 30006 + 59049z`: buyer `566350868242 + 1114512556032z`. -/
def route15r30006 : Chain :=
  ⟨⟨566350868242, 1114512556032⟩, 21,
    [⟨⟨132588772075, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨314284496779, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r30006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 566350868242 1114512556032 :=
  path (face J) hinv route15r30006 (by decide +kernel)

/-- Row (2,15), `t = 30134 + 59049z`: buyer `568766787346 + 1114512556032z`. -/
def route15r30134 : Chain :=
  ⟨⟨568766787346, 1114512556032⟩, 21,
    [⟨⟨315625160242, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨299597320180, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨315625160251, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r30134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568766787346 1114512556032 :=
  path (face J) hinv route15r30134 (by decide +kernel)

/-- Row (2,15), `t = 30462 + 59049z`: buyer `574957580050 + 1114512556032z`. -/
def route15r30462 : Chain :=
  ⟨⟨574957580050, 1114512556032⟩, 21,
    [⟨⟨45480042955, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨71869697515, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨287478790066, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨113571867691, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨159530305195, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r30462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 574957580050 1114512556032 :=
  path (face J) hinv route15r30462 (by decide +kernel)

/-- Row (2,15), `t = 30498 + 59049z`: buyer `575637057298 + 1114512556032z`. -/
def route15r30498 : Chain :=
  ⟨⟨575637057298, 1114512556032⟩, 21,
    [⟨⟨485693767090, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨319437671986, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r30498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 575637057298 1114512556032 :=
  path (face J) hinv route15r30498 (by decide +kernel)

/-- Row (2,15), `t = 30543 + 59049z`: buyer `576486403858 + 1114512556032z`. -/
def route15r30543 : Chain :=
  ⟨⟨576486403858, 1114512556032⟩, 21,
    [⟨⟨359897623858, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨119965874482, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨79977249748, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r30543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 576486403858 1114512556032 :=
  path (face J) hinv route15r30543 (by decide +kernel)

/-- Row (2,15), `t = 30660 + 59049z`: buyer `578694704914 + 1114512556032z`. -/
def route15r30660 : Chain :=
  ⟨⟨578694704914, 1114512556032⟩, 21,
    [⟨⟨45775655371, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨135478595764, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5358284308, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨321134449195, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r30660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 578694704914 1114512556032 :=
  path (face J) hinv route15r30660 (by decide +kernel)

/-- Row (2,15), `t = 30845 + 59049z`: buyer `582186462994 + 1114512556032z`. -/
def route15r30845 : Chain :=
  ⟨⟨582186462994, 1114512556032⟩, 21,
    [⟨⟨136296053515, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨323072126866, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r30845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 582186462994 1114512556032 :=
  path (face J) hinv route15r30845 (by decide +kernel)

/-- Row (2,15), `t = 30897 + 59049z`: buyer `583167930130 + 1114512556032z`. -/
def route15r30897 : Chain :=
  ⟨⟨583167930130, 1114512556032⟩, 21,
    [⟨⟨485425157131, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨485425156978, 927712935936⟩, false, 35, 35⟩,
     ⟨⟨242712578548, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨80904192850, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r30897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583167930130 1114512556032 :=
  path (face J) hinv route15r30897 (by decide +kernel)

/-- Row (2,15), `t = 31183 + 59049z`: buyer `588565999378 + 1114512556032z`. -/
def route15r31183 : Chain :=
  ⟨⟨588565999378, 1114512556032⟩, 21,
    [⟨⟨51671089108, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨551158284052, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨275579142004, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨326612316340, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r31183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 588565999378 1114512556032 :=
  path (face J) hinv route15r31183 (by decide +kernel)

/-- Row (2,15), `t = 31385 + 59049z`: buyer `592378621714 + 1114512556032z`. -/
def route15r31385 : Chain :=
  ⟨⟨592378621714, 1114512556032⟩, 21,
    [⟨⟨328728050866, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨328728050875, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r31385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 592378621714 1114512556032 :=
  path (face J) hinv route15r31385 (by decide +kernel)

/-- Row (2,15), `t = 31422 + 59049z`: buyer `593076973330 + 1114512556032z`. -/
def route15r31422 : Chain :=
  ⟨⟨593076973330, 1114512556032⟩, 21,
    [⟨⟨46913315275, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨263589765931, 495338913792⟩, false, 23, 23⟩,
     ⟨⟨370255034674, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨329115586411, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r31422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 593076973330 1114512556032 :=
  path (face J) hinv route15r31422 (by decide +kernel)

/-- Row (2,15), `t = 31473 + 59049z`: buyer `594039566098 + 1114512556032z`. -/
def route15r31473 : Chain :=
  ⟨⟨594039566098, 1114512556032⟩, 21,
    [⟨⟨234682297714, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨78227432587, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨329649757012, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r31473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 594039566098 1114512556032 :=
  path (face J) hinv route15r31473 (by decide +kernel)

/-- Row (2,15), `t = 31628 + 59049z`: buyer `596965093138 + 1114512556032z`. -/
def route15r31628 : Chain :=
  ⟨⟨596965093138, 1114512556032⟩, 21,
    [⟨⟨165636608338, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r31628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 596965093138 1114512556032 :=
  path (face J) hinv route15r31628 (by decide +kernel)

/-- Row (2,15), `t = 31713 + 59049z`: buyer `598569414418 + 1114512556032z`. -/
def route15r31713 : Chain :=
  ⟨⟨598569414418, 1114512556032⟩, 21,
    [⟨⟨166081750507, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r31713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 598569414418 1114512556032 :=
  path (face J) hinv route15r31713 (by decide +kernel)

/-- Row (2,15), `t = 31857 + 59049z`: buyer `601287323410 + 1114512556032z`. -/
def route15r31857 : Chain :=
  ⟨⟨601287323410, 1114512556032⟩, 21,
    [⟨⟨333671747419, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r31857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601287323410 1114512556032 :=
  path (face J) hinv route15r31857 (by decide +kernel)

/-- Row (2,15), `t = 32067 + 59049z`: buyer `605250940690 + 1114512556032z`. -/
def route15r32067 : Chain :=
  ⟨⟨605250940690, 1114512556032⟩, 21,
    [⟨⟨318815310322, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨5604175378, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨83967818356, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r32067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 605250940690 1114512556032 :=
  path (face J) hinv route15r32067 (by decide +kernel)

/-- Row (2,15), `t = 32235 + 59049z`: buyer `608421834514 + 1114512556032z`. -/
def route15r32235 : Chain :=
  ⟨⟨608421834514, 1114512556032⟩, 21,
    [⟨⟨189917378002, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5275482715, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨337630894228, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 608421834514 1114512556032 :=
  path (face J) hinv route15r32235 (by decide +kernel)

/-- Row (2,15), `t = 32369 + 59049z`: buyer `610950999826 + 1114512556032z`. -/
def route15r32369 : Chain :=
  ⟨⟨610950999826, 1114512556032⟩, 21,
    [⟨⟨107272603531, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨339034401298, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 610950999826 1114512556032 :=
  path (face J) hinv route15r32369 (by decide +kernel)

/-- Row (2,15), `t = 32474 + 59049z`: buyer `612932808466 + 1114512556032z`. -/
def route15r32474 : Chain :=
  ⟨⟨612932808466, 1114512556032⟩, 21,
    [⟨⟨382650934834, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨10629192619, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨340134164299, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 612932808466 1114512556032 :=
  path (face J) hinv route15r32474 (by decide +kernel)

/-- Row (2,15), `t = 32568 + 59049z`: buyer `614706999058 + 1114512556032z`. -/
def route15r32568 : Chain :=
  ⟨⟨614706999058, 1114512556032⟩, 21,
    [⟨⟨518659030450, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨161898139666, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨95939638219, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨341118714034, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 614706999058 1114512556032 :=
  path (face J) hinv route15r32568 (by decide +kernel)

/-- Row (2,15), `t = 32616 + 59049z`: buyer `615612968722 + 1114512556032z`. -/
def route15r32616 : Chain :=
  ⟨⟨615612968722, 1114512556032⟩, 21,
    [⟨⟨20267093620, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨341621462836, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 615612968722 1114512556032 :=
  path (face J) hinv route15r32616 (by decide +kernel)

/-- Row (2,15), `t = 32619 + 59049z`: buyer `615669591826 + 1114512556032z`. -/
def route15r32619 : Chain :=
  ⟨⟨615669591826, 1114512556032⟩, 21,
    [⟨⟨162151662043, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨341652884635, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r32619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 615669591826 1114512556032 :=
  path (face J) hinv route15r32619 (by decide +kernel)

/-- Row (2,15), `t = 32764 + 59049z`: buyer `618406375186 + 1114512556032z`. -/
def route15r32764 : Chain :=
  ⟨⟨618406375186, 1114512556032⟩, 21,
    [⟨⟨549694555723, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨343171604971, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r32764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 618406375186 1114512556032 :=
  path (face J) hinv route15r32764 (by decide +kernel)

/-- Row (2,15), `t = 32997 + 59049z`: buyer `622804102930 + 1114512556032z`. -/
def route15r32997 : Chain :=
  ⟨⟨622804102930, 1114512556032⟩, 21,
    [⟨⟨246046065355, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨262745480980, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨172806015700, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨345612031444, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r32997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 622804102930 1114512556032 :=
  path (face J) hinv route15r32997 (by decide +kernel)

/-- Row (2,15), `t = 33027 + 59049z`: buyer `623370333970 + 1114512556032z`. -/
def route15r33027 : Chain :=
  ⟨⟨623370333970, 1114512556032⟩, 21,
    [⟨⟨583750545931, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨246269761300, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨172963124722, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r33027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 623370333970 1114512556032 :=
  path (face J) hinv route15r33027 (by decide +kernel)

/-- Row (2,15), `t = 33711 + 59049z`: buyer `636280401682 + 1114512556032z`. -/
def route15r33711 : Chain :=
  ⟨⟨636280401682, 1114512556032⟩, 21,
    [⟨⟨198613361170, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨353090419858, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r33711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 636280401682 1114512556032 :=
  path (face J) hinv route15r33711 (by decide +kernel)

/-- Row (2,15), `t = 34058 + 59049z`: buyer `642829807378 + 1114512556032z`. -/
def route15r34058 : Chain :=
  ⟨⟨642829807378, 1114512556032⟩, 21,
    [⟨⟨50848842187, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨80353725931, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨23808511387, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨80353725940, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨89181218683, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r34058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642829807378 1114512556032 :=
  path (face J) hinv route15r34058 (by decide +kernel)

/-- Row (2,15), `t = 34062 + 59049z`: buyer `642905304850 + 1114512556032z`. -/
def route15r34062 : Chain :=
  ⟨⟨642905304850, 1114512556032⟩, 21,
    [⟨⟨50854814155, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨80363163115, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨321452652466, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨56441618011, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨22297923154, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r34062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642905304850 1114512556032 :=
  path (face J) hinv route15r34062 (by decide +kernel)

/-- Row (2,15), `t = 34092 + 59049z`: buyer `643471535890 + 1114512556032z`. -/
def route15r34092 : Chain :=
  ⟨⟨643471535890, 1114512556032⟩, 21,
    [⟨⟨542929108402, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨225965313010, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨89270247115, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨357080988466, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643471535890 1114512556032 :=
  path (face J) hinv route15r34092 (by decide +kernel)

/-- Row (2,15), `t = 34143 + 59049z`: buyer `644434128658 + 1114512556032z`. -/
def route15r34143 : Chain :=
  ⟨⟨644434128658, 1114512556032⟩, 21,
    [⟨⟨357615159067, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r34143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 644434128658 1114512556032 :=
  path (face J) hinv route15r34143 (by decide +kernel)

/-- Row (2,15), `t = 34251 + 59049z`: buyer `646472560402 + 1114512556032z`. -/
def route15r34251 : Chain :=
  ⟨⟨646472560402, 1114512556032⟩, 21,
    [⟨⟨358746343867, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r34251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 646472560402 1114512556032 :=
  path (face J) hinv route15r34251 (by decide +kernel)

/-- Row (2,15), `t = 34301 + 59049z`: buyer `647416278802 + 1114512556032z`. -/
def route15r34301 : Chain :=
  ⟨⟨647416278802, 1114512556032⟩, 21,
    [⟨⟨51211639243, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨80927034859, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨23978380699, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨80927034868, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨44908755067, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r34301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 647416278802 1114512556032 :=
  path (face J) hinv route15r34301 (by decide +kernel)

/-- Row (2,15), `t = 34305 + 59049z`: buyer `647491776274 + 1114512556032z`. -/
def route15r34305 : Chain :=
  ⟨⟨647491776274, 1114512556032⟩, 21,
    [⟨⟨51217611211, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨538967904427, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨101056482091, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨359311936267, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r34305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 647491776274 1114512556032 :=
  path (face J) hinv route15r34305 (by decide +kernel)

/-- Row (2,15), `t = 34379 + 59049z`: buyer `648888479506 + 1114512556032z`. -/
def route15r34379 : Chain :=
  ⟨⟨648888479506, 1114512556032⟩, 21,
    [⟨⟨128175502123, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨360087007339, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648888479506 1114512556032 :=
  path (face J) hinv route15r34379 (by decide +kernel)

/-- Row (2,15), `t = 34380 + 59049z`: buyer `648907353874 + 1114512556032z`. -/
def route15r34380 : Chain :=
  ⟨⟨648907353874, 1114512556032⟩, 21,
    [⟨⟨151916124907, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨341811281044, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨273757789972, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨180048740635, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r34380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648907353874 1114512556032 :=
  path (face J) hinv route15r34380 (by decide +kernel)

/-- Row (2,15), `t = 34465 + 59049z`: buyer `650511675154 + 1114512556032z`. -/
def route15r34465 : Chain :=
  ⟨⟨650511675154, 1114512556032⟩, 21,
    [⟨⟨578232600139, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨180493882507, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨180493882804, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r34465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 650511675154 1114512556032 :=
  path (face J) hinv route15r34465 (by decide +kernel)

/-- Row (2,15), `t = 34494 + 59049z`: buyer `651059031826 + 1114512556032z`. -/
def route15r34494 : Chain :=
  ⟨⟨651059031826, 1114512556032⟩, 21,
    [⟨⟨228629783467, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨274665529108, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨10717021099, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨180645754834, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r34494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651059031826 1114512556032 :=
  path (face J) hinv route15r34494 (by decide +kernel)

/-- Row (2,15), `t = 34521 + 59049z`: buyer `651568639762 + 1114512556032z`. -/
def route15r34521 : Chain :=
  ⟨⟨651568639762, 1114512556032⟩, 21,
    [⟨⟨51540097483, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨81446079979, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨325784319922, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨45196788187, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨361574305876, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651568639762 1114512556032 :=
  path (face J) hinv route15r34521 (by decide +kernel)

/-- Row (2,15), `t = 34524 + 59049z`: buyer `651625262866 + 1114512556032z`. -/
def route15r34524 : Chain :=
  ⟨⟨651625262866, 1114512556032⟩, 21,
    [⟨⟨128716101307, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨361605727675, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651625262866 1114512556032 :=
  path (face J) hinv route15r34524 (by decide +kernel)

/-- Row (2,15), `t = 34556 + 59049z`: buyer `652229242642 + 1114512556032z`. -/
def route15r34556 : Chain :=
  ⟨⟨652229242642, 1114512556032⟩, 21,
    [⟨⟨114520360843, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨515341623979, 880602513408⟩, true, 27, 27⟩,
     ⟨⟨180970446772, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r34556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 652229242642 1114512556032 :=
  path (face J) hinv route15r34556 (by decide +kernel)

/-- Row (2,15), `t = 34653 + 59049z`: buyer `654060056338 + 1114512556032z`. -/
def route15r34653 : Chain :=
  ⟨⟨654060056338, 1114512556032⟩, 21,
    [⟨⟨181478432539, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r34653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 654060056338 1114512556032 :=
  path (face J) hinv route15r34653 (by decide +kernel)

/-- Row (2,15), `t = 34738 + 59049z`: buyer `655664377618 + 1114512556032z`. -/
def route15r34738 : Chain :=
  ⟨⟨655664377618, 1114512556032⟩, 21,
    [⟨⟨194270926708, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨129513951163, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨674551828, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨181923574708, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r34738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 655664377618 1114512556032 :=
  path (face J) hinv route15r34738 (by decide +kernel)

/-- Row (2,15), `t = 34811 + 59049z`: buyer `657042206482 + 1114512556032z`. -/
def route15r34811 : Chain :=
  ⟨⟨657042206482, 1114512556032⟩, 21,
    [⟨⟨136729404955, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨12818381707, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨364611746548, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657042206482 1114512556032 :=
  path (face J) hinv route15r34811 (by decide +kernel)

/-- Row (2,15), `t = 34814 + 59049z`: buyer `657098829586 + 1114512556032z`. -/
def route15r34814 : Chain :=
  ⟨⟨657098829586, 1114512556032⟩, 21,
    [⟨⟨51977544139, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨82137353707, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨328549414834, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨364643168347, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r34814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657098829586 1114512556032 :=
  path (face J) hinv route15r34814 (by decide +kernel)

/-- Row (2,15), `t = 34854 + 59049z`: buyer `657853804306 + 1114512556032z`. -/
def route15r34854 : Chain :=
  ⟨⟨657853804306, 1114512556032⟩, 21,
    [⟨⟨173261907307, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨231015876139, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨51336861364, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨231015876427, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨365062125682, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r34854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657853804306 1114512556032 :=
  path (face J) hinv route15r34854 (by decide +kernel)

/-- Row (2,15), `t = 34868 + 59049z`: buyer `658118045458 + 1114512556032z`. -/
def route15r34868 : Chain :=
  ⟨⟨658118045458, 1114512556032⟩, 21,
    [⟨⟨52058165707, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨82264755691, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨329059022770, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨365208760747, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r34868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 658118045458 1114512556032 :=
  path (face J) hinv route15r34868 (by decide +kernel)

/-- Row (2,15), `t = 35034 + 59049z`: buyer `661251190546 + 1114512556032z`. -/
def route15r35034 : Chain :=
  ⟨⟨661251190546, 1114512556032⟩, 21,
    [⟨⟨52306002379, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨154805948596, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨103203965746, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨183473716843, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r35034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 661251190546 1114512556032 :=
  path (face J) hinv route15r35034 (by decide +kernel)

/-- Row (2,15), `t = 35115 + 59049z`: buyer `662780014354 + 1114512556032z`. -/
def route15r35115 : Chain :=
  ⟨⟨662780014354, 1114512556032⟩, 21,
    [⟨⟨413770300075, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨77581931275, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨6136851988, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨91948955572, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r35115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 662780014354 1114512556032 :=
  path (face J) hinv route15r35115 (by decide +kernel)

/-- Row (2,15), `t = 35136 + 59049z`: buyer `663176376082 + 1114512556032z`. -/
def route15r35136 : Chain :=
  ⟨⟨663176376082, 1114512556032⟩, 21,
    [⟨⟨196496704018, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨184007887435, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨184007887444, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r35136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 663176376082 1114512556032 :=
  path (face J) hinv route15r35136 (by decide +kernel)

/-- Row (2,15), `t = 35192 + 59049z`: buyer `664233340690 + 1114512556032z`. -/
def route15r35192 : Chain :=
  ⟨⟨664233340690, 1114512556032⟩, 21,
    [⟨⟨43735528603, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨147607409035, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨31135937842, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨184301157547, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨368602315156, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r35192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 664233340690 1114512556032 :=
  path (face J) hinv route15r35192 (by decide +kernel)

/-- Row (2,15), `t = 35196 + 59049z`: buyer `664308838162 + 1114512556032z`. -/
def route15r35196 : Chain :=
  ⟨⟨664308838162, 1114512556032⟩, 21,
    [⟨⟨276483158164, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨92161052722, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r35196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 664308838162 1114512556032 :=
  path (face J) hinv route15r35196 (by decide +kernel)

/-- Row (2,15), `t = 35235 + 59049z`: buyer `665044938514 + 1114512556032z`. -/
def route15r35235 : Chain :=
  ⟨⟨665044938514, 1114512556032⟩, 21,
    [⟨⟨98525176075, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨369052694290, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r35235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 665044938514 1114512556032 :=
  path (face J) hinv route15r35235 (by decide +kernel)

/-- Row (2,15), `t = 35313 + 59049z`: buyer `666517139218 + 1114512556032z`. -/
def route15r35313 : Chain :=
  ⟨⟨666517139218, 1114512556032⟩, 21,
    [⟨⟨52722547147, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨208051684372, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨312077526571, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨184934830546, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r35313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 666517139218 1114512556032 :=
  path (face J) hinv route15r35313 (by decide +kernel)

/-- Row (2,15), `t = 35573 + 59049z`: buyer `671424474898 + 1114512556032z`. -/
def route15r35573 : Chain :=
  ⟨⟨671424474898, 1114512556032⟩, 21,
    [⟨⟨9824226427, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨582833746, 967458816⟩, false, 14, 14⟩,
     ⟨⟨372592883764, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r35573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 671424474898 1114512556032 :=
  path (face J) hinv route15r35573 (by decide +kernel)

/-- Row (2,15), `t = 35667 + 59049z`: buyer `673198665490 + 1114512556032z`. -/
def route15r35667 : Chain :=
  ⟨⟨673198665490, 1114512556032⟩, 21,
    [⟨⟨373577433499, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r35667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673198665490 1114512556032 :=
  path (face J) hinv route15r35667 (by decide +kernel)

/-- Row (2,15), `t = 35813 + 59049z`: buyer `675954323218 + 1114512556032z`. -/
def route15r35813 : Chain :=
  ⟨⟨675954323218, 1114512556032⟩, 21,
    [⟨⟨66760920811, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨187553313883, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r35813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675954323218 1114512556032 :=
  path (face J) hinv route15r35813 (by decide +kernel)

/-- Row (2,15), `t = 35898 + 59049z`: buyer `677558644498 + 1114512556032z`. -/
def route15r35898 : Chain :=
  ⟨⟨677558644498, 1114512556032⟩, 21,
    [⟨⟨571690106290, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨634494789163, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨70499421019, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨375996912274, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨187998456052, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r35898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 677558644498 1114512556032 :=
  path (face J) hinv route15r35898 (by decide +kernel)

/-- Row (2,15), `t = 36048 + 59049z`: buyer `680389799698 + 1114512556032z`. -/
def route15r36048 : Chain :=
  ⟨⟨680389799698, 1114512556032⟩, 21,
    [⟨⟨67198992562, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨377568002107, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r36048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 680389799698 1114512556032 :=
  path (face J) hinv route15r36048 (by decide +kernel)

/-- Row (2,15), `t = 36324 + 59049z`: buyer `685599125266 + 1114512556032z`. -/
def route15r36324 : Chain :=
  ⟨⟨685599125266, 1114512556032⟩, 21,
    [⟨⟨214008079339, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨5642791147, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨80253029620, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨626976811, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨47557350964, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r36324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 685599125266 1114512556032 :=
  path (face J) hinv route15r36324 (by decide +kernel)

/-- Row (2,15), `t = 36335 + 59049z`: buyer `685806743314 + 1114512556032z`. -/
def route15r36335 : Chain :=
  ⟨⟨685806743314, 1114512556032⟩, 21,
    [⟨⟨54248384971, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨50800499506, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨428145773707, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨380574020980, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r36335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 685806743314 1114512556032 :=
  path (face J) hinv route15r36335 (by decide +kernel)

/-- Row (2,15), `t = 36483 + 59049z`: buyer `688600149778 + 1114512556032z`. -/
def route15r36483 : Chain :=
  ⟨⟨688600149778, 1114512556032⟩, 21,
    [⟨⟨54469347787, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨86075018731, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨344300074930, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨181359710299, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨483625894123, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨382124163115, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r36483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 688600149778 1114512556032 :=
  path (face J) hinv route15r36483 (by decide +kernel)

/-- Row (2,15), `t = 36569 + 59049z`: buyer `690223345426 + 1114512556032z`. -/
def route15r36569 : Chain :=
  ⟨⟨690223345426, 1114512556032⟩, 21,
    [⟨⟨13465719892, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨191512460692, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r36569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 690223345426 1114512556032 :=
  path (face J) hinv route15r36569 (by decide +kernel)

/-- Row (2,15), `t = 36746 + 59049z`: buyer `693564108562 + 1114512556032z`. -/
def route15r36746 : Chain :=
  ⟨⟨693564108562, 1114512556032⟩, 21,
    [⟨⟨577318211371, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨137000317780, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨192439403794, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r36746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 693564108562 1114512556032 :=
  path (face J) hinv route15r36746 (by decide +kernel)

/-- Row (2,15), `t = 36759 + 59049z`: buyer `693809475346 + 1114512556032z`. -/
def route15r36759 : Chain :=
  ⟨⟨693809475346, 1114512556032⟩, 21,
    [⟨⟨365463427339, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨8565549076, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨385014968722, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r36759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 693809475346 1114512556032 :=
  path (face J) hinv route15r36759 (by decide +kernel)

/-- Row (2,15), `t = 36848 + 59049z`: buyer `695489294098 + 1114512556032z`. -/
def route15r36848 : Chain :=
  ⟨⟨695489294098, 1114512556032⟩, 21,
    [⟨⟨192973574386, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨61058045035, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨192973574395, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r36848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 695489294098 1114512556032 :=
  path (face J) hinv route15r36848 (by decide +kernel)

/-- Row (2,15), `t = 36864 + 59049z`: buyer `695791283986 + 1114512556032z`. -/
def route15r36864 : Chain :=
  ⟨⟨695791283986, 1114512556032⟩, 21,
    [⟨⟨244338228667, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨386114731723, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r36864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 695791283986 1114512556032 :=
  path (face J) hinv route15r36864 (by decide +kernel)

/-- Row (2,15), `t = 36924 + 59049z`: buyer `696923746066 + 1114512556032z`. -/
def route15r36924 : Chain :=
  ⟨⟨696923746066, 1114512556032⟩, 21,
    [⟨⟨55127757259, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨137663949844, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨45887983282, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨96685791931, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r36924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 696923746066 1114512556032 :=
  path (face J) hinv route15r36924 (by decide +kernel)

/-- Row (2,15), `t = 37097 + 59049z`: buyer `700189011730 + 1114512556032z`. -/
def route15r37097 : Chain :=
  ⟨⟨700189011730, 1114512556032⟩, 21,
    [⟨⟨388555158187, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨388555158196, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 700189011730 1114512556032 :=
  path (face J) hinv route15r37097 (by decide +kernel)

/-- Row (2,15), `t = 37188 + 59049z`: buyer `701906579218 + 1114512556032z`. -/
def route15r37188 : Chain :=
  ⟨⟨701906579218, 1114512556032⟩, 21,
    [⟨⟨184864284235, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨54774602740, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨73032803659, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨389508286132, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 701906579218 1114512556032 :=
  path (face J) hinv route15r37188 (by decide +kernel)

/-- Row (2,15), `t = 37191 + 59049z`: buyer `701963202322 + 1114512556032z`. -/
def route15r37191 : Chain :=
  ⟨⟨701963202322, 1114512556032⟩, 21,
    [⟨⟨389539707931, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 701963202322 1114512556032 :=
  path (face J) hinv route15r37191 (by decide +kernel)

/-- Row (2,15), `t = 37422 + 59049z`: buyer `706323181330 + 1114512556032z`. -/
def route15r37422 : Chain :=
  ⟨⟨706323181330, 1114512556032⟩, 21,
    [⟨⟨418561885234, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨73492347412, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨195979593268, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r37422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 706323181330 1114512556032 :=
  path (face J) hinv route15r37422 (by decide +kernel)

/-- Row (2,15), `t = 37626 + 59049z`: buyer `710173552402 + 1114512556032z`. -/
def route15r37626 : Chain :=
  ⟨⟨710173552402, 1114512556032⟩, 21,
    [⟨⟨56175837643, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨532630164331, 835884417024⟩, false, 19, 19⟩,
     ⟨⟨591143803444, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨6575681044, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨394095868939, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710173552402 1114512556032 :=
  path (face J) hinv route15r37626 (by decide +kernel)

/-- Row (2,15), `t = 37663 + 59049z`: buyer `710871904018 + 1114512556032z`. -/
def route15r37663 : Chain :=
  ⟨⟨710871904018, 1114512556032⟩, 21,
    [⟨⟨394483404475, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨249634029394, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r37663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710871904018 1114512556032 :=
  path (face J) hinv route15r37663 (by decide +kernel)

/-- Row (2,15), `t = 37734 + 59049z`: buyer `712211984146 + 1114512556032z`. -/
def route15r37734 : Chain :=
  ⟨⟨712211984146, 1114512556032⟩, 21,
    [⟨⟨395227053739, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r37734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 712211984146 1114512556032 :=
  path (face J) hinv route15r37734 (by decide +kernel)

/-- Row (2,15), `t = 37811 + 59049z`: buyer `713665310482 + 1114512556032z`. -/
def route15r37811 : Chain :=
  ⟨⟨713665310482, 1114512556032⟩, 21,
    [⟨⟨250614978706, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨31326872338, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨396033546610, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 713665310482 1114512556032 :=
  path (face J) hinv route15r37811 (by decide +kernel)

/-- Row (2,15), `t = 37862 + 59049z`: buyer `714627903250 + 1114512556032z`. -/
def route15r37862 : Chain :=
  ⟨⟨714627903250, 1114512556032⟩, 21,
    [⟨⟨141161067307, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨396567717211, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r37862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 714627903250 1114512556032 :=
  path (face J) hinv route15r37862 (by decide +kernel)

/-- Row (2,15), `t = 38007 + 59049z`: buyer `717364686610 + 1114512556032z`. -/
def route15r38007 : Chain :=
  ⟨⟨717364686610, 1114512556032⟩, 21,
    [⟨⟨141701666491, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨398086437547, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r38007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 717364686610 1114512556032 :=
  path (face J) hinv route15r38007 (by decide +kernel)

/-- Row (2,15), `t = 38058 + 59049z`: buyer `718327279378 + 1114512556032z`. -/
def route15r38058 : Chain :=
  ⟨⟨718327279378, 1114512556032⟩, 21,
    [⟨⟨126126051796, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨199310304187, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨398620608148, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r38058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 718327279378 1114512556032 :=
  path (face J) hinv route15r38058 (by decide +kernel)

/-- Row (2,15), `t = 38533 + 59049z`: buyer `727292604178 + 1114512556032z`. -/
def route15r38533 : Chain :=
  ⟨⟨727292604178, 1114512556032⟩, 21,
    [⟨⟨646482314827, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨403595726491, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r38533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 727292604178 1114512556032 :=
  path (face J) hinv route15r38533 (by decide +kernel)

/-- Row (2,15), `t = 38679 + 59049z`: buyer `730048261906 + 1114512556032z`. -/
def route15r38679 : Chain :=
  ⟨⟨730048261906, 1114512556032⟩, 21,
    [⟨⟨57747958219, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨91256032747, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨365024130994, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨202562460379, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r38679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 730048261906 1114512556032 :=
  path (face J) hinv route15r38679 (by decide +kernel)

/-- Row (2,15), `t = 38752 + 59049z`: buyer `731426090770 + 1114512556032z`. -/
def route15r38752 : Chain :=
  ⟨⟨731426090770, 1114512556032⟩, 21,
    [⟨⟨304417138420, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨405889517899, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨456625707634, 695784701952⟩, false, 33, 33⟩], 21⟩

theorem row15r38752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731426090770 1114512556032 :=
  path (face J) hinv route15r38752 (by decide +kernel)

/-- Row (2,15), `t = 38769 + 59049z`: buyer `731746955026 + 1114512556032z`. -/
def route15r38769 : Chain :=
  ⟨⟨731746955026, 1114512556032⟩, 21,
    [⟨⟨406067574763, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r38769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731746955026 1114512556032 :=
  path (face J) hinv route15r38769 (by decide +kernel)

/-- Row (2,15), `t = 38855 + 59049z`: buyer `733370150674 + 1114512556032z`. -/
def route15r38855 : Chain :=
  ⟨⟨733370150674, 1114512556032⟩, 21,
    [⟨⟨203484166507, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨162971144587, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨144863239636, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨25435520884, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨203484166516, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r38855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 733370150674 1114512556032 :=
  path (face J) hinv route15r38855 (by decide +kernel)

/-- Row (2,15), `t = 38911 + 59049z`: buyer `734427115282 + 1114512556032z`. -/
def route15r38911 : Chain :=
  ⟨⟨734427115282, 1114512556032⟩, 21,
    [⟨⟨652824102475, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨38208269332, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨407554873300, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r38911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 734427115282 1114512556032 :=
  path (face J) hinv route15r38911 (by decide +kernel)

/-- Row (2,15), `t = 39292 + 59049z`: buyer `741618249490 + 1114512556032z`. -/
def route15r39292 : Chain :=
  ⟨⟨741618249490, 1114512556032⟩, 21,
    [⟨⟨58663162315, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨154329540724, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨617318163028, 927712935936⟩, false, 35, 35⟩,
     ⟨⟨411545441908, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r39292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 741618249490 1114512556032 :=
  path (face J) hinv route15r39292 (by decide +kernel)

/-- Row (2,15), `t = 39335 + 59049z`: buyer `742429847314 + 1114512556032z`. -/
def route15r39335 : Chain :=
  ⟨⟨742429847314, 1114512556032⟩, 21,
    [⟨⟨58727360971, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨54994803508, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨65179026379, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨411995821042, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r39335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 742429847314 1114512556032 :=
  path (face J) hinv route15r39335 (by decide +kernel)

/-- Row (2,15), `t = 39435 + 59049z`: buyer `744317284114 + 1114512556032z`. -/
def route15r39435 : Chain :=
  ⟨⟨744317284114, 1114512556032⟩, 21,
    [⟨⟨58876660171, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨147025636372, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨154891206091, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨206521607188, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r39435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 744317284114 1114512556032 :=
  path (face J) hinv route15r39435 (by decide +kernel)

/-- Row (2,15), `t = 40054 + 59049z`: buyer `756000517906 + 1114512556032z`. -/
def route15r40054 : Chain :=
  ⟨⟨756000517906, 1114512556032⟩, 21,
    [⟨⟨672000460363, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨353975551282, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨419526579124, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r40054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 756000517906 1114512556032 :=
  path (face J) hinv route15r40054 (by decide +kernel)

/-- Row (2,15), `t = 40145 + 59049z`: buyer `757718085394 + 1114512556032z`. -/
def route15r40145 : Chain :=
  ⟨⟨757718085394, 1114512556032⟩, 21,
    [⟨⟨236519835220, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨399127222036, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨420479707060, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r40145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 757718085394 1114512556032 :=
  path (face J) hinv route15r40145 (by decide +kernel)

/-- Row (2,15), `t = 40327 + 59049z`: buyer `761153220370 + 1114512556032z`. -/
def route15r40327 : Chain :=
  ⟨⟨761153220370, 1114512556032⟩, 21,
    [⟨⟨225526880116, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨507435480370, 743008370688⟩, false, 22, 22⟩,
     ⟨⟨267291117172, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨422385962932, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r40327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 761153220370 1114512556032 :=
  path (face J) hinv route15r40327 (by decide +kernel)

/-- Row (2,15), `t = 40374 + 59049z`: buyer `762040315666 + 1114512556032z`. -/
def route15r40374 : Chain :=
  ⟨⟨762040315666, 1114512556032⟩, 21,
    [⟨⟨89200878283, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨100350988075, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨211439118898, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r40374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762040315666 1114512556032 :=
  path (face J) hinv route15r40374 (by decide +kernel)

/-- Row (2,15), `t = 40379 + 59049z`: buyer `762134687506 + 1114512556032z`. -/
def route15r40379 : Chain :=
  ⟨⟨762134687506, 1114512556032⟩, 21,
    [⟨⟨401453662555, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨26433162955, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨211465303732, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r40379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762134687506 1114512556032 :=
  path (face J) hinv route15r40379 (by decide +kernel)

/-- Row (2,15), `t = 40461 + 59049z`: buyer `763682385682 + 1114512556032z`. -/
def route15r40461 : Chain :=
  ⟨⟨763682385682, 1114512556032⟩, 21,
    [⟨⟨423789470011, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2483141419, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨105947367499, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r40461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763682385682 1114512556032 :=
  path (face J) hinv route15r40461 (by decide +kernel)

/-- Row (2,15), `t = 40579 + 59049z`: buyer `765909561106 + 1114512556032z`. -/
def route15r40579 : Chain :=
  ⟨⟨765909561106, 1114512556032⟩, 21,
    [⟨⟨478153568395, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨478153568404, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨53128174267, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨268961382226, 391378894848⟩, false, 29, 29⟩], 21⟩

theorem row15r40579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 765909561106 1114512556032 :=
  path (face J) hinv route15r40579 (by decide +kernel)

/-- Row (2,15), `t = 40725 + 59049z`: buyer `768665218834 + 1114512556032z`. -/
def route15r40725 : Chain :=
  ⟨⟨768665218834, 1114512556032⟩, 21,
    [⟨⟨648561278386, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨179952716980, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨426554588404, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r40725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 768665218834 1114512556032 :=
  path (face J) hinv route15r40725 (by decide +kernel)

/-- Row (2,15), `t = 40728 + 59049z`: buyer `768721841938 + 1114512556032z`. -/
def route15r40728 : Chain :=
  ⟨⟨768721841938, 1114512556032⟩, 21,
    [⟨⟨60807098827, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨96090230251, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨384360921010, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨426586010203, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r40728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 768721841938 1114512556032 :=
  path (face J) hinv route15r40728 (by decide +kernel)

/-- Row (2,15), `t = 40857 + 59049z`: buyer `771156635410 + 1114512556032z`. -/
def route15r40857 : Chain :=
  ⟨⟨771156635410, 1114512556032⟩, 21,
    [⟨⟨60999694795, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨213968573812, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨120357322795, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨213968573803, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r40857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 771156635410 1114512556032 :=
  path (face J) hinv route15r40857 (by decide +kernel)

/-- Row (2,15), `t = 40938 + 59049z`: buyer `772685459218 + 1114512556032z`. -/
def route15r40938 : Chain :=
  ⟨⟨772685459218, 1114512556032⟩, 21,
    [⟨⟨407011270699, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨3179775547, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨40198643956, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨107196384052, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r40938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 772685459218 1114512556032 :=
  path (face J) hinv route15r40938 (by decide +kernel)

/-- Row (2,15), `t = 41106 + 59049z`: buyer `775856353042 + 1114512556032z`. -/
def route15r41106 : Chain :=
  ⟨⟨775856353042, 1114512556032⟩, 21,
    [⟨⟨61371449803, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨96982044139, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨387928176562, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨322908867883, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨430545157012, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r41106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 775856353042 1114512556032 :=
  path (face J) hinv route15r41106 (by decide +kernel)

/-- Row (2,15), `t = 41227 + 59049z`: buyer `778140151570 + 1114512556032z`. -/
def route15r41227 : Chain :=
  ⟨⟨778140151570, 1114512556032⟩, 21,
    [⟨⟨61552101835, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨97267518955, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨389070075826, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨107953125652, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨215906251474, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r41227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 778140151570 1114512556032 :=
  path (face J) hinv route15r41227 (by decide +kernel)

/-- Row (2,15), `t = 41238 + 59049z`: buyer `778347769618 + 1114512556032z`. -/
def route15r41238 : Chain :=
  ⟨⟨778347769618, 1114512556032⟩, 21,
    [⟨⟨273329257915, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨215963858107, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r41238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 778347769618 1114512556032 :=
  path (face J) hinv route15r41238 (by decide +kernel)

/-- Row (2,15), `t = 41345 + 59049z`: buyer `780367326994 + 1114512556032z`. -/
def route15r41345 : Chain :=
  ⟨⟨780367326994, 1114512556032⟩, 21,
    [⟨⟨154146632500, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨433048427083, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r41345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 780367326994 1114512556032 :=
  path (face J) hinv route15r41345 (by decide +kernel)

/-- Row (2,15), `t = 41721 + 59049z`: buyer `787464089362 + 1114512556032z`. -/
def route15r41721 : Chain :=
  ⟨⟨787464089362, 1114512556032⟩, 21,
    [⟨⟨737414931403, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨218493313012, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r41721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787464089362 1114512556032 :=
  path (face J) hinv route15r41721 (by decide +kernel)

/-- Row (2,15), `t = 41726 + 59049z`: buyer `787558461202 + 1114512556032z`. -/
def route15r41726 : Chain :=
  ⟨⟨787558461202, 1114512556032⟩, 21,
    [⟨⟨77783551723, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨437038995691, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r41726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787558461202 1114512556032 :=
  path (face J) hinv route15r41726 (by decide +kernel)

/-- Row (2,15), `t = 41834 + 59049z`: buyer `789596892946 + 1114512556032z`. -/
def route15r41834 : Chain :=
  ⟨⟨789596892946, 1114512556032⟩, 21,
    [⟨⟨62458347979, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨98699611627, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨394798446514, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨438170180491, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r41834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 789596892946 1114512556032 :=
  path (face J) hinv route15r41834 (by decide +kernel)

/-- Row (2,15), `t = 42000 + 59049z`: buyer `792730038034 + 1114512556032z`. -/
def route15r42000 : Chain :=
  ⟨⟨792730038034, 1114512556032⟩, 21,
    [⟨⟨62706184651, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨99091254763, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨396365019058, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨219954426715, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r42000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 792730038034 1114512556032 :=
  path (face J) hinv route15r42000 (by decide +kernel)

/-- Row (2,15), `t = 42249 + 59049z`: buyer `797429755666 + 1114512556032z`. -/
def route15r42249 : Chain :=
  ⟨⟨797429755666, 1114512556032⟩, 21,
    [⟨⟨63077939659, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨186686801515, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨157516988779, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨124457867659, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨442516862836, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r42249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 797429755666 1114512556032 :=
  path (face J) hinv route15r42249 (by decide +kernel)

/-- Row (2,15), `t = 42660 + 59049z`: buyer `805187120914 + 1114512556032z`. -/
def route15r42660 : Chain :=
  ⟨⟨805187120914, 1114512556032⟩, 21,
    [⟨⟨477147923506, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨111705412267, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨119286980884, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨223410824722, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r42660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805187120914 1114512556032 :=
  path (face J) hinv route15r42660 (by decide +kernel)

/-- Row (2,15), `t = 42673 + 59049z`: buyer `805432487698 + 1114512556032z`. -/
def route15r42673 : Chain :=
  ⟨⟨805432487698, 1114512556032⟩, 21,
    [⟨⟨715939989067, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨339791830804, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨119323331515, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨446957810578, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r42673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805432487698 1114512556032 :=
  path (face J) hinv route15r42673 (by decide +kernel)

/-- Row (2,15), `t = 42725 + 59049z`: buyer `806413954834 + 1114512556032z`. -/
def route15r42725 : Chain :=
  ⟨⟨806413954834, 1114512556032⟩, 21,
    [⟨⟨63788603851, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨212388860539, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨111875613778, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r42725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 806413954834 1114512556032 :=
  path (face J) hinv route15r42725 (by decide +kernel)

/-- Row (2,15), `t = 42762 + 59049z`: buyer `807112306450 + 1114512556032z`. -/
def route15r42762 : Chain :=
  ⟨⟨807112306450, 1114512556032⟩, 21,
    [⟨⟨681001008562, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨425145577051, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨340500504340, 470184984576⟩, true, 15, 15⟩,
     ⟨⟨358716580786, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨59786096788, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨223944995323, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r42762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 807112306450 1114512556032 :=
  path (face J) hinv route15r42762 (by decide +kernel)

/-- Row (2,15), `t = 42963 + 59049z`: buyer `810906054418 + 1114512556032z`. -/
def route15r42963 : Chain :=
  ⟨⟨810906054418, 1114512556032⟩, 21,
    [⟨⟨684201983410, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨189841746619, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨342100991764, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨47460436651, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨449995251250, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r42963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 810906054418 1114512556032 :=
  path (face J) hinv route15r42963 (by decide +kernel)

/-- Row (2,15), `t = 43011 + 59049z`: buyer `811812024082 + 1114512556032z`. -/
def route15r43011 : Chain :=
  ⟨⟨811812024082, 1114512556032⟩, 21,
    [⟨⟨481073792050, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨5939182612, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨450498000052, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r43011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 811812024082 1114512556032 :=
  path (face J) hinv route15r43011 (by decide +kernel)

/-- Row (2,15), `t = 43245 + 59049z`: buyer `816228626194 + 1114512556032z`. -/
def route15r43245 : Chain :=
  ⟨⟨816228626194, 1114512556032⟩, 21,
    [⟨⟨429947589106, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨7557672466, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨226474450228, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r43245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 816228626194 1114512556032 :=
  path (face J) hinv route15r43245 (by decide +kernel)

/-- Row (2,15), `t = 43251 + 59049z`: buyer `816341872402 + 1114512556032z`. -/
def route15r43251 : Chain :=
  ⟨⟨816341872402, 1114512556032⟩, 21,
    [⟨⟨764457318091, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨226505872027, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r43251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 816341872402 1114512556032 :=
  path (face J) hinv route15r43251 (by decide +kernel)

/-- Row (2,15), `t = 43301 + 59049z`: buyer `817285590802 + 1114512556032z`. -/
def route15r43301 : Chain :=
  ⟨⟨817285590802, 1114512556032⟩, 21,
    [⟨⟨64648567243, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨60539673394, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨53813043028, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨80719564564, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨453535440724, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r43301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817285590802 1114512556032 :=
  path (face J) hinv route15r43301 (by decide +kernel)

/-- Row (2,15), `t = 43395 + 59049z`: buyer `819059781394 + 1114512556032z`. -/
def route15r43395 : Chain :=
  ⟨⟨819059781394, 1114512556032⟩, 21,
    [⟨⟨454519990450, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨323579172628, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨454519990459, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r43395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 819059781394 1114512556032 :=
  path (face J) hinv route15r43395 (by decide +kernel)

/-- Row (2,15), `t = 43449 + 59049z`: buyer `820078997266 + 1114512556032z`. -/
def route15r43449 : Chain :=
  ⟨⟨820078997266, 1114512556032⟩, 21,
    [⟨⟨143991922699, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨455085582859, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r43449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820078997266 1114512556032 :=
  path (face J) hinv route15r43449 (by decide +kernel)

/-- Row (2,15), `t = 43689 + 59049z`: buyer `824608845586 + 1114512556032z`. -/
def route15r43689 : Chain :=
  ⟨⟨824608845586, 1114512556032⟩, 21,
    [⟨⟨64349905339, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨171599747572, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨228799663435, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨257399621362, 347892350976⟩, false, 32, 32⟩], 21⟩

theorem row15r43689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 824608845586 1114512556032 :=
  path (face J) hinv route15r43689 (by decide +kernel)

/-- Row (2,15), `t = 43776 + 59049z`: buyer `826250915602 + 1114512556032z`. -/
def route15r43776 : Chain :=
  ⟨⟨826250915602, 1114512556032⟩, 21,
    [⟨⟨458510559067, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r43776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 826250915602 1114512556032 :=
  path (face J) hinv route15r43776 (by decide +kernel)

/-- Row (2,15), `t = 43814 + 59049z`: buyer `826968141586 + 1114512556032z`. -/
def route15r43814 : Chain :=
  ⟨⟨826968141586, 1114512556032⟩, 21,
    [⟨⟨697754369458, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨516272139595, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨229454284267, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r43814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 826968141586 1114512556032 :=
  path (face J) hinv route15r43814 (by decide +kernel)

/-- Row (2,15), `t = 43895 + 59049z`: buyer `828496965394 + 1114512556032z`. -/
def route15r43895 : Chain :=
  ⟨⟨828496965394, 1114512556032⟩, 21,
    [⟨⟨65535404491, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨61370145586, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨229878478603, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨114939239284, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r43895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 828496965394 1114512556032 :=
  path (face J) hinv route15r43895 (by decide +kernel)

/-- Row (2,15), `t = 44007 + 59049z`: buyer `830610894610 + 1114512556032z`. -/
def route15r44007 : Chain :=
  ⟨⟨830610894610, 1114512556032⟩, 21,
    [⟨⟨700827942322, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨259273146187, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨12153428731, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨230465018836, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r44007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 830610894610 1114512556032 :=
  path (face J) hinv route15r44007 (by decide +kernel)

/-- Row (2,15), `t = 44444 + 59049z`: buyer `838858993426 + 1114512556032z`. -/
def route15r44444 : Chain :=
  ⟨⟨838858993426, 1114512556032⟩, 21,
    [⟨⟨294578741170, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨196385827348, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨16365485620, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨465507146548, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r44444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 838858993426 1114512556032 :=
  path (face J) hinv route15r44444 (by decide +kernel)

/-- Row (2,15), `t = 44538 + 59049z`: buyer `840633184018 + 1114512556032z`. -/
def route15r44538 : Chain :=
  ⟨⟨840633184018, 1114512556032⟩, 21,
    [⟨⟨466491696283, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r44538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 840633184018 1114512556032 :=
  path (face J) hinv route15r44538 (by decide +kernel)

/-- Row (2,15), `t = 44592 + 59049z`: buyer `841652399890 + 1114512556032z`. -/
def route15r44592 : Chain :=
  ⟨⟨841652399890, 1114512556032⟩, 21,
    [⟨⟨467057288683, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r44592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 841652399890 1114512556032 :=
  path (face J) hinv route15r44592 (by decide +kernel)

/-- Row (2,15), `t = 44700 + 59049z`: buyer `843690831634 + 1114512556032z`. -/
def route15r44700 : Chain :=
  ⟨⟨843690831634, 1114512556032⟩, 21,
    [⟨⟨296275518379, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨351141355243, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨468188473483, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r44700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 843690831634 1114512556032 :=
  path (face J) hinv route15r44700 (by decide +kernel)

/-- Row (2,15), `t = 44769 + 59049z`: buyer `844993163026 + 1114512556032z`. -/
def route15r44769 : Chain :=
  ⟨⟨844993163026, 1114512556032⟩, 21,
    [⟨⟨791287607602, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨197821901899, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨234455587444, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r44769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 844993163026 1114512556032 :=
  path (face J) hinv route15r44769 (by decide +kernel)

/-- Row (2,15), `t = 44855 + 59049z`: buyer `846616358674 + 1114512556032z`. -/
def route15r44855 : Chain :=
  ⟨⟨846616358674, 1114512556032⟩, 21,
    [⟨⟨66968676811, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨234905966578, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r44855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 846616358674 1114512556032 :=
  path (face J) hinv route15r44855 (by decide +kernel)

/-- Row (2,15), `t = 45249 + 59049z`: buyer `854052859666 + 1114512556032z`. -/
def route15r45249 : Chain :=
  ⟨⟨854052859666, 1114512556032⟩, 21,
    [⟨⟨67556915659, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨106756607467, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨427026429874, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨56233933147, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨473938662898, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r45249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 854052859666 1114512556032 :=
  path (face J) hinv route15r45249 (by decide +kernel)

/-- Row (2,15), `t = 45591 + 59049z`: buyer `860507893522 + 1114512556032z`. -/
def route15r45591 : Chain :=
  ⟨⟨860507893522, 1114512556032⟩, 21,
    [⟨⟨68067518923, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨169976867860, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨119380187026, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r45591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 860507893522 1114512556032 :=
  path (face J) hinv route15r45591 (by decide +kernel)

/-- Row (2,15), `t = 45719 + 59049z`: buyer `862923812626 + 1114512556032z`. -/
def route15r45719 : Chain :=
  ⟨⟨862923812626, 1114512556032⟩, 21,
    [⟨⟨170454086443, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨134679772027, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨239430705787, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r45719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 862923812626 1114512556032 :=
  path (face J) hinv route15r45719 (by decide +kernel)

/-- Row (2,15), `t = 45886 + 59049z`: buyer `866075832082 + 1114512556032z`. -/
def route15r45886 : Chain :=
  ⟨⟨866075832082, 1114512556032⟩, 21,
    [⟨⟨769845184075, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨365375741716, 470184984576⟩, false, 15, 15⟩,
     ⟨⟨128307530683, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨120152639611, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r45886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 866075832082 1114512556032 :=
  path (face J) hinv route15r45886 (by decide +kernel)

/-- Row (2,15), `t = 45920 + 59049z`: buyer `866717560594 + 1114512556032z`. -/
def route15r45920 : Chain :=
  ⟨⟨866717560594, 1114512556032⟩, 21,
    [⟨⟨101453907412, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨480966672178, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r45920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 866717560594 1114512556032 :=
  path (face J) hinv route15r45920 (by decide +kernel)

/-- Row (2,15), `t = 45968 + 59049z`: buyer `867623530258 + 1114512556032z`. -/
def route15r45968 : Chain :=
  ⟨⟨867623530258, 1114512556032⟩, 21,
    [⟨⟨270826549300, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨481469420980, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r45968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 867623530258 1114512556032 :=
  path (face J) hinv route15r45968 (by decide +kernel)

/-- Row (2,15), `t = 46208 + 59049z`: buyer `872153378578 + 1114512556032z`. -/
def route15r46208 : Chain :=
  ⟨⟨872153378578, 1114512556032⟩, 21,
    [⟨⟨241991582482, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38283824530, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨241991582491, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r46208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 872153378578 1114512556032 :=
  path (face J) hinv route15r46208 (by decide +kernel)

/-- Row (2,15), `t = 46293 + 59049z`: buyer `873757699858 + 1114512556032z`. -/
def route15r46293 : Chain :=
  ⟨⟨873757699858, 1114512556032⟩, 21,
    [⟨⟨136370657620, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨57531371284, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨181827543538, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨242436724660, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r46293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 873757699858 1114512556032 :=
  path (face J) hinv route15r46293 (by decide +kernel)

/-- Row (2,15), `t = 46608 + 59049z`: buyer `879703125778 + 1114512556032z`. -/
def route15r46608 : Chain :=
  ⟨⟨879703125778, 1114512556032⟩, 21,
    [⟨⟨488172738322, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r46608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 879703125778 1114512556032 :=
  path (face J) hinv route15r46608 (by decide +kernel)

/-- Row (2,15), `t = 46642 + 59049z`: buyer `880344854290 + 1114512556032z`. -/
def route15r46642 : Chain :=
  ⟨⟨880344854290, 1114512556032⟩, 21,
    [⟨⟨782528759371, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨488528852059, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r46642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 880344854290 1114512556032 :=
  path (face J) hinv route15r46642 (by decide +kernel)

/-- Row (2,15), `t = 46682 + 59049z`: buyer `881099829010 + 1114512556032z`. -/
def route15r46682 : Chain :=
  ⟨⟨881099829010, 1114512556032⟩, 21,
    [⟨⟨69696373195, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨825099428395, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨25784357131, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨733421714068, 927712935936⟩, false, 35, 35⟩,
     ⟨⟨488947809394, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r46682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 881099829010 1114512556032 :=
  path (face J) hinv route15r46682 (by decide +kernel)

/-- Row (2,15), `t = 46773 + 59049z`: buyer `882817396498 + 1114512556032z`. -/
def route15r46773 : Chain :=
  ⟨⟨882817396498, 1114512556032⟩, 21,
    [⟨⟨744877178290, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨413353915867, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨122475234331, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r46773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 882817396498 1114512556032 :=
  path (face J) hinv route15r46773 (by decide +kernel)

/-- Row (2,15), `t = 46878 + 59049z`: buyer `884799205138 + 1114512556032z`. -/
def route15r46878 : Chain :=
  ⟨⟨884799205138, 1114512556032⟩, 21,
    [⟨⟨276187893931, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨466067071090, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨491000700331, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r46878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 884799205138 1114512556032 :=
  path (face J) hinv route15r46878 (by decide +kernel)

/-- Row (2,15), `t = 46964 + 59049z`: buyer `886422400786 + 1114512556032z`. -/
def route15r46964 : Chain :=
  ⟨⟨886422400786, 1114512556032⟩, 21,
    [⟨⟨747918900658, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨276694570459, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨61487682418, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨245950729300, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r46964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 886422400786 1114512556032 :=
  path (face J) hinv route15r46964 (by decide +kernel)

/-- Row (2,15), `t = 47020 + 59049z`: buyer `887479365394 + 1114512556032z`. -/
def route15r47020 : Chain :=
  ⟨⟨887479365394, 1114512556032⟩, 21,
    [⟨⟨788870547019, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨23085374932, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨492487998868, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 887479365394 1114512556032 :=
  path (face J) hinv route15r47020 (by decide +kernel)

/-- Row (2,15), `t = 47063 + 59049z`: buyer `888290963218 + 1114512556032z`. -/
def route15r47063 : Chain :=
  ⟨⟨888290963218, 1114512556032⟩, 21,
    [⟨⟨70265203147, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨369703783531, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨111036370420, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨492938378002, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 888290963218 1114512556032 :=
  path (face J) hinv route15r47063 (by decide +kernel)

/-- Row (2,15), `t = 47259 + 59049z`: buyer `891990339346 + 1114512556032z`. -/
def route15r47259 : Chain :=
  ⟨⟨891990339346, 1114512556032⟩, 21,
    [⟨⟨371243451700, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨494991268939, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 891990339346 1114512556032 :=
  path (face J) hinv route15r47259 (by decide +kernel)

/-- Row (2,15), `t = 47401 + 59049z`: buyer `894670499602 + 1114512556032z`. -/
def route15r47401 : Chain :=
  ⟨⟨894670499602, 1114512556032⟩, 21,
    [⟨⟨265087555444, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨744717851371, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨496478567476, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 894670499602 1114512556032 :=
  path (face J) hinv route15r47401 (by decide +kernel)

/-- Row (2,15), `t = 47414 + 59049z`: buyer `894915866386 + 1114512556032z`. -/
def route15r47414 : Chain :=
  ⟨⟨894915866386, 1114512556032⟩, 21,
    [⟨⟨70789243339, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨248307364315, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨744922092916, 927712935936⟩, false, 35, 35⟩], 21⟩

theorem row15r47414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 894915866386 1114512556032 :=
  path (face J) hinv route15r47414 (by decide +kernel)

/-- Row (2,15), `t = 47442 + 59049z`: buyer `895444348690 + 1114512556032z`. -/
def route15r47442 : Chain :=
  ⟨⟨895444348690, 1114512556032⟩, 21,
    [⟨⟨755531169202, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨265316844052, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨248453999371, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨209633061970, 260919263232⟩, false, 30, 30⟩], 21⟩

theorem row15r47442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 895444348690 1114512556032 :=
  path (face J) hinv route15r47442 (by decide +kernel)

/-- Row (2,15), `t = 47495 + 59049z`: buyer `896444690194 + 1114512556032z`. -/
def route15r47495 : Chain :=
  ⟨⟨896444690194, 1114512556032⟩, 21,
    [⟨⟨70910175691, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨112055586283, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨448222345138, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨497463117211, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 896444690194 1114512556032 :=
  path (face J) hinv route15r47495 (by decide +kernel)

/-- Row (2,15), `t = 47691 + 59049z`: buyer `900144066322 + 1114512556032z`. -/
def route15r47691 : Chain :=
  ⟨⟨900144066322, 1114512556032⟩, 21,
    [⟨⟨266709352978, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨70244438644, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨499516008148, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 900144066322 1114512556032 :=
  path (face J) hinv route15r47691 (by decide +kernel)

/-- Row (2,15), `t = 47823 + 59049z`: buyer `902635482898 + 1114512556032z`. -/
def route15r47823 : Chain :=
  ⟨⟨902635482898, 1114512556032⟩, 21,
    [⟨⟨633949749307, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨250449283675, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r47823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 902635482898 1114512556032 :=
  path (face J) hinv route15r47823 (by decide +kernel)

/-- Row (2,15), `t = 47876 + 59049z`: buyer `903635824402 + 1114512556032z`. -/
def route15r47876 : Chain :=
  ⟨⟨903635824402, 1114512556032⟩, 21,
    [⟨⟨634652321131, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨237994620427, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨501453685819, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r47876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 903635824402 1114512556032 :=
  path (face J) hinv route15r47876 (by decide +kernel)

/-- Row (2,15), `t = 47990 + 59049z`: buyer `905787502354 + 1114512556032z`. -/
def route15r47990 : Chain :=
  ⟨⟨905787502354, 1114512556032⟩, 21,
    [⟨⟨71649206731, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨113223437803, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨33547685275, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨113223437812, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨125661928555, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r47990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 905787502354 1114512556032 :=
  path (face J) hinv route15r47990 (by decide +kernel)

/-- Row (2,15), `t = 47994 + 59049z`: buyer `905862999826 + 1114512556032z`. -/
def route15r47994 : Chain :=
  ⟨⟨905862999826, 1114512556032⟩, 21,
    [⟨⟨62836201243, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r47994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 905862999826 1114512556032 :=
  path (face J) hinv route15r47994 (by decide +kernel)

/-- Row (2,15), `t = 48152 + 59049z`: buyer `908845149970 + 1114512556032z`. -/
def route15r48152 : Chain :=
  ⟨⟨908845149970, 1114512556032⟩, 21,
    [⟨⟨94564592146, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨378258368626, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨3324536443, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨63043061428, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r48152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 908845149970 1114512556032 :=
  path (face J) hinv route15r48152 (by decide +kernel)

/-- Row (2,15), `t = 48163 + 59049z`: buyer `909052768018 + 1114512556032z`. -/
def route15r48163 : Chain :=
  ⟨⟨909052768018, 1114512556032⟩, 21,
    [⟨⟨808046904907, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨31528731538, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨504459704692, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r48163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 909052768018 1114512556032 :=
  path (face J) hinv route15r48163 (by decide +kernel)

/-- Row (2,15), `t = 48237 + 59049z`: buyer `910449471250 + 1114512556032z`. -/
def route15r48237 : Chain :=
  ⟨⟨910449471250, 1114512556032⟩, 21,
    [⟨⟨505234775755, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r48237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 910449471250 1114512556032 :=
  path (face J) hinv route15r48237 (by decide +kernel)

/-- Row (2,15), `t = 48285 + 59049z`: buyer `911355440914 + 1114512556032z`. -/
def route15r48285 : Chain :=
  ⟨⟨911355440914, 1114512556032⟩, 21,
    [⟨⟨72089639371, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨113919430123, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨455677720498, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨20002314187, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨17779834891, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2746900, 3359232⟩, true, 9, 9⟩,
     ⟨⟨126434381140, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r48285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 911355440914 1114512556032 :=
  path (face J) hinv route15r48285 (by decide +kernel)

/-- Row (2,15), `t = 48312 + 59049z`: buyer `911865048850 + 1114512556032z`. -/
def route15r48312 : Chain :=
  ⟨⟨911865048850, 1114512556032⟩, 21,
    [⟨⟨72129950155, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨113983131115, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨455932524466, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨253010160379, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r48312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 911865048850 1114512556032 :=
  path (face J) hinv route15r48312 (by decide +kernel)

/-- Row (2,15), `t = 48453 + 59049z`: buyer `914526334738 + 1114512556032z`. -/
def route15r48453 : Chain :=
  ⟨⟨914526334738, 1114512556032⟩, 21,
    [⟨⟨507497145355, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨63437143186, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨507497145364, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r48453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 914526334738 1114512556032 :=
  path (face J) hinv route15r48453 (by decide +kernel)

/-- Row (2,15), `t = 48692 + 59049z`: buyer `919037308690 + 1114512556032z`. -/
def route15r48692 : Chain :=
  ⟨⟨919037308690, 1114512556032⟩, 21,
    [⟨⟨860625701083, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨510000415435, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r48692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 919037308690 1114512556032 :=
  path (face J) hinv route15r48692 (by decide +kernel)

/-- Row (2,15), `t = 48837 + 59049z`: buyer `921774092050 + 1114512556032z`. -/
def route15r48837 : Chain :=
  ⟨⟨921774092050, 1114512556032⟩, 21,
    [⟨⟨72913770955, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨115221761515, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨460887046066, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨511519135771, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r48837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 921774092050 1114512556032 :=
  path (face J) hinv route15r48837 (by decide +kernel)

/-- Row (2,15), `t = 48966 + 59049z`: buyer `924208885522 + 1114512556032z`. -/
def route15r48966 : Chain :=
  ⟨⟨924208885522, 1114512556032⟩, 21,
    [⟨⟨73106366923, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨256435136596, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨60853260052, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨256435136587, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r48966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 924208885522 1114512556032 :=
  path (face J) hinv route15r48966 (by decide +kernel)

/-- Row (2,15), `t = 49074 + 59049z`: buyer `926247317266 + 1114512556032z`. -/
def route15r49074 : Chain :=
  ⟨⟨926247317266, 1114512556032⟩, 21,
    [⟨⟨257000728987, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r49074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 926247317266 1114512556032 :=
  path (face J) hinv route15r49074 (by decide +kernel)

/-- Row (2,15), `t = 49164 + 59049z`: buyer `927946010386 + 1114512556032z`. -/
def route15r49164 : Chain :=
  ⟨⟨927946010386, 1114512556032⟩, 21,
    [⟨⟨73401979339, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨115993251307, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨463973005234, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨514944111979, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r49164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 927946010386 1114512556032 :=
  path (face J) hinv route15r49164 (by decide +kernel)

/-- Row (2,15), `t = 49215 + 59049z`: buyer `928908603154 + 1114512556032z`. -/
def route15r49215 : Chain :=
  ⟨⟨928908603154, 1114512556032⟩, 21,
    [⟨⟨73478121931, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨116113575403, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨464454301618, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨128869570612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨515478282580, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r49215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 928908603154 1114512556032 :=
  path (face J) hinv route15r49215 (by decide +kernel)

/-- Row (2,15), `t = 49830 + 59049z`: buyer `940516339474 + 1114512556032z`. -/
def route15r49830 : Chain :=
  ⟨⟨940516339474, 1114512556032⟩, 21,
    [⟨⟨74396312011, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨117564542443, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨470258169778, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨260959875634, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨260959875796, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r49830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 940516339474 1114512556032 :=
  path (face J) hinv route15r49830 (by decide +kernel)

/-- Row (2,15), `t = 50109 + 59049z`: buyer `945782288146 + 1114512556032z`. -/
def route15r50109 : Chain :=
  ⟨⟨945782288146, 1114512556032⟩, 21,
    [⟨⟨74812856779, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨118222786027, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨472891144114, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨62273730907, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨262420989499, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r50109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 945782288146 1114512556032 :=
  path (face J) hinv route15r50109 (by decide +kernel)

/-- Row (2,15), `t = 50189 + 59049z`: buyer `947292237586 + 1114512556032z`. -/
def route15r50189 : Chain :=
  ⟨⟨947292237586, 1114512556032⟩, 21,
    [⟨⟨295694940178, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨221771205163, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨7796643931, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨262839946834, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r50189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 947292237586 1114512556032 :=
  path (face J) hinv route15r50189 (by decide +kernel)

/-- Row (2,15), `t = 50310 + 59049z`: buyer `949576036114 + 1114512556032z`. -/
def route15r50310 : Chain :=
  ⟨⟨949576036114, 1114512556032⟩, 21,
    [⟨⟨250094100052, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨526947239602, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r50310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 949576036114 1114512556032 :=
  path (face J) hinv route15r50310 (by decide +kernel)

/-- Row (2,15), `t = 50358 + 59049z`: buyer `950482005778 + 1114512556032z`. -/
def route15r50358 : Chain :=
  ⟨⟨950482005778, 1114512556032⟩, 21,
    [⟨⟨250332709339, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨527449987954, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨527449988404, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r50358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 950482005778 1114512556032 :=
  path (face J) hinv route15r50358 (by decide +kernel)

/-- Row (2,15), `t = 50371 + 59049z`: buyer `950727372562 + 1114512556032z`. -/
def route15r50371 : Chain :=
  ⟨⟨950727372562, 1114512556032⟩, 21,
    [⟨⟨75204020683, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨105636374731, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨263793074770, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r50371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 950727372562 1114512556032 :=
  path (face J) hinv route15r50371 (by decide +kernel)

/-- Row (2,15), `t = 50597 + 59049z`: buyer `954992979730 + 1114512556032z`. -/
def route15r50597 : Chain :=
  ⟨⟨954992979730, 1114512556032⟩, 21,
    [⟨⟨754562354356, 880602513408⟩, true, 27, 27⟩,
     ⟨⟨529953258610, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨529953258475, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r50597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 954992979730 1114512556032 :=
  path (face J) hinv route15r50597 (by decide +kernel)

/-- Row (2,15), `t = 50683 + 59049z`: buyer `956616175378 + 1114512556032z`. -/
def route15r50683 : Chain :=
  ⟨⟨956616175378, 1114512556032⟩, 21,
    [⟨⟨850325489227, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨9331418251, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨265427008372, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r50683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 956616175378 1114512556032 :=
  path (face J) hinv route15r50683 (by decide +kernel)

/-- Row (2,15), `t = 50739 + 59049z`: buyer `957673139986 + 1114512556032z`. -/
def route15r50739 : Chain :=
  ⟨⟨957673139986, 1114512556032⟩, 21,
    [⟨⟨672604454971, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨336302227531, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨531440557012, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r50739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 957673139986 1114512556032 :=
  path (face J) hinv route15r50739 (by decide +kernel)

/-- Row (2,15), `t = 50769 + 59049z`: buyer `958239371026 + 1114512556032z`. -/
def route15r50769 : Chain :=
  ⟨⟨958239371026, 1114512556032⟩, 21,
    [⟨⟨897336182827, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨479119685554, 557256278016⟩, false, 20, 20⟩,
     ⟨⟨673002137179, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨265877387506, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r50769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 958239371026 1114512556032 :=
  path (face J) hinv route15r50769 (by decide +kernel)

/-- Row (2,15), `t = 50856 + 59049z`: buyer `959881441042 + 1114512556032z`. -/
def route15r50856 : Chain :=
  ⟨⟨959881441042, 1114512556032⟩, 21,
    [⟨⟨75928121803, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨189606210580, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨337077707698, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨133166501803, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r50856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 959881441042 1114512556032 :=
  path (face J) hinv route15r50856 (by decide +kernel)

/-- Row (2,15), `t = 51072 + 59049z`: buyer `963958304530 + 1114512556032z`. -/
def route15r51072 : Chain :=
  ⟨⟨963958304530, 1114512556032⟩, 21,
    [⟨⟨813339819442, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨133732094203, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r51072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 963958304530 1114512556032 :=
  path (face J) hinv route15r51072 (by decide +kernel)

/-- Row (2,15), `t = 51453 + 59049z`: buyer `971149438738 + 1114512556032z`. -/
def route15r51453 : Chain :=
  ⟨⟨971149438738, 1114512556032⟩, 21,
    [⟨⟨191831987899, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨303141906802, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨538918945426, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r51453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 971149438738 1114512556032 :=
  path (face J) hinv route15r51453 (by decide +kernel)

/-- Row (2,15), `t = 51531 + 59049z`: buyer `972621639442 + 1114512556032z`. -/
def route15r51531 : Chain :=
  ⟨⟨972621639442, 1114512556032⟩, 21,
    [⟨⟨76935891403, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨170775815986, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨269867956114, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r51531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 972621639442 1114512556032 :=
  path (face J) hinv route15r51531 (by decide +kernel)

/-- Row (2,15), `t = 51558 + 59049z`: buyer `973131247378 + 1114512556032z`. -/
def route15r51558 : Chain :=
  ⟨⟨973131247378, 1114512556032⟩, 21,
    [⟨⟨455640785236, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨540018708427, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r51558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 973131247378 1114512556032 :=
  path (face J) hinv route15r51558 (by decide +kernel)

/-- Row (2,15), `t = 51635 + 59049z`: buyer `974584573714 + 1114512556032z`. -/
def route15r51635 : Chain :=
  ⟨⟨974584573714, 1114512556032⟩, 21,
    [⟨⟨77091162571, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨67603150162, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r51635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 974584573714 1114512556032 :=
  path (face J) hinv route15r51635 (by decide +kernel)

/-- Row (2,15), `t = 51794 + 59049z`: buyer `977585598226 + 1114512556032z`. -/
def route15r51794 : Chain :=
  ⟨⟨977585598226, 1114512556032⟩, 21,
    [⟨⟨542490556699, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r51794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 977585598226 1114512556032 :=
  path (face J) hinv route15r51794 (by decide +kernel)

/-- Row (2,15), `t = 51885 + 59049z`: buyer `979303165714 + 1114512556032z`. -/
def route15r51885 : Chain :=
  ⟨⟨979303165714, 1114512556032⟩, 21,
    [⟨⟨543443684635, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r51885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 979303165714 1114512556032 :=
  path (face J) hinv route15r51885 (by decide +kernel)

/-- Row (2,15), `t = 52122 + 59049z`: buyer `983776390930 + 1114512556032z`. -/
def route15r52122 : Chain :=
  ⟨⟨983776390930, 1114512556032⟩, 21,
    [⟨⟨921250136539, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨272963003419, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r52122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 983776390930 1114512556032 :=
  path (face J) hinv route15r52122 (by decide +kernel)

/-- Row (2,15), `t = 52155 + 59049z`: buyer `984399245074 + 1114512556032z`. -/
def route15r52155 : Chain :=
  ⟨⟨984399245074, 1114512556032⟩, 21,
    [⟨⟨307277801227, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨307277801236, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨546271646644, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 984399245074 1114512556032 :=
  path (face J) hinv route15r52155 (by decide +kernel)

/-- Row (2,15), `t = 52172 + 59049z`: buyer `984720109330 + 1114512556032z`. -/
def route15r52172 : Chain :=
  ⟨⟨984720109330, 1114512556032⟩, 21,
    [⟨⟨77892899275, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨461066937355, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨546449703508, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 984720109330 1114512556032 :=
  path (face J) hinv route15r52172 (by decide +kernel)

/-- Row (2,15), `t = 52202 + 59049z`: buyer `985286340370 + 1114512556032z`. -/
def route15r52202 : Chain :=
  ⟨⟨985286340370, 1114512556032⟩, 21,
    [⟨⟨831335349682, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨57666507346, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨273381960754, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r52202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 985286340370 1114512556032 :=
  path (face J) hinv route15r52202 (by decide +kernel)

/-- Row (2,15), `t = 52553 + 59049z`: buyer `991911243538 + 1114512556032z`. -/
def route15r52553 : Chain :=
  ⟨⟨991911243538, 1114512556032⟩, 21,
    [⟨⟨78461729227, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨123988905451, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨495955621810, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨412830204148, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨550440272116, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 991911243538 1114512556032 :=
  path (face J) hinv route15r52553 (by decide +kernel)

/-- Row (2,15), `t = 52596 + 59049z`: buyer `992722841362 + 1114512556032z`. -/
def route15r52596 : Chain :=
  ⟨⟨992722841362, 1114512556032⟩, 21,
    [⟨⟨588280202290, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨51645998539, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨147070050580, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨550890651250, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 992722841362 1114512556032 :=
  path (face J) hinv route15r52596 (by decide +kernel)

/-- Row (2,15), `t = 52611 + 59049z`: buyer `993005956882 + 1114512556032z`. -/
def route15r52611 : Chain :=
  ⟨⟨993005956882, 1114512556032⟩, 21,
    [⟨⟨275523880123, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r52611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 993005956882 1114512556032 :=
  path (face J) hinv route15r52611 (by decide +kernel)

/-- Row (2,15), `t = 52647 + 59049z`: buyer `993685434130 + 1114512556032z`. -/
def route15r52647 : Chain :=
  ⟨⟨993685434130, 1114512556032⟩, 21,
    [⟨⟨551424821851, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 993685434130 1114512556032 :=
  path (face J) hinv route15r52647 (by decide +kernel)

/-- Row (2,15), `t = 52657 + 59049z`: buyer `993874177810 + 1114512556032z`. -/
def route15r52657 : Chain :=
  ⟨⟨993874177810, 1114512556032⟩, 21,
    [⟨⟨116338266811, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨827294341780, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨275764780594, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨465353067250, 521838526464⟩, false, 31, 31⟩], 21⟩

theorem row15r52657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 993874177810 1114512556032 :=
  path (face J) hinv route15r52657 (by decide +kernel)

/-- Row (2,15), `t = 52685 + 59049z`: buyer `994402660114 + 1114512556032z`. -/
def route15r52685 : Chain :=
  ⟨⟨994402660114, 1114512556032⟩, 21,
    [⟨⟨196425216811, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨220978368946, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨275911415659, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r52685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 994402660114 1114512556032 :=
  path (face J) hinv route15r52685 (by decide +kernel)

/-- Row (2,15), `t = 52766 + 59049z`: buyer `995931483922 + 1114512556032z`. -/
def route15r52766 : Chain :=
  ⟨⟨995931483922, 1114512556032⟩, 21,
    [⟨⟨196727206699, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨73772702452, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨103625853652, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨138167804980, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r52766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 995931483922 1114512556032 :=
  path (face J) hinv route15r52766 (by decide +kernel)

/-- Row (2,15), `t = 52878 + 59049z`: buyer `998045413138 + 1114512556032z`. -/
def route15r52878 : Chain :=
  ⟨⟨998045413138, 1114512556032⟩, 21,
    [⟨⟨78946951627, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨443575739179, 495338913792⟩, false, 23, 23⟩,
     ⟨⟨934612256971, 1043677052928⟩, false, 32, 32⟩,
     ⟨⟨14603316436, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨276922150228, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r52878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 998045413138 1114512556032 :=
  path (face J) hinv route15r52878 (by decide +kernel)

/-- Row (2,15), `t = 52977 + 59049z`: buyer `999913975570 + 1114512556032z`. -/
def route15r52977 : Chain :=
  ⟨⟨999913975570, 1114512556032⟩, 21,
    [⟨⟨790055486866, 880602513408⟩, true, 27, 27⟩,
     ⟨⟨554881219858, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r52977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 999913975570 1114512556032 :=
  path (face J) hinv route15r52977 (by decide +kernel)

/-- Row (2,15), `t = 53066 + 59049z`: buyer `1001593794322 + 1114512556032z`. -/
def route15r53066 : Chain :=
  ⟨⟨1001593794322, 1114512556032⟩, 21,
    [⟨⟨69476674987, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨277906699963, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r53066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1001593794322 1114512556032 :=
  path (face J) hinv route15r53066 (by decide +kernel)

/-- Row (2,15), `t = 53142 + 59049z`: buyer `1003028246290 + 1114512556032z`. -/
def route15r53142 : Chain :=
  ⟨⟨1003028246290, 1114512556032⟩, 21,
    [⟨⟨79341101515, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨125378530795, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨501514123186, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨198129036331, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨139152354715, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r53142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1003028246290 1114512556032 :=
  path (face J) hinv route15r53142 (by decide +kernel)

/-- Row (2,15), `t = 53315 + 59049z`: buyer `1006293511954 + 1114512556032z`. -/
def route15r53315 : Chain :=
  ⟨⟨1006293511954, 1114512556032⟩, 21,
    [⟨⟨849060150706, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨235584032059, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨3494074699, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨558421409332, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r53315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1006293511954 1114512556032 :=
  path (face J) hinv route15r53315 (by decide +kernel)

/-- Row (2,15), `t = 53409 + 59049z`: buyer `1008067702546 + 1114512556032z`. -/
def route15r53409 : Chain :=
  ⟨⟨1008067702546, 1114512556032⟩, 21,
    [⟨⟨398248968907, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨559405959067, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r53409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1008067702546 1114512556032 :=
  path (face J) hinv route15r53409 (by decide +kernel)

/-- Row (2,15), `t = 53574 + 59049z`: buyer `1011181973266 + 1114512556032z`. -/
def route15r53574 : Chain :=
  ⟨⟨1011181973266, 1114512556032⟩, 21,
    [⟨⟨177546354706, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨561134158066, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r53574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1011181973266 1114512556032 :=
  path (face J) hinv route15r53574 (by decide +kernel)

/-- Row (2,15), `t = 53790 + 59049z`: buyer `1015258836754 + 1114512556032z`. -/
def route15r53790 : Chain :=
  ⟨⟨1015258836754, 1114512556032⟩, 21,
    [⟨⟨563396527666, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨133696636939, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨563396527675, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r53790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1015258836754 1114512556032 :=
  path (face J) hinv route15r53790 (by decide +kernel)

/-- Row (2,15), `t = 53898 + 59049z`: buyer `1017297268498 + 1114512556032z`. -/
def route15r53898 : Chain :=
  ⟨⟨1017297268498, 1114512556032⟩, 21,
    [⟨⟨858344570290, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨238160128699, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨52924473010, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨564527712475, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r53898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1017297268498 1114512556032 :=
  path (face J) hinv route15r53898 (by decide +kernel)

/-- Row (2,15), `t = 54077 + 59049z`: buyer `1020675780370 + 1114512556032z`. -/
def route15r54077 : Chain :=
  ⟨⟨1020675780370, 1114512556032⟩, 21,
    [⟨⟨861195189682, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨238951074322, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨212400954955, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨566402546548, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r54077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1020675780370 1114512556032 :=
  path (face J) hinv route15r54077 (by decide +kernel)

/-- Row (2,15), `t = 54120 + 59049z`: buyer `1021487378194 + 1114512556032z`. -/
def route15r54120 : Chain :=
  ⟨⟨1021487378194, 1114512556032⟩, 21,
    [⟨⟨80801247691, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨453994390315, 495338913792⟩, false, 23, 23⟩,
     ⟨⟨47882220850, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨403550569108, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨212569847092, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨566852925682, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r54120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1021487378194 1114512556032 :=
  path (face J) hinv route15r54120 (by decide +kernel)

/-- Row (2,15), `t = 54225 + 59049z`: buyer `1023469186834 + 1114512556032z`. -/
def route15r54225 : Chain :=
  ⟨⟨1023469186834, 1114512556032⟩, 21,
    [⟨⟨239605040539, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨269555670676, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨567952688683, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r54225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1023469186834 1114512556032 :=
  path (face J) hinv route15r54225 (by decide +kernel)

/-- Row (2,15), `t = 54276 + 59049z`: buyer `1024431779602 + 1114512556032z`. -/
def route15r54276 : Chain :=
  ⟨⟨1024431779602, 1114512556032⟩, 21,
    [⟨⟨568486859275, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨29978799220, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨568486859284, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r54276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1024431779602 1114512556032 :=
  path (face J) hinv route15r54276 (by decide +kernel)

/-- Row (2,15), `t = 54488 + 59049z`: buyer `1028433145618 + 1114512556032z`. -/
def route15r54488 : Chain :=
  ⟨⟨1028433145618, 1114512556032⟩, 21,
    [⟨⟨22571920891, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨285353666578, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r54488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1028433145618 1114512556032 :=
  path (face J) hinv route15r54488 (by decide +kernel)

/-- Row (2,15), `t = 54501 + 59049z`: buyer `1028678512402 + 1114512556032z`. -/
def route15r54501 : Chain :=
  ⟨⟨1028678512402, 1114512556032⟩, 21,
    [⟨⟨81370077643, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨203195755540, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨71355436786, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r54501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1028678512402 1114512556032 :=
  path (face J) hinv route15r54501 (by decide +kernel)

/-- Row (2,15), `t = 54553 + 59049z`: buyer `1029659979538 + 1114512556032z`. -/
def route15r54553 : Chain :=
  ⟨⟨1029659979538, 1114512556032⟩, 21,
    [⟨⟨142847034706, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r54553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1029659979538 1114512556032 :=
  path (face J) hinv route15r54553 (by decide +kernel)

/-- Row (2,15), `t = 54590 + 59049z`: buyer `1030358331154 + 1114512556032z`. -/
def route15r54590 : Chain :=
  ⟨⟨1030358331154, 1114512556032⟩, 21,
    [⟨⟨285887837170, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨285887837179, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r54590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1030358331154 1114512556032 :=
  path (face J) hinv route15r54590 (by decide +kernel)

/-- Row (2,15), `t = 54789 + 59049z`: buyer `1034114330386 + 1114512556032z`. -/
def route15r54789 : Chain :=
  ⟨⟨1034114330386, 1114512556032⟩, 21,
    [⟨⟨872533966258, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨322796242738, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨161398121419, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨286929993547, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r54789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1034114330386 1114512556032 :=
  path (face J) hinv route15r54789 (by decide +kernel)

/-- Row (2,15), `t = 54791 + 59049z`: buyer `1034152079122 + 1114512556032z`. -/
def route15r54791 : Chain :=
  ⟨⟨1034152079122, 1114512556032⟩, 21,
    [⟨⟨204276953899, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨229811573170, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨573880934962, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r54791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1034152079122 1114512556032 :=
  path (face J) hinv route15r54791 (by decide +kernel)

/-- Row (2,15), `t = 55068 + 59049z`: buyer `1039380279058 + 1114512556032z`. -/
def route15r55068 : Chain :=
  ⟨⟨1039380279058, 1114512556032⟩, 21,
    [⟨⟨865173321739, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨576782214292, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨288391107250, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r55068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1039380279058 1114512556032 :=
  path (face J) hinv route15r55068 (by decide +kernel)

/-- Row (2,15), `t = 55073 + 59049z`: buyer `1039474650898 + 1114512556032z`. -/
def route15r55073 : Chain :=
  ⟨⟨1039474650898, 1114512556032⟩, 21,
    [⟨⟨60838022548, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨288417292084, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r55073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1039474650898 1114512556032 :=
  path (face J) hinv route15r55073 (by decide +kernel)

/-- Row (2,15), `t = 55223 + 59049z`: buyer `1042305806098 + 1114512556032z`. -/
def route15r55223 : Chain :=
  ⟨⟨1042305806098, 1114512556032⟩, 21,
    [⟨⟨578405674162, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨231623512498, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨578405674171, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r55223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1042305806098 1114512556032 :=
  path (face J) hinv route15r55223 (by decide +kernel)

/-- Row (2,15), `t = 55278 + 59049z`: buyer `1043343896338 + 1114512556032z`. -/
def route15r55278 : Chain :=
  ⟨⟨1043343896338, 1114512556032⟩, 21,
    [⟨⟨732773765323, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨289490870251, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r55278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1043343896338 1114512556032 :=
  path (face J) hinv route15r55278 (by decide +kernel)

/-- Row (2,15), `t = 55419 + 59049z`: buyer `1046005182226 + 1114512556032z`. -/
def route15r55419 : Chain :=
  ⟨⟨1046005182226, 1114512556032⟩, 21,
    [⟨⟨82740644299, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨130750647787, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨523002591154, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨435343923595, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨580458565108, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r55419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1046005182226 1114512556032 :=
  path (face J) hinv route15r55419 (by decide +kernel)

/-- Row (2,15), `t = 55604 + 59049z`: buyer `1049496940306 + 1114512556032z`. -/
def route15r55604 : Chain :=
  ⟨⟨1049496940306, 1114512556032⟩, 21,
    [⟨⟨655195773106, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨291198121426, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨582396242779, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r55604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1049496940306 1114512556032 :=
  path (face J) hinv route15r55604 (by decide +kernel)

/-- Row (2,15), `t = 55800 + 59049z`: buyer `1053196316434 + 1114512556032z`. -/
def route15r55800 : Chain :=
  ⟨⟨1053196316434, 1114512556032⟩, 21,
    [⟨⟨328752637714, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨17336564875, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨101581435, 107495424⟩, true, 14, 14⟩,
     ⟨⟨584449133716, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r55800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1053196316434 1114512556032 :=
  path (face J) hinv route15r55800 (by decide +kernel)

/-- Row (2,15), `t = 55934 + 59049z`: buyer `1055725481746 + 1114512556032z`. -/
def route15r55934 : Chain :=
  ⟨⟨1055725481746, 1114512556032⟩, 21,
    [⟨⟨61789145707, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨247156582834, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨139025577844, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨585852640786, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r55934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1055725481746 1114512556032 :=
  path (face J) hinv route15r55934 (by decide +kernel)

/-- Row (2,15), `t = 55986 + 59049z`: buyer `1056706948882 + 1114512556032z`. -/
def route15r55986 : Chain :=
  ⟨⟨1056706948882, 1114512556032⟩, 21,
    [⟨⟨83587170763, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨989545419019, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨313098355243, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨123693177394, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨146599321330, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r55986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1056706948882 1114512556032 :=
  path (face J) hinv route15r55986 (by decide +kernel)

/-- Row (2,15), `t = 56130 + 59049z`: buyer `1059424857874 + 1114512556032z`. -/
def route15r56130 : Chain :=
  ⟨⟨1059424857874, 1114512556032⟩, 21,
    [⟨⟨661393723186, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨587905531723, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r56130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1059424857874 1114512556032 :=
  path (face J) hinv route15r56130 (by decide +kernel)

/-- Row (2,15), `t = 56184 + 59049z`: buyer `1060444073746 + 1114512556032z`. -/
def route15r56184 : Chain :=
  ⟨⟨1060444073746, 1114512556032⟩, 21,
    [⟨⟨83882783179, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨132555509227, 139314069504⟩, true, 18, 18⟩,
     ⟨⟨530222036914, 557256278016⟩, true, 20, 20⟩,
     ⟨⟨588471124123, 618475290624⟩, true, 36, 36⟩], 21⟩

theorem row15r56184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1060444073746 1114512556032 :=
  path (face J) hinv route15r56184 (by decide +kernel)

/-- Row (2,15), `t = 56190 + 59049z`: buyer `1060557319954 + 1114512556032z`. -/
def route15r56190 : Chain :=
  ⟨⟨1060557319954, 1114512556032⟩, 21,
    [⟨⟨882800951572, 927712935936⟩, true, 35, 35⟩,
     ⟨⟨588533967730, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨248287767634, 260919263232⟩, false, 30, 30⟩], 21⟩

theorem row15r56190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1060557319954 1114512556032 :=
  path (face J) hinv route15r56190 (by decide +kernel)

/-- Row (2,15), `t = 56272 + 59049z`: buyer `1062105018130 + 1114512556032z`. -/
def route15r56272 : Chain :=
  ⟨⟨1062105018130, 1114512556032⟩, 21,
    [⟨⟨944093349451, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨82883366740, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨589392830260, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r56272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1062105018130 1114512556032 :=
  path (face J) hinv route15r56272 (by decide +kernel)

/-- Row (2,15), `t = 56511 + 59049z`: buyer `1066615992082 + 1114512556032z`. -/
def route15r56511 : Chain :=
  ⟨⟨1066615992082, 1114512556032⟩, 21,
    [⟨⟨591896100331, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r56511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1066615992082 1114512556032 :=
  path (face J) hinv route15r56511 (by decide +kernel)

/-- Row (2,15), `t = 56562 + 59049z`: buyer `1067578584850 + 1114512556032z`. -/
def route15r56562 : Chain :=
  ⟨⟨1067578584850, 1114512556032⟩, 21,
    [⟨⟨562345921234, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨13885084459, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨592430270932, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r56562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1067578584850 1114512556032 :=
  path (face J) hinv route15r56562 (by decide +kernel)

/-- Row (2,15), `t = 56943 + 59049z`: buyer `1074769719058 + 1114512556032z`. -/
def route15r56943 : Chain :=
  ⟨⟨1074769719058, 1114512556032⟩, 21,
    [⟨⟨141533460946, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨335486722258, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨596420839540, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r56943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1074769719058 1114512556032 :=
  path (face J) hinv route15r56943 (by decide +kernel)

/-- Row (2,15), `t = 57354 + 59049z`: buyer `1082527084306 + 1114512556032z`. -/
def route15r57354 : Chain :=
  ⟨⟨1082527084306, 1114512556032⟩, 21,
    [⟨⟨913382227378, 940369969152⟩, false, 16, 16⟩,
     ⟨⟨285110013970, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨600725625778, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨300362813074, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r57354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1082527084306 1114512556032 :=
  path (face J) hinv route15r57354 (by decide +kernel)

/-- Row (2,15), `t = 57957 + 59049z`: buyer `1093908328210 + 1114512556032z`. -/
def route15r57957 : Chain :=
  ⟨⟨1093908328210, 1114512556032⟩, 21,
    [⟨⟨682921583947, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨85365197938, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨75880175995, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r57957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1093908328210 1114512556032 :=
  path (face J) hinv route15r57957 (by decide +kernel)

/-- Row (2,15), `t = 58035 + 59049z`: buyer `1095380528914 + 1114512556032z`. -/
def route15r58035 : Chain :=
  ⟨⟨1095380528914, 1114512556032⟩, 21,
    [⟨⟨512880503707, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨607858374763, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r58035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1095380528914 1114512556032 :=
  path (face J) hinv route15r58035 (by decide +kernel)

/-- Row (2,15), `t = 58036 + 59049z`: buyer `1095399403282 + 1114512556032z`. -/
def route15r58036 : Chain :=
  ⟨⟨1095399403282, 1114512556032⟩, 21,
    [⟨⟨973688358475, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨303934424347, 309237645312⟩, true, 35, 35⟩], 21⟩

theorem row15r58036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1095399403282 1114512556032 :=
  path (face J) hinv route15r58036 (by decide +kernel)

/-- Row (2,15), `t = 58218 + 59049z`: buyer `1098834538258 + 1114512556032z`. -/
def route15r58218 : Chain :=
  ⟨⟨1098834538258, 1114512556032⟩, 21,
    [⟨⟨1028995488946, 1043677052928⟩, true, 32, 32⟩,
     ⟨⟨304887552283, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r58218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1098834538258 1114512556032 :=
  path (face J) hinv route15r58218 (by decide +kernel)

/-- Row (2,15), `t = 58443 + 59049z`: buyer `1103081271058 + 1114512556032z`. -/
def route15r58443 : Chain :=
  ⟨⟨1103081271058, 1114512556032⟩, 21,
    [⟨⟨87255452107, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨516486155275, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨38258233723, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r58443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1103081271058 1114512556032 :=
  path (face J) hinv route15r58443 (by decide +kernel)

/-- Row (2,15), `t = 58467 + 59049z`: buyer `1103534255890 + 1114512556032z`. -/
def route15r58467 : Chain :=
  ⟨⟨1103534255890, 1114512556032⟩, 21,
    [⟨⟨87291283915, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨193761844660, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨612383113972, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r58467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1103534255890 1114512556032 :=
  path (face J) hinv route15r58467 (by decide +kernel)

/-- Row (2,15), `t = 58599 + 59049z`: buyer `1106025672466 + 1114512556032z`. -/
def route15r58599 : Chain :=
  ⟨⟨1106025672466, 1114512556032⟩, 21,
    [⟨⟨258932393371, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨306882836587, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r58599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1106025672466 1114512556032 :=
  path (face J) hinv route15r58599 (by decide +kernel)

/-- Row (2,15), `t = 58601 + 59049z`: buyer `1106063421202 + 1114512556032z`. -/
def route15r58601 : Chain :=
  ⟨⟨1106063421202, 1114512556032⟩, 21,
    [⟨⟨613786621042, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨10789217947, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨153446655259, 154618822656⟩, true, 34, 34⟩], 21⟩

theorem row15r58601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1106063421202 1114512556032 :=
  path (face J) hinv route15r58601 (by decide +kernel)

/-- Row (2,15), `t = 58680 + 59049z`: buyer `1107554496274 + 1114512556032z`. -/
def route15r58680 : Chain :=
  ⟨⟨1107554496274, 1114512556032⟩, 21,
    [⟨⟨194467730482, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨388935461035, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨48616932628, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨153653515444, 154618822656⟩, false, 34, 34⟩], 21⟩

theorem row15r58680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1107554496274 1114512556032 :=
  path (face J) hinv route15r58680 (by decide +kernel)

/-- Row (2,15), `t = 58706 + 59049z`: buyer `1108045229842 + 1114512556032z`. -/
def route15r58706 : Chain :=
  ⟨⟨1108045229842, 1114512556032⟩, 21,
    [⟨⟨87648109003, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨518810386546, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨614886384178, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨614886384043, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r58706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1108045229842 1114512556032 :=
  path (face J) hinv route15r58706 (by decide +kernel)

/-- Row (2,15), `t = 58792 + 59049z`: buyer `1109668425490 + 1114512556032z`. -/
def route15r58792 : Chain :=
  ⟨⟨1109668425490, 1114512556032⟩, 21,
    [⟨⟨986371933771, 990677827584⟩, true, 24, 24⟩,
     ⟨⟨307893570859, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨307893571156, 309237645312⟩, false, 35, 35⟩], 21⟩

theorem row15r58792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1109668425490 1114512556032 :=
  path (face J) hinv route15r58792 (by decide +kernel)

/-- Row (2,15), `t = 58848 + 59049z`: buyer `1110725390098 + 1114512556032z`. -/
def route15r58848 : Chain :=
  ⟨⟨1110725390098, 1114512556032⟩, 21,
    [⟨⟨87860113867, 88159684608⟩, true, 11, 11⟩,
     ⟨⟨780097942027, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨346710196468, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨616373682580, 618475290624⟩, false, 36, 36⟩], 21⟩

theorem row15r58848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1110725390098 1114512556032 :=
  path (face J) hinv route15r58848 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row15
