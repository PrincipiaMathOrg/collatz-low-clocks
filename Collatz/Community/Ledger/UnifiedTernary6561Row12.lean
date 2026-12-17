import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,12): 89 new classes

Formalizes the 89 new exact face-price Bottom-helper paths of
n-79e31de851 on row (2,12) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 89 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 361 mod-2187 classes,
whose 1083 lifts are excluded; parent t=1389 mod 2187 has all three lifts paid by separate
certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 58 + 6561z`: buyer `137522962 + 15479341056z`. -/
def route12r58 : Chain :=
  ⟨⟨137522962, 15479341056⟩, 18,
    [⟨⟨116034994, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨85854898, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨85855060, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨42926932, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4834738, 544195584⟩, true, 10, 10⟩,
     ⟨⟨8048818, 905969664⟩, true, 25, 25⟩,
     ⟨⟨85854907, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r58_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137522962 15479341056 :=
  path (face J) hinv route12r58 (by decide +kernel)

/-- Row (2,12), `t = 60 + 6561z`: buyer `142241554 + 15479341056z`. -/
def route12r60 : Chain :=
  ⟨⟨142241554, 15479341056⟩, 18,
    [⟨⟨3951154, 429981696⟩, true, 16, 16⟩,
     ⟨⟨88800859, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1875259, 204073344⟩, false, 7, 7⟩,
     ⟨⟨66600658, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨35560459, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨31609234, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r60_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142241554 15479341056 :=
  path (face J) hinv route12r60 (by decide +kernel)

/-- Row (2,12), `t = 169 + 6561z`: buyer `399404818 + 15479341056z`. -/
def route12r169 : Chain :=
  ⟨⟨399404818, 15479341056⟩, 18,
    [⟨⟨249346459, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 399404818 15479341056 :=
  path (face J) hinv route12r169 (by decide +kernel)

/-- Row (2,12), `t = 188 + 6561z`: buyer `444231442 + 15479341056z`. -/
def route12r188 : Chain :=
  ⟨⟨444231442, 15479341056⟩, 18,
    [⟨⟨138665746, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨116999227, 4076863488⟩, false, 24, 24⟩], 18⟩

theorem row12r188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444231442 15479341056 :=
  path (face J) hinv route12r188 (by decide +kernel)

/-- Row (2,12), `t = 193 + 6561z`: buyer `456027922 + 15479341056z`. -/
def route12r193 : Chain :=
  ⟨⟨456027922, 15479341056⟩, 18,
    [⟨⟨142347988, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨160141492, 5435817984⟩, false, 26, 26⟩], 18⟩

theorem row12r193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 456027922 15479341056 :=
  path (face J) hinv route12r193 (by decide +kernel)

/-- Row (2,12), `t = 214 + 6561z`: buyer `505573138 + 15479341056z`. -/
def route12r214 : Chain :=
  ⟨⟨505573138, 15479341056⟩, 18,
    [⟨⟨236720116, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨157813426, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨19726642, 603979776⟩, false, 26, 26⟩,
     ⟨⟨88770043, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 505573138 15479341056 :=
  path (face J) hinv route12r214 (by decide +kernel)

/-- Row (2,12), `t = 255 + 6561z`: buyer `602304274 + 15479341056z`. -/
def route12r255 : Chain :=
  ⟨⟨602304274, 15479341056⟩, 18,
    [⟨⟨535381579, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨588187, 15116544⟩, false, 8, 8⟩,
     ⟨⟨141005611, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨130708, 3359232⟩, true, 9, 9⟩,
     ⟨⟨188007796, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 602304274 15479341056 :=
  path (face J) hinv route12r255 (by decide +kernel)

/-- Row (2,12), `t = 272 + 6561z`: buyer `642412306 + 15479341056z`. -/
def route12r272 : Chain :=
  ⟨⟨642412306, 15479341056⟩, 18,
    [⟨⟨150395563, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨123922, 2985984⟩, true, 12, 12⟩,
     ⟨⟨100263700, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨601582258, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642412306 15479341056 :=
  path (face J) hinv route12r272 (by decide +kernel)

/-- Row (2,12), `t = 285 + 6561z`: buyer `673083154 + 15479341056z`. -/
def route12r285 : Chain :=
  ⟨⟨673083154, 15479341056⟩, 18,
    [⟨⟨18696754, 429981696⟩, true, 16, 16⟩,
     ⟨⟨56090260, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨39931444, 918330048⟩, false, 6, 6⟩,
     ⟨⟨420202459, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨189304651, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨630303796, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨13131307, 301989888⟩, false, 25, 25⟩,
     ⟨⟨149574034, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673083154 15479341056 :=
  path (face J) hinv route12r285 (by decide +kernel)

/-- Row (2,12), `t = 520 + 6561z`: buyer `1227517714 + 15479341056z`. -/
def route12r520 : Chain :=
  ⟨⟨1227517714, 15479341056⟩, 18,
    [⟨⟨215531227, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨40412107, 509607936⟩, true, 21, 21⟩,
     ⟨⟨191583316, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1227517714 15479341056 :=
  path (face J) hinv route12r520 (by decide +kernel)

/-- Row (2,12), `t = 633 + 6561z`: buyer `1494118162 + 15479341056z`. -/
def route12r633 : Chain :=
  ⟨⟨1494118162, 15479341056⟩, 18,
    [⟨⟨1328105035, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨49189042, 509607936⟩, false, 21, 21⟩,
     ⟨⟨324244, 3359232⟩, true, 9, 9⟩,
     ⟨⟨932770612, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1494118162 15479341056 :=
  path (face J) hinv route12r633 (by decide +kernel)

/-- Row (2,12), `t = 712 + 6561z`: buyer `1680502546 + 15479341056z`. -/
def route12r712 : Chain :=
  ⟨⟨1680502546, 15479341056⟩, 18,
    [⟨⟨524564731, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1680502546 15479341056 :=
  path (face J) hinv route12r712 (by decide +kernel)

/-- Row (2,12), `t = 757 + 6561z`: buyer `1786670866 + 15479341056z`. -/
def route12r757 : Chain :=
  ⟨⟨1786670866, 15479341056⟩, 18,
    [⟨⟨627418027, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1588152331, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨132346027, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨139426228, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1786670866 15479341056 :=
  path (face J) hinv route12r757 (by decide +kernel)

/-- Row (2,12), `t = 759 + 6561z`: buyer `1791389458 + 15479341056z`. -/
def route12r759 : Chain :=
  ⟨⟨1791389458, 15479341056⟩, 18,
    [⟨⟨1592346187, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨895694770, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨279588916, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5528980, 47775744⟩, false, 16, 16⟩,
     ⟨⟨1677533428, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1791389458 15479341056 :=
  path (face J) hinv route12r759 (by decide +kernel)

/-- Row (2,12), `t = 806 + 6561z`: buyer `1902276370 + 15479341056z`. -/
def route12r806 : Chain :=
  ⟨⟨1902276370, 15479341056⟩, 18,
    [⟨⟨334007371, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1781372692, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1187581771, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1902276370 15479341056 :=
  path (face J) hinv route12r806 (by decide +kernel)

/-- Row (2,12), `t = 907 + 6561z`: buyer `2140565266 + 15479341056z`. -/
def route12r907 : Chain :=
  ⟨⟨2140565266, 15479341056⟩, 18,
    [⟨⟨1268483122, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨125282251, 905969664⟩, true, 25, 25⟩,
     ⟨⟨317120788, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨668172178, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2140565266 15479341056 :=
  path (face J) hinv route12r907 (by decide +kernel)

/-- Row (2,12), `t = 935 + 6561z`: buyer `2206625554 + 15479341056z`. -/
def route12r935 : Chain :=
  ⟨⟨2206625554, 15479341056⟩, 18,
    [⟨⟨1377585460, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6810571, 47775744⟩, false, 16, 16⟩,
     ⟨⟨2066378203, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2206625554 15479341056 :=
  path (face J) hinv route12r935 (by decide +kernel)

/-- Row (2,12), `t = 988 + 6561z`: buyer `2331668242 + 15479341056z`. -/
def route12r988 : Chain :=
  ⟨⟨2331668242, 15479341056⟩, 18,
    [⟨⟨1455649003, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2331668242 15479341056 :=
  path (face J) hinv route12r988 (by decide +kernel)

/-- Row (2,12), `t = 1079 + 6561z`: buyer `2546364178 + 15479341056z`. -/
def route12r1079 : Chain :=
  ⟨⟨2546364178, 15479341056⟩, 18,
    [⟨⟨1341294706, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1589682619, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2546364178 15479341056 :=
  path (face J) hinv route12r1079 (by decide +kernel)

/-- Row (2,12), `t = 1261 + 6561z`: buyer `2975756050 + 15479341056z`. -/
def route12r1261 : Chain :=
  ⟨⟨2975756050, 15479341056⟩, 18,
    [⟨⟨1857749851, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2975756050 15479341056 :=
  path (face J) hinv route12r1261 (by decide +kernel)

/-- Row (2,12), `t = 1276 + 6561z`: buyer `3011145490 + 15479341056z`. -/
def route12r1276 : Chain :=
  ⟨⟨3011145490, 15479341056⟩, 18,
    [⟨⟨892191250, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2114823700, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1189588402, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨111523915, 573308928⟩, true, 18, 18⟩,
     ⟨⟨594794260, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨939921652, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3011145490 15479341056 :=
  path (face J) hinv route12r1276 (by decide +kernel)

/-- Row (2,12), `t = 1323 + 6561z`: buyer `3122032402 + 15479341056z`. -/
def route12r1323 : Chain :=
  ⟨⟨3122032402, 15479341056⟩, 18,
    [⟨⟨2634214834, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨730901044, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1949069332, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨231261643, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨1949069458, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1096351570, 5435817984⟩, false, 26, 26⟩], 18⟩

theorem row12r1323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3122032402 15479341056 :=
  path (face J) hinv route12r1323 (by decide +kernel)

/-- Row (2,12), `t = 1361 + 6561z`: buyer `3211685650 + 15479341056z`. -/
def route12r1361 : Chain :=
  ⟨⟨3211685650, 15479341056⟩, 18,
    [⟨⟨1127834740, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2005039540, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3211685650 15479341056 :=
  path (face J) hinv route12r1361 (by decide +kernel)

/-- Row (2,12), `t = 1389 + 6561z`: buyer `3277745938 + 15479341056z`. -/
def route12r1389 : Chain :=
  ⟨⟨3277745938, 15479341056⟩, 18,
    [⟨⟨2913551947, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6744331, 31850496⟩, true, 17, 17⟩,
     ⟨⟨1023140404, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1726549300, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r1389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3277745938 15479341056 :=
  path (face J) hinv route12r1389 (by decide +kernel)

/-- Row (2,12), `t = 1531 + 6561z`: buyer `3612765970 + 15479341056z`. -/
def route12r1531 : Chain :=
  ⟨⟨3612765970, 15479341056⟩, 18,
    [⟨⟨634340251, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨563857867, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1268680555, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨356816395, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨563858002, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3612765970 15479341056 :=
  path (face J) hinv route12r1531 (by decide +kernel)

/-- Row (2,12), `t = 1693 + 6561z`: buyer `3994971922 + 15479341056z`. -/
def route12r1693 : Chain :=
  ⟨⟨3994971922, 15479341056⟩, 18,
    [⟨⟨1052173675, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1247020651, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3994971922 15479341056 :=
  path (face J) hinv route12r1693 (by decide +kernel)

/-- Row (2,12), `t = 1798 + 6561z`: buyer `4242698002 + 15479341056z`. -/
def route12r1798 : Chain :=
  ⟨⟨4242698002, 15479341056⟩, 18,
    [⟨⟨2514191410, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨17459659, 63700992⟩, true, 18, 18⟩,
     ⟨⟨628547860, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨2648695474, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4242698002 15479341056 :=
  path (face J) hinv route12r1798 (by decide +kernel)

/-- Row (2,12), `t = 1836 + 6561z`: buyer `4332351250 + 15479341056z`. -/
def route12r1836 : Chain :=
  ⟨⟨4332351250, 15479341056⟩, 18,
    [⟨⟨2704665547, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨320914891, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨676166356, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2704665556, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4332351250 15479341056 :=
  path (face J) hinv route12r1836 (by decide +kernel)

/-- Row (2,12), `t = 1918 + 6561z`: buyer `4525813522 + 15479341056z`. -/
def route12r1918 : Chain :=
  ⟨⟨4525813522, 15479341056⟩, 18,
    [⟨⟨2825443099, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r1918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4525813522 15479341056 :=
  path (face J) hinv route12r1918 (by decide +kernel)

/-- Row (2,12), `t = 1932 + 6561z`: buyer `4558843666 + 15479341056z`. -/
def route12r1932 : Chain :=
  ⟨⟨4558843666, 15479341056⟩, 18,
    [⟨⟨126634546, 429981696⟩, true, 16, 16⟩,
     ⟨⟨1600910866, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2846063755, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1067273938, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1013076370, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r1932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4558843666 15479341056 :=
  path (face J) hinv route12r1932 (by decide +kernel)

/-- Row (2,12), `t = 2162 + 6561z`: buyer `5101481746 + 15479341056z`. -/
def route12r2162 : Chain :=
  ⟨⟨5101481746, 15479341056⟩, 18,
    [⟨⟨3582933652, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨796207474, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3184829938, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r2162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5101481746 15479341056 :=
  path (face J) hinv route12r2162 (by decide +kernel)

/-- Row (2,12), `t = 2247 + 6561z`: buyer `5302021906 + 15479341056z`. -/
def route12r2247 : Chain :=
  ⟨⟨5302021906, 15479341056⟩, 18,
    [⟨⟨147278386, 429981696⟩, true, 16, 16⟩,
     ⟨⟨883670347, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨3310026292, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12273202, 35831808⟩, true, 14, 14⟩,
     ⟨⟨232736203, 679477248⟩, true, 23, 23⟩,
     ⟨⟨1178227090, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r2247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5302021906 15479341056 :=
  path (face J) hinv route12r2247 (by decide +kernel)

/-- Row (2,12), `t = 2269 + 6561z`: buyer `5353926418 + 15479341056z`. -/
def route12r2269 : Chain :=
  ⟨⟨5353926418, 15479341056⟩, 18,
    [⟨⟨470029204, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨835607476, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r2269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5353926418 15479341056 :=
  path (face J) hinv route12r2269 (by decide +kernel)

/-- Row (2,12), `t = 2282 + 6561z`: buyer `5384597266 + 15479341056z`. -/
def route12r2282 : Chain :=
  ⟨⟨5384597266, 15479341056⟩, 18,
    [⟨⟨3361577563, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r2282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5384597266 15479341056 :=
  path (face J) hinv route12r2282 (by decide +kernel)

/-- Row (2,12), `t = 2344 + 6561z`: buyer `5530873618 + 15479341056z`. -/
def route12r2344 : Chain :=
  ⟨⟨5530873618, 15479341056⟩, 18,
    [⟨⟨1294836436, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨34141195, 95551488⟩, false, 17, 17⟩,
     ⟨⟨3452897170, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r2344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5530873618 15479341056 :=
  path (face J) hinv route12r2344 (by decide +kernel)

/-- Row (2,12), `t = 2363 + 6561z`: buyer `5575700242 + 15479341056z`. -/
def route12r2363 : Chain :=
  ⟨⟨5575700242, 15479341056⟩, 18,
    [⟨⟨1740441106, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5221323442, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨261360955, 725594112⟩, true, 12, 12⟩,
     ⟨⟨1305330859, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨5221323316, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r2363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5575700242 15479341056 :=
  path (face J) hinv route12r2363 (by decide +kernel)

/-- Row (2,12), `t = 2459 + 6561z`: buyer `5802192658 + 15479341056z`. -/
def route12r2459 : Chain :=
  ⟨⟨5802192658, 15479341056⟩, 18,
    [⟨⟨1358355115, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨573056011, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨127345780, 339738624⟩, true, 22, 22⟩,
     ⟨⟨56598130, 150994944⟩, false, 24, 24⟩,
     ⟨⟨5433420466, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r2459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5802192658 15479341056 :=
  path (face J) hinv route12r2459 (by decide +kernel)

/-- Row (2,12), `t = 2463 + 6561z`: buyer `5811629842 + 15479341056z`. -/
def route12r2463 : Chain :=
  ⟨⟨5811629842, 15479341056⟩, 18,
    [⟨⟨161434162, 429981696⟩, true, 16, 16⟩,
     ⟨⟨113380372, 301989888⟩, true, 25, 25⟩,
     ⟨⟨42517675, 113246208⟩, false, 22, 22⟩,
     ⟨⟨340141042, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1020423124, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1291473298, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r2463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5811629842 15479341056 :=
  path (face J) hinv route12r2463 (by decide +kernel)

/-- Row (2,12), `t = 2646 + 6561z`: buyer `6243381010 + 15479341056z`. -/
def route12r2646 : Chain :=
  ⟨⟨6243381010, 15479341056⟩, 18,
    [⟨⟨3897712027, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r2646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6243381010 15479341056 :=
  path (face J) hinv route12r2646 (by decide +kernel)

/-- Row (2,12), `t = 2661 + 6561z`: buyer `6278770450 + 15479341056z`. -/
def route12r2661 : Chain :=
  ⟨⟨6278770450, 15479341056⟩, 18,
    [⟨⟨2480501899, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨523230868, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨372495412, 918330048⟩, false, 6, 6⟩,
     ⟨⟨1860376411, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨5879708146, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨979951348, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨979951339, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1395282322, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r2661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6278770450 15479341056 :=
  path (face J) hinv route12r2661 (by decide +kernel)

/-- Row (2,12), `t = 2857 + 6561z`: buyer `6741192466 + 15479341056z`. -/
def route12r2857 : Chain :=
  ⟨⟨6741192466, 15479341056⟩, 18,
    [⟨⟨4734554923, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨526061611, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1052123284, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4208493268, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r2857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6741192466 15479341056 :=
  path (face J) hinv route12r2857 (by decide +kernel)

/-- Row (2,12), `t = 2890 + 6561z`: buyer `6819049234 + 15479341056z`. -/
def route12r2890 : Chain :=
  ⟨⟨6819049234, 15479341056⟩, 18,
    [⟨⟨1064274715, 2415919104⟩, true, 28, 28⟩], 18⟩

theorem row12r2890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6819049234 15479341056 :=
  path (face J) hinv route12r2890 (by decide +kernel)

/-- Row (2,12), `t = 2896 + 6561z`: buyer `6833205010 + 15479341056z`. -/
def route12r2896 : Chain :=
  ⟨⟨6833205010, 15479341056⟩, 18,
    [⟨⟨2024653330, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2132968114, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨533242036, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨66655243, 150994944⟩, false, 24, 24⟩,
     ⟨⟨6673051, 15116544⟩, true, 8, 8⟩,
     ⟨⟨2132968123, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r2896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6833205010 15479341056 :=
  path (face J) hinv route12r2896 (by decide +kernel)

/-- Row (2,12), `t = 3025 + 6561z`: buyer `7137554194 + 15479341056z`. -/
def route12r3025 : Chain :=
  ⟨⟨7137554194, 15479341056⟩, 18,
    [⟨⟨1253233108, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨556992523, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2227969972, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r3025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7137554194 15479341056 :=
  path (face J) hinv route12r3025 (by decide +kernel)

/-- Row (2,12), `t = 3166 + 6561z`: buyer `7470214930 + 15479341056z`. -/
def route12r3166 : Chain :=
  ⟨⟨7470214930, 15479341056⟩, 18,
    [⟨⟨2213397010, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1165904596, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3934928818, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨92224882, 191102976⟩, false, 18, 18⟩,
     ⟨⟨1311642676, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r3166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7470214930 15479341056 :=
  path (face J) hinv route12r3166 (by decide +kernel)

/-- Row (2,12), `t = 3219 + 6561z`: buyer `7595257618 + 15479341056z`. -/
def route12r3219 : Chain :=
  ⟨⟨7595257618, 15479341056⟩, 18,
    [⟨⟨210979378, 429981696⟩, true, 16, 16⟩,
     ⟨⟨632938132, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨450597556, 918330048⟩, false, 6, 6⟩,
     ⟨⟨1185420475, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1068083092, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨7112522836, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨500099284, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1687835026, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r3219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7595257618 15479341056 :=
  path (face J) hinv route12r3219 (by decide +kernel)

/-- Row (2,12), `t = 3223 + 6561z`: buyer `7604694802 + 15479341056z`. -/
def route12r3223 : Chain :=
  ⟨⟨7604694802, 15479341056⟩, 18,
    [⟨⟨4747573522, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r3223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7604694802 15479341056 :=
  path (face J) hinv route12r3223 (by decide +kernel)

/-- Row (2,12), `t = 3290 + 6561z`: buyer `7762767634 + 15479341056z`. -/
def route12r3290 : Chain :=
  ⟨⟨7762767634, 15479341056⟩, 18,
    [⟨⟨766693099, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨35938738, 71663616⟩, true, 15, 15⟩,
     ⟨⟨1211564404, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r3290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7762767634 15479341056 :=
  path (face J) hinv route12r3290 (by decide +kernel)

/-- Row (2,12), `t = 3313 + 6561z`: buyer `7817031442 + 15479341056z`. -/
def route12r3313 : Chain :=
  ⟨⟨7817031442, 15479341056⟩, 18,
    [⟨⟨4117613266, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨915025204, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨64337707, 127401984⟩, false, 19, 19⟩,
     ⟨⟨772052491, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2440067122, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r3313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7817031442 15479341056 :=
  path (face J) hinv route12r3313 (by decide +kernel)

/-- Row (2,12), `t = 3365 + 6561z`: buyer `7939714834 + 15479341056z`. -/
def route12r3365 : Chain :=
  ⟨⟨7939714834, 15479341056⟩, 18,
    [⟨⟨697039435, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨24505291, 47775744⟩, false, 16, 16⟩,
     ⟨⟨619590610, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4956724882, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r3365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7939714834 15479341056 :=
  path (face J) hinv route12r3365 (by decide +kernel)

/-- Row (2,12), `t = 3394 + 6561z`: buyer `8008134418 + 15479341056z`. -/
def route12r3394 : Chain :=
  ⟨⟨8008134418, 15479341056⟩, 18,
    [⟨⟨2109138283, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1249859764, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4999438891, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r3394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8008134418 15479341056 :=
  path (face J) hinv route12r3394 (by decide +kernel)

/-- Row (2,12), `t = 3576 + 6561z`: buyer `8437526290 + 15479341056z`. -/
def route12r3576 : Chain :=
  ⟨⟨8437526290, 15479341056⟩, 18,
    [⟨⟨7500023371, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨5267506123, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4444458292, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r3576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8437526290 15479341056 :=
  path (face J) hinv route12r3576 (by decide +kernel)

/-- Row (2,12), `t = 3667 + 6561z`: buyer `8652222226 + 15479341056z`. -/
def route12r3667 : Chain :=
  ⟨⟨8652222226, 15479341056⟩, 18,
    [⟨⟨5401539739, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r3667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8652222226 15479341056 :=
  path (face J) hinv route12r3667 (by decide +kernel)

/-- Row (2,12), `t = 3838 + 6561z`: buyer `9055661842 + 15479341056z`. -/
def route12r3838 : Chain :=
  ⟨⟨9055661842, 15479341056⟩, 18,
    [⟨⟨5653405108, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3180040372, 5435817984⟩, false, 26, 26⟩], 18⟩

theorem row12r3838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9055661842 15479341056 :=
  path (face J) hinv route12r3838 (by decide +kernel)

/-- Row (2,12), `t = 3895 + 6561z`: buyer `9190141714 + 15479341056z`. -/
def route12r3895 : Chain :=
  ⟨⟨9190141714, 15479341056⟩, 18,
    [⟨⟨2868680107, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨28364635, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1613632564, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r3895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9190141714 15479341056 :=
  path (face J) hinv route12r3895 (by decide +kernel)

/-- Row (2,12), `t = 4046 + 6561z`: buyer `9546395410 + 15479341056z`. -/
def route12r4046 : Chain :=
  ⟨⟨9546395410, 15479341056⟩, 18,
    [⟨⟨2979883819, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨279364114, 452984832⟩, true, 24, 24⟩,
     ⟨⟨744970987, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2979883954, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2979883828, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r4046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9546395410 15479341056 :=
  path (face J) hinv route12r4046 (by decide +kernel)

/-- Row (2,12), `t = 4051 + 6561z`: buyer `9558191890 + 15479341056z`. -/
def route12r4051 : Chain :=
  ⟨⟨9558191890, 15479341056⟩, 18,
    [⟨⟨5967132139, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r4051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9558191890 15479341056 :=
  path (face J) hinv route12r4051 (by decide +kernel)

/-- Row (2,12), `t = 4321 + 6561z`: buyer `10195201810 + 15479341056z`. -/
def route12r4321 : Chain :=
  ⟨⟨10195201810, 15479341056⟩, 18,
    [⟨⟨3182407147, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r4321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10195201810 15479341056 :=
  path (face J) hinv route12r4321 (by decide +kernel)

/-- Row (2,12), `t = 4424 + 6561z`: buyer `10438209298 + 15479341056z`. -/
def route12r4424 : Chain :=
  ⟨⟨10438209298, 15479341056⟩, 18,
    [⟨⟨1030934251, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨4123737010, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨6516522676, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r4424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10438209298 15479341056 :=
  path (face J) hinv route12r4424 (by decide +kernel)

/-- Row (2,12), `t = 4588 + 6561z`: buyer `10825133842 + 15479341056z`. -/
def route12r4588 : Chain :=
  ⟨⟨10825133842, 15479341056⟩, 18,
    [⟨⟨5068558324, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3379038868, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1689519412, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2138298004, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1900709371, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r4588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10825133842 15479341056 :=
  path (face J) hinv route12r4588 (by decide +kernel)

/-- Row (2,12), `t = 4597 + 6561z`: buyer `10846367506 + 15479341056z`. -/
def route12r4597 : Chain :=
  ⟨⟨10846367506, 15479341056⟩, 18,
    [⟨⟨9151622578, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨5078500372, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2142492436, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨238054699, 339738624⟩, true, 22, 22⟩,
     ⟨⟨6771333835, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r4597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10846367506 15479341056 :=
  path (face J) hinv route12r4597 (by decide +kernel)

/-- Row (2,12), `t = 4606 + 6561z`: buyer `10867601170 + 15479341056z`. -/
def route12r4606 : Chain :=
  ⟨⟨10867601170, 15479341056⟩, 18,
    [⟨⟨9169538482, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨6784589899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6784589908, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r4606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10867601170 15479341056 :=
  path (face J) hinv route12r4606 (by decide +kernel)

/-- Row (2,12), `t = 4650 + 6561z`: buyer `10971410194 + 15479341056z`. -/
def route12r4650 : Chain :=
  ⟨⟨10971410194, 15479341056⟩, 18,
    [⟨⟨304761394, 429981696⟩, true, 16, 16⟩,
     ⟨⟨6849397522, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3250788283, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2438091154, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r4650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10971410194 15479341056 :=
  path (face J) hinv route12r4650 (by decide +kernel)

/-- Row (2,12), `t = 4659 + 6561z`: buyer `10992643858 + 15479341056z`. -/
def route12r4659 : Chain :=
  ⟨⟨10992643858, 15479341056⟩, 18,
    [⟨⟨305351218, 429981696⟩, true, 16, 16⟩,
     ⟨⟨3431326708, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6862653460, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1085693140, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨458026795, 644972544⟩, true, 15, 15⟩,
     ⟨⟨10735003, 15116544⟩, true, 8, 8⟩,
     ⟨⟨2442809746, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r4659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10992643858 15479341056 :=
  path (face J) hinv route12r4659 (by decide +kernel)

/-- Row (2,12), `t = 4769 + 6561z`: buyer `11252166418 + 15479341056z`. -/
def route12r4769 : Chain :=
  ⟨⟨11252166418, 15479341056⟩, 18,
    [⟨⟨878084011, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨555662548, 764411904⟩, true, 20, 20⟩,
     ⟨⟨10537008148, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r4769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11252166418 15479341056 :=
  path (face J) hinv route12r4769 (by decide +kernel)

/-- Row (2,12), `t = 5031 + 6561z`: buyer `11870301970 + 15479341056z`. -/
def route12r5031 : Chain :=
  ⟨⟨11870301970, 15479341056⟩, 18,
    [⟨⟨463160692, 603979776⟩, true, 26, 26⟩,
     ⟨⟨6106123, 7962624⟩, false, 15, 15⟩,
     ⟨⟨1042111531, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨2778964084, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨8336892466, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r5031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11870301970 15479341056 :=
  path (face J) hinv route12r5031 (by decide +kernel)

/-- Row (2,12), `t = 5143 + 6561z`: buyer `12134543122 + 15479341056z`. -/
def route12r5143 : Chain :=
  ⟨⟨12134543122, 15479341056⟩, 18,
    [⟨⟨4793893579, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7575535531, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r5143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12134543122 15479341056 :=
  path (face J) hinv route12r5143 (by decide +kernel)

/-- Row (2,12), `t = 5263 + 6561z`: buyer `12417658642 + 15479341056z`. -/
def route12r5263 : Chain :=
  ⟨⟨12417658642, 15479341056⟩, 18,
    [⟨⟨4905741682, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1453553074, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7752283156, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r5263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12417658642 15479341056 :=
  path (face J) hinv route12r5263 (by decide +kernel)

/-- Row (2,12), `t = 5296 + 6561z`: buyer `12495515410 + 15479341056z`. -/
def route12r5296 : Chain :=
  ⟨⟨12495515410, 15479341056⟩, 18,
    [⟨⟨1950222187, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7800888754, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4387999924, 5435817984⟩, false, 26, 26⟩], 18⟩

theorem row12r5296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12495515410 15479341056 :=
  path (face J) hinv route12r5296 (by decide +kernel)

/-- Row (2,12), `t = 5345 + 6561z`: buyer `12611120914 + 15479341056z`. -/
def route12r5345 : Chain :=
  ⟨⟨12611120914, 15479341056⟩, 18,
    [⟨⟨7873060699, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r5345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12611120914 15479341056 :=
  path (face J) hinv route12r5345 (by decide +kernel)

/-- Row (2,12), `t = 5627 + 6561z`: buyer `13276442386 + 15479341056z`. -/
def route12r5627 : Chain :=
  ⟨⟨13276442386, 15479341056⟩, 18,
    [⟨⟨11201998258, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨8288417611, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8288417620, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r5627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13276442386 15479341056 :=
  path (face J) hinv route12r5627 (by decide +kernel)

/-- Row (2,12), `t = 5666 + 6561z`: buyer `13368454930 + 15479341056z`. -/
def route12r5666 : Chain :=
  ⟨⟨13368454930, 15479341056⟩, 18,
    [⟨⟨4172930290, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7922047348, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3520909972, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨8345860651, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4172930299, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r5666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13368454930 15479341056 :=
  path (face J) hinv route12r5666 (by decide +kernel)

/-- Row (2,12), `t = 5697 + 6561z`: buyer `13441593106 + 15479341056z`. -/
def route12r5697 : Chain :=
  ⟨⟨13441593106, 15479341056⟩, 18,
    [⟨⟨11341344178, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨3146820148, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4195760203, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4720230226, 5435817984⟩, false, 26, 26⟩], 18⟩

theorem row12r5697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13441593106 15479341056 :=
  path (face J) hinv route12r5697 (by decide +kernel)

/-- Row (2,12), `t = 5709 + 6561z`: buyer `13469904658 + 15479341056z`. -/
def route12r5709 : Chain :=
  ⟨⟨13469904658, 15479341056⟩, 18,
    [⟨⟨11973248587, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8409195163, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r5709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13469904658 15479341056 :=
  path (face J) hinv route12r5709 (by decide +kernel)

/-- Row (2,12), `t = 5763 + 6561z`: buyer `13597306642 + 15479341056z`. -/
def route12r5763 : Chain :=
  ⟨⟨13597306642, 15479341056⟩, 18,
    [⟨⟨12086494795, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨9549822898, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2387455732, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1061091442, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7162367284, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r5763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13597306642 15479341056 :=
  path (face J) hinv route12r5763 (by decide +kernel)

/-- Row (2,12), `t = 5842 + 6561z`: buyer `13783691026 + 15479341056z`. -/
def route12r5842 : Chain :=
  ⟨⟨13783691026, 15479341056⟩, 18,
    [⟨⟨4840363378, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1075636306, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r5842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13783691026 15479341056 :=
  path (face J) hinv route12r5842 (by decide +kernel)

/-- Row (2,12), `t = 5953 + 6561z`: buyer `14045572882 + 15479341056z`. -/
def route12r5953 : Chain :=
  ⟨⟨14045572882, 15479341056⟩, 18,
    [⟨⟨462405691, 509607936⟩, true, 21, 21⟩,
     ⟨⟨8768582002, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r5953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14045572882 15479341056 :=
  path (face J) hinv route12r5953 (by decide +kernel)

/-- Row (2,12), `t = 6073 + 6561z`: buyer `14328688402 + 15479341056z`. -/
def route12r6073 : Chain :=
  ⟨⟨14328688402, 15479341056⟩, 18,
    [⟨⟨5660716402, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1061384347, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1257937003, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3354498667, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨8945329627, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r6073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14328688402 15479341056 :=
  path (face J) hinv route12r6073 (by decide +kernel)

/-- Row (2,12), `t = 6083 + 6561z`: buyer `14352281362 + 15479341056z`. -/
def route12r6083 : Chain :=
  ⟨⟨14352281362, 15479341056⟩, 18,
    [⟨⟨3780024715, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨4480029298, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r6083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14352281362 15479341056 :=
  path (face J) hinv route12r6083 (by decide +kernel)

/-- Row (2,12), `t = 6164 + 6561z`: buyer `14543384338 + 15479341056z`. -/
def route12r6164 : Chain :=
  ⟨⟨14543384338, 15479341056⟩, 18,
    [⟨⟨1134920404, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2269840852, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨9079363243, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r6164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14543384338 15479341056 :=
  path (face J) hinv route12r6164 (by decide +kernel)

/-- Row (2,12), `t = 6306 + 6561z`: buyer `14878404370 + 15479341056z`. -/
def route12r6306 : Chain :=
  ⟨⟨14878404370, 15479341056⟩, 18,
    [⟨⟨413289010, 429981696⟩, true, 16, 16⟩,
     ⟨⟨9288514603, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3306312082, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r6306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14878404370 15479341056 :=
  path (face J) hinv route12r6306 (by decide +kernel)

/-- Row (2,12), `t = 6343 + 6561z`: buyer `14965698322 + 15479341056z`. -/
def route12r6343 : Chain :=
  ⟨⟨14965698322, 15479341056⟩, 18,
    [⟨⟨2956187323, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨7883166196, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2335752946, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r6343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14965698322 15479341056 :=
  path (face J) hinv route12r6343 (by decide +kernel)

/-- Row (2,12), `t = 6437 + 6561z`: buyer `15187472146 + 15479341056z`. -/
def route12r6437 : Chain :=
  ⟨⟨15187472146, 15479341056⟩, 18,
    [⟨⟨9481464091, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r6437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15187472146 15479341056 :=
  path (face J) hinv route12r6437 (by decide +kernel)

/-- Row (2,12), `t = 6447 + 6561z`: buyer `15211065106 + 15479341056z`. -/
def route12r6447 : Chain :=
  ⟨⟨15211065106, 15479341056⟩, 18,
    [⟨⟨14244289579, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4748096530, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r6447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15211065106 15479341056 :=
  path (face J) hinv route12r6447 (by decide +kernel)

/-- Row (2,12), `t = 6452 + 6561z`: buyer `15222861586 + 15479341056z`. -/
def route12r6452 : Chain :=
  ⟨⟨15222861586, 15479341056⟩, 18,
    [⟨⟨12844289458, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨5345751115, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4751778772, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r6452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15222861586 15479341056 :=
  path (face J) hinv route12r6452 (by decide +kernel)

/-- Row (2,12), `t = 6505 + 6561z`: buyer `15347904274 + 15479341056z`. -/
def route12r6505 : Chain :=
  ⟨⟨15347904274, 15479341056⟩, 18,
    [⟨⟨3031684795, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4790810539, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r6505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15347904274 15479341056 :=
  path (face J) hinv route12r6505 (by decide +kernel)

/-- Row (2,12), `t = 6518 + 6561z`: buyer `15378575122 + 15479341056z`. -/
def route12r6518 : Chain :=
  ⟨⟨15378575122, 15479341056⟩, 18,
    [⟨⟨1200096091, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4800384370, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨126572635, 127401984⟩, true, 19, 19⟩,
     ⟨⟨14401153108, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r6518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15378575122 15479341056 :=
  path (face J) hinv route12r6518 (by decide +kernel)

/-- Row (2,12), `t = 6522 + 6561z`: buyer `15388012306 + 15479341056z`. -/
def route12r6522 : Chain :=
  ⟨⟨15388012306, 15479341056⟩, 18,
    [⟨⟨427444786, 429981696⟩, true, 16, 16⟩,
     ⟨⟨14409990676, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5403746548, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4803330322, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3419558290, 3439853568⟩, false, 19, 19⟩], 18⟩

theorem row12r6522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15388012306 15479341056 :=
  path (face J) hinv route12r6522 (by decide +kernel)

/-- Row (2,12), `t = 6528 + 6561z`: buyer `15402168082 + 15479341056z`. -/
def route12r6528 : Chain :=
  ⟨⟨15402168082, 15479341056⟩, 18,
    [⟨⟨9615497707, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r6528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15402168082 15479341056 :=
  path (face J) hinv route12r6528 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row12
