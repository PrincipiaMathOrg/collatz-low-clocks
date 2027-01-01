import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,13) part B: 895 of 1791 new classes

Formalizes part B of the 1791 new exact face-price Bottom-helper
paths of n-d3b5c69e10 on row (2,13) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 895 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11959 mod-59049
classes, whose 35877 lifts are excluded; parents 1307, 20990, 24944, 37277, 40673, 40821, 48509, 51385, 53170, 55589 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row13B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 88406 + 177147z`: buyer `417156067090 + 835884417024z`. -/
def route13r88406 : Chain :=
  ⟨⟨417156067090, 835884417024⟩, 19,
    [⟨⟨308655975115, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨36622754875, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨86809493035, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨308655975124, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r88406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417156067090 835884417024 :=
  path (face J) hinv route13r88406 (by decide +kernel)

/-- Row (2,12), `t = 88529 + 177147z`: buyer `417736453906 + 835884417024z`. -/
def route13r88529 : Chain :=
  ⟨⟨417736453906, 835884417024⟩, 19,
    [⟨⟨154542703195, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r88529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417736453906 835884417024 :=
  path (face J) hinv route13r88529 (by decide +kernel)

/-- Row (2,12), `t = 88580 + 177147z`: buyer `417977102098 + 835884417024z`. -/
def route13r88580 : Chain :=
  ⟨⟨417977102098, 835884417024⟩, 19,
    [⟨⟨154631731627, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r88580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417977102098 835884417024 :=
  path (face J) hinv route13r88580 (by decide +kernel)

/-- Row (2,12), `t = 88769 + 177147z`: buyer `418868915986 + 835884417024z`. -/
def route13r88769 : Chain :=
  ⟨⟨418868915986, 835884417024⟩, 19,
    [⟨⟨147092513707, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨38740415131, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r88769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 418868915986 835884417024 :=
  path (face J) hinv route13r88769 (by decide +kernel)

/-- Row (2,12), `t = 88887 + 177147z`: buyer `419425709842 + 835884417024z`. -/
def route13r88887 : Chain :=
  ⟨⟨419425709842, 835884417024⟩, 19,
    [⟨⟨372822853195, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨310335295771, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r88887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 419425709842 835884417024 :=
  path (face J) hinv route13r88887 (by decide +kernel)

/-- Row (2,12), `t = 89030 + 177147z`: buyer `420100468498 + 835884417024z`. -/
def route13r89030 : Chain :=
  ⟨⟨420100468498, 835884417024⟩, 19,
    [⟨⟨174844436203, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨77708638315, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r89030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 420100468498 835884417024 :=
  path (face J) hinv route13r89030 (by decide +kernel)

/-- Row (2,12), `t = 89042 + 177147z`: buyer `420157091602 + 835884417024z`. -/
def route13r89042 : Chain :=
  ⟨⟨420157091602, 835884417024⟩, 19,
    [⟨⟨155438224498, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨32787750484, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10929250171, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1296781147, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨38859556123, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r89042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 420157091602 835884417024 :=
  path (face J) hinv route13r89042 (by decide +kernel)

/-- Row (2,12), `t = 89098 + 177147z`: buyer `420421332754 + 835884417024z`. -/
def route13r89098 : Chain :=
  ⟨⟨420421332754, 835884417024⟩, 19,
    [⟨⟨19441997650, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨364949074, 725594112⟩, false, 12, 12⟩,
     ⟨⟨13841031538, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨393700452436, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r89098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 420421332754 835884417024 :=
  path (face J) hinv route13r89098 (by decide +kernel)

/-- Row (2,12), `t = 89216 + 177147z`: buyer `420978126610 + 835884417024z`. -/
def route13r89216 : Chain :=
  ⟨⟨420978126610, 835884417024⟩, 19,
    [⟨⟨311483937115, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨16425910747, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨147833196724, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r89216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 420978126610 835884417024 :=
  path (face J) hinv route13r89216 (by decide +kernel)

/-- Row (2,12), `t = 89362 + 177147z`: buyer `421667041042 + 835884417024z`. -/
def route13r89362 : Chain :=
  ⟨⟨421667041042, 835884417024⟩, 19,
    [⟨⟨355781565874, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨263244657835, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨77998417138, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r89362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 421667041042 835884417024 :=
  path (face J) hinv route13r89362 (by decide +kernel)

/-- Row (2,12), `t = 89399 + 177147z`: buyer `421841628946 + 835884417024z`. -/
def route13r89399 : Chain :=
  ⟨⟨421841628946, 835884417024⟩, 19,
    [⟨⟨156061423531, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨98757619579, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r89399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 421841628946 835884417024 :=
  path (face J) hinv route13r89399 (by decide +kernel)

/-- Row (2,12), `t = 89516 + 177147z`: buyer `422393704210 + 835884417024z`. -/
def route13r89516 : Chain :=
  ⟨⟨422393704210, 835884417024⟩, 19,
    [⟨⟨49443433138, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2746857403, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨39066416308, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r89516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 422393704210 835884417024 :=
  path (face J) hinv route13r89516 (by decide +kernel)

/-- Row (2,12), `t = 89549 + 177147z`: buyer `422549417746 + 835884417024z`. -/
def route13r89549 : Chain :=
  ⟨⟨422549417746, 835884417024⟩, 19,
    [⟨⟨197846640955, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨52818677236, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨65948880340, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨312646543732, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r89549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 422549417746 835884417024 :=
  path (face J) hinv route13r89549 (by decide +kernel)

/-- Row (2,12), `t = 89609 + 177147z`: buyer `422832533266 + 835884417024z`. -/
def route13r89609 : Chain :=
  ⟨⟨422832533266, 835884417024⟩, 19,
    [⟨⟨312856022386, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1305038683, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨74242200628, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r89609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 422832533266 835884417024 :=
  path (face J) hinv route13r89609 (by decide +kernel)

/-- Row (2,12), `t = 89771 + 177147z`: buyer `423596945170 + 835884417024z`. -/
def route13r89771 : Chain :=
  ⟨⟨423596945170, 835884417024⟩, 19,
    [⟨⟨357409922482, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨198337115611, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨352599316651, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨313421614795, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r89771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423596945170 835884417024 :=
  path (face J) hinv route13r89771 (by decide +kernel)

/-- Row (2,12), `t = 89794 + 177147z`: buyer `423705472786 + 835884417024z`. -/
def route13r89794 : Chain :=
  ⟨⟨423705472786, 835884417024⟩, 19,
    [⟨⟨352689654322, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨148790947762, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨313501914955, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r89794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423705472786 835884417024 :=
  path (face J) hinv route13r89794 (by decide +kernel)

/-- Row (2,12), `t = 89853 + 177147z`: buyer `423983869714 + 835884417024z`. -/
def route13r89853 : Chain :=
  ⟨⟨423983869714, 835884417024⟩, 19,
    [⟨⟨27916633396, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5514396715, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨313707902482, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨156853951156, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r89853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423983869714 835884417024 :=
  path (face J) hinv route13r89853 (by decide +kernel)

/-- Row (2,12), `t = 89915 + 177147z`: buyer `424276422418 + 835884417024z`. -/
def route13r89915 : Chain :=
  ⟨⟨424276422418, 835884417024⟩, 19,
    [⟨⟨353164909042, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨33109210162, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨58860818452, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨78481090900, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r89915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424276422418 835884417024 :=
  path (face J) hinv route13r89915 (by decide +kernel)

/-- Row (2,12), `t = 89975 + 177147z`: buyer `424559537938 + 835884417024z`. -/
def route13r89975 : Chain :=
  ⟨⟨424559537938, 835884417024⟩, 19,
    [⟨⟨314133842260, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2454170635, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨314133842251, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨49696955515, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r89975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424559537938 835884417024 :=
  path (face J) hinv route13r89975 (by decide +kernel)

/-- Row (2,12), `t = 89996 + 177147z`: buyer `424658628370 + 835884417024z`. -/
def route13r89996 : Chain :=
  ⟨⟨424658628370, 835884417024⟩, 19,
    [⟨⟨223688495602, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨157103579899, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r89996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424658628370 835884417024 :=
  path (face J) hinv route13r89996 (by decide +kernel)

/-- Row (2,12), `t = 90021 + 177147z`: buyer `424776593170 + 835884417024z`. -/
def route13r90021 : Chain :=
  ⟨⟨424776593170, 835884417024⟩, 19,
    [⟨⟨358405250482, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨314294442571, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4143530251, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨314294442580, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r90021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 424776593170 835884417024 :=
  path (face J) hinv route13r90021 (by decide +kernel)

/-- Row (2,12), `t = 90111 + 177147z`: buyer `425201266450 + 835884417024z`. -/
def route13r90111 : Chain :=
  ⟨⟨425201266450, 835884417024⟩, 19,
    [⟨⟨377956681291, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨111987164827, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨298632439540, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨157304330290, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r90111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425201266450 835884417024 :=
  path (face J) hinv route13r90111 (by decide +kernel)

/-- Row (2,12), `t = 90188 + 177147z`: buyer `425564598034 + 835884417024z`. -/
def route13r90188 : Chain :=
  ⟨⟨425564598034, 835884417024⟩, 19,
    [⟨⟨88559294491, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨28020714283, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨236158118740, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨78719372884, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r90188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425564598034 835884417024 :=
  path (face J) hinv route13r90188 (by decide +kernel)

/-- Row (2,12), `t = 90220 + 177147z`: buyer `425715592978 + 835884417024z`. -/
def route13r90220 : Chain :=
  ⟨⟨425715592978, 835884417024⟩, 19,
    [⟨⟨359197531570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨314989213483, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨7382559691, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨314989213492, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r90220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425715592978 835884417024 :=
  path (face J) hinv route13r90220 (by decide +kernel)

/-- Row (2,12), `t = 90229 + 177147z`: buyer `425758060306 + 835884417024z`. -/
def route13r90229 : Chain :=
  ⟨⟨425758060306, 835884417024⟩, 19,
    [⟨⟨12459312235, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10512544699, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨315020635291, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r90229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425758060306 835884417024 :=
  path (face J) hinv route13r90229 (by decide +kernel)

/-- Row (2,12), `t = 90419 + 177147z`: buyer `426654592786 + 835884417024z`. -/
def route13r90419 : Chain :=
  ⟨⟨426654592786, 835884417024⟩, 19,
    [⟨⟨49942192843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨99884385748, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨315683984404, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r90419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 426654592786 835884417024 :=
  path (face J) hinv route13r90419 (by decide +kernel)

/-- Row (2,12), `t = 90524 + 177147z`: buyer `427150044946 + 835884417024z`. -/
def route13r90524 : Chain :=
  ⟨⟨427150044946, 835884417024⟩, 19,
    [⟨⟨158025286027, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨88889223115, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨14062552939, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨158025286036, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r90524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427150044946 835884417024 :=
  path (face J) hinv route13r90524 (by decide +kernel)

/-- Row (2,12), `t = 90664 + 177147z`: buyer `427810647826 + 835884417024z`. -/
def route13r90664 : Chain :=
  ⟨⟨427810647826, 835884417024⟩, 19,
    [⟨⟨316539355627, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r90664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 427810647826 835884417024 :=
  path (face J) hinv route13r90664 (by decide +kernel)

/-- Row (2,12), `t = 90914 + 177147z`: buyer `428990295826 + 835884417024z`. -/
def route13r90914 : Chain :=
  ⟨⟨428990295826, 835884417024⟩, 19,
    [⟨⟨84738823867, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨238059137458, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨317412183412, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r90914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 428990295826 835884417024 :=
  path (face J) hinv route13r90914 (by decide +kernel)

/-- Row (2,12), `t = 90932 + 177147z`: buyer `429075230482 + 835884417024z`. -/
def route13r90932 : Chain :=
  ⟨⟨429075230482, 835884417024⟩, 19,
    [⟨⟨127133401618, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨158737513492, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨150676623892, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨419018779, 816293376⟩, true, 9, 9⟩,
     ⟨⟨401804331058, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r90932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 429075230482 835884417024 :=
  path (face J) hinv route13r90932 (by decide +kernel)

/-- Row (2,12), `t = 91136 + 177147z`: buyer `430037823250 + 835884417024z`. -/
def route13r91136 : Chain :=
  ⟨⟨430037823250, 835884417024⟩, 19,
    [⟨⟨204099982516, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨302029307956, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨238640440843, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨318187254475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r91136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 430037823250 835884417024 :=
  path (face J) hinv route13r91136 (by decide +kernel)

/-- Row (2,12), `t = 91164 + 177147z`: buyer `430169943826 + 835884417024z`. -/
def route13r91164 : Chain :=
  ⟨⟨430169943826, 835884417024⟩, 19,
    [⟨⟨382373283403, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨268552978354, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨318285011188, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r91164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 430169943826 835884417024 :=
  path (face J) hinv route13r91164 (by decide +kernel)

/-- Row (2,12), `t = 91453 + 177147z`: buyer `431533616914 + 835884417024z`. -/
def route13r91453 : Chain :=
  ⟨⟨431533616914, 835884417024⟩, 19,
    [⟨⟨179602875028, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨101026617202, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨159647000050, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r91453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 431533616914 835884417024 :=
  path (face J) hinv route13r91453 (by decide +kernel)

/-- Row (2,12), `t = 91460 + 177147z`: buyer `431566647058 + 835884417024z`. -/
def route13r91460 : Chain :=
  ⟨⟨431566647058, 835884417024⟩, 19,
    [⟨⟨319318439275, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r91460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 431566647058 835884417024 :=
  path (face J) hinv route13r91460 (by decide +kernel)

/-- Row (2,12), `t = 91685 + 177147z`: buyer `432628330258 + 835884417024z`. -/
def route13r91685 : Chain :=
  ⟨⟨432628330258, 835884417024⟩, 19,
    [⟨⟨151924351915, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨33760966987, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨33760967131, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨160051992139, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r91685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 432628330258 835884417024 :=
  path (face J) hinv route13r91685 (by decide +kernel)

/-- Row (2,12), `t = 91803 + 177147z`: buyer `433185124114 + 835884417024z`. -/
def route13r91803 : Chain :=
  ⟨⟨433185124114, 835884417024⟩, 19,
    [⟨⟨385053443659, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨50706626356, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨80128989748, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r91803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433185124114 835884417024 :=
  path (face J) hinv route13r91803 (by decide +kernel)

/-- Row (2,12), `t = 91958 + 177147z`: buyer `433916505874 + 835884417024z`. -/
def route13r91958 : Chain :=
  ⟨⟨433916505874, 835884417024⟩, 19,
    [⟨⟨120396417076, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨160528556107, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r91958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433916505874 835884417024 :=
  path (face J) hinv route13r91958 (by decide +kernel)

/-- Row (2,12), `t = 91964 + 177147z`: buyer `433944817426 + 835884417024z`. -/
def route13r91964 : Chain :=
  ⟨⟨433944817426, 835884417024⟩, 19,
    [⟨⟨366140939698, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨57144996532, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨321078060082, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r91964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 433944817426 835884417024 :=
  path (face J) hinv route13r91964 (by decide +kernel)

/-- Row (2,12), `t = 92009 + 177147z`: buyer `434157154066 + 835884417024z`. -/
def route13r92009 : Chain :=
  ⟨⟨434157154066, 835884417024⟩, 19,
    [⟨⟨160617584539, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r92009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 434157154066 835884417024 :=
  path (face J) hinv route13r92009 (by decide +kernel)

/-- Row (2,12), `t = 92256 + 177147z`: buyer `435322646290 + 835884417024z`. -/
def route13r92256 : Chain :=
  ⟨⟨435322646290, 835884417024⟩, 19,
    [⟨⟨38217626011, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨217661323186, 417942208512⟩, false, 18, 18⟩,
     ⟨⟨90589928338, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨271769785012, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨322097522932, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r92256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 435322646290 835884417024 :=
  path (face J) hinv route13r92256 (by decide +kernel)

/-- Row (2,12), `t = 92282 + 177147z`: buyer `435445329682 + 835884417024z`. -/
def route13r92282 : Chain :=
  ⟨⟨435445329682, 835884417024⟩, 19,
    [⟨⟨129020838418, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨161094148498, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨407769562900, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨161094148507, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r92282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 435445329682 835884417024 :=
  path (face J) hinv route13r92282 (by decide +kernel)

/-- Row (2,12), `t = 92515 + 177147z`: buyer `436544761618 + 835884417024z`. -/
def route13r92515 : Chain :=
  ⟨⟨436544761618, 835884417024⟩, 19,
    [⟨⟨368334642610, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨363376994059, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨161500886155, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨323001772507, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r92515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 436544761618 835884417024 :=
  path (face J) hinv route13r92515 (by decide +kernel)

/-- Row (2,12), `t = 92522 + 177147z`: buyer `436577791762 + 835884417024z`. -/
def route13r92522 : Chain :=
  ⟨⟨436577791762, 835884417024⟩, 19,
    [⟨⟨40378276459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨34069170763, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨408830049163, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r92522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 436577791762 835884417024 :=
  path (face J) hinv route13r92522 (by decide +kernel)

/-- Row (2,12), `t = 92536 + 177147z`: buyer `436643852050 + 835884417024z`. -/
def route13r92536 : Chain :=
  ⟨⟨436643852050, 835884417024⟩, 19,
    [⟨⟨102222977707, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨181729738324, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨10096096564, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨408891910834, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r92536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 436643852050 835884417024 :=
  path (face J) hinv route13r92536 (by decide +kernel)

/-- Row (2,12), `t = 92552 + 177147z`: buyer `436719349522 + 835884417024z`. -/
def route13r92552 : Chain :=
  ⟨⟨436719349522, 835884417024⟩, 19,
    [⟨⟨153360978706, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨323130951019, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r92552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 436719349522 835884417024 :=
  path (face J) hinv route13r92552 (by decide +kernel)

/-- Row (2,12), `t = 92705 + 177147z`: buyer `437441294098 + 835884417024z`. -/
def route13r92705 : Chain :=
  ⟨⟨437441294098, 835884417024⟩, 19,
    [⟨⟨259224470578, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨30343605076, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨323665121620, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r92705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 437441294098 835884417024 :=
  path (face J) hinv route13r92705 (by decide +kernel)

/-- Row (2,12), `t = 92927 + 177147z`: buyer `438488821522 + 835884417024z`. -/
def route13r92927 : Chain :=
  ⟨⟨438488821522, 835884417024⟩, 19,
    [⟨⟨324440192683, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨136873205938, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨102654904843, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨324440192692, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r92927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438488821522 835884417024 :=
  path (face J) hinv route13r92927 (by decide +kernel)

/-- Row (2,12), `t = 93101 + 177147z`: buyer `439309856530 + 835884417024z`. -/
def route13r93101 : Chain :=
  ⟨⟨439309856530, 835884417024⟩, 19,
    [⟨⟨86777255611, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨162523840411, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r93101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 439309856530 835884417024 :=
  path (face J) hinv route13r93101 (by decide +kernel)

/-- Row (2,12), `t = 93260 + 177147z`: buyer `440060112658 + 835884417024z`. -/
def route13r93260 : Chain :=
  ⟨⟨440060112658, 835884417024⟩, 19,
    [⟨⟨206045521426, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨325602799291, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r93260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440060112658 835884417024 :=
  path (face J) hinv route13r93260 (by decide +kernel)

/-- Row (2,12), `t = 93422 + 177147z`: buyer `440824524562 + 835884417024z`. -/
def route13r93422 : Chain :=
  ⟨⟨440824524562, 835884417024⟩, 19,
    [⟨⟨371945692594, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨58050966196, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨326168391691, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r93422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440824524562 835884417024 :=
  path (face J) hinv route13r93422 (by decide +kernel)

/-- Row (2,12), `t = 93450 + 177147z`: buyer `440956645138 + 835884417024z`. -/
def route13r93450 : Chain :=
  ⟨⟨440956645138, 835884417024⟩, 19,
    [⟨⟨391961462347, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨25808162068, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨326266148404, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r93450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 440956645138 835884417024 :=
  path (face J) hinv route13r93450 (by decide +kernel)

/-- Row (2,12), `t = 93505 + 177147z`: buyer `441216167698 + 835884417024z`. -/
def route13r93505 : Chain :=
  ⟨⟨441216167698, 835884417024⟩, 19,
    [⟨⟨122421813940, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨137724540724, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨326458170514, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r93505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 441216167698 835884417024 :=
  path (face J) hinv route13r93505 (by decide +kernel)

/-- Row (2,12), `t = 93971 + 177147z`: buyer `443415031570 + 835884417024z`. -/
def route13r93971 : Chain :=
  ⟨⟨443415031570, 835884417024⟩, 19,
    [⟨⟨311424548923, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨164042560747, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r93971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 443415031570 835884417024 :=
  path (face J) hinv route13r93971 (by decide +kernel)

/-- Row (2,12), `t = 94232 + 177147z`: buyer `444646584082 + 835884417024z`. -/
def route13r94232 : Chain :=
  ⟨⟨444646584082, 835884417024⟩, 19,
    [⟨⟨328996353691, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨6506031403, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨185060448955, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r94232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444646584082 835884417024 :=
  path (face J) hinv route13r94232 (by decide +kernel)

/-- Row (2,12), `t = 94249 + 177147z`: buyer `444726800146 + 835884417024z`. -/
def route13r94249 : Chain :=
  ⟨⟨444726800146, 835884417024⟩, 19,
    [⟨⟨164527852987, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨98828177842, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨277640751538, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨138820375963, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r94249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444726800146 835884417024 :=
  path (face J) hinv route13r94249 (by decide +kernel)

/-- Row (2,12), `t = 94250 + 177147z`: buyer `444731518738 + 835884417024z`. -/
def route13r94250 : Chain :=
  ⟨⟨444731518738, 835884417024⟩, 19,
    [⟨⟨208232773291, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨82264799323, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r94250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444731518738 835884417024 :=
  path (face J) hinv route13r94250 (by decide +kernel)

/-- Row (2,12), `t = 94277 + 177147z`: buyer `444858920722 + 835884417024z`. -/
def route13r94277 : Chain :=
  ⟨⟨444858920722, 835884417024⟩, 19,
    [⟨⟨78109659604, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨104146212916, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨813642292, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨164576731348, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r94277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444858920722 835884417024 :=
  path (face J) hinv route13r94277 (by decide +kernel)

/-- Row (2,12), `t = 94297 + 177147z`: buyer `444953292562 + 835884417024z`. -/
def route13r94297 : Chain :=
  ⟨⟨444953292562, 835884417024⟩, 19,
    [⟨⟨211179004084, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨329223288916, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨61729366699, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨104168306260, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r94297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444953292562 835884417024 :=
  path (face J) hinv route13r94297 (by decide +kernel)

/-- Row (2,12), `t = 94542 + 177147z`: buyer `446109347602 + 835884417024z`. -/
def route13r94542 : Chain :=
  ⟨⟨446109347602, 835884417024⟩, 19,
    [⟨⟨139251934747, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨917920468, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨330078660148, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r94542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446109347602 835884417024 :=
  path (face J) hinv route13r94542 (by decide +kernel)

/-- Row (2,12), `t = 94546 + 177147z`: buyer `446128221970 + 835884417024z`. -/
def route13r94546 : Chain :=
  ⟨⟨446128221970, 835884417024⟩, 19,
    [⟨⟨88124093227, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨313330109428, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨82523156347, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r94546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446128221970 835884417024 :=
  path (face J) hinv route13r94546 (by decide +kernel)

/-- Row (2,12), `t = 94550 + 177147z`: buyer `446147096338 + 835884417024z`. -/
def route13r94550 : Chain :=
  ⟨⟨446147096338, 835884417024⟩, 19,
    [⟨⟨132191732242, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨165053295307, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨123789971476, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨165053295316, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r94550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446147096338 835884417024 :=
  path (face J) hinv route13r94550 (by decide +kernel)

/-- Row (2,12), `t = 94558 + 177147z`: buyer `446184845074 + 835884417024z`. -/
def route13r94558 : Chain :=
  ⟨⟨446184845074, 835884417024⟩, 19,
    [⟨⟨23212583515, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨185700668050, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨188234231572, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨20633407570, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r94558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446184845074 835884417024 :=
  path (face J) hinv route13r94558 (by decide +kernel)

/-- Row (2,12), `t = 94565 + 177147z`: buyer `446217875218 + 835884417024z`. -/
def route13r94565 : Chain :=
  ⟨⟨446217875218, 835884417024⟩, 19,
    [⟨⟨376496332210, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨185714415163, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨330158960299, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r94565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446217875218 835884417024 :=
  path (face J) hinv route13r94565 (by decide +kernel)

/-- Row (2,12), `t = 94619 + 177147z`: buyer `446472679186 + 835884417024z`. -/
def route13r94619 : Chain :=
  ⟨⟨446472679186, 835884417024⟩, 19,
    [⟨⟨235179024427, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨16536025108, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨92910231604, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨165173745547, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r94619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446472679186 835884417024 :=
  path (face J) hinv route13r94619 (by decide +kernel)

/-- Row (2,12), `t = 94714 + 177147z`: buyer `446920945426 + 835884417024z`. -/
def route13r94714 : Chain :=
  ⟨⟨446920945426, 835884417024⟩, 19,
    [⟨⟨377089547698, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨82669791412, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨726589963, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨34876318267, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨372014061364, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r94714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 446920945426 835884417024 :=
  path (face J) hinv route13r94714 (by decide +kernel)

/-- Row (2,12), `t = 94801 + 177147z`: buyer `447331462930 + 835884417024z`. -/
def route13r94801 : Chain :=
  ⟨⟨447331462930, 835884417024⟩, 19,
    [⟨⟨330982909723, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r94801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447331462930 835884417024 :=
  path (face J) hinv route13r94801 (by decide +kernel)

/-- Row (2,12), `t = 94898 + 177147z`: buyer `447789166354 + 835884417024z`. -/
def route13r94898 : Chain :=
  ⟨⟨447789166354, 835884417024⟩, 19,
    [⟨⟨377822109106, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨82830391723, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r94898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447789166354 835884417024 :=
  path (face J) hinv route13r94898 (by decide +kernel)

/-- Row (2,12), `t = 94902 + 177147z`: buyer `447808040722 + 835884417024z`. -/
def route13r94902 : Chain :=
  ⟨⟨447808040722, 835884417024⟩, 19,
    [⟨⟨165667766068, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨46594059211, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨279564355252, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r94902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447808040722 835884417024 :=
  path (face J) hinv route13r94902 (by decide +kernel)

/-- Row (2,12), `t = 95074 + 177147z`: buyer `448619638546 + 835884417024z`. -/
def route13r95074 : Chain :=
  ⟨⟨448619638546, 835884417024⟩, 19,
    [⟨⟨331936037659, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448619638546 835884417024 :=
  path (face J) hinv route13r95074 (by decide +kernel)

/-- Row (2,12), `t = 95092 + 177147z`: buyer `448704573202 + 835884417024z`. -/
def route13r95092 : Chain :=
  ⟨⟨448704573202, 835884417024⟩, 19,
    [⟨⟨210093042034, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨52523260507, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨186749370676, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨82999720306, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨82999720315, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r95092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448704573202 835884417024 :=
  path (face J) hinv route13r95092 (by decide +kernel)

/-- Row (2,12), `t = 95125 + 177147z`: buyer `448860286738 + 835884417024z`. -/
def route13r95125 : Chain :=
  ⟨⟨448860286738, 835884417024⟩, 19,
    [⟨⟨378725866930, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨280221267250, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨332114094523, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r95125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448860286738 835884417024 :=
  path (face J) hinv route13r95125 (by decide +kernel)

/-- Row (2,12), `t = 95198 + 177147z`: buyer `449204743954 + 835884417024z`. -/
def route13r95198 : Chain :=
  ⟨⟨449204743954, 835884417024⟩, 19,
    [⟨⟨166184480116, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨10386530011, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨249276720178, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r95198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449204743954 835884417024 :=
  path (face J) hinv route13r95198 (by decide +kernel)

/-- Row (2,12), `t = 95275 + 177147z`: buyer `449568075538 + 835884417024z`. -/
def route13r95275 : Chain :=
  ⟨⟨449568075538, 835884417024⟩, 19,
    [⟨⟨379323063730, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨374217515083, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨41579723899, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r95275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449568075538 835884417024 :=
  path (face J) hinv route13r95275 (by decide +kernel)

/-- Row (2,12), `t = 95276 + 177147z`: buyer `449572794130 + 835884417024z`. -/
def route13r95276 : Chain :=
  ⟨⟨449572794130, 835884417024⟩, 19,
    [⟨⟨249480961876, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨83160320626, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r95276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449572794130 835884417024 :=
  path (face J) hinv route13r95276 (by decide +kernel)

/-- Row (2,12), `t = 95306 + 177147z`: buyer `449714351890 + 835884417024z`. -/
def route13r95306 : Chain :=
  ⟨⟨449714351890, 835884417024⟩, 19,
    [⟨⟨133248696850, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨332746021819, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨105282920971, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨421131683890, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r95306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 449714351890 835884417024 :=
  path (face J) hinv route13r95306 (by decide +kernel)

/-- Row (2,12), `t = 95387 + 177147z`: buyer `450096557842 + 835884417024z`. -/
def route13r95387 : Chain :=
  ⟨⟨450096557842, 835884417024⟩, 19,
    [⟨⟨133361943058, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨166514409010, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9878662450, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨166514409019, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r95387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 450096557842 835884417024 :=
  path (face J) hinv route13r95387 (by decide +kernel)

/-- Row (2,12), `t = 95393 + 177147z`: buyer `450124869394 + 835884417024z`. -/
def route13r95393 : Chain :=
  ⟨⟨450124869394, 835884417024⟩, 19,
    [⟨⟨237102811858, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨93670246603, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨9879283828, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨333049765906, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 450124869394 835884417024 :=
  path (face J) hinv route13r95393 (by decide +kernel)

/-- Row (2,12), `t = 95660 + 177147z`: buyer `451384733458 + 835884417024z`. -/
def route13r95660 : Chain :=
  ⟨⟨451384733458, 835884417024⟩, 19,
    [⟨⟨178324832971, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨52836987547, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨166990972987, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r95660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 451384733458 835884417024 :=
  path (face J) hinv route13r95660 (by decide +kernel)

/-- Row (2,12), `t = 95708 + 177147z`: buyer `451611225874 + 835884417024z`. -/
def route13r95708 : Chain :=
  ⟨⟨451611225874, 835884417024⟩, 19,
    [⟨⟨381046971826, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨93979555003, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨250612146676, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨334149528907, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 451611225874 835884417024 :=
  path (face J) hinv route13r95708 (by decide +kernel)

/-- Row (2,12), `t = 95767 + 177147z`: buyer `451889622802 + 835884417024z`. -/
def route13r95767 : Chain :=
  ⟨⟨451889622802, 835884417024⟩, 19,
    [⟨⟨381281869234, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨119016196948, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨167177758132, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r95767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 451889622802 835884417024 :=
  path (face J) hinv route13r95767 (by decide +kernel)

/-- Row (2,12), `t = 95785 + 177147z`: buyer `451974557458 + 835884417024z`. -/
def route13r95785 : Chain :=
  ⟨⟨451974557458, 835884417024⟩, 19,
    [⟨⟨167209179931, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r95785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 451974557458 835884417024 :=
  path (face J) hinv route13r95785 (by decide +kernel)

/-- Row (2,12), `t = 95821 + 177147z`: buyer `452144426770 + 835884417024z`. -/
def route13r95821 : Chain :=
  ⟨⟨452144426770, 835884417024⟩, 19,
    [⟨⟨41818005883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26462956843, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨23522628331, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨83636011828, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨376362052948, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r95821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452144426770 835884417024 :=
  path (face J) hinv route13r95821 (by decide +kernel)

/-- Row (2,12), `t = 95854 + 177147z`: buyer `452300140306 + 835884417024z`. -/
def route13r95854 : Chain :=
  ⟨⟨452300140306, 835884417024⟩, 19,
    [⟨⟨211776563179, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨5229050923, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨167329630162, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r95854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452300140306 835884417024 :=
  path (face J) hinv route13r95854 (by decide +kernel)

/-- Row (2,12), `t = 95861 + 177147z`: buyer `452333170450 + 835884417024z`. -/
def route13r95861 : Chain :=
  ⟨⟨452333170450, 835884417024⟩, 19,
    [⟨⟨119133016084, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨31376596843, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨334683699508, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452333170450 835884417024 :=
  path (face J) hinv route13r95861 (by decide +kernel)

/-- Row (2,12), `t = 95870 + 177147z`: buyer `452375637778 + 835884417024z`. -/
def route13r95870 : Chain :=
  ⟨⟨452375637778, 835884417024⟩, 19,
    [⟨⟨334715121307, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452375637778 835884417024 :=
  path (face J) hinv route13r95870 (by decide +kernel)

/-- Row (2,12), `t = 95884 + 177147z`: buyer `452441698066 + 835884417024z`. -/
def route13r95884 : Chain :=
  ⟨⟨452441698066, 835884417024⟩, 19,
    [⟨⟨334763999659, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨62768249938, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨334763999668, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452441698066 835884417024 :=
  path (face J) hinv route13r95884 (by decide +kernel)

/-- Row (2,12), `t = 95935 + 177147z`: buyer `452682346258 + 835884417024z`. -/
def route13r95935 : Chain :=
  ⟨⟨452682346258, 835884417024⟩, 19,
    [⟨⟨334942056523, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨334942056532, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r95935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 452682346258 835884417024 :=
  path (face J) hinv route13r95935 (by decide +kernel)

/-- Row (2,12), `t = 96134 + 177147z`: buyer `453621346066 + 835884417024z`. -/
def route13r96134 : Chain :=
  ⟨⟨453621346066, 835884417024⟩, 19,
    [⟨⟨268812649522, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨167818413268, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨335636827444, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r96134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453621346066 835884417024 :=
  path (face J) hinv route13r96134 (by decide +kernel)

/-- Row (2,12), `t = 96143 + 177147z`: buyer `453663813394 + 835884417024z`. -/
def route13r96143 : Chain :=
  ⟨⟨453663813394, 835884417024⟩, 19,
    [⟨⟨382778842546, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨335668249243, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r96143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453663813394 835884417024 :=
  path (face J) hinv route13r96143 (by decide +kernel)

/-- Row (2,12), `t = 96148 + 177147z`: buyer `453687406354 + 835884417024z`. -/
def route13r96148 : Chain :=
  ⟨⟨453687406354, 835884417024⟩, 19,
    [⟨⟨335685705787, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1400269771, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨424852221403, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r96148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453687406354 835884417024 :=
  path (face J) hinv route13r96148 (by decide +kernel)

/-- Row (2,12), `t = 96326 + 177147z`: buyer `454527315730 + 835884417024z`. -/
def route13r96326 : Chain :=
  ⟨⟨454527315730, 835884417024⟩, 19,
    [⟨⟨383507422642, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨239421795931, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨84076789780, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨126115184692, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r96326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454527315730 835884417024 :=
  path (face J) hinv route13r96326 (by decide +kernel)

/-- Row (2,12), `t = 96331 + 177147z`: buyer `454550908690 + 835884417024z`. -/
def route13r96331 : Chain :=
  ⟨⟨454550908690, 835884417024⟩, 19,
    [⟨⟨168162307867, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r96331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454550908690 835884417024 :=
  path (face J) hinv route13r96331 (by decide +kernel)

/-- Row (2,12), `t = 96398 + 177147z`: buyer `454867054354 + 835884417024z`. -/
def route13r96398 : Chain :=
  ⟨⟨454867054354, 835884417024⟩, 19,
    [⟨⟨336558533563, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨84139633396, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨283971262708, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r96398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 454867054354 835884417024 :=
  path (face J) hinv route13r96398 (by decide +kernel)

/-- Row (2,12), `t = 96536 + 177147z`: buyer `455518220050 + 835884417024z`. -/
def route13r96536 : Chain :=
  ⟨⟨455518220050, 835884417024⟩, 19,
    [⟨⟨84260083627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨53320834171, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r96536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 455518220050 835884417024 :=
  path (face J) hinv route13r96536 (by decide +kernel)

/-- Row (2,12), `t = 96578 + 177147z`: buyer `455716400914 + 835884417024z`. -/
def route13r96578 : Chain :=
  ⟨⟨455716400914, 835884417024⟩, 19,
    [⟨⟨120024072667, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨337186969579, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r96578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 455716400914 835884417024 :=
  path (face J) hinv route13r96578 (by decide +kernel)

/-- Row (2,12), `t = 96814 + 177147z`: buyer `456829988626 + 835884417024z`. -/
def route13r96814 : Chain :=
  ⟨⟨456829988626, 835884417024⟩, 19,
    [⟨⟨90238022443, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨320846302027, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨338010919003, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r96814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 456829988626 835884417024 :=
  path (face J) hinv route13r96814 (by decide +kernel)

/-- Row (2,12), `t = 96851 + 177147z`: buyer `457004576530 + 835884417024z`. -/
def route13r96851 : Chain :=
  ⟨⟨457004576530, 835884417024⟩, 19,
    [⟨⟨240726690514, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨2971934443, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨338140097515, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r96851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457004576530 835884417024 :=
  path (face J) hinv route13r96851 (by decide +kernel)

/-- Row (2,12), `t = 96934 + 177147z`: buyer `457396219666 + 835884417024z`. -/
def route13r96934 : Chain :=
  ⟨⟨457396219666, 835884417024⟩, 19,
    [⟨⟨160621992082, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨20077749010, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨338429876338, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r96934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457396219666 835884417024 :=
  path (face J) hinv route13r96934 (by decide +kernel)

/-- Row (2,12), `t = 96969 + 177147z`: buyer `457561370386 + 835884417024z`. -/
def route13r96969 : Chain :=
  ⟨⟨457561370386, 835884417024⟩, 19,
    [⟨⟨406721218123, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨20084998420, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨169276036114, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r96969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457561370386 835884417024 :=
  path (face J) hinv route13r96969 (by decide +kernel)

/-- Row (2,12), `t = 96976 + 177147z`: buyer `457594400530 + 835884417024z`. -/
def route13r96976 : Chain :=
  ⟨⟨457594400530, 835884417024⟩, 19,
    [⟨⟨90389017387, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨338576511403, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r96976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 457594400530 835884417024 :=
  path (face J) hinv route13r96976 (by decide +kernel)

/-- Row (2,12), `t = 97109 + 177147z`: buyer `458221973266 + 835884417024z`. -/
def route13r97109 : Chain :=
  ⟨⟨458221973266, 835884417024⟩, 19,
    [⟨⟨71516430514, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨169520427892, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r97109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 458221973266 835884417024 :=
  path (face J) hinv route13r97109 (by decide +kernel)

/-- Row (2,12), `t = 97360 + 177147z`: buyer `459406339858 + 835884417024z`. -/
def route13r97360 : Chain :=
  ⟨⟨459406339858, 835884417024⟩, 19,
    [⟨⟨339917174875, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r97360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 459406339858 835884417024 :=
  path (face J) hinv route13r97360 (by decide +kernel)

/-- Row (2,12), `t = 97382 + 177147z`: buyer `459510148882 + 835884417024z`. -/
def route13r97382 : Chain :=
  ⟨⟨459510148882, 835884417024⟩, 19,
    [⟨⟨169996991851, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨22691859211, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨382493231794, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨193855844116, 352638738432⟩, true, 13, 13⟩,
     ⟨⟨169996991860, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r97382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 459510148882 835884417024 :=
  path (face J) hinv route13r97382 (by decide +kernel)

/-- Row (2,12), `t = 97510 + 177147z`: buyer `460114128658 + 835884417024z`. -/
def route13r97510 : Chain :=
  ⟨⟨460114128658, 835884417024⟩, 19,
    [⟨⟨161576429266, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨13464702388, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨70128658, 127401984⟩, true, 19, 19⟩,
     ⟨⟨170220435796, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨287246985364, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r97510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 460114128658 835884417024 :=
  path (face J) hinv route13r97510 (by decide +kernel)

/-- Row (2,12), `t = 97571 + 177147z`: buyer `460401962770 + 835884417024z`. -/
def route13r97571 : Chain :=
  ⟨⟨460401962770, 835884417024⟩, 19,
    [⟨⟨170326920754, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r97571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 460401962770 835884417024 :=
  path (face J) hinv route13r97571 (by decide +kernel)

/-- Row (2,12), `t = 97717 + 177147z`: buyer `461090877202 + 835884417024z`. -/
def route13r97717 : Chain :=
  ⟨⟨461090877202, 835884417024⟩, 19,
    [⟨⟨389045427634, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨47976127444, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨80959715092, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨85290893236, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r97717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 461090877202 835884417024 :=
  path (face J) hinv route13r97717 (by decide +kernel)

/-- Row (2,12), `t = 97780 + 177147z`: buyer `461388148498 + 835884417024z`. -/
def route13r97780 : Chain :=
  ⟨⟨461388148498, 835884417024⟩, 19,
    [⟨⟨243035732539, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨20252977723, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨170691762772, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r97780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 461388148498 835884417024 :=
  path (face J) hinv route13r97780 (by decide +kernel)

/-- Row (2,12), `t = 97841 + 177147z`: buyer `461675982610 + 835884417024z`. -/
def route13r97841 : Chain :=
  ⟨⟨461675982610, 835884417024⟩, 19,
    [⟨⟨192148028731, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨24018503572, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨42699561940, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r97841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 461675982610 835884417024 :=
  path (face J) hinv route13r97841 (by decide +kernel)

/-- Row (2,12), `t = 97878 + 177147z`: buyer `461850570514 + 835884417024z`. -/
def route13r97878 : Chain :=
  ⟨⟨461850570514, 835884417024⟩, 19,
    [⟨⟨410533840459, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨256294255051, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨216248278132, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨341725674034, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r97878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 461850570514 835884417024 :=
  path (face J) hinv route13r97878 (by decide +kernel)

/-- Row (2,12), `t = 97948 + 177147z`: buyer `462180871954 + 835884417024z`. -/
def route13r97948 : Chain :=
  ⟨⟨462180871954, 835884417024⟩, 19,
    [⟨⟨20287774900, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨341970065812, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r97948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462180871954 835884417024 :=
  path (face J) hinv route13r97948 (by decide +kernel)

/-- Row (2,12), `t = 98114 + 177147z`: buyer `462964158226 + 835884417024z`. -/
def route13r98114 : Chain :=
  ⟨⟨462964158226, 835884417024⟩, 19,
    [⟨⟨137174565394, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨48171040795, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨162577262683, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨171274811698, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨85637405908, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨42818702932, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r98114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462964158226 835884417024 :=
  path (face J) hinv route13r98114 (by decide +kernel)

/-- Row (2,12), `t = 98155 + 177147z`: buyer `463157620498 + 835884417024z`. -/
def route13r98155 : Chain :=
  ⟨⟨463157620498, 835884417024⟩, 19,
    [⟨⟨171346383604, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨13553766667, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨385529363092, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨257019575410, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r98155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463157620498 835884417024 :=
  path (face J) hinv route13r98155 (by decide +kernel)

/-- Row (2,12), `t = 98156 + 177147z`: buyer `463162339090 + 835884417024z`. -/
def route13r98156 : Chain :=
  ⟨⟨463162339090, 835884417024⟩, 19,
    [⟨⟨385533290836, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨342696258523, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r98156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463162339090 835884417024 :=
  path (face J) hinv route13r98156 (by decide +kernel)

/-- Row (2,12), `t = 98276 + 177147z`: buyer `463728570130 + 835884417024z`. -/
def route13r98276 : Chain :=
  ⟨⟨463728570130, 835884417024⟩, 19,
    [⟨⟨325691396299, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨21444700978, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1431261019, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨85778803963, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r98276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463728570130 835884417024 :=
  path (face J) hinv route13r98276 (by decide +kernel)

/-- Row (2,12), `t = 98311 + 177147z`: buyer `463893720850 + 835884417024z`. -/
def route13r98311 : Chain :=
  ⟨⟨463893720850, 835884417024⟩, 19,
    [⟨⟨91633327570, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨412349974066, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨103087493515, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨144803283058, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨171618705874, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r98311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463893720850 835884417024 :=
  path (face J) hinv route13r98311 (by decide +kernel)

/-- Row (2,12), `t = 98326 + 177147z`: buyer `463964499730 + 835884417024z`. -/
def route13r98326 : Chain :=
  ⟨⟨463964499730, 835884417024⟩, 19,
    [⟨⟨171644890708, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8045854228, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨122196411451, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r98326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 463964499730 835884417024 :=
  path (face J) hinv route13r98326 (by decide +kernel)

/-- Row (2,12), `t = 98494 + 177147z`: buyer `464757223186 + 835884417024z`. -/
def route13r98494 : Chain :=
  ⟨⟨464757223186, 835884417024⟩, 19,
    [⟨⟨81603463051, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨128953620658, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨343876321684, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r98494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 464757223186 835884417024 :=
  path (face J) hinv route13r98494 (by decide +kernel)

/-- Row (2,12), `t = 98543 + 177147z`: buyer `464988434194 + 835884417024z`. -/
def route13r98543 : Chain :=
  ⟨⟨464988434194, 835884417024⟩, 19,
    [⟨⟨387053320411, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨86011848820, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨172023697963, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r98543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 464988434194 835884417024 :=
  path (face J) hinv route13r98543 (by decide +kernel)

/-- Row (2,12), `t = 98724 + 177147z`: buyer `465842499346 + 835884417024z`. -/
def route13r98724 : Chain :=
  ⟨⟨465842499346, 835884417024⟩, 19,
    [⟨⟨414082221643, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨64627373044, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨172339661620, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r98724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 465842499346 835884417024 :=
  path (face J) hinv route13r98724 (by decide +kernel)

/-- Row (2,12), `t = 98936 + 177147z`: buyer `466842840850 + 835884417024z`. -/
def route13r98936 : Chain :=
  ⟨⟨466842840850, 835884417024⟩, 19,
    [⟨⟨172709740594, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8095769074, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨291447687259, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r98936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 466842840850 835884417024 :=
  path (face J) hinv route13r98936 (by decide +kernel)

/-- Row (2,12), `t = 99091 + 177147z`: buyer `467574222610 + 835884417024z`. -/
def route13r99091 : Chain :=
  ⟨⟨467574222610, 835884417024⟩, 19,
    [⟨⟨394515750322, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨184720680532, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨48650714155, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨194602856788, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨345960634420, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 467574222610 835884417024 :=
  path (face J) hinv route13r99091 (by decide +kernel)

/-- Row (2,12), `t = 99364 + 177147z`: buyer `468862398226 + 835884417024z`. -/
def route13r99364 : Chain :=
  ⟨⟨468862398226, 835884417024⟩, 19,
    [⟨⟨73177121746, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨123486392980, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨346913762356, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 468862398226 835884417024 :=
  path (face J) hinv route13r99364 (by decide +kernel)

/-- Row (2,12), `t = 99373 + 177147z`: buyer `468904865554 + 835884417024z`. -/
def route13r99373 : Chain :=
  ⟨⟨468904865554, 835884417024⟩, 19,
    [⟨⟨346945184155, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 468904865554 835884417024 :=
  path (face J) hinv route13r99373 (by decide +kernel)

/-- Row (2,12), `t = 99380 + 177147z`: buyer `468937895698 + 835884417024z`. -/
def route13r99380 : Chain :=
  ⟨⟨468937895698, 835884417024⟩, 19,
    [⟨⟨82337518036, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨21685601458, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨173484811666, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r99380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 468937895698 835884417024 :=
  path (face J) hinv route13r99380 (by decide +kernel)

/-- Row (2,12), `t = 99419 + 177147z`: buyer `469121920786 + 835884417024z`. -/
def route13r99419 : Chain :=
  ⟨⟨469121920786, 835884417024⟩, 19,
    [⟨⟨92666058427, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨195247003762, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨347105784466, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 469121920786 835884417024 :=
  path (face J) hinv route13r99419 (by decide +kernel)

/-- Row (2,12), `t = 99493 + 177147z`: buyer `469471096594 + 835884417024z`. -/
def route13r99493 : Chain :=
  ⟨⟨469471096594, 835884417024⟩, 19,
    [⟨⟨86841035371, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73272123595, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨82431139060, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨195392329588, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r99493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 469471096594 835884417024 :=
  path (face J) hinv route13r99493 (by decide +kernel)

/-- Row (2,12), `t = 99653 + 177147z`: buyer `470226071314 + 835884417024z`. -/
def route13r99653 : Chain :=
  ⟨⟨470226071314, 835884417024⟩, 19,
    [⟨⟨65235515860, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨13760616628, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨173961375634, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r99653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470226071314 835884417024 :=
  path (face J) hinv route13r99653 (by decide +kernel)

/-- Row (2,12), `t = 99692 + 177147z`: buyer `470410096402 + 835884417024z`. -/
def route13r99692 : Chain :=
  ⟨⟨470410096402, 835884417024⟩, 19,
    [⟨⟨396908518834, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨130522092148, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨348058912402, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470410096402 835884417024 :=
  path (face J) hinv route13r99692 (by decide +kernel)

/-- Row (2,12), `t = 99722 + 177147z`: buyer `470551654162 + 835884417024z`. -/
def route13r99722 : Chain :=
  ⟨⟨470551654162, 835884417024⟩, 19,
    [⟨⟨247862599723, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨261122738068, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨21760228171, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨348163651828, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨195842054098, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r99722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470551654162 835884417024 :=
  path (face J) hinv route13r99722 (by decide +kernel)

/-- Row (2,12), `t = 99734 + 177147z`: buyer `470608277266 + 835884417024z`. -/
def route13r99734 : Chain :=
  ⟨⟨470608277266, 835884417024⟩, 19,
    [⟨⟨293798430676, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨348205547467, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r99734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470608277266 835884417024 :=
  path (face J) hinv route13r99734 (by decide +kernel)

/-- Row (2,12), `t = 99809 + 177147z`: buyer `470962171666 + 835884417024z`. -/
def route13r99809 : Chain :=
  ⟨⟨470962171666, 835884417024⟩, 19,
    [⟨⟨397374332338, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨87116848948, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2041801147, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨130675273426, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r99809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470962171666 835884417024 :=
  path (face J) hinv route13r99809 (by decide +kernel)

/-- Row (2,12), `t = 99811 + 177147z`: buyer `470971608850 + 835884417024z`. -/
def route13r99811 : Chain :=
  ⟨⟨470971608850, 835884417024⟩, 19,
    [⟨⟨93031428907, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨36753157099, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨174237189211, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r99811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 470971608850 835884417024 :=
  path (face J) hinv route13r99811 (by decide +kernel)

/-- Row (2,12), `t = 99870 + 177147z`: buyer `471250005778 + 835884417024z`. -/
def route13r99870 : Chain :=
  ⟨⟨471250005778, 835884417024⟩, 19,
    [⟨⟨392265411499, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨13090277908, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨196132705300, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨174340182898, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨392265411508, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r99870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 471250005778 835884417024 :=
  path (face J) hinv route13r99870 (by decide +kernel)

/-- Row (2,12), `t = 99947 + 177147z`: buyer `471613337362 + 835884417024z`. -/
def route13r99947 : Chain :=
  ⟨⟨471613337362, 835884417024⟩, 19,
    [⟨⟨348949196731, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨294425884747, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r99947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 471613337362 835884417024 :=
  path (face J) hinv route13r99947 (by decide +kernel)

/-- Row (2,12), `t = 100066 + 177147z`: buyer `472174849810 + 835884417024z`. -/
def route13r100066 : Chain :=
  ⟨⟨472174849810, 835884417024⟩, 19,
    [⟨⟨31089702043, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨104927744395, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨196517622772, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨147388217140, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨174682331380, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r100066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 472174849810 835884417024 :=
  path (face J) hinv route13r100066 (by decide +kernel)

/-- Row (2,12), `t = 100324 + 177147z`: buyer `473392246546 + 835884417024z`. -/
def route13r100324 : Chain :=
  ⟨⟨473392246546, 835884417024⟩, 19,
    [⟨⟨43783177627, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨221652336754, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨175132710514, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r100324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 473392246546 835884417024 :=
  path (face J) hinv route13r100324 (by decide +kernel)

/-- Row (2,12), `t = 100442 + 177147z`: buyer `473949040402 + 835884417024z`. -/
def route13r100442 : Chain :=
  ⟨⟨473949040402, 835884417024⟩, 19,
    [⟨⟨350677395739, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r100442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 473949040402 835884417024 :=
  path (face J) hinv route13r100442 (by decide +kernel)

/-- Row (2,12), `t = 100460 + 177147z`: buyer `474033975058 + 835884417024z`. -/
def route13r100460 : Chain :=
  ⟨⟨474033975058, 835884417024⟩, 19,
    [⟨⟨41616151444, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨263055179476, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨87685059835, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r100460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 474033975058 835884417024 :=
  path (face J) hinv route13r100460 (by decide +kernel)

/-- Row (2,12), `t = 100516 + 177147z`: buyer `474298216210 + 835884417024z`. -/
def route13r100516 : Chain :=
  ⟨⟨474298216210, 835884417024⟩, 19,
    [⟨⟨400189119922, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨100047279979, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨350935752754, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨350935752763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r100516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 474298216210 835884417024 :=
  path (face J) hinv route13r100516 (by decide +kernel)

/-- Row (2,12), `t = 100880 + 177147z`: buyer `476015783698 + 835884417024z`. -/
def route13r100880 : Chain :=
  ⟨⟨476015783698, 835884417024⟩, 19,
    [⟨⟨176103295003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9286697179, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨167160549556, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r100880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 476015783698 835884417024 :=
  path (face J) hinv route13r100880 (by decide +kernel)

/-- Row (2,12), `t = 100988 + 177147z`: buyer `476525391634 + 835884417024z`. -/
def route13r100988 : Chain :=
  ⟨⟨476525391634, 835884417024⟩, 19,
    [⟨⟨352583651611, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r100988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 476525391634 835884417024 :=
  path (face J) hinv route13r100988 (by decide +kernel)

/-- Row (2,12), `t = 101112 + 177147z`: buyer `477110497042 + 835884417024z`. -/
def route13r101112 : Chain :=
  ⟨⟨477110497042, 835884417024⟩, 19,
    [⟨⟨176508287092, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨176508286804, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨335089951282, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r101112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477110497042 835884417024 :=
  path (face J) hinv route13r101112 (by decide +kernel)

/-- Row (2,12), `t = 101344 + 177147z`: buyer `478205210386 + 835884417024z`. -/
def route13r101344 : Chain :=
  ⟨⟨478205210386, 835884417024⟩, 19,
    [⟨⟨199027439083, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1382134987, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨583088203, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨44228319796, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r101344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 478205210386 835884417024 :=
  path (face J) hinv route13r101344 (by decide +kernel)

/-- Row (2,12), `t = 101543 + 177147z`: buyer `479144210194 + 835884417024z`. -/
def route13r101543 : Chain :=
  ⟨⟨479144210194, 835884417024⟩, 19,
    [⟨⟨141968654866, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨299127371563, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨132945498514, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨177260664340, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨448691057371, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r101543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 479144210194 835884417024 :=
  path (face J) hinv route13r101543 (by decide +kernel)

/-- Row (2,12), `t = 101576 + 177147z`: buyer `479299923730 + 835884417024z`. -/
def route13r101576 : Chain :=
  ⟨⟨479299923730, 835884417024⟩, 19,
    [⟨⟨398966110363, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨2337692050, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨354636542548, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r101576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 479299923730 835884417024 :=
  path (face J) hinv route13r101576 (by decide +kernel)

/-- Row (2,12), `t = 101681 + 177147z`: buyer `479795375890 + 835884417024z`. -/
def route13r101681 : Chain :=
  ⟨⟨479795375890, 835884417024⟩, 19,
    [⟨⟨177501565099, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨28081302292, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨177501565108, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r101681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 479795375890 835884417024 :=
  path (face J) hinv route13r101681 (by decide +kernel)

/-- Row (2,12), `t = 101756 + 177147z`: buyer `480149270290 + 835884417024z`. -/
def route13r101756 : Chain :=
  ⟨⟨480149270290, 835884417024⟩, 19,
    [⟨⟨405125946802, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨88816244635, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨56204029810, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨299754825652, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r101756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480149270290 835884417024 :=
  path (face J) hinv route13r101756 (by decide +kernel)

/-- Row (2,12), `t = 101798 + 177147z`: buyer `480347451154 + 835884417024z`. -/
def route13r101798 : Chain :=
  ⟨⟨480347451154, 835884417024⟩, 19,
    [⟨⟨44426451700, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨355411613620, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r101798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480347451154 835884417024 :=
  path (face J) hinv route13r101798 (by decide +kernel)

/-- Row (2,12), `t = 101821 + 177147z`: buyer `480455978770 + 835884417024z`. -/
def route13r101821 : Chain :=
  ⟨⟨480455978770, 835884417024⟩, 19,
    [⟨⟨47452442347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨189809769394, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨355491913771, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r101821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480455978770 835884417024 :=
  path (face J) hinv route13r101821 (by decide +kernel)

/-- Row (2,12), `t = 101849 + 177147z`: buyer `480588099346 + 835884417024z`. -/
def route13r101849 : Chain :=
  ⟨⟨480588099346, 835884417024⟩, 19,
    [⟨⟨405496208818, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨355589670475, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨355589670484, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r101849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480588099346 835884417024 :=
  path (face J) hinv route13r101849 (by decide +kernel)

/-- Row (2,12), `t = 102079 + 177147z`: buyer `481673375506 + 835884417024z`. -/
def route13r102079 : Chain :=
  ⟨⟨481673375506, 835884417024⟩, 19,
    [⟨⟨12529429876, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨178196336020, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r102079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 481673375506 835884417024 :=
  path (face J) hinv route13r102079 (by decide +kernel)

/-- Row (2,12), `t = 102610 + 177147z`: buyer `484178947858 + 835884417024z`. -/
def route13r102610 : Chain :=
  ⟨⟨484178947858, 835884417024⟩, 19,
    [⟨⟨127520381323, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨179123279122, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r102610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484178947858 835884417024 :=
  path (face J) hinv route13r102610 (by decide +kernel)

/-- Row (2,12), `t = 102620 + 177147z`: buyer `484226133778 + 835884417024z`. -/
def route13r102620 : Chain :=
  ⟨⟨484226133778, 835884417024⟩, 19,
    [⟨⟨179140735675, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r102620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484226133778 835884417024 :=
  path (face J) hinv route13r102620 (by decide +kernel)

/-- Row (2,12), `t = 102649 + 177147z`: buyer `484362972946 + 835884417024z`. -/
def route13r102649 : Chain :=
  ⟨⟨484362972946, 835884417024⟩, 19,
    [⟨⟨340183596907, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨1574924059, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨358382719378, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r102649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484362972946 835884417024 :=
  path (face J) hinv route13r102649 (by decide +kernel)

/-- Row (2,12), `t = 102700 + 177147z`: buyer `484603621138 + 835884417024z`. -/
def route13r102700 : Chain :=
  ⟨⟨484603621138, 835884417024⟩, 19,
    [⟨⟨358560776242, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨107689693618, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨5982760747, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨127632229435, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r102700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484603621138 835884417024 :=
  path (face J) hinv route13r102700 (by decide +kernel)

/-- Row (2,12), `t = 102713 + 177147z`: buyer `484664962834 + 835884417024z`. -/
def route13r102713 : Chain :=
  ⟨⟨484664962834, 835884417024⟩, 19,
    [⟨⟨100857983419, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨89651540818, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨85098923515, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r102713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484664962834 835884417024 :=
  path (face J) hinv route13r102713 (by decide +kernel)

/-- Row (2,12), `t = 102848 + 177147z`: buyer `485301972754 + 835884417024z`. -/
def route13r102848 : Chain :=
  ⟨⟨485301972754, 835884417024⟩, 19,
    [⟨⟨191724236146, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨89769372571, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨359077490290, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r102848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485301972754 835884417024 :=
  path (face J) hinv route13r102848 (by decide +kernel)

/-- Row (2,12), `t = 102893 + 177147z`: buyer `485514309394 + 835884417024z`. -/
def route13r102893 : Chain :=
  ⟨⟨485514309394, 835884417024⟩, 19,
    [⟨⟨409652698546, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨227328144859, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨9472006036, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨67356487243, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨179617299643, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r102893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485514309394 835884417024 :=
  path (face J) hinv route13r102893 (by decide +kernel)

/-- Row (2,12), `t = 102916 + 177147z`: buyer `485622837010 + 835884417024z`. -/
def route13r102916 : Chain :=
  ⟨⟨485622837010, 835884417024⟩, 19,
    [⟨⟨179657449723, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r102916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485622837010 835884417024 :=
  path (face J) hinv route13r102916 (by decide +kernel)

/-- Row (2,12), `t = 102964 + 177147z`: buyer `485849329426 + 835884417024z`. -/
def route13r102964 : Chain :=
  ⟨⟨485849329426, 835884417024⟩, 19,
    [⟨⟨227485008379, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨359482482379, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r102964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485849329426 835884417024 :=
  path (face J) hinv route13r102964 (by decide +kernel)

/-- Row (2,12), `t = 102992 + 177147z`: buyer `485981450002 + 835884417024z`. -/
def route13r102992 : Chain :=
  ⟨⟨485981450002, 835884417024⟩, 19,
    [⟨⟨63997557202, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨71997251860, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨359580239092, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r102992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 485981450002 835884417024 :=
  path (face J) hinv route13r102992 (by decide +kernel)

/-- Row (2,12), `t = 103001 + 177147z`: buyer `486023917330 + 835884417024z`. -/
def route13r103001 : Chain :=
  ⟨⟨486023917330, 835884417024⟩, 19,
    [⟨⟨227566754155, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨89902914994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨113783377195, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨50570389810, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨359611660891, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r103001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 486023917330 835884417024 :=
  path (face J) hinv route13r103001 (by decide +kernel)

/-- Row (2,12), `t = 103121 + 177147z`: buyer `486590148370 + 835884417024z`. -/
def route13r103121 : Chain :=
  ⟨⟨486590148370, 835884417024⟩, 19,
    [⟨⟨303775834123, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨360030618226, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r103121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 486590148370 835884417024 :=
  path (face J) hinv route13r103121 (by decide +kernel)

/-- Row (2,12), `t = 103186 + 177147z`: buyer `486896856850 + 835884417024z`. -/
def route13r103186 : Chain :=
  ⟨⟨486896856850, 835884417024⟩, 19,
    [⟨⟨360257553460, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨140884507, 241864704⟩, false, 12, 12⟩,
     ⟨⟨128236209211, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r103186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 486896856850 835884417024 :=
  path (face J) hinv route13r103186 (by decide +kernel)

/-- Row (2,12), `t = 103241 + 177147z`: buyer `487156379410 + 835884417024z`. -/
def route13r103241 : Chain :=
  ⟨⟨487156379410, 835884417024⟩, 19,
    [⟨⟨411038195122, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨456193994059, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨67584295243, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨360449575570, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨50688221563, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r103241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 487156379410 835884417024 :=
  path (face J) hinv route13r103241 (by decide +kernel)

/-- Row (2,12), `t = 103421 + 177147z`: buyer `488005725970 + 835884417024z`. -/
def route13r103421 : Chain :=
  ⟨⟨488005725970, 835884417024⟩, 19,
    [⟨⟨411754831282, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨128528257042, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨25388297650, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨180539005780, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r103421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 488005725970 835884417024 :=
  path (face J) hinv route13r103421 (by decide +kernel)

/-- Row (2,12), `t = 103585 + 177147z`: buyer `488779575058 + 835884417024z`. -/
def route13r103585 : Chain :=
  ⟨⟨488779575058, 835884417024⟩, 19,
    [⟨⟨412407766450, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨90412646644, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨406856909908, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r103585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 488779575058 835884417024 :=
  path (face J) hinv route13r103585 (by decide +kernel)

/-- Row (2,12), `t = 103694 + 177147z`: buyer `489293901586 + 835884417024z`. -/
def route13r103694 : Chain :=
  ⟨⟨489293901586, 835884417024⟩, 19,
    [⟨⟨289951941682, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨50910628852, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨101821260052, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨181015569748, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r103694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 489293901586 835884417024 :=
  path (face J) hinv route13r103694 (by decide +kernel)

/-- Row (2,12), `t = 103709 + 177147z`: buyer `489364680466 + 835884417024z`. -/
def route13r103709 : Chain :=
  ⟨⟨489364680466, 835884417024⟩, 19,
    [⟨⟨412901449138, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨203671973899, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨28641371284, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨362083509163, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r103709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 489364680466 835884417024 :=
  path (face J) hinv route13r103709 (by decide +kernel)

/-- Row (2,12), `t = 103921 + 177147z`: buyer `490365021970 + 835884417024z`. -/
def route13r103921 : Chain :=
  ⟨⟨490365021970, 835884417024⟩, 19,
    [⟨⟨181411833547, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨459198703666, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨114799675915, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨38266558642, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨204088312756, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r103921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 490365021970 835884417024 :=
  path (face J) hinv route13r103921 (by decide +kernel)

/-- Row (2,12), `t = 104158 + 177147z`: buyer `491483328274 + 835884417024z`. -/
def route13r104158 : Chain :=
  ⟨⟨491483328274, 835884417024⟩, 19,
    [⟨⟨363651107851, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨28765370836, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨129444168763, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r104158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 491483328274 835884417024 :=
  path (face J) hinv route13r104158 (by decide +kernel)

/-- Row (2,12), `t = 104171 + 177147z`: buyer `491544669970 + 835884417024z`. -/
def route13r104171 : Chain :=
  ⟨⟨491544669970, 835884417024⟩, 19,
    [⟨⟨414740815282, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨181848247444, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨363696494356, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨136386185419, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨86306883067, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r104171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 491544669970 835884417024 :=
  path (face J) hinv route13r104171 (by decide +kernel)

/-- Row (2,12), `t = 104258 + 177147z`: buyer `491955187474 + 835884417024z`. -/
def route13r104258 : Chain :=
  ⟨⟨491955187474, 835884417024⟩, 19,
    [⟨⟨233486544052, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨345515851828, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨45500029867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨182000119483, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r104258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 491955187474 835884417024 :=
  path (face J) hinv route13r104258 (by decide +kernel)

/-- Row (2,12), `t = 104351 + 177147z`: buyer `492394016530 + 835884417024z`. -/
def route13r104351 : Chain :=
  ⟨⟨492394016530, 835884417024⟩, 19,
    [⟨⟨91081232722, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r104351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 492394016530 835884417024 :=
  path (face J) hinv route13r104351 (by decide +kernel)

/-- Row (2,12), `t = 104582 + 177147z`: buyer `493484011282 + 835884417024z`. -/
def route13r104582 : Chain :=
  ⟨⟨493484011282, 835884417024⟩, 19,
    [⟨⟨259942195243, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨273848566996, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨205386426091, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨182565711883, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r104582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 493484011282 835884417024 :=
  path (face J) hinv route13r104582 (by decide +kernel)

/-- Row (2,12), `t = 104638 + 177147z`: buyer `493748252434 + 835884417024z`. -/
def route13r104638 : Chain :=
  ⟨⟨493748252434, 835884417024⟩, 19,
    [⟨⟨182663468587, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨365326937227, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨6421762612, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨182663468596, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r104638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 493748252434 835884417024 :=
  path (face J) hinv route13r104638 (by decide +kernel)

/-- Row (2,12), `t = 104861 + 177147z`: buyer `494800498450 + 835884417024z`. -/
def route13r104861 : Chain :=
  ⟨⟨494800498450, 835884417024⟩, 19,
    [⟨⟨91526374891, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r104861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 494800498450 835884417024 :=
  path (face J) hinv route13r104861 (by decide +kernel)

/-- Row (2,12), `t = 105014 + 177147z`: buyer `495522443026 + 835884417024z`. -/
def route13r105014 : Chain :=
  ⟨⟨495522443026, 835884417024⟩, 19,
    [⟨⟨418097061298, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨366639670162, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨366639670171, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 495522443026 835884417024 :=
  path (face J) hinv route13r105014 (by decide +kernel)

/-- Row (2,12), `t = 105278 + 177147z`: buyer `496768151314 + 835884417024z`. -/
def route13r105278 : Chain :=
  ⟨⟨496768151314, 835884417024⟩, 19,
    [⟨⟨196254084466, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨11486293003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨367561376308, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 496768151314 835884417024 :=
  path (face J) hinv route13r105278 (by decide +kernel)

/-- Row (2,12), `t = 105287 + 177147z`: buyer `496810618642 + 835884417024z`. -/
def route13r105287 : Chain :=
  ⟨⟨496810618642, 835884417024⟩, 19,
    [⟨⟨367592798107, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 496810618642 835884417024 :=
  path (face J) hinv route13r105287 (by decide +kernel)

/-- Row (2,12), `t = 105347 + 177147z`: buyer `497093734162 + 835884417024z`. -/
def route13r105347 : Chain :=
  ⟨⟨497093734162, 835884417024⟩, 19,
    [⟨⟨45975284596, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨413777561716, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨206888780683, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r105347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 497093734162 835884417024 :=
  path (face J) hinv route13r105347 (by decide +kernel)

/-- Row (2,12), `t = 105551 + 177147z`: buyer `498056326930 + 835884417024z`. -/
def route13r105551 : Chain :=
  ⟨⟨498056326930, 835884417024⟩, 19,
    [⟨⟨155467056475, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨207289408276, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨368514504244, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498056326930 835884417024 :=
  path (face J) hinv route13r105551 (by decide +kernel)

/-- Row (2,12), `t = 105574 + 177147z`: buyer `498164854546 + 835884417024z`. -/
def route13r105574 : Chain :=
  ⟨⟨498164854546, 835884417024⟩, 19,
    [⟨⟨207334577458, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨58312849906, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨58312849915, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨368594804395, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r105574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498164854546 835884417024 :=
  path (face J) hinv route13r105574 (by decide +kernel)

/-- Row (2,12), `t = 105697 + 177147z`: buyer `498745241362 + 835884417024z`. -/
def route13r105697 : Chain :=
  ⟨⟨498745241362, 835884417024⟩, 19,
    [⟨⟨262713542770, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨144312859, 241864704⟩, true, 12, 12⟩,
     ⟨⟨184512117835, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨207576132562, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r105697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 498745241362 835884417024 :=
  path (face J) hinv route13r105697 (by decide +kernel)

/-- Row (2,12), `t = 105805 + 177147z`: buyer `499254849298 + 835884417024z`. -/
def route13r105805 : Chain :=
  ⟨⟨499254849298, 835884417024⟩, 19,
    [⟨⟨98618241835, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨92350324315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨369401297266, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499254849298 835884417024 :=
  path (face J) hinv route13r105805 (by decide +kernel)

/-- Row (2,12), `t = 105958 + 177147z`: buyer `499976793874 + 835884417024z`. -/
def route13r105958 : Chain :=
  ⟨⟨499976793874, 835884417024⟩, 19,
    [⟨⟨395043392692, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨43893710299, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨369935467867, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r105958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499976793874 835884417024 :=
  path (face J) hinv route13r105958 (by decide +kernel)

/-- Row (2,12), `t = 106157 + 177147z`: buyer `500915793682 + 835884417024z`. -/
def route13r106157 : Chain :=
  ⟨⟨500915793682, 835884417024⟩, 19,
    [⟨⟨422647700914, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨370630238770, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨92657559691, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨370630238779, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r106157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 500915793682 835884417024 :=
  path (face J) hinv route13r106157 (by decide +kernel)

/-- Row (2,12), `t = 106202 + 177147z`: buyer `501128130322 + 835884417024z`. -/
def route13r106202 : Chain :=
  ⟨⟨501128130322, 835884417024⟩, 19,
    [⟨⟨185393673883, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨104283941554, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨26070985387, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨104283941563, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r106202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501128130322 835884417024 :=
  path (face J) hinv route13r106202 (by decide +kernel)

/-- Row (2,12), `t = 106215 + 177147z`: buyer `501189472018 + 835884417024z`. -/
def route13r106215 : Chain :=
  ⟨⟨501189472018, 835884417024⟩, 19,
    [⟨⟨46354091851, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69531137236, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨46354091698, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨352001385010, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r106215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501189472018 835884417024 :=
  path (face J) hinv route13r106215 (by decide +kernel)

/-- Row (2,12), `t = 106465 + 177147z`: buyer `502369120018 + 835884417024z`. -/
def route13r106465 : Chain :=
  ⟨⟨502369120018, 835884417024⟩, 19,
    [⟨⟨185852781298, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r106465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 502369120018 835884417024 :=
  path (face J) hinv route13r106465 (by decide +kernel)

/-- Row (2,12), `t = 106499 + 177147z`: buyer `502529552146 + 835884417024z`. -/
def route13r106499 : Chain :=
  ⟨⟨502529552146, 835884417024⟩, 19,
    [⟨⟨209151150283, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨78431681323, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨99265096747, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨92956066795, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r106499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 502529552146 835884417024 :=
  path (face J) hinv route13r106499 (by decide +kernel)

/-- Row (2,12), `t = 106544 + 177147z`: buyer `502741888786 + 835884417024z`. -/
def route13r106544 : Chain :=
  ⟨⟨502741888786, 835884417024⟩, 19,
    [⟨⟨424188468658, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨66204693172, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨689632219, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨185990688091, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r106544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 502741888786 835884417024 :=
  path (face J) hinv route13r106544 (by decide +kernel)

/-- Row (2,12), `t = 106620 + 177147z`: buyer `503100501778 + 835884417024z`. -/
def route13r106620 : Chain :=
  ⟨⟨503100501778, 835884417024⟩, 19,
    [⟨⟨33125958964, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨26173597195, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨69796259218, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨372246715828, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r106620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 503100501778 835884417024 :=
  path (face J) hinv route13r106620 (by decide +kernel)

/-- Row (2,12), `t = 106754 + 177147z`: buyer `503732793106 + 835884417024z`. -/
def route13r106754 : Chain :=
  ⟨⟨503732793106, 835884417024⟩, 19,
    [⟨⟨157238951419, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨372714551515, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r106754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 503732793106 835884417024 :=
  path (face J) hinv route13r106754 (by decide +kernel)

/-- Row (2,12), `t = 106944 + 177147z`: buyer `504629325586 + 835884417024z`. -/
def route13r106944 : Chain :=
  ⟨⟨504629325586, 835884417024⟩, 19,
    [⟨⟨373377900619, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5537770354, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨13126566772, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨354417304114, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r106944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504629325586 835884417024 :=
  path (face J) hinv route13r106944 (by decide +kernel)

/-- Row (2,12), `t = 106985 + 177147z`: buyer `504822787858 + 835884417024z`. -/
def route13r106985 : Chain :=
  ⟨⟨504822787858, 835884417024⟩, 19,
    [⟨⟨177276589426, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨210105587467, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨46690130548, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r106985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504822787858 835884417024 :=
  path (face J) hinv route13r106985 (by decide +kernel)

/-- Row (2,12), `t = 107439 + 177147z`: buyer `506965028626 + 835884417024z`. -/
def route13r107439 : Chain :=
  ⟨⟨506965028626, 835884417024⟩, 19,
    [⟨⟨375106099627, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨133521653620, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨421994362123, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨210997181044, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r107439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 506965028626 835884417024 :=
  path (face J) hinv route13r107439 (by decide +kernel)

/-- Row (2,12), `t = 107471 + 177147z`: buyer `507116023570 + 835884417024z`. -/
def route13r107471 : Chain :=
  ⟨⟨507116023570, 835884417024⟩, 19,
    [⟨⟨46902227698, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨59360631931, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r107471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 507116023570 835884417024 :=
  path (face J) hinv route13r107471 (by decide +kernel)

/-- Row (2,12), `t = 107558 + 177147z`: buyer `507526541074 + 835884417024z`. -/
def route13r107558 : Chain :=
  ⟨⟨507526541074, 835884417024⟩, 19,
    [⟨⟨118817370379, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨475269481675, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨187760782891, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨422461761364, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r107558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 507526541074 835884417024 :=
  path (face J) hinv route13r107558 (by decide +kernel)

/-- Row (2,12), `t = 107615 + 177147z`: buyer `507795500818 + 835884417024z`. -/
def route13r107615 : Chain :=
  ⟨⟨507795500818, 835884417024⟩, 19,
    [⟨⟨39626778907, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨93930142546, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨375720570388, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r107615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 507795500818 835884417024 :=
  path (face J) hinv route13r107615 (by decide +kernel)

/-- Row (2,12), `t = 107735 + 177147z`: buyer `508361731858 + 835884417024z`. -/
def route13r107735 : Chain :=
  ⟨⟨508361731858, 835884417024⟩, 19,
    [⟨⟨178519346164, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨376139527723, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r107735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 508361731858 835884417024 :=
  path (face J) hinv route13r107735 (by decide +kernel)

/-- Row (2,12), `t = 107971 + 177147z`: buyer `509475319570 + 835884417024z`. -/
def route13r107971 : Chain :=
  ⟨⟨509475319570, 835884417024⟩, 19,
    [⟨⟨357820800571, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨376963477147, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r107971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 509475319570 835884417024 :=
  path (face J) hinv route13r107971 (by decide +kernel)

/-- Row (2,12), `t = 107993 + 177147z`: buyer `509579128594 + 835884417024z`. -/
def route13r107993 : Chain :=
  ⟨⟨509579128594, 835884417024⟩, 19,
    [⟨⟨188520142987, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨188520142996, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r107993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 509579128594 835884417024 :=
  path (face J) hinv route13r107993 (by decide +kernel)

/-- Row (2,12), `t = 108008 + 177147z`: buyer `509649907474 + 835884417024z`. -/
def route13r108008 : Chain :=
  ⟨⟨509649907474, 835884417024⟩, 19,
    [⟨⟨178971709618, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨119314473076, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨377092655659, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r108008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 509649907474 835884417024 :=
  path (face J) hinv route13r108008 (by decide +kernel)

/-- Row (2,12), `t = 108290 + 177147z`: buyer `510980550418 + 835884417024z`. -/
def route13r108290 : Chain :=
  ⟨⟨510980550418, 835884417024⟩, 19,
    [⟨⟨431139839410, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨141778952020, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨47259650674, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r108290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 510980550418 835884417024 :=
  path (face J) hinv route13r108290 (by decide +kernel)

/-- Row (2,12), `t = 108400 + 177147z`: buyer `511499595538 + 835884417024z`. -/
def route13r108400 : Chain :=
  ⟨⟨511499595538, 835884417024⟩, 19,
    [⟨⟨94615312402, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨67357971451, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨478990019188, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨319326679243, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨425768905819, 695784701952⟩, true, 33, 33⟩], 19⟩

theorem row13r108400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 511499595538 835884417024 :=
  path (face J) hinv route13r108400 (by decide +kernel)

/-- Row (2,12), `t = 108409 + 177147z`: buyer `511542062866 + 835884417024z`. -/
def route13r108409 : Chain :=
  ⟨⟨511542062866, 835884417024⟩, 19,
    [⟨⟨212902127668, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨2368250290, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨189246335707, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r108409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 511542062866 835884417024 :=
  path (face J) hinv route13r108409 (by decide +kernel)

/-- Row (2,12), `t = 108545 + 177147z`: buyer `512183791378 + 835884417024z`. -/
def route13r108545 : Chain :=
  ⟨⟨512183791378, 835884417024⟩, 19,
    [⟨⟨94741872427, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2220512635, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨13323075787, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨89930761723, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r108545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 512183791378 835884417024 :=
  path (face J) hinv route13r108545 (by decide +kernel)

/-- Row (2,12), `t = 108605 + 177147z`: buyer `512466906898 + 835884417024z`. -/
def route13r108605 : Chain :=
  ⟨⟨512466906898, 835884417024⟩, 19,
    [⟨⟨432393952690, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨284382726292, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨379176968395, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r108605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 512466906898 835884417024 :=
  path (face J) hinv route13r108605 (by decide +kernel)

/-- Row (2,12), `t = 108679 + 177147z`: buyer `512816082706 + 835884417024z`. -/
def route13r108679 : Chain :=
  ⟨⟨512816082706, 835884417024⟩, 19,
    [⟨⟨379435325419, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r108679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 512816082706 835884417024 :=
  path (face J) hinv route13r108679 (by decide +kernel)

/-- Row (2,12), `t = 108797 + 177147z`: buyer `513372876562 + 835884417024z`. -/
def route13r108797 : Chain :=
  ⟨⟨513372876562, 835884417024⟩, 19,
    [⟨⟨304220963890, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨20031009931, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨76055240980, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨189923650066, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r108797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 513372876562 835884417024 :=
  path (face J) hinv route13r108797 (by decide +kernel)

/-- Row (2,12), `t = 108933 + 177147z`: buyer `514014605074 + 835884417024z`. -/
def route13r108933 : Chain :=
  ⟨⟨514014605074, 835884417024⟩, 19,
    [⟨⟨60168147643, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨406134997003, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨427862383282, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨95080529611, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨240672590578, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r108933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514014605074 835884417024 :=
  path (face J) hinv route13r108933 (by decide +kernel)

/-- Row (2,12), `t = 108937 + 177147z`: buyer `514033479442 + 835884417024z`. -/
def route13r108937 : Chain :=
  ⟨⟨514033479442, 835884417024⟩, 19,
    [⟨⟨120340713979, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨142626030994, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨53484761611, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨33052564, 53747712⟩, true, 13, 13⟩,
     ⟨⟨190168041844, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r108937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514033479442 835884417024 :=
  path (face J) hinv route13r108937 (by decide +kernel)

/-- Row (2,12), `t = 109058 + 177147z`: buyer `514604429074 + 835884417024z`. -/
def route13r109058 : Chain :=
  ⟨⟨514604429074, 835884417024⟩, 19,
    [⟨⟨101650257595, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨30118594843, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨95189633083, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r109058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514604429074 835884417024 :=
  path (face J) hinv route13r109058 (by decide +kernel)

/-- Row (2,12), `t = 109082 + 177147z`: buyer `514717675282 + 835884417024z`. -/
def route13r109082 : Chain :=
  ⟨⟨514717675282, 835884417024⟩, 19,
    [⟨⟨380842323787, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨190421161876, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨80333927668, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1412119819, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨120500891515, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r109082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514717675282 835884417024 :=
  path (face J) hinv route13r109082 (by decide +kernel)

/-- Row (2,12), `t = 109105 + 177147z`: buyer `514826202898 + 835884417024z`. -/
def route13r109105 : Chain :=
  ⟨⟨514826202898, 835884417024⟩, 19,
    [⟨⟨482105195947, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨11299340530, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨380922623956, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r109105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 514826202898 835884417024 :=
  path (face J) hinv route13r109105 (by decide +kernel)

/-- Row (2,12), `t = 109302 + 177147z`: buyer `515755765522 + 835884417024z`. -/
def route13r109302 : Chain :=
  ⟨⟨515755765522, 835884417024⟩, 19,
    [⟨⟨160991892667, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨190805206123, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r109302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 515755765522 835884417024 :=
  path (face J) hinv route13r109302 (by decide +kernel)

/-- Row (2,12), `t = 109308 + 177147z`: buyer `515784077074 + 835884417024z`. -/
def route13r109308 : Chain :=
  ⟨⟨515784077074, 835884417024⟩, 19,
    [⟨⟨95407840027, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r109308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 515784077074 835884417024 :=
  path (face J) hinv route13r109308 (by decide +kernel)

/-- Row (2,12), `t = 109427 + 177147z`: buyer `516345589522 + 835884417024z`. -/
def route13r109427 : Chain :=
  ⟨⟨516345589522, 835884417024⟩, 19,
    [⟨⟨90661502683, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨3777562612, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨191023413067, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r109427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516345589522 835884417024 :=
  path (face J) hinv route13r109427 (by decide +kernel)

/-- Row (2,12), `t = 109433 + 177147z`: buyer `516373901074 + 835884417024z`. -/
def route13r109433 : Chain :=
  ⟨⟨516373901074, 835884417024⟩, 19,
    [⟨⟨161184842155, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨33999927643, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨382067774002, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r109433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516373901074 835884417024 :=
  path (face J) hinv route13r109433 (by decide +kernel)

/-- Row (2,12), `t = 109483 + 177147z`: buyer `516609830674 + 835884417024z`. -/
def route13r109483 : Chain :=
  ⟨⟨516609830674, 835884417024⟩, 19,
    [⟨⟨181415797876, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨107505658027, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨191121169780, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r109483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516609830674 835884417024 :=
  path (face J) hinv route13r109483 (by decide +kernel)

/-- Row (2,12), `t = 109628 + 177147z`: buyer `517294026514 + 835884417024z`. -/
def route13r109628 : Chain :=
  ⟨⟨517294026514, 835884417024⟩, 19,
    [⟨⟨382748579659, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨181656064180, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r109628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 517294026514 835884417024 :=
  path (face J) hinv route13r109628 (by decide +kernel)

/-- Row (2,12), `t = 109858 + 177147z`: buyer `518379302674 + 835884417024z`. -/
def route13r109858 : Chain :=
  ⟨⟨518379302674, 835884417024⟩, 19,
    [⟨⟨191775790603, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨242716234996, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r109858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 518379302674 835884417024 :=
  path (face J) hinv route13r109858 (by decide +kernel)

/-- Row (2,12), `t = 109910 + 177147z`: buyer `518624669458 + 835884417024z`. -/
def route13r109910 : Chain :=
  ⟨⟨518624669458, 835884417024⟩, 19,
    [⟨⟨182123340715, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨383733129403, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r109910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 518624669458 835884417024 :=
  path (face J) hinv route13r109910 (by decide +kernel)

/-- Row (2,12), `t = 110248 + 177147z`: buyer `520219553554 + 835884417024z`. -/
def route13r110248 : Chain :=
  ⟨⟨520219553554, 835884417024⟩, 19,
    [⟨⟨365366819476, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨6766052212, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨54128417707, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨384913192564, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r110248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520219553554 835884417024 :=
  path (face J) hinv route13r110248 (by decide +kernel)

/-- Row (2,12), `t = 110264 + 177147z`: buyer `520295051026 + 835884417024z`. -/
def route13r110264 : Chain :=
  ⟨⟨520295051026, 835884417024⟩, 19,
    [⟨⟨154161496594, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨288726790132, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨108272546299, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1605848923, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨144363395188, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨192484526770, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r110264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520295051026 835884417024 :=
  path (face J) hinv route13r110264 (by decide +kernel)

/-- Row (2,12), `t = 110294 + 177147z`: buyer `520436608786 + 835884417024z`. -/
def route13r110294 : Chain :=
  ⟨⟨520436608786, 835884417024⟩, 19,
    [⟨⟨51401146546, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨385073792875, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r110294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520436608786 835884417024 :=
  path (face J) hinv route13r110294 (by decide +kernel)

/-- Row (2,12), `t = 110297 + 177147z`: buyer `520450764562 + 835884417024z`. -/
def route13r110297 : Chain :=
  ⟨⟨520450764562, 835884417024⟩, 19,
    [⟨⟨91382301595, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨192542133403, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r110297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520450764562 835884417024 :=
  path (face J) hinv route13r110297 (by decide +kernel)

/-- Row (2,12), `t = 110434 + 177147z`: buyer `521097211666 + 835884417024z`. -/
def route13r110434 : Chain :=
  ⟨⟨521097211666, 835884417024⟩, 19,
    [⟨⟨162659211922, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨385562576404, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨2412487090, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨162659211931, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r110434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 521097211666 835884417024 :=
  path (face J) hinv route13r110434 (by decide +kernel)

/-- Row (2,12), `t = 110677 + 177147z`: buyer `522243829522 + 835884417024z`. -/
def route13r110677 : Chain :=
  ⟨⟨522243829522, 835884417024⟩, 19,
    [⟨⟨440643231154, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨122262844402, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨424523764, 679477248⟩, true, 23, 23⟩,
     ⟨⟨193205482516, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r110677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 522243829522 835884417024 :=
  path (face J) hinv route13r110677 (by decide +kernel)

/-- Row (2,12), `t = 110720 + 177147z`: buyer `522446728978 + 835884417024z`. -/
def route13r110720 : Chain :=
  ⟨⟨522446728978, 835884417024⟩, 19,
    [⟨⟨440814427570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨386561091403, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨108720306964, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨386561091412, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r110720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 522446728978 835884417024 :=
  path (face J) hinv route13r110720 (by decide +kernel)

/-- Row (2,12), `t = 110729 + 177147z`: buyer `522489196306 + 835884417024z`. -/
def route13r110729 : Chain :=
  ⟨⟨522489196306, 835884417024⟩, 19,
    [⟨⟨386592513211, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r110729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 522489196306 835884417024 :=
  path (face J) hinv route13r110729 (by decide +kernel)

/-- Row (2,12), `t = 110774 + 177147z`: buyer `522701532946 + 835884417024z`. -/
def route13r110774 : Chain :=
  ⟨⟨522701532946, 835884417024⟩, 19,
    [⟨⟨193374811099, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨326319993739, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r110774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 522701532946 835884417024 :=
  path (face J) hinv route13r110774 (by decide +kernel)

/-- Row (2,12), `t = 110894 + 177147z`: buyer `523267763986 + 835884417024z`. -/
def route13r110894 : Chain :=
  ⟨⟨523267763986, 835884417024⟩, 19,
    [⟨⟨275630756338, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨193584289771, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r110894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 523267763986 835884417024 :=
  path (face J) hinv route13r110894 (by decide +kernel)

/-- Row (2,12), `t = 110923 + 177147z`: buyer `523404603154 + 835884417024z`. -/
def route13r110923 : Chain :=
  ⟨⟨523404603154, 835884417024⟩, 19,
    [⟨⟨24204364219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨91900945396, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨387269827570, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r110923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 523404603154 835884417024 :=
  path (face J) hinv route13r110923 (by decide +kernel)

/-- Row (2,12), `t = 110928 + 177147z`: buyer `523428196114 + 835884417024z`. -/
def route13r110928 : Chain :=
  ⟨⟨523428196114, 835884417024⟩, 19,
    [⟨⟨465269507659, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨387287284123, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r110928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 523428196114 835884417024 :=
  path (face J) hinv route13r110928 (by decide +kernel)

/-- Row (2,12), `t = 111044 + 177147z`: buyer `523975552786 + 835884417024z`. -/
def route13r111044 : Chain :=
  ⟨⟨523975552786, 835884417024⟩, 19,
    [⟨⟨92001194452, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨72692301844, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨122668259275, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨387692276212, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r111044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 523975552786 835884417024 :=
  path (face J) hinv route13r111044 (by decide +kernel)

/-- Row (2,12), `t = 111167 + 177147z`: buyer `524555939602 + 835884417024z`. -/
def route13r111167 : Chain :=
  ⟨⟨524555939602, 835884417024⟩, 19,
    [⟨⟨491216536027, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨194060853739, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r111167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 524555939602 835884417024 :=
  path (face J) hinv route13r111167 (by decide +kernel)

/-- Row (2,12), `t = 111269 + 177147z`: buyer `525037235986 + 835884417024z`. -/
def route13r111269 : Chain :=
  ⟨⟨525037235986, 835884417024⟩, 19,
    [⟨⟨327778161652, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨194238910603, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨122916810619, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r111269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 525037235986 835884417024 :=
  path (face J) hinv route13r111269 (by decide +kernel)

/-- Row (2,12), `t = 111775 + 177147z`: buyer `527424843538 + 835884417024z`. -/
def route13r111775 : Chain :=
  ⟨⟨527424843538, 835884417024⟩, 19,
    [⟨⟨390244424635, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨13022835643, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨329268733291, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r111775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 527424843538 835884417024 :=
  path (face J) hinv route13r111775 (by decide +kernel)

/-- Row (2,12), `t = 112062 + 177147z`: buyer `528779079442 + 835884417024z`. -/
def route13r112062 : Chain :=
  ⟨⟨528779079442, 835884417024⟩, 19,
    [⟨⟨69633459019, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨15474102004, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨391246430932, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r112062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 528779079442 835884417024 :=
  path (face J) hinv route13r112062 (by decide +kernel)

/-- Row (2,12), `t = 112129 + 177147z`: buyer `529095225106 + 835884417024z`. -/
def route13r112129 : Chain :=
  ⟨⟨529095225106, 835884417024⟩, 19,
    [⟨⟨195740174386, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨371600487316, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r112129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529095225106 835884417024 :=
  path (face J) hinv route13r112129 (by decide +kernel)

/-- Row (2,12), `t = 112183 + 177147z`: buyer `529350029074 + 835884417024z`. -/
def route13r112183 : Chain :=
  ⟨⟨529350029074, 835884417024⟩, 19,
    [⟨⟨165235308562, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨391668879547, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨146875829842, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r112183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529350029074 835884417024 :=
  path (face J) hinv route13r112183 (by decide +kernel)

/-- Row (2,12), `t = 112219 + 177147z`: buyer `529519898386 + 835884417024z`. -/
def route13r112219 : Chain :=
  ⟨⟨529519898386, 835884417024⟩, 19,
    [⟨⟨123966249643, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2295671284, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨195897283444, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨495864998578, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r112219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529519898386 835884417024 :=
  path (face J) hinv route13r112219 (by decide +kernel)

/-- Row (2,12), `t = 112288 + 177147z`: buyer `529845481234 + 835884417024z`. -/
def route13r112288 : Chain :=
  ⟨⟨529845481234, 835884417024⟩, 19,
    [⟨⟨98008866802, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨98008866811, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r112288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529845481234 835884417024 :=
  path (face J) hinv route13r112288 (by decide +kernel)

/-- Row (2,12), `t = 112460 + 177147z`: buyer `530657079058 + 835884417024z`. -/
def route13r112460 : Chain :=
  ⟨⟨530657079058, 835884417024⟩, 19,
    [⟨⟨104821151419, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨73619244811, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨392635972756, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r112460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 530657079058 835884417024 :=
  path (face J) hinv route13r112460 (by decide +kernel)

/-- Row (2,12), `t = 112502 + 177147z`: buyer `530855259922 + 835884417024z`. -/
def route13r112502 : Chain :=
  ⟨⟨530855259922, 835884417024⟩, 19,
    [⟨⟨93209154004, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨36823369483, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨98195651956, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r112502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 530855259922 835884417024 :=
  path (face J) hinv route13r112502 (by decide +kernel)

/-- Row (2,12), `t = 112565 + 177147z`: buyer `531152531218 + 835884417024z`. -/
def route13r112565 : Chain :=
  ⟨⟨531152531218, 835884417024⟩, 19,
    [⟨⟨139892024683, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨147375959986, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨196501280212, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r112565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 531152531218 835884417024 :=
  path (face J) hinv route13r112565 (by decide +kernel)

/-- Row (2,12), `t = 112745 + 177147z`: buyer `532001877778 + 835884417024z`. -/
def route13r112745 : Chain :=
  ⟨⟨532001877778, 835884417024⟩, 19,
    [⟨⟨448876584370, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨332126153227, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨49203874450, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨98407749106, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r112745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 532001877778 835884417024 :=
  path (face J) hinv route13r112745 (by decide +kernel)

/-- Row (2,12), `t = 113018 + 177147z`: buyer `533290053394 + 835884417024z`. -/
def route13r113018 : Chain :=
  ⟨⟨533290053394, 835884417024⟩, 19,
    [⟨⟨295938093259, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨70227496747, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨98646031090, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r113018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 533290053394 835884417024 :=
  path (face J) hinv route13r113018 (by decide +kernel)

/-- Row (2,12), `t = 113135 + 177147z`: buyer `533842128658 + 835884417024z`. -/
def route13r113135 : Chain :=
  ⟨⟨533842128658, 835884417024⟩, 19,
    [⟨⟨210900594034, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨222183341812, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨25023849778, 39182082048⟩, true, 13, 13⟩,
     ⟨⟨374934389419, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨394992607762, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r113135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 533842128658 835884417024 :=
  path (face J) hinv route13r113135 (by decide +kernel)

/-- Row (2,12), `t = 113177 + 177147z`: buyer `534040309522 + 835884417024z`. -/
def route13r113177 : Chain :=
  ⟨⟨534040309522, 835884417024⟩, 19,
    [⟨⟨444531648178, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨125024526100, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨395139242827, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r113177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 534040309522 835884417024 :=
  path (face J) hinv route13r113177 (by decide +kernel)

/-- Row (2,12), `t = 113402 + 177147z`: buyer `535101992722 + 835884417024z`. -/
def route13r113402 : Chain :=
  ⟨⟨535101992722, 835884417024⟩, 19,
    [⟨⟨451492306354, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨334061539723, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨197962393906, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨197962393915, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r113402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 535101992722 835884417024 :=
  path (face J) hinv route13r113402 (by decide +kernel)

/-- Row (2,12), `t = 113450 + 177147z`: buyer `535328485138 + 835884417024z`. -/
def route13r113450 : Chain :=
  ⟨⟨535328485138, 835884417024⟩, 19,
    [⟨⟨451683409330, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨297069278068, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨396092370763, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r113450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 535328485138 835884417024 :=
  path (face J) hinv route13r113450 (by decide +kernel)

/-- Row (2,12), `t = 113494 + 177147z`: buyer `535536103186 + 835884417024z`. -/
def route13r113494 : Chain :=
  ⟨⟨535536103186, 835884417024⟩, 19,
    [⟨⟨334332552754, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨70523272882, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨334332552916, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨198122994226, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r113494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 535536103186 835884417024 :=
  path (face J) hinv route13r113494 (by decide +kernel)

/-- Row (2,12), `t = 113509 + 177147z`: buyer `535606882066 + 835884417024z`. -/
def route13r113509 : Chain :=
  ⟨⟨535606882066, 835884417024⟩, 19,
    [⟨⟨376173832123, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨31347819307, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨225959153428, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨198149179060, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r113509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 535606882066 835884417024 :=
  path (face J) hinv route13r113509 (by decide +kernel)

/-- Row (2,12), `t = 113601 + 177147z`: buyer `536040992530 + 835884417024z`. -/
def route13r113601 : Chain :=
  ⟨⟨536040992530, 835884417024⟩, 19,
    [⟨⟨125492907259, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨198309779371, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r113601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 536040992530 835884417024 :=
  path (face J) hinv route13r113601 (by decide +kernel)

/-- Row (2,12), `t = 113612 + 177147z`: buyer `536092897042 + 835884417024z`. -/
def route13r113612 : Chain :=
  ⟨⟨536092897042, 835884417024⟩, 19,
    [⟨⟨49582245394, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11766099250, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨396657963163, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r113612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 536092897042 835884417024 :=
  path (face J) hinv route13r113612 (by decide +kernel)

/-- Row (2,12), `t = 113708 + 177147z`: buyer `536545881874 + 835884417024z`. -/
def route13r113708 : Chain :=
  ⟨⟨536545881874, 835884417024⟩, 19,
    [⟨⟨188416660843, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨198496564507, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨55827158770, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r113708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 536545881874 835884417024 :=
  path (face J) hinv route13r113708 (by decide +kernel)

/-- Row (2,12), `t = 113844 + 177147z`: buyer `537187610386 + 835884417024z`. -/
def route13r113844 : Chain :=
  ⟨⟨537187610386, 835884417024⟩, 19,
    [⟨⟨477500098123, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨223575720139, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨198733973716, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨99366986836, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r113844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537187610386 835884417024 :=
  path (face J) hinv route13r113844 (by decide +kernel)

/-- Row (2,12), `t = 113876 + 177147z`: buyer `537338605330 + 835884417024z`. -/
def route13r113876 : Chain :=
  ⟨⟨537338605330, 835884417024⟩, 19,
    [⟨⟨83864461492, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨397579669300, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r113876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537338605330 835884417024 :=
  path (face J) hinv route13r113876 (by decide +kernel)

/-- Row (2,12), `t = 113885 + 177147z`: buyer `537381072658 + 835884417024z`. -/
def route13r113885 : Chain :=
  ⟨⟨537381072658, 835884417024⟩, 19,
    [⟨⟨397611091099, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r113885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537381072658 835884417024 :=
  path (face J) hinv route13r113885 (by decide +kernel)

/-- Row (2,12), `t = 113925 + 177147z`: buyer `537569816338 + 835884417024z`. -/
def route13r113925 : Chain :=
  ⟨⟨537569816338, 835884417024⟩, 19,
    [⟨⟨477839836747, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨198875371771, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r113925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 537569816338 835884417024 :=
  path (face J) hinv route13r113925 (by decide +kernel)

/-- Row (2,12), `t = 114158 + 177147z`: buyer `538669248274 + 835884417024z`. -/
def route13r114158 : Chain :=
  ⟨⟨538669248274, 835884417024⟩, 19,
    [⟨⟨252216419851, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨49820527378, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨398564219035, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r114158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 538669248274 835884417024 :=
  path (face J) hinv route13r114158 (by decide +kernel)

/-- Row (2,12), `t = 114392 + 177147z`: buyer `539773398802 + 835884417024z`. -/
def route13r114392 : Chain :=
  ⟨⟨539773398802, 835884417024⟩, 19,
    [⟨⟨24961324114, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨94775027572, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨505466813323, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r114392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 539773398802 835884417024 :=
  path (face J) hinv route13r114392 (by decide +kernel)

/-- Row (2,12), `t = 114542 + 177147z`: buyer `540481187602 + 835884417024z`. -/
def route13r114542 : Chain :=
  ⟨⟨540481187602, 835884417024⟩, 19,
    [⟨⟨399904882507, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨449892992818, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r114542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540481187602 835884417024 :=
  path (face J) hinv route13r114542 (by decide +kernel)

/-- Row (2,12), `t = 114593 + 177147z`: buyer `540721835794 + 835884417024z`. -/
def route13r114593 : Chain :=
  ⟨⟨540721835794, 835884417024⟩, 19,
    [⟨⟨400082939371, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r114593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540721835794 835884417024 :=
  path (face J) hinv route13r114593 (by decide +kernel)

/-- Row (2,12), `t = 114638 + 177147z`: buyer `540934172434 + 835884417024z`. -/
def route13r114638 : Chain :=
  ⟨⟨540934172434, 835884417024⟩, 19,
    [⟨⟨160276791826, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨450270054388, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨25356289330, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨400240048267, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨253276905547, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨189957678868, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨528256027, 816293376⟩, true, 9, 9⟩,
     ⟨⟨150090018139, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r114638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540934172434 835884417024 :=
  path (face J) hinv route13r114638 (by decide +kernel)

/-- Row (2,12), `t = 114820 + 177147z`: buyer `541792956178 + 835884417024z`. -/
def route13r114820 : Chain :=
  ⟨⟨541792956178, 835884417024⟩, 19,
    [⟨⟨450984900340, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨21139917202, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨400875466996, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r114820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 541792956178 835884417024 :=
  path (face J) hinv route13r114820 (by decide +kernel)

/-- Row (2,12), `t = 114824 + 177147z`: buyer `541811830546 + 835884417024z`. -/
def route13r114824 : Chain :=
  ⟨⟨541811830546, 835884417024⟩, 19,
    [⟨⟨225500305627, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨42281307307, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨35674853140, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨100222358059, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r114824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 541811830546 835884417024 :=
  path (face J) hinv route13r114824 (by decide +kernel)

/-- Row (2,12), `t = 114866 + 177147z`: buyer `542010011410 + 835884417024z`. -/
def route13r114866 : Chain :=
  ⟨⟨542010011410, 835884417024⟩, 19,
    [⟨⟨401036067307, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r114866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 542010011410 835884417024 :=
  path (face J) hinv route13r114866 (by decide +kernel)

/-- Row (2,12), `t = 114943 + 177147z`: buyer `542373342994 + 835884417024z`. -/
def route13r114943 : Chain :=
  ⟨⟨542373342994, 835884417024⟩, 19,
    [⟨⟨11903941684, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨75244668427, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨200652449131, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r114943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 542373342994 835884417024 :=
  path (face J) hinv route13r114943 (by decide +kernel)

/-- Row (2,12), `t = 115019 + 177147z`: buyer `542731955986 + 835884417024z`. -/
def route13r115019 : Chain :=
  ⟨⟨542731955986, 835884417024⟩, 19,
    [⟨⟨214412624587, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨107206312267, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨401570237908, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r115019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 542731955986 835884417024 :=
  path (face J) hinv route13r115019 (by decide +kernel)

/-- Row (2,12), `t = 115093 + 177147z`: buyer `543081131794 + 835884417024z`. -/
def route13r115093 : Chain :=
  ⟨⟨543081131794, 835884417024⟩, 19,
    [⟨⟨401828594932, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨31785269716, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨143033713723, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r115093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 543081131794 835884417024 :=
  path (face J) hinv route13r115093 (by decide +kernel)

/-- Row (2,12), `t = 115186 + 177147z`: buyer `543519960850 + 835884417024z`. -/
def route13r115186 : Chain :=
  ⟨⟨543519960850, 835884417024⟩, 19,
    [⟨⟨100538321707, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨75403741618, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨100538321716, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r115186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 543519960850 835884417024 :=
  path (face J) hinv route13r115186 (by decide +kernel)

/-- Row (2,12), `t = 115296 + 177147z`: buyer `544039005970 + 835884417024z`. -/
def route13r115296 : Chain :=
  ⟨⟨544039005970, 835884417024⟩, 19,
    [⟨⟨150951499156, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨50317166386, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨191047991122, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r115296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 544039005970 835884417024 :=
  path (face J) hinv route13r115296 (by decide +kernel)

/-- Row (2,12), `t = 115620 + 177147z`: buyer `545567829778 + 835884417024z`. -/
def route13r115620 : Chain :=
  ⟨⟨545567829778, 835884417024⟩, 19,
    [⟨⟨47896215508, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨403668515890, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r115620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 545567829778 835884417024 :=
  path (face J) hinv route13r115620 (by decide +kernel)

/-- Row (2,12), `t = 115889 + 177147z`: buyer `546837131026 + 835884417024z`. -/
def route13r115889 : Chain :=
  ⟨⟨546837131026, 835884417024⟩, 19,
    [⟨⟨54008605531, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨42673466098, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨151727879476, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨404607678580, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r115889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 546837131026 835884417024 :=
  path (face J) hinv route13r115889 (by decide +kernel)

/-- Row (2,12), `t = 116086 + 177147z`: buyer `547766693650 + 835884417024z`. -/
def route13r116086 : Chain :=
  ⟨⟨547766693650, 835884417024⟩, 19,
    [⟨⟨256476037627, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨202647733435, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r116086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547766693650 835884417024 :=
  path (face J) hinv route13r116086 (by decide +kernel)

/-- Row (2,12), `t = 116107 + 177147z`: buyer `547865784082 + 835884417024z`. -/
def route13r116107 : Chain :=
  ⟨⟨547865784082, 835884417024⟩, 19,
    [⟨⟨405368784370, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨256522433851, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨513044867764, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r116107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547865784082 835884417024 :=
  path (face J) hinv route13r116107 (by decide +kernel)

/-- Row (2,12), `t = 116156 + 177147z`: buyer `548096995090 + 835884417024z`. -/
def route13r116156 : Chain :=
  ⟨⟨548096995090, 835884417024⟩, 19,
    [⟨⟨171087127867, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨42771781963, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨101384964658, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨456232340980, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r116156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548096995090 835884417024 :=
  path (face J) hinv route13r116156 (by decide +kernel)

/-- Row (2,12), `t = 116167 + 177147z`: buyer `548148899602 + 835884417024z`. -/
def route13r116167 : Chain :=
  ⟨⟨548148899602, 835884417024⟩, 19,
    [⟨⟨405578263051, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨487243466290, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨121810866571, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨304183697266, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨128327497300, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r116167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548148899602 835884417024 :=
  path (face J) hinv route13r116167 (by decide +kernel)

/-- Row (2,12), `t = 116291 + 177147z`: buyer `548734005010 + 835884417024z`. -/
def route13r116291 : Chain :=
  ⟨⟨548734005010, 835884417024⟩, 19,
    [⟨⟨101502796411, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨406011185650, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r116291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548734005010 835884417024 :=
  path (face J) hinv route13r116291 (by decide +kernel)

/-- Row (2,12), `t = 116296 + 177147z`: buyer `548757597970 + 835884417024z`. -/
def route13r116296 : Chain :=
  ⟨⟨548757597970, 835884417024⟩, 19,
    [⟨⟨406028642203, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨456782221972, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨289057500235, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨144528750100, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨256940000146, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r116296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 548757597970 835884417024 :=
  path (face J) hinv route13r116296 (by decide +kernel)

/-- Row (2,12), `t = 116407 + 177147z`: buyer `549281361682 + 835884417024z`. -/
def route13r116407 : Chain :=
  ⟨⟨549281361682, 835884417024⟩, 19,
    [⟨⟨171456824980, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨406416177739, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r116407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 549281361682 835884417024 :=
  path (face J) hinv route13r116407 (by decide +kernel)

/-- Row (2,12), `t = 116421 + 177147z`: buyer `549347421970 + 835884417024z`. -/
def route13r116421 : Chain :=
  ⟨⟨549347421970, 835884417024⟩, 19,
    [⟨⟨406465056091, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨385824252466, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r116421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 549347421970 835884417024 :=
  path (face J) hinv route13r116421 (by decide +kernel)

/-- Row (2,12), `t = 116466 + 177147z`: buyer `549559758610 + 835884417024z`. -/
def route13r116466 : Chain :=
  ⟨⟨549559758610, 835884417024⟩, 19,
    [⟨⟨42885931474, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨203311082539, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨203311082548, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r116466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 549559758610 835884417024 :=
  path (face J) hinv route13r116466 (by decide +kernel)

/-- Row (2,12), `t = 116634 + 177147z`: buyer `550352482066 + 835884417024z`. -/
def route13r116634 : Chain :=
  ⟨⟨550352482066, 835884417024⟩, 19,
    [⟨⟨489202206283, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨12725272018, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨407208705364, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r116634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 550352482066 835884417024 :=
  path (face J) hinv route13r116634 (by decide +kernel)

/-- Row (2,12), `t = 116754 + 177147z`: buyer `550918713106 + 835884417024z`. -/
def route13r116754 : Chain :=
  ⟨⟨550918713106, 835884417024⟩, 19,
    [⟨⟨407627662699, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨193463910226, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r116754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 550918713106 835884417024 :=
  path (face J) hinv route13r116754 (by decide +kernel)

/-- Row (2,12), `t = 116795 + 177147z`: buyer `551112175378 + 835884417024z`. -/
def route13r116795 : Chain :=
  ⟨⟨551112175378, 835884417024⟩, 19,
    [⟨⟨465000897970, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨387063695179, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨407770806475, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨43007077243, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r116795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551112175378 835884417024 :=
  path (face J) hinv route13r116795 (by decide +kernel)

/-- Row (2,12), `t = 116916 + 177147z`: buyer `551683125010 + 835884417024z`. -/
def route13r116916 : Chain :=
  ⟨⟨551683125010, 835884417024⟩, 19,
    [⟨⟨102048313771, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨290598518548, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨193732345684, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨408193255099, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r116916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551683125010 835884417024 :=
  path (face J) hinv route13r116916 (by decide +kernel)

/-- Row (2,12), `t = 116995 + 177147z`: buyer `552055893778 + 835884417024z`. -/
def route13r116995 : Chain :=
  ⟨⟨552055893778, 835884417024⟩, 19,
    [⟨⟨172322888338, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨102117267154, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2555814322, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨172322888347, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r116995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 552055893778 835884417024 :=
  path (face J) hinv route13r116995 (by decide +kernel)

/-- Row (2,12), `t = 117280 + 177147z`: buyer `553400692498 + 835884417024z`. -/
def route13r117280 : Chain :=
  ⟨⟨553400692498, 835884417024⟩, 19,
    [⟨⟨204732046171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨122977931698, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨307098068788, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨145751622715, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r117280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 553400692498 835884417024 :=
  path (face J) hinv route13r117280 (by decide +kernel)

/-- Row (2,12), `t = 117326 + 177147z`: buyer `553617747730 + 835884417024z`. -/
def route13r117326 : Chain :=
  ⟨⟨553617747730, 835884417024⟩, 19,
    [⟨⟨204812346322, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨540642331, 816293376⟩, false, 9, 9⟩,
     ⟨⟨72904394674, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨230413889620, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r117326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 553617747730 835884417024 :=
  path (face J) hinv route13r117326 (by decide +kernel)

/-- Row (2,12), `t = 117434 + 177147z`: buyer `554127355666 + 835884417024z`. -/
def route13r117434 : Chain :=
  ⟨⟨554127355666, 835884417024⟩, 19,
    [⟨⟨467544956338, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨153750657844, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1013493106, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨43242372532, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨51250219282, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r117434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 554127355666 835884417024 :=
  path (face J) hinv route13r117434 (by decide +kernel)

/-- Row (2,12), `t = 117466 + 177147z`: buyer `554278350610 + 835884417024z`. -/
def route13r117466 : Chain :=
  ⟨⟨554278350610, 835884417024⟩, 19,
    [⟨⟨205056738091, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨9123923467, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨346033245556, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r117466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 554278350610 835884417024 :=
  path (face J) hinv route13r117466 (by decide +kernel)

/-- Row (2,12), `t = 117550 + 177147z`: buyer `554674712338 + 835884417024z`. -/
def route13r117550 : Chain :=
  ⟨⟨554674712338, 835884417024⟩, 19,
    [⟨⟨109565375275, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨410406746347, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r117550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 554674712338 835884417024 :=
  path (face J) hinv route13r117550 (by decide +kernel)

/-- Row (2,12), `t = 117632 + 177147z`: buyer `555061636882 + 835884417024z`. -/
def route13r117632 : Chain :=
  ⟨⟨555061636882, 835884417024⟩, 19,
    [⟨⟨205346516923, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨173261123659, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r117632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 555061636882 835884417024 :=
  path (face J) hinv route13r117632 (by decide +kernel)

/-- Row (2,12), `t = 117874 + 177147z`: buyer `556203536146 + 835884417024z`. -/
def route13r117874 : Chain :=
  ⟨⟨556203536146, 835884417024⟩, 19,
    [⟨⟨109867365163, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨390639520756, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨411537931147, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r117874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 556203536146 835884417024 :=
  path (face J) hinv route13r117874 (by decide +kernel)

/-- Row (2,12), `t = 117974 + 177147z`: buyer `556675395346 + 835884417024z`. -/
def route13r117974 : Chain :=
  ⟨⟨556675395346, 835884417024⟩, 19,
    [⟨⟨146614095892, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨205943531131, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r117974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 556675395346 835884417024 :=
  path (face J) hinv route13r117974 (by decide +kernel)

/-- Row (2,12), `t = 118372 + 177147z`: buyer `558553394962 + 835884417024z`. -/
def route13r118372 : Chain :=
  ⟨⟨558553394962, 835884417024⟩, 19,
    [⟨⟨232468089787, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨392289901714, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨206638302043, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r118372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 558553394962 835884417024 :=
  path (face J) hinv route13r118372 (by decide +kernel)

/-- Row (2,12), `t = 118448 + 177147z`: buyer `558912007954 + 835884417024z`. -/
def route13r118448 : Chain :=
  ⟨⟨558912007954, 835884417024⟩, 19,
    [⟨⟨147203162587, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨103385485810, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨413541943732, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r118448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 558912007954 835884417024 :=
  path (face J) hinv route13r118448 (by decide +kernel)

/-- Row (2,12), `t = 118658 + 177147z`: buyer `559902912274 + 835884417024z`. -/
def route13r118658 : Chain :=
  ⟨⟨559902912274, 835884417024⟩, 19,
    [⟨⟨196618855339, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨21846539467, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨36866035378, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨51784389883, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r118658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 559902912274 835884417024 :=
  path (face J) hinv route13r118658 (by decide +kernel)

/-- Row (2,12), `t = 118730 + 177147z`: buyer `560242650898 + 835884417024z`. -/
def route13r118730 : Chain :=
  ⟨⟨560242650898, 835884417024⟩, 19,
    [⟨⟨414526493467, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r118730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 560242650898 835884417024 :=
  path (face J) hinv route13r118730 (by decide +kernel)

/-- Row (2,12), `t = 118931 + 177147z`: buyer `561191087890 + 835884417024z`. -/
def route13r118931 : Chain :=
  ⟨⟨561191087890, 835884417024⟩, 19,
    [⟨⟨131380812523, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨1732071259, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨12975882715, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨207614123506, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨51903530875, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r118931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 561191087890 835884417024 :=
  path (face J) hinv route13r118931 (by decide +kernel)

/-- Row (2,12), `t = 118994 + 177147z`: buyer `561488359186 + 835884417024z`. -/
def route13r118994 : Chain :=
  ⟨⟨561488359186, 835884417024⟩, 19,
    [⟨⟨415448199595, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨131450406868, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨155793074635, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨467379224587, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨233689612276, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r118994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 561488359186 835884417024 :=
  path (face J) hinv route13r118994 (by decide +kernel)

/-- Row (2,12), `t = 119119 + 177147z`: buyer `562078183186 + 835884417024z`. -/
def route13r119119 : Chain :=
  ⟨⟨562078183186, 835884417024⟩, 19,
    [⟨⟨116967547540, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨415884613492, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r119119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 562078183186 835884417024 :=
  path (face J) hinv route13r119119 (by decide +kernel)

/-- Row (2,12), `t = 119316 + 177147z`: buyer `563007745810 + 835884417024z`. -/
def route13r119316 : Chain :=
  ⟨⟨563007745810, 835884417024⟩, 19,
    [⟨⟨500451329611, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨527224445812, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨21967685236, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨208286200891, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r119316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563007745810 835884417024 :=
  path (face J) hinv route13r119316 (by decide +kernel)

/-- Row (2,12), `t = 119405 + 177147z`: buyer `563427700498 + 835884417024z`. -/
def route13r119405 : Chain :=
  ⟨⟨563427700498, 835884417024⟩, 19,
    [⟨⟨296784961579, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨208441563796, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨208441559764, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9770698324, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨234496759762, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r119405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563427700498 835884417024 :=
  path (face J) hinv route13r119405 (by decide +kernel)

/-- Row (2,12), `t = 119423 + 177147z`: buyer `563512635154 + 835884417024z`. -/
def route13r119423 : Chain :=
  ⟨⟨563512635154, 835884417024⟩, 19,
    [⟨⟨527697245899, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨39088684882, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨208472986036, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r119423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563512635154 835884417024 :=
  path (face J) hinv route13r119423 (by decide +kernel)

/-- Row (2,12), `t = 119441 + 177147z`: buyer `563597569810 + 835884417024z`. -/
def route13r119441 : Chain :=
  ⟨⟨563597569810, 835884417024⟩, 19,
    [⟨⟨208504407835, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r119441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563597569810 835884417024 :=
  path (face J) hinv route13r119441 (by decide +kernel)

/-- Row (2,12), `t = 119477 + 177147z`: buyer `563767439122 + 835884417024z`. -/
def route13r119477 : Chain :=
  ⟨⟨563767439122, 835884417024⟩, 19,
    [⟨⟨52141812859, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨104283625618, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨13035453202, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨469276315732, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r119477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563767439122 835884417024 :=
  path (face J) hinv route13r119477 (by decide +kernel)

/-- Row (2,12), `t = 119480 + 177147z`: buyer `563781594898 + 835884417024z`. -/
def route13r119480 : Chain :=
  ⟨⟨563781594898, 835884417024⟩, 19,
    [⟨⟨52143122098, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨78214682836, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨156429365716, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨98990458363, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r119480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563781594898 835884417024 :=
  path (face J) hinv route13r119480 (by decide +kernel)

/-- Row (2,12), `t = 119498 + 177147z`: buyer `563866529554 + 835884417024z`. -/
def route13r119498 : Chain :=
  ⟨⟨563866529554, 835884417024⟩, 19,
    [⟨⟨104301955099, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨104301954964, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨52150977586, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨99005371444, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r119498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 563866529554 835884417024 :=
  path (face J) hinv route13r119498 (by decide +kernel)

/-- Row (2,12), `t = 119714 + 177147z`: buyer `564885745426 + 835884417024z`. -/
def route13r119714 : Chain :=
  ⟨⟨564885745426, 835884417024⟩, 19,
    [⟨⟨208980971803, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r119714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 564885745426 835884417024 :=
  path (face J) hinv route13r119714 (by decide +kernel)

/-- Row (2,12), `t = 119765 + 177147z`: buyer `565126393618 + 835884417024z`. -/
def route13r119765 : Chain :=
  ⟨⟨565126393618, 835884417024⟩, 19,
    [⟨⟨209070000235, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r119765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 565126393618 835884417024 :=
  path (face J) hinv route13r119765 (by decide +kernel)

/-- Row (2,12), `t = 119919 + 177147z`: buyer `565853056786 + 835884417024z`. -/
def route13r119919 : Chain :=
  ⟨⟨565853056786, 835884417024⟩, 19,
    [⟨⟨502980494923, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨223546886578, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨111773443339, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨104669415595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨418677662386, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r119919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 565853056786 835884417024 :=
  path (face J) hinv route13r119919 (by decide +kernel)

/-- Row (2,12), `t = 120017 + 177147z`: buyer `566315478802 + 835884417024z`. -/
def route13r120017 : Chain :=
  ⟨⟨566315478802, 835884417024⟩, 19,
    [⟨⟨477828685234, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨419019810868, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨78566214484, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨41949294706, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨132580487035, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r120017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 566315478802 835884417024 :=
  path (face J) hinv route13r120017 (by decide +kernel)

/-- Row (2,12), `t = 120089 + 177147z`: buyer `566655217426 + 835884417024z`. -/
def route13r120089 : Chain :=
  ⟨⟨566655217426, 835884417024⟩, 19,
    [⟨⟨209635592635, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r120089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 566655217426 835884417024 :=
  path (face J) hinv route13r120089 (by decide +kernel)

/-- Row (2,12), `t = 120197 + 177147z`: buyer `567164825362 + 835884417024z`. -/
def route13r120197 : Chain :=
  ⟨⟨567164825362, 835884417024⟩, 19,
    [⟨⟨419648246875, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r120197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 567164825362 835884417024 :=
  path (face J) hinv route13r120197 (by decide +kernel)

/-- Row (2,12), `t = 120234 + 177147z`: buyer `567339413266 + 835884417024z`. -/
def route13r120234 : Chain :=
  ⟨⟨567339413266, 835884417024⟩, 19,
    [⟨⟨504301700683, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨419777425387, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r120234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 567339413266 835884417024 :=
  path (face J) hinv route13r120234 (by decide +kernel)

/-- Row (2,12), `t = 120359 + 177147z`: buyer `567929237266 + 835884417024z`. -/
def route13r120359 : Chain :=
  ⟨⟨567929237266, 835884417024⟩, 19,
    [⟨⟨236370284587, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨420213839275, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r120359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 567929237266 835884417024 :=
  path (face J) hinv route13r120359 (by decide +kernel)

/-- Row (2,12), `t = 120389 + 177147z`: buyer `568070795026 + 835884417024z`. -/
def route13r120389 : Chain :=
  ⟨⟨568070795026, 835884417024⟩, 19,
    [⟨⟨168317272594, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨236429200459, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨105079644658, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26269911163, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r120389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568070795026 835884417024 :=
  path (face J) hinv route13r120389 (by decide +kernel)

/-- Row (2,12), `t = 120461 + 177147z`: buyer `568410533650 + 835884417024z`. -/
def route13r120461 : Chain :=
  ⟨⟨568410533650, 835884417024⟩, 19,
    [⟨⟨336835871794, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨354855898027, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨420569953012, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r120461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568410533650 835884417024 :=
  path (face J) hinv route13r120461 (by decide +kernel)

/-- Row (2,12), `t = 120470 + 177147z`: buyer `568453000978 + 835884417024z`. -/
def route13r120470 : Chain :=
  ⟨⟨568453000978, 835884417024⟩, 19,
    [⟨⟨479632219570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨420601374811, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r120470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568453000978 835884417024 :=
  path (face J) hinv route13r120470 (by decide +kernel)

/-- Row (2,12), `t = 120547 + 177147z`: buyer `568816332562 + 835884417024z`. -/
def route13r120547 : Chain :=
  ⟨⟨568816332562, 835884417024⟩, 19,
    [⟨⟨133165963540, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨88777309042, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨199748945332, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨105217551442, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r120547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568816332562 835884417024 :=
  path (face J) hinv route13r120547 (by decide +kernel)

/-- Row (2,12), `t = 120563 + 177147z`: buyer `568891830034 + 835884417024z`. -/
def route13r120563 : Chain :=
  ⟨⟨568891830034, 835884417024⟩, 19,
    [⟨⟨420926066731, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨8323977394, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨199775457460, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r120563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 568891830034 835884417024 :=
  path (face J) hinv route13r120563 (by decide +kernel)

/-- Row (2,12), `t = 120658 + 177147z`: buyer `569340096274 + 835884417024z`. -/
def route13r120658 : Chain :=
  ⟨⟨569340096274, 835884417024⟩, 19,
    [⟨⟨210628870642, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨39492913195, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨112462241266, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨210628870651, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r120658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 569340096274 835884417024 :=
  path (face J) hinv route13r120658 (by decide +kernel)

/-- Row (2,12), `t = 120857 + 177147z`: buyer `570279096082 + 835884417024z`. -/
def route13r120857 : Chain :=
  ⟨⟨570279096082, 835884417024⟩, 19,
    [⟨⟨300393927154, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨210976256107, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r120857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 570279096082 835884417024 :=
  path (face J) hinv route13r120857 (by decide +kernel)

/-- Row (2,12), `t = 120863 + 177147z`: buyer `570307407634 + 835884417024z`. -/
def route13r120863 : Chain :=
  ⟨⟨570307407634, 835884417024⟩, 19,
    [⟨⟨300408840235, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨105493365019, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r120863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 570307407634 835884417024 :=
  path (face J) hinv route13r120863 (by decide +kernel)

/-- Row (2,12), `t = 121025 + 177147z`: buyer `571071819538 + 835884417024z`. -/
def route13r121025 : Chain :=
  ⟨⟨571071819538, 835884417024⟩, 19,
    [⟨⟨481841847730, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨316904289355, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨422539052491, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨237678217138, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨356517325531, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r121025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571071819538 835884417024 :=
  path (face J) hinv route13r121025 (by decide +kernel)

/-- Row (2,12), `t = 121093 + 177147z`: buyer `571392683794 + 835884417024z`. -/
def route13r121093 : Chain :=
  ⟨⟨571392683794, 835884417024⟩, 19,
    [⟨⟨100326836107, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨105694115410, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r121093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571392683794 835884417024 :=
  path (face J) hinv route13r121093 (by decide +kernel)

/-- Row (2,12), `t = 121100 + 177147z`: buyer `571425713938 + 835884417024z`. -/
def route13r121100 : Chain :=
  ⟨⟨571425713938, 835884417024⟩, 19,
    [⟨⟨16722105940, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨55114363, 80621568⟩, false, 12, 12⟩,
     ⟨⟨105700225204, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r121100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571425713938 835884417024 :=
  path (face J) hinv route13r121100 (by decide +kernel)

/-- Row (2,12), `t = 121117 + 177147z`: buyer `571505930002 + 835884417024z`. -/
def route13r121117 : Chain :=
  ⟨⟨571505930002, 835884417024⟩, 19,
    [⟨⟨211430126548, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨237858892372, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r121117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571505930002 835884417024 :=
  path (face J) hinv route13r121117 (by decide +kernel)

/-- Row (2,12), `t = 121130 + 177147z`: buyer `571567271698 + 835884417024z`. -/
def route13r121130 : Chain :=
  ⟨⟨571567271698, 835884417024⟩, 19,
    [⟨⟨200714981554, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨133809987700, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨211452820075, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r121130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571567271698 835884417024 :=
  path (face J) hinv route13r121130 (by decide +kernel)

/-- Row (2,12), `t = 121178 + 177147z`: buyer `571793764114 + 835884417024z`. -/
def route13r121178 : Chain :=
  ⟨⟨571793764114, 835884417024⟩, 19,
    [⟨⟨423073223083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r121178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 571793764114 835884417024 :=
  path (face J) hinv route13r121178 (by decide +kernel)

/-- Row (2,12), `t = 121373 + 177147z`: buyer `572713889554 + 835884417024z`. -/
def route13r121373 : Chain :=
  ⟨⟨572713889554, 835884417024⟩, 19,
    [⟨⟨59590410292, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨52969253707, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨105938507188, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r121373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 572713889554 835884417024 :=
  path (face J) hinv route13r121373 (by decide +kernel)

/-- Row (2,12), `t = 121389 + 177147z`: buyer `572789387026 + 835884417024z`. -/
def route13r121389 : Chain :=
  ⟨⟨572789387026, 835884417024⟩, 19,
    [⟨⟨26488118107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨310407634, 452984832⟩, true, 24, 24⟩,
     ⟨⟨317857417300, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r121389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 572789387026 835884417024 :=
  path (face J) hinv route13r121389 (by decide +kernel)

/-- Row (2,12), `t = 121405 + 177147z`: buyer `572864884498 + 835884417024z`. -/
def route13r121405 : Chain :=
  ⟨⟨572864884498, 835884417024⟩, 19,
    [⟨⟨483354746290, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨423865750699, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨105966437716, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨392911444, 573308928⟩, false, 18, 18⟩,
     ⟨⟨423865750708, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r121405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 572864884498 835884417024 :=
  path (face J) hinv route13r121405 (by decide +kernel)

/-- Row (2,12), `t = 121436 + 177147z`: buyer `573011160850 + 835884417024z`. -/
def route13r121436 : Chain :=
  ⟨⟨573011160850, 835884417024⟩, 19,
    [⟨⟨201222026299, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨238485364498, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨211986990667, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨211986990676, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r121436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 573011160850 835884417024 :=
  path (face J) hinv route13r121436 (by decide +kernel)

/-- Row (2,12), `t = 121694 + 177147z`: buyer `574228557586 + 835884417024z`. -/
def route13r121694 : Chain :=
  ⟨⟨574228557586, 835884417024⟩, 19,
    [⟨⟨113427863227, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨89622015346, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨358488061588, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨212437369810, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r121694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 574228557586 835884417024 :=
  path (face J) hinv route13r121694 (by decide +kernel)

/-- Row (2,12), `t = 122125 + 177147z`: buyer `576262270738 + 835884417024z`. -/
def route13r122125 : Chain :=
  ⟨⟨576262270738, 835884417024⟩, 19,
    [⟨⟨539636547979, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨79946155252, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2667880882, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨213189747355, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r122125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 576262270738 835884417024 :=
  path (face J) hinv route13r122125 (by decide +kernel)

/-- Row (2,12), `t = 122275 + 177147z`: buyer `576970059538 + 835884417024z`. -/
def route13r122275 : Chain :=
  ⟨⟨576970059538, 835884417024⟩, 19,
    [⟨⟨486818487730, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨426903191371, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨426903191668, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨426903191380, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r122275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 576970059538 835884417024 :=
  path (face J) hinv route13r122275 (by decide +kernel)

/-- Row (2,12), `t = 122414 + 177147z`: buyer `577625943826 + 835884417024z`. -/
def route13r122414 : Chain :=
  ⟨⟨577625943826, 835884417024⟩, 19,
    [⟨⟨171148427794, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨427388483602, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨1782796123, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨101421290548, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r122414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 577625943826 835884417024 :=
  path (face J) hinv route13r122414 (by decide +kernel)

/-- Row (2,12), `t = 122557 + 177147z`: buyer `578300702482 + 835884417024z`. -/
def route13r122557 : Chain :=
  ⟨⟨578300702482, 835884417024⟩, 19,
    [⟨⟨57116118763, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨427887741115, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r122557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 578300702482 835884417024 :=
  path (face J) hinv route13r122557 (by decide +kernel)

/-- Row (2,12), `t = 122645 + 177147z`: buyer `578715938578 + 835884417024z`. -/
def route13r122645 : Chain :=
  ⟨⟨578715938578, 835884417024⟩, 19,
    [⟨⟨488291573170, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨135483566779, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨40143278962, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨428194976491, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r122645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 578715938578 835884417024 :=
  path (face J) hinv route13r122645 (by decide +kernel)

/-- Row (2,12), `t = 122719 + 177147z`: buyer `579065114386 + 835884417024z`. -/
def route13r122719 : Chain :=
  ⟨⟨579065114386, 835884417024⟩, 19,
    [⟨⟨57191616235, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨228766464946, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨428453333515, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r122719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 579065114386 835884417024 :=
  path (face J) hinv route13r122719 (by decide +kernel)

/-- Row (2,12), `t = 122747 + 177147z`: buyer `579197234962 + 835884417024z`. -/
def route13r122747 : Chain :=
  ⟨⟨579197234962, 835884417024⟩, 19,
    [⟨⟨114409330363, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨60264997003, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨4767055435, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨428551090228, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r122747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 579197234962 835884417024 :=
  path (face J) hinv route13r122747 (by decide +kernel)

/-- Row (2,12), `t = 122857 + 177147z`: buyer `579716280082 + 835884417024z`. -/
def route13r122857 : Chain :=
  ⟨⟨579716280082, 835884417024⟩, 19,
    [⟨⟨214467567220, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨80425337716, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨271435514770, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r122857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 579716280082 835884417024 :=
  path (face J) hinv route13r122857 (by decide +kernel)

/-- Row (2,12), `t = 123029 + 177147z`: buyer `580527877906 + 835884417024z`. -/
def route13r123029 : Chain :=
  ⟨⟨580527877906, 835884417024⟩, 19,
    [⟨⟨429535639963, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r123029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 580527877906 835884417024 :=
  path (face J) hinv route13r123029 (by decide +kernel)

/-- Row (2,12), `t = 123263 + 177147z`: buyer `581632028434 + 835884417024z`. -/
def route13r123263 : Chain :=
  ⟨⟨581632028434, 835884417024⟩, 19,
    [⟨⟨215176303378, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨6382793179, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨242073341227, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨181555005979, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r123263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 581632028434 835884417024 :=
  path (face J) hinv route13r123263 (by decide +kernel)

/-- Row (2,12), `t = 123449 + 177147z`: buyer `582509686546 + 835884417024z`. -/
def route13r123449 : Chain :=
  ⟨⟨582509686546, 835884417024⟩, 19,
    [⟨⟨272743447186, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨34092930898, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨323251492978, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨107750497483, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨215500995316, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r123449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 582509686546 835884417024 :=
  path (face J) hinv route13r123449 (by decide +kernel)

/-- Row (2,12), `t = 123536 + 177147z`: buyer `582920204050 + 835884417024z`. -/
def route13r123536 : Chain :=
  ⟨⟨582920204050, 835884417024⟩, 19,
    [⟨⟨491838922162, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨215652867346, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r123536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 582920204050 835884417024 :=
  path (face J) hinv route13r123536 (by decide +kernel)

/-- Row (2,12), `t = 123598 + 177147z`: buyer `583212756754 + 835884417024z`. -/
def route13r123598 : Chain :=
  ⟨⟨583212756754, 835884417024⟩, 19,
    [⟨⟨431522195986, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨153603359803, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r123598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583212756754 835884417024 :=
  path (face J) hinv route13r123598 (by decide +kernel)

/-- Row (2,12), `t = 123617 + 177147z`: buyer `583302410002 + 835884417024z`. -/
def route13r123617 : Chain :=
  ⟨⟨583302410002, 835884417024⟩, 19,
    [⟨⟨485537097259, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨431588530900, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r123617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583302410002 835884417024 :=
  path (face J) hinv route13r123617 (by decide +kernel)

/-- Row (2,12), `t = 123700 + 177147z`: buyer `583694053138 + 835884417024z`. -/
def route13r123700 : Chain :=
  ⟨⟨583694053138, 835884417024⟩, 19,
    [⟨⟨431878309723, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r123700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583694053138 835884417024 :=
  path (face J) hinv route13r123700 (by decide +kernel)

/-- Row (2,12), `t = 123707 + 177147z`: buyer `583727083282 + 835884417024z`. -/
def route13r123707 : Chain :=
  ⟨⟨583727083282, 835884417024⟩, 19,
    [⟨⟨53987843611, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121472648011, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨215951374450, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r123707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583727083282 835884417024 :=
  path (face J) hinv route13r123707 (by decide +kernel)

/-- Row (2,12), `t = 123722 + 177147z`: buyer `583797862162 + 835884417024z`. -/
def route13r123722 : Chain :=
  ⟨⟨583797862162, 835884417024⟩, 19,
    [⟨⟨91115532820, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨215977559284, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r123722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 583797862162 835884417024 :=
  path (face J) hinv route13r123722 (by decide +kernel)

/-- Row (2,12), `t = 123788 + 177147z`: buyer `584109289234 + 835884417024z`. -/
def route13r123788 : Chain :=
  ⟨⟨584109289234, 835884417024⟩, 19,
    [⟨⟨51279827860, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨432185545099, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r123788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 584109289234 835884417024 :=
  path (face J) hinv route13r123788 (by decide +kernel)

/-- Row (2,12), `t = 123791 + 177147z`: buyer `584123445010 + 835884417024z`. -/
def route13r123791 : Chain :=
  ⟨⟨584123445010, 835884417024⟩, 19,
    [⟨⟨410248564939, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨216098009515, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r123791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 584123445010 835884417024 :=
  path (face J) hinv route13r123791 (by decide +kernel)

/-- Row (2,12), `t = 123814 + 177147z`: buyer `584231972626 + 835884417024z`. -/
def route13r123814 : Chain :=
  ⟨⟨584231972626, 835884417024⟩, 19,
    [⟨⟨216138159595, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r123814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 584231972626 835884417024 :=
  path (face J) hinv route13r123814 (by decide +kernel)

/-- Row (2,12), `t = 123980 + 177147z`: buyer `585015258898 + 835884417024z`. -/
def route13r123980 : Chain :=
  ⟨⟨585015258898, 835884417024⟩, 19,
    [⟨⟨182611073035, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨273916609579, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨16250423860, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨365222146132, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨410874914395, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨216427938418, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r123980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 585015258898 835884417024 :=
  path (face J) hinv route13r123980 (by decide +kernel)

/-- Row (2,12), `t = 124057 + 177147z`: buyer `585378590482 + 835884417024z`. -/
def route13r124057 : Chain :=
  ⟨⟨585378590482, 835884417024⟩, 19,
    [⟨⟨493913185714, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨205565046859, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨216562353931, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨108281176948, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r124057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 585378590482 835884417024 :=
  path (face J) hinv route13r124057 (by decide +kernel)

/-- Row (2,12), `t = 124103 + 177147z`: buyer `585595645714 + 835884417024z`. -/
def route13r124103 : Chain :=
  ⟨⟨585595645714, 835884417024⟩, 19,
    [⟨⟨433285308091, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨91396119700, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨243722987083, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨60930746452, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r124103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 585595645714 835884417024 :=
  path (face J) hinv route13r124103 (by decide +kernel)

/-- Row (2,12), `t = 124172 + 177147z`: buyer `585921228562 + 835884417024z`. -/
def route13r124172 : Chain :=
  ⟨⟨585921228562, 835884417024⟩, 19,
    [⟨⟨19289587771, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨433526208571, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r124172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 585921228562 835884417024 :=
  path (face J) hinv route13r124172 (by decide +kernel)

/-- Row (2,12), `t = 124309 + 177147z`: buyer `586567675666 + 835884417024z`. -/
def route13r124309 : Chain :=
  ⟨⟨586567675666, 835884417024⟩, 19,
    [⟨⟨217002259090, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨325503388594, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨549286968340, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r124309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 586567675666 835884417024 :=
  path (face J) hinv route13r124309 (by decide +kernel)

/-- Row (2,12), `t = 124393 + 177147z`: buyer `586964037394 + 835884417024z`. -/
def route13r124393 : Chain :=
  ⟨⟨586964037394, 835884417024⟩, 19,
    [⟨⟨274829069170, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨217148894164, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r124393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 586964037394 835884417024 :=
  path (face J) hinv route13r124393 (by decide +kernel)

/-- Row (2,12), `t = 124570 + 177147z`: buyer `587799228178 + 835884417024z`. -/
def route13r124570 : Chain :=
  ⟨⟨587799228178, 835884417024⟩, 19,
    [⟨⟨434915750386, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨154811319355, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r124570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 587799228178 835884417024 :=
  path (face J) hinv route13r124570 (by decide +kernel)

/-- Row (2,12), `t = 124635 + 177147z`: buyer `588105936658 + 835884417024z`. -/
def route13r124635 : Chain :=
  ⟨⟨588105936658, 835884417024⟩, 19,
    [⟨⟨45893955124, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨435142685620, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r124635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 588105936658 835884417024 :=
  path (face J) hinv route13r124635 (by decide +kernel)

/-- Row (2,12), `t = 124644 + 177147z`: buyer `588148403986 + 835884417024z`. -/
def route13r124644 : Chain :=
  ⟨⟨588148403986, 835884417024⟩, 19,
    [⟨⟨435174107419, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r124644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 588148403986 835884417024 :=
  path (face J) hinv route13r124644 (by decide +kernel)

/-- Row (2,12), `t = 124769 + 177147z`: buyer `588738227986 + 835884417024z`. -/
def route13r124769 : Chain :=
  ⟨⟨588738227986, 835884417024⟩, 19,
    [⟨⟨496747879858, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨77529313972, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨435610521307, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r124769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 588738227986 835884417024 :=
  path (face J) hinv route13r124769 (by decide +kernel)

/-- Row (2,12), `t = 125299 + 177147z`: buyer `591239081746 + 835884417024z`. -/
def route13r125299 : Chain :=
  ⟨⟨591239081746, 835884417024⟩, 19,
    [⟨⟨218730458098, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨131386462642, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨218730457810, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨155717289019, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r125299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 591239081746 835884417024 :=
  path (face J) hinv route13r125299 (by decide +kernel)

/-- Row (2,12), `t = 125337 + 177147z`: buyer `591418388242 + 835884417024z`. -/
def route13r125337 : Chain :=
  ⟨⟨591418388242, 835884417024⟩, 19,
    [⟨⟨525705233995, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨41024398708, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨218796793012, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r125337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 591418388242 835884417024 :=
  path (face J) hinv route13r125337 (by decide +kernel)

/-- Row (2,12), `t = 125399 + 177147z`: buyer `591710940946 + 835884417024z`. -/
def route13r125399 : Chain :=
  ⟨⟨591710940946, 835884417024⟩, 19,
    [⟨⟨123134075803, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨73963867636, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨328357535563, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨109452511828, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r125399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 591710940946 835884417024 :=
  path (face J) hinv route13r125399 (by decide +kernel)

/-- Row (2,12), `t = 125463 + 177147z`: buyer `592012930834 + 835884417024z`. -/
def route13r125463 : Chain :=
  ⟨⟨592012930834, 835884417024⟩, 19,
    [⟨⟨103947400747, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨438033491227, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r125463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 592012930834 835884417024 :=
  path (face J) hinv route13r125463 (by decide +kernel)

/-- Row (2,12), `t = 125480 + 177147z`: buyer `592093146898 + 835884417024z`. -/
def route13r125480 : Chain :=
  ⟨⟨592093146898, 835884417024⟩, 19,
    [⟨⟨219046421755, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r125480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 592093146898 835884417024 :=
  path (face J) hinv route13r125480 (by decide +kernel)

/-- Row (2,12), `t = 125704 + 177147z`: buyer `593150111506 + 835884417024z`. -/
def route13r125704 : Chain :=
  ⟨⟨593150111506, 835884417024⟩, 19,
    [⟨⟨500470406578, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨277725520882, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨370300693780, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨20090098, 28311552⟩, true, 20, 20⟩,
     ⟨⟨438874897204, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r125704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 593150111506 835884417024 :=
  path (face J) hinv route13r125704 (by decide +kernel)

/-- Row (2,12), `t = 125735 + 177147z`: buyer `593296387858 + 835884417024z`. -/
def route13r125735 : Chain :=
  ⟨⟨593296387858, 835884417024⟩, 19,
    [⟨⟨219491563915, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨8681062834, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨219491563924, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r125735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 593296387858 835884417024 :=
  path (face J) hinv route13r125735 (by decide +kernel)

/-- Row (2,12), `t = 125759 + 177147z`: buyer `593409634066 + 835884417024z`. -/
def route13r125759 : Chain :=
  ⟨⟨593409634066, 835884417024⟩, 19,
    [⟨⟨500689378738, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨164650094740, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨54883364914, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r125759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 593409634066 835884417024 :=
  path (face J) hinv route13r125759 (by decide +kernel)

/-- Row (2,12), `t = 125986 + 177147z`: buyer `594480754450 + 835884417024z`. -/
def route13r125986 : Chain :=
  ⟨⟨594480754450, 835884417024⟩, 19,
    [⟨⟨439859446939, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r125986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 594480754450 835884417024 :=
  path (face J) hinv route13r125986 (by decide +kernel)

/-- Row (2,12), `t = 125993 + 177147z`: buyer `594513784594 + 835884417024z`. -/
def route13r125993 : Chain :=
  ⟨⟨594513784594, 835884417024⟩, 19,
    [⟨⟨156579762196, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨494869372084, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨219941943058, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r125993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 594513784594 835884417024 :=
  path (face J) hinv route13r125993 (by decide +kernel)

/-- Row (2,12), `t = 126032 + 177147z`: buyer `594697809682 + 835884417024z`. -/
def route13r126032 : Chain :=
  ⟨⟨594697809682, 835884417024⟩, 19,
    [⟨⟨156628229707, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨52209409915, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6969114955, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨330015035314, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨440020047250, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r126032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 594697809682 835884417024 :=
  path (face J) hinv route13r126032 (by decide +kernel)

/-- Row (2,12), `t = 126125 + 177147z`: buyer `595136638738 + 835884417024z`. -/
def route13r126125 : Chain :=
  ⟨⟨595136638738, 835884417024⟩, 19,
    [⟨⟨440344739179, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨1290072475, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨440344739188, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r126125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 595136638738 835884417024 :=
  path (face J) hinv route13r126125 (by decide +kernel)

/-- Row (2,12), `t = 126250 + 177147z`: buyer `595726462738 + 835884417024z`. -/
def route13r126250 : Chain :=
  ⟨⟨595726462738, 835884417024⟩, 19,
    [⟨⟨209198867572, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨557863646923, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨14709295378, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨440781153076, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r126250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 595726462738 835884417024 :=
  path (face J) hinv route13r126250 (by decide +kernel)

/-- Row (2,12), `t = 126266 + 177147z`: buyer `595801960210 + 835884417024z`. -/
def route13r126266 : Chain :=
  ⟨⟨595801960210, 835884417024⟩, 19,
    [⟨⟨69741793234, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨78459517387, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨220418507026, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r126266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 595801960210 835884417024 :=
  path (face J) hinv route13r126266 (by decide +kernel)

/-- Row (2,12), `t = 126305 + 177147z`: buyer `595985985298 + 835884417024z`. -/
def route13r126305 : Chain :=
  ⟨⟨595985985298, 835884417024⟩, 19,
    [⟨⟨313935004594, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨209290003156, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨124023705364, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨440973175186, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r126305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 595985985298 835884417024 :=
  path (face J) hinv route13r126305 (by decide +kernel)

/-- Row (2,12), `t = 126472 + 177147z`: buyer `596773990162 + 835884417024z`. -/
def route13r126472 : Chain :=
  ⟨⟨596773990162, 835884417024⟩, 19,
    [⟨⟨248375376082, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨441556224139, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r126472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 596773990162 835884417024 :=
  path (face J) hinv route13r126472 (by decide +kernel)

/-- Row (2,12), `t = 126572 + 177147z`: buyer `597245849362 + 835884417024z`. -/
def route13r126572 : Chain :=
  ⟨⟨597245849362, 835884417024⟩, 19,
    [⟨⟨176961733138, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨419464848916, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨497143524628, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨279643232818, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨220952677627, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r126572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 597245849362 835884417024 :=
  path (face J) hinv route13r126572 (by decide +kernel)

/-- Row (2,12), `t = 126597 + 177147z`: buyer `597363814162 + 835884417024z`. -/
def route13r126597 : Chain :=
  ⟨⟨597363814162, 835884417024⟩, 19,
    [⟨⟨530990057035, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨5827051378, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨441992638036, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r126597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 597363814162 835884417024 :=
  path (face J) hinv route13r126597 (by decide +kernel)

/-- Row (2,12), `t = 126679 + 177147z`: buyer `597750738706 + 835884417024z`. -/
def route13r126679 : Chain :=
  ⟨⟨597750738706, 835884417024⟩, 19,
    [⟨⟨186586421707, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨177111330004, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨209909724436, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨221139462772, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r126679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 597750738706 835884417024 :=
  path (face J) hinv route13r126679 (by decide +kernel)

/-- Row (2,12), `t = 126937 + 177147z`: buyer `598968135442 + 835884417024z`. -/
def route13r126937 : Chain :=
  ⟨⟨598968135442, 835884417024⟩, 19,
    [⟨⟨55397460475, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨118314693460, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨221589841906, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r126937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 598968135442 835884417024 :=
  path (face J) hinv route13r126937 (by decide +kernel)

/-- Row (2,12), `t = 127175 + 177147z`: buyer `600091160338 + 835884417024z`. -/
def route13r127175 : Chain :=
  ⟨⟨600091160338, 835884417024⟩, 19,
    [⟨⟨316097401330, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨46829244619, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨187316978635, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨7804874107, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨444010615858, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r127175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 600091160338 835884417024 :=
  path (face J) hinv route13r127175 (by decide +kernel)

/-- Row (2,12), `t = 127319 + 177147z`: buyer `600770637586 + 835884417024z`. -/
def route13r127319 : Chain :=
  ⟨⟨600770637586, 835884417024⟩, 19,
    [⟨⟨356012229682, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨2472307147, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨444513364660, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r127319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 600770637586 835884417024 :=
  path (face J) hinv route13r127319 (by decide +kernel)

/-- Row (2,12), `t = 127379 + 177147z`: buyer `601053753106 + 835884417024z`. -/
def route13r127379 : Chain :=
  ⟨⟨601053753106, 835884417024⟩, 19,
    [⟨⟨444722843323, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r127379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601053753106 835884417024 :=
  path (face J) hinv route13r127379 (by decide +kernel)

/-- Row (2,12), `t = 127438 + 177147z`: buyer `601332150034 + 835884417024z`. -/
def route13r127438 : Chain :=
  ⟨⟨601332150034, 835884417024⟩, 19,
    [⟨⟨111232207666, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨27808051915, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨422334788500, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r127438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601332150034 835884417024 :=
  path (face J) hinv route13r127438 (by decide +kernel)

/-- Row (2,12), `t = 127439 + 177147z`: buyer `601336868626 + 835884417024z`. -/
def route13r127439 : Chain :=
  ⟨⟨601336868626, 835884417024⟩, 19,
    [⟨⟨158376788443, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨444932321995, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨140779367506, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r127439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601336868626 835884417024 :=
  path (face J) hinv route13r127439 (by decide +kernel)

/-- Row (2,12), `t = 127442 + 177147z`: buyer `601351024402 + 835884417024z`. -/
def route13r127442 : Chain :=
  ⟨⟨601351024402, 835884417024⟩, 19,
    [⟨⟨250280322706, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨222471397963, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r127442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601351024402 835884417024 :=
  path (face J) hinv route13r127442 (by decide +kernel)

/-- Row (2,12), `t = 127460 + 177147z`: buyer `601435959058 + 835884417024z`. -/
def route13r127460 : Chain :=
  ⟨⟨601435959058, 835884417024⟩, 19,
    [⟨⟨55625704939, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r127460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 601435959058 835884417024 :=
  path (face J) hinv route13r127460 (by decide +kernel)

/-- Row (2,12), `t = 127757 + 177147z`: buyer `602837380882 + 835884417024z`. -/
def route13r127757 : Chain :=
  ⟨⟨602837380882, 835884417024⟩, 19,
    [⟨⟨27877659931, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨167265959572, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨564522613588, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨501797878795, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r127757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 602837380882 835884417024 :=
  path (face J) hinv route13r127757 (by decide +kernel)

/-- Row (2,12), `t = 127907 + 177147z`: buyer `603545169682 + 835884417024z`. -/
def route13r127907 : Chain :=
  ⟨⟨603545169682, 835884417024⟩, 19,
    [⟨⟨446566255579, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨334924691698, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r127907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 603545169682 835884417024 :=
  path (face J) hinv route13r127907 (by decide +kernel)

/-- Row (2,12), `t = 127999 + 177147z`: buyer `603979280146 + 835884417024z`. -/
def route13r127999 : Chain :=
  ⟨⟨603979280146, 835884417024⟩, 19,
    [⟨⟨502748388244, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨83791398034, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨446887456219, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r127999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 603979280146 835884417024 :=
  path (face J) hinv route13r127999 (by decide +kernel)

/-- Row (2,12), `t = 128189 + 177147z`: buyer `604875812626 + 835884417024z`. -/
def route13r128189 : Chain :=
  ⟨⟨604875812626, 835884417024⟩, 19,
    [⟨⟨510363966898, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨447550805323, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r128189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 604875812626 835884417024 :=
  path (face J) hinv route13r128189 (by decide +kernel)

/-- Row (2,12), `t = 128294 + 177147z`: buyer `605371264786 + 835884417024z`. -/
def route13r128294 : Chain :=
  ⟨⟨605371264786, 835884417024⟩, 19,
    [⟨⟨510782004658, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨212585793940, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨10498063915, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨223958696500, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r128294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 605371264786 835884417024 :=
  path (face J) hinv route13r128294 (by decide +kernel)

/-- Row (2,12), `t = 128462 + 177147z`: buyer `606163988242 + 835884417024z`. -/
def route13r128462 : Chain :=
  ⟨⟨606163988242, 835884417024⟩, 19,
    [⟨⟨159648128587, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨378425193778, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨84094487371, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨31535432875, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨448503933268, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r128462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 606163988242 835884417024 :=
  path (face J) hinv route13r128462 (by decide +kernel)

/-- Row (2,12), `t = 128471 + 177147z`: buyer `606206455570 + 835884417024z`. -/
def route13r128471 : Chain :=
  ⟨⟨606206455570, 835884417024⟩, 19,
    [⟨⟨283838779378, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨448535355067, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r128471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 606206455570 835884417024 :=
  path (face J) hinv route13r128471 (by decide +kernel)

/-- Row (2,12), `t = 128744 + 177147z`: buyer `607494631186 + 835884417024z`. -/
def route13r128744 : Chain :=
  ⟨⟨607494631186, 835884417024⟩, 19,
    [⟨⟨449488482994, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨5925873547, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨449488483003, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r128744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 607494631186 835884417024 :=
  path (face J) hinv route13r128744 (by decide +kernel)

/-- Row (2,12), `t = 128825 + 177147z`: buyer `607876837138 + 835884417024z`. -/
def route13r128825 : Chain :=
  ⟨⟨607876837138, 835884417024⟩, 19,
    [⟨⟨56221409899, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨126498172276, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r128825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 607876837138 835884417024 :=
  path (face J) hinv route13r128825 (by decide +kernel)

/-- Row (2,12), `t = 128896 + 177147z`: buyer `608211857170 + 835884417024z`. -/
def route13r128896 : Chain :=
  ⟨⟨608211857170, 835884417024⟩, 19,
    [⟨⟨225009581140, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨659207755, 905969664⟩, false, 25, 25⟩,
     ⟨⟨47462958523, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨427166626708, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r128896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 608211857170 835884417024 :=
  path (face J) hinv route13r128896 (by decide +kernel)

/-- Row (2,12), `t = 128906 + 177147z`: buyer `608259043090 + 835884417024z`. -/
def route13r128906 : Chain :=
  ⟨⟨608259043090, 835884417024⟩, 19,
    [⟨⟨71199961147, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨168770278315, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨569599689394, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨450054075403, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r128906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 608259043090 835884417024 :=
  path (face J) hinv route13r128906 (by decide +kernel)

/-- Row (2,12), `t = 129145 + 177147z`: buyer `609386786578 + 835884417024z`. -/
def route13r129145 : Chain :=
  ⟨⟨609386786578, 835884417024⟩, 19,
    [⟨⟨514170101170, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨53498977147, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨31703097556, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨47554646356, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨213995908603, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨112722124690, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r129145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 609386786578 835884417024 :=
  path (face J) hinv route13r129145 (by decide +kernel)

/-- Row (2,12), `t = 129188 + 177147z`: buyer `609589686034 + 835884417024z`. -/
def route13r129188 : Chain :=
  ⟨⟨609589686034, 835884417024⟩, 19,
    [⟨⟨112759656283, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r129188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 609589686034 835884417024 :=
  path (face J) hinv route13r129188 (by decide +kernel)

/-- Row (2,12), `t = 129332 + 177147z`: buyer `610269163282 + 835884417024z`. -/
def route13r129332 : Chain :=
  ⟨⟨610269163282, 835884417024⟩, 19,
    [⟨⟨160729326955, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨451541373499, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨42332003803, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨60273497611, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨451541373940, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r129332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 610269163282 835884417024 :=
  path (face J) hinv route13r129332 (by decide +kernel)

/-- Row (2,12), `t = 129529 + 177147z`: buyer `611198725906 + 835884417024z`. -/
def route13r129529 : Chain :=
  ⟨⟨611198725906, 835884417024⟩, 19,
    [⟨⟨190784177812, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨107316100018, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨226114581115, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r129529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 611198725906 835884417024 :=
  path (face J) hinv route13r129529 (by decide +kernel)

/-- Row (2,12), `t = 129614 + 177147z`: buyer `611599806226 + 835884417024z`. -/
def route13r129614 : Chain :=
  ⟨⟨611599806226, 835884417024⟩, 19,
    [⟨⟨452525923675, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r129614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 611599806226 835884417024 :=
  path (face J) hinv route13r129614 (by decide +kernel)

/-- Row (2,12), `t = 129716 + 177147z`: buyer `612081102610 + 835884417024z`. -/
def route13r129716 : Chain :=
  ⟨⟨612081102610, 835884417024⟩, 19,
    [⟨⟨452882037394, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨191059609492, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨254746146043, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r129716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 612081102610 835884417024 :=
  path (face J) hinv route13r129716 (by decide +kernel)

/-- Row (2,12), `t = 129728 + 177147z`: buyer `612137725714 + 835884417024z`. -/
def route13r129728 : Chain :=
  ⟨⟨612137725714, 835884417024⟩, 19,
    [⟨⟨509539424779, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨226461966571, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r129728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 612137725714 835884417024 :=
  path (face J) hinv route13r129728 (by decide +kernel)

/-- Row (2,12), `t = 129917 + 177147z`: buyer `613029539602 + 835884417024z`. -/
def route13r129917 : Chain :=
  ⟨⟨613029539602, 835884417024⟩, 19,
    [⟨⟨56697973867, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨47838915451, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r129917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 613029539602 835884417024 :=
  path (face J) hinv route13r129917 (by decide +kernel)

/-- Row (2,12), `t = 129971 + 177147z`: buyer `613284343570 + 835884417024z`. -/
def route13r129971 : Chain :=
  ⟨⟨613284343570, 835884417024⟩, 19,
    [⟨⟨382870396468, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨4486762459, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨113443080436, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r129971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 613284343570 835884417024 :=
  path (face J) hinv route13r129971 (by decide +kernel)

/-- Row (2,12), `t = 130030 + 177147z`: buyer `613562740498 + 835884417024z`. -/
def route13r130030 : Chain :=
  ⟨⟨613562740498, 835884417024⟩, 19,
    [⟨⟨17955196795, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨113494577275, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r130030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 613562740498 835884417024 :=
  path (face J) hinv route13r130030 (by decide +kernel)

/-- Row (2,12), `t = 130214 + 177147z`: buyer `614430961426 + 835884417024z`. -/
def route13r130214 : Chain :=
  ⟨⟨614430961426, 835884417024⟩, 19,
    [⟨⟨340965532756, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨113655177586, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r130214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 614430961426 835884417024 :=
  path (face J) hinv route13r130214 (by decide +kernel)

/-- Row (2,12), `t = 130276 + 177147z`: buyer `614723514130 + 835884417024z`. -/
def route13r130276 : Chain :=
  ⟨⟨614723514130, 835884417024⟩, 19,
    [⟨⟨431739971515, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨85281969682, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨454837171636, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r130276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 614723514130 835884417024 :=
  path (face J) hinv route13r130276 (by decide +kernel)

/-- Row (2,12), `t = 130646 + 177147z`: buyer `616469393170 + 835884417024z`. -/
def route13r130646 : Chain :=
  ⟨⟨616469393170, 835884417024⟩, 19,
    [⟨⟨520146050482, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨342096717556, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨456128956747, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r130646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 616469393170 835884417024 :=
  path (face J) hinv route13r130646 (by decide +kernel)

/-- Row (2,12), `t = 130682 + 177147z`: buyer `616639262482 + 835884417024z`. -/
def route13r130682 : Chain :=
  ⟨⟨616639262482, 835884417024⟩, 19,
    [⟨⟨228127321972, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨342190982962, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r130682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 616639262482 835884417024 :=
  path (face J) hinv route13r130682 (by decide +kernel)

/-- Row (2,12), `t = 130826 + 177147z`: buyer `617318739730 + 835884417024z`. -/
def route13r130826 : Chain :=
  ⟨⟨617318739730, 835884417024⟩, 19,
    [⟨⟨325172011051, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨32115754162, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨28936815922, 39182082048⟩, true, 13, 13⟩,
     ⟨⟨114189348178, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨114189348187, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r130826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 617318739730 835884417024 :=
  path (face J) hinv route13r130826 (by decide +kernel)

/-- Row (2,12), `t = 130871 + 177147z`: buyer `617531076370 + 835884417024z`. -/
def route13r130871 : Chain :=
  ⟨⟨617531076370, 835884417024⟩, 19,
    [⟨⟨325283859154, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨342685875988, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨5082560299, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨60990723595, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨228457250875, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r130871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 617531076370 835884417024 :=
  path (face J) hinv route13r130871 (by decide +kernel)

/-- Row (2,12), `t = 130919 + 177147z`: buyer `617757568786 + 835884417024z`. -/
def route13r130919 : Chain :=
  ⟨⟨617757568786, 835884417024⟩, 19,
    [⟨⟨128554336315, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1906659163, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨457082084683, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r130919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 617757568786 835884417024 :=
  path (face J) hinv route13r130919 (by decide +kernel)

/-- Row (2,12), `t = 130996 + 177147z`: buyer `618120900370 + 835884417024z`. -/
def route13r130996 : Chain :=
  ⟨⟨618120900370, 835884417024⟩, 19,
    [⟨⟨122097955627, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨228675457819, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r130996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 618120900370 835884417024 :=
  path (face J) hinv route13r130996 (by decide +kernel)

/-- Row (2,12), `t = 131144 + 177147z`: buyer `618819251986 + 835884417024z`. -/
def route13r131144 : Chain :=
  ⟨⟨618819251986, 835884417024⟩, 19,
    [⟨⟨386325812530, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨228933814834, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨108654134779, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r131144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 618819251986 835884417024 :=
  path (face J) hinv route13r131144 (by decide +kernel)

/-- Row (2,12), `t = 131251 + 177147z`: buyer `619324141330 + 835884417024z`. -/
def route13r131251 : Chain :=
  ⟨⟨619324141330, 835884417024⟩, 19,
    [⟨⟨128880337492, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨229120599988, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r131251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 619324141330 835884417024 :=
  path (face J) hinv route13r131251 (by decide +kernel)

/-- Row (2,12), `t = 131419 + 177147z`: buyer `620116864786 + 835884417024z`. -/
def route13r131419 : Chain :=
  ⟨⟨620116864786, 835884417024⟩, 19,
    [⟨⟨523223604658, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨458827740235, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨229413870514, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨458827740244, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r131419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 620116864786 835884417024 :=
  path (face J) hinv route13r131419 (by decide +kernel)

/-- Row (2,12), `t = 131428 + 177147z`: buyer `620159332114 + 835884417024z`. -/
def route13r131428 : Chain :=
  ⟨⟨620159332114, 835884417024⟩, 19,
    [⟨⟨96790604491, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨43018046443, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨179444251, 241864704⟩, false, 12, 12⟩,
     ⟨⟨458859162043, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r131428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 620159332114 835884417024 :=
  path (face J) hinv route13r131428 (by decide +kernel)

/-- Row (2,12), `t = 131627 + 177147z`: buyer `621098331922 + 835884417024z`. -/
def route13r131627 : Chain :=
  ⟨⟨621098331922, 835884417024⟩, 19,
    [⟨⟨57444241618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨459553932955, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r131627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 621098331922 835884417024 :=
  path (face J) hinv route13r131627 (by decide +kernel)

/-- Row (2,12), `t = 131664 + 177147z`: buyer `621272919826 + 835884417024z`. -/
def route13r131664 : Chain :=
  ⟨⟨621272919826, 835884417024⟩, 19,
    [⟨⟨552242595403, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨129285874900, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨2693455732, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨459683111467, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r131664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 621272919826 835884417024 :=
  path (face J) hinv route13r131664 (by decide +kernel)

/-- Row (2,12), `t = 132238 + 177147z`: buyer `623981391634 + 835884417024z`. -/
def route13r132238 : Chain :=
  ⟨⟨623981391634, 835884417024⟩, 19,
    [⟨⟨461687124043, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨180550171, 241864704⟩, false, 12, 12⟩,
     ⟨⟨519398014555, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r132238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 623981391634 835884417024 :=
  path (face J) hinv route13r132238 (by decide +kernel)

/-- Row (2,12), `t = 132320 + 177147z`: buyer `624368316178 + 835884417024z`. -/
def route13r132320 : Chain :=
  ⟨⟨624368316178, 835884417024⟩, 19,
    [⟨⟨230986705780, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨519720088114, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨115493352850, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨86620014667, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r132320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 624368316178 835884417024 :=
  path (face J) hinv route13r132320 (by decide +kernel)

/-- Row (2,12), `t = 132418 + 177147z`: buyer `624830738194 + 835884417024z`. -/
def route13r132418 : Chain :=
  ⟨⟨624830738194, 835884417024⟩, 19,
    [⟨⟨390078753778, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨97519688443, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨462315560050, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r132418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 624830738194 835884417024 :=
  path (face J) hinv route13r132418 (by decide +kernel)

/-- Row (2,12), `t = 132511 + 177147z`: buyer `625269567250 + 835884417024z`. -/
def route13r132511 : Chain :=
  ⟨⟨625269567250, 835884417024⟩, 19,
    [⟨⟨462640251979, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨41170012660, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨185265056980, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨173490095188, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨462640251988, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r132511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 625269567250 835884417024 :=
  path (face J) hinv route13r132511 (by decide +kernel)

/-- Row (2,12), `t = 132527 + 177147z`: buyer `625345064722 + 835884417024z`. -/
def route13r132527 : Chain :=
  ⟨⟨625345064722, 835884417024⟩, 19,
    [⟨⟨329399869483, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨23160928276, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨146399941675, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨20587492180, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨28918507060, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r132527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 625345064722 835884417024 :=
  path (face J) hinv route13r132527 (by decide +kernel)

/-- Row (2,12), `t = 132662 + 177147z`: buyer `625982074642 + 835884417024z`. -/
def route13r132662 : Chain :=
  ⟨⟨625982074642, 835884417024⟩, 19,
    [⟨⟨231583719979, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨390797527474, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨97699381867, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r132662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 625982074642 835884417024 :=
  path (face J) hinv route13r132662 (by decide +kernel)

/-- Row (2,12), `t = 132691 + 177147z`: buyer `626118913810 + 835884417024z`. -/
def route13r132691 : Chain :=
  ⟨⟨626118913810, 835884417024⟩, 19,
    [⟨⟨115817171995, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r132691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 626118913810 835884417024 :=
  path (face J) hinv route13r132691 (by decide +kernel)

/-- Row (2,12), `t = 133006 + 177147z`: buyer `627605270290 + 835884417024z`. -/
def route13r133006 : Chain :=
  ⟨⟨627605270290, 835884417024⟩, 19,
    [⟨⟨61985705707, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨464368450987, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r133006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 627605270290 835884417024 :=
  path (face J) hinv route13r133006 (by decide +kernel)

/-- Row (2,12), `t = 133094 + 177147z`: buyer `628020506386 + 835884417024z`. -/
def route13r133094 : Chain :=
  ⟨⟨628020506386, 835884417024⟩, 19,
    [⟨⟨522760147147, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨87126691186, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨464675686363, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r133094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628020506386 835884417024 :=
  path (face J) hinv route13r133094 (by decide +kernel)

/-- Row (2,12), `t = 133139 + 177147z`: buyer `628232843026 + 835884417024z`. -/
def route13r133139 : Chain :=
  ⟨⟨628232843026, 835884417024⟩, 19,
    [⟨⟨232416397684, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1815753106, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨147076001659, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r133139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628232843026 835884417024 :=
  path (face J) hinv route13r133139 (by decide +kernel)

/-- Row (2,12), `t = 133233 + 177147z`: buyer `628676390674 + 835884417024z`. -/
def route13r133233 : Chain :=
  ⟨⟨628676390674, 835884417024⟩, 19,
    [⟨⟨530445704626, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨220769761330, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨5821077682, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨32706631090, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨465160978612, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r133233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628676390674 835884417024 :=
  path (face J) hinv route13r133233 (by decide +kernel)

/-- Row (2,12), `t = 133256 + 177147z`: buyer `628784918290 + 835884417024z`. -/
def route13r133256 : Chain :=
  ⟨⟨628784918290, 835884417024⟩, 19,
    [⟨⟨73602624178, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨465241278763, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r133256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628784918290 835884417024 :=
  path (face J) hinv route13r133256 (by decide +kernel)

/-- Row (2,12), `t = 133264 + 177147z`: buyer `628822667026 + 835884417024z`. -/
def route13r133264 : Chain :=
  ⟨⟨628822667026, 835884417024⟩, 19,
    [⟨⟨124211884843, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨98142723604, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨383370004, 509607936⟩, true, 21, 21⟩,
     ⟨⟨232634604628, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r133264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628822667026 835884417024 :=
  path (face J) hinv route13r133264 (by decide +kernel)

/-- Row (2,12), `t = 133432 + 177147z`: buyer `629615390482 + 835884417024z`. -/
def route13r133432 : Chain :=
  ⟨⟨629615390482, 835884417024⟩, 19,
    [⟨⟨531237985714, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨165824629588, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨32755482388, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨465855749524, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r133432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 629615390482 835884417024 :=
  path (face J) hinv route13r133432 (by decide +kernel)

/-- Row (2,12), `t = 133663 + 177147z`: buyer `630705385234 + 835884417024z`. -/
def route13r133663 : Chain :=
  ⟨⟨630705385234, 835884417024⟩, 19,
    [⟨⟨466662242395, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨43749585163, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨147654850132, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r133663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 630705385234 835884417024 :=
  path (face J) hinv route13r133663 (by decide +kernel)

/-- Row (2,12), `t = 133685 + 177147z`: buyer `630809194258 + 835884417024z`. -/
def route13r133685 : Chain :=
  ⟨⟨630809194258, 835884417024⟩, 19,
    [⟨⟨233369525611, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9229947058, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨221518729396, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r133685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 630809194258 835884417024 :=
  path (face J) hinv route13r133685 (by decide +kernel)

/-- Row (2,12), `t = 133724 + 177147z`: buyer `630993219346 + 835884417024z`. -/
def route13r133724 : Chain :=
  ⟨⟨630993219346, 835884417024⟩, 19,
    [⟨⟨65654326738, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨41546878642, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨393925960747, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨116718803092, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r133724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 630993219346 835884417024 :=
  path (face J) hinv route13r133724 (by decide +kernel)

/-- Row (2,12), `t = 133754 + 177147z`: buyer `631134777106 + 835884417024z`. -/
def route13r133754 : Chain :=
  ⟨⟨631134777106, 835884417024⟩, 19,
    [⟨⟨110816531506, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨8208631963, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨233489975851, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r133754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 631134777106 835884417024 :=
  path (face J) hinv route13r133754 (by decide +kernel)

/-- Row (2,12), `t = 133810 + 177147z`: buyer `631399018258 + 835884417024z`. -/
def route13r133810 : Chain :=
  ⟨⟨631399018258, 835884417024⟩, 19,
    [⟨⟨262786199131, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨684339058, 905969664⟩, true, 25, 25⟩,
     ⟨⟨233587732564, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r133810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 631399018258 835884417024 :=
  path (face J) hinv route13r133810 (by decide +kernel)

/-- Row (2,12), `t = 133913 + 177147z`: buyer `631885033234 + 835884417024z`. -/
def route13r133913 : Chain :=
  ⟨⟨631885033234, 835884417024⟩, 19,
    [⟨⟨591724073179, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨2600349931, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨467535070171, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r133913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 631885033234 835884417024 :=
  path (face J) hinv route13r133913 (by decide +kernel)

/-- Row (2,12), `t = 133997 + 177147z`: buyer `632281394962 + 835884417024z`. -/
def route13r133997 : Chain :=
  ⟨⟨632281394962, 835884417024⟩, 19,
    [⟨⟨37005952699, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8223545044, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨116957085076, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r133997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 632281394962 835884417024 :=
  path (face J) hinv route13r133997 (by decide +kernel)

/-- Row (2,12), `t = 134080 + 177147z`: buyer `632673038098 + 835884417024z`. -/
def route13r134080 : Chain :=
  ⟨⟨632673038098, 835884417024⟩, 19,
    [⟨⟨468118119115, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨49371832891, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨526632884020, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r134080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 632673038098 835884417024 :=
  path (face J) hinv route13r134080 (by decide +kernel)

/-- Row (2,12), `t = 134149 + 177147z`: buyer `632998620946 + 835884417024z`. -/
def route13r134149 : Chain :=
  ⟨⟨632998620946, 835884417024⟩, 19,
    [⟨⟨592766884180, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨98794480690, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨234179509780, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨468359019595, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r134149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 632998620946 835884417024 :=
  path (face J) hinv route13r134149 (by decide +kernel)

/-- Row (2,12), `t = 134329 + 177147z`: buyer `633847967506 + 835884417024z`. -/
def route13r134329 : Chain :=
  ⟨⟨633847967506, 835884417024⟩, 19,
    [⟨⟨534809222578, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨395708165650, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨117246863899, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r134329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 633847967506 835884417024 :=
  path (face J) hinv route13r134329 (by decide +kernel)

/-- Row (2,12), `t = 134533 + 177147z`: buyer `634810560274 + 835884417024z`. -/
def route13r134533 : Chain :=
  ⟨⟨634810560274, 835884417024⟩, 19,
    [⟨⟨117424920763, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨167192904763, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r134533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 634810560274 835884417024 :=
  path (face J) hinv route13r134533 (by decide +kernel)

/-- Row (2,12), `t = 134561 + 177147z`: buyer `634942680850 + 835884417024z`. -/
def route13r134561 : Chain :=
  ⟨⟨634942680850, 835884417024⟩, 19,
    [⟨⟨469797439771, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨44043509899, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨396391589812, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r134561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 634942680850 835884417024 :=
  path (face J) hinv route13r134561 (by decide +kernel)

/-- Row (2,12), `t = 134575 + 177147z`: buyer `635008741138 + 835884417024z`. -/
def route13r134575 : Chain :=
  ⟨⟨635008741138, 835884417024⟩, 19,
    [⟨⟨99108207730, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨282226107250, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨55748366866, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2939855284, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨469846318132, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r134575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 635008741138 835884417024 :=
  path (face J) hinv route13r134575 (by decide +kernel)

/-- Row (2,12), `t = 134823 + 177147z`: buyer `636178951954 + 835884417024z`. -/
def route13r134823 : Chain :=
  ⟨⟨636178951954, 835884417024⟩, 19,
    [⟨⟨565492401739, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨235356081643, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r134823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 636178951954 835884417024 :=
  path (face J) hinv route13r134823 (by decide +kernel)

/-- Row (2,12), `t = 134857 + 177147z`: buyer `636339384082 + 835884417024z`. -/
def route13r134857 : Chain :=
  ⟨⟨636339384082, 835884417024⟩, 19,
    [⟨⟨335191115890, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨470830867867, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r134857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 636339384082 835884417024 :=
  path (face J) hinv route13r134857 (by decide +kernel)

/-- Row (2,12), `t = 135293 + 177147z`: buyer `638396690194 + 835884417024z`. -/
def route13r135293 : Chain :=
  ⟨⟨638396690194, 835884417024⟩, 19,
    [⟨⟨538647207346, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨118088269876, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨14761033714, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨199273955419, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r135293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 638396690194 835884417024 :=
  path (face J) hinv route13r135293 (by decide +kernel)

/-- Row (2,12), `t = 135332 + 177147z`: buyer `638580715282 + 835884417024z`. -/
def route13r135332 : Chain :=
  ⟨⟨638580715282, 835884417024⟩, 19,
    [⟨⟨354366930475, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨37374637195, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨118122310162, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r135332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 638580715282 835884417024 :=
  path (face J) hinv route13r135332 (by decide +kernel)

/-- Row (2,12), `t = 135445 + 177147z`: buyer `639113916178 + 835884417024z`. -/
def route13r135445 : Chain :=
  ⟨⟨639113916178, 835884417024⟩, 19,
    [⟨⟨66499278580, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨472883758804, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r135445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 639113916178 835884417024 :=
  path (face J) hinv route13r135445 (by decide +kernel)

/-- Row (2,12), `t = 135767 + 177147z`: buyer `640633302802 + 835884417024z`. -/
def route13r135767 : Chain :=
  ⟨⟨640633302802, 835884417024⟩, 19,
    [⟨⟨540534349234, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨149979081403, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3703187188, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨33328684756, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨237003980491, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r135767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 640633302802 835884417024 :=
  path (face J) hinv route13r135767 (by decide +kernel)

/-- Row (2,12), `t = 135841 + 177147z`: buyer `640982478610 + 835884417024z`. -/
def route13r135841 : Chain :=
  ⟨⟨640982478610, 835884417024⟩, 19,
    [⟨⟨63306911467, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨237133159003, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r135841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 640982478610 835884417024 :=
  path (face J) hinv route13r135841 (by decide +kernel)

/-- Row (2,12), `t = 135989 + 177147z`: buyer `641680830226 + 835884417024z`. -/
def route13r135989 : Chain :=
  ⟨⟨641680830226, 835884417024⟩, 19,
    [⟨⟨150224318731, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨237391516027, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r135989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 641680830226 835884417024 :=
  path (face J) hinv route13r135989 (by decide +kernel)

/-- Row (2,12), `t = 136000 + 177147z`: buyer `641732734738 + 835884417024z`. -/
def route13r136000 : Chain :=
  ⟨⟨641732734738, 835884417024⟩, 19,
    [⟨⟨56338676299, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7922626354, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨63381010834, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨474821436475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r136000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 641732734738 835884417024 :=
  path (face J) hinv route13r136000 (by decide +kernel)

/-- Row (2,12), `t = 136102 + 177147z`: buyer `642214031122 + 835884417024z`. -/
def route13r136102 : Chain :=
  ⟨⟨642214031122, 835884417024⟩, 19,
    [⟨⟨118794387547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨300698293492, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r136102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642214031122 835884417024 :=
  path (face J) hinv route13r136102 (by decide +kernel)

/-- Row (2,12), `t = 136127 + 177147z`: buyer `642331995922 + 835884417024z`. -/
def route13r136127 : Chain :=
  ⟨⟨642331995922, 835884417024⟩, 19,
    [⟨⟨541967621554, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨534672937099, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨33417058546, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨59408104123, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r136127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642331995922 835884417024 :=
  path (face J) hinv route13r136127 (by decide +kernel)

/-- Row (2,12), `t = 136190 + 177147z`: buyer `642629267218 + 835884417024z`. -/
def route13r136190 : Chain :=
  ⟨⟨642629267218, 835884417024⟩, 19,
    [⟨⟨475484785579, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨475484785588, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r136190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 642629267218 835884417024 :=
  path (face J) hinv route13r136190 (by decide +kernel)

/-- Row (2,12), `t = 136342 + 177147z`: buyer `643346493202 + 835884417024z`. -/
def route13r136342 : Chain :=
  ⟨⟨643346493202, 835884417024⟩, 19,
    [⟨⟨127080788779, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨100409512123, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨119003866219, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r136342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643346493202 835884417024 :=
  path (face J) hinv route13r136342 (by decide +kernel)

/-- Row (2,12), `t = 136354 + 177147z`: buyer `643403116306 + 835884417024z`. -/
def route13r136354 : Chain :=
  ⟨⟨643403116306, 835884417024⟩, 19,
    [⟨⟨542871379378, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨59507170075, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r136354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643403116306 835884417024 :=
  path (face J) hinv route13r136354 (by decide +kernel)

/-- Row (2,12), `t = 136389 + 177147z`: buyer `643568267026 + 835884417024z`. -/
def route13r136389 : Chain :=
  ⟨⟨643568267026, 835884417024⟩, 19,
    [⟨⟨572060681803, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨401776500628, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨89283666772, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨50222062603, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨476179556500, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r136389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643568267026 835884417024 :=
  path (face J) hinv route13r136389 (by decide +kernel)

/-- Row (2,12), `t = 136535 + 177147z`: buyer `644257181458 + 835884417024z`. -/
def route13r136535 : Chain :=
  ⟨⟨644257181458, 835884417024⟩, 19,
    [⟨⟨238344643954, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨127260677908, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨67034431099, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨603309880027, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r136535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 644257181458 835884417024 :=
  path (face J) hinv route13r136535 (by decide +kernel)

/-- Row (2,12), `t = 136589 + 177147z`: buyer `644511985426 + 835884417024z`. -/
def route13r136589 : Chain :=
  ⟨⟨644511985426, 835884417024⟩, 19,
    [⟨⟨190966514194, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨119219454676, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨29804863636, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨134121886516, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r136589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 644511985426 835884417024 :=
  path (face J) hinv route13r136589 (by decide +kernel)

/-- Row (2,12), `t = 136828 + 177147z`: buyer `645639728914 + 835884417024z`. -/
def route13r136828 : Chain :=
  ⟨⟨645639728914, 835884417024⟩, 19,
    [⟨⟨127533773611, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨25191856459, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨89571046258, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨59714030260, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r136828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 645639728914 835884417024 :=
  path (face J) hinv route13r136828 (by decide +kernel)

/-- Row (2,12), `t = 136861 + 177147z`: buyer `645795442450 + 835884417024z`. -/
def route13r136861 : Chain :=
  ⟨⟨645795442450, 835884417024⟩, 19,
    [⟨⟨544889904562, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨477827455339, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨477827455348, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r136861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 645795442450 835884417024 :=
  path (face J) hinv route13r136861 (by decide +kernel)

/-- Row (2,12), `t = 136984 + 177147z`: buyer `646375829266 + 835884417024z`. -/
def route13r136984 : Chain :=
  ⟨⟨646375829266, 835884417024⟩, 19,
    [⟨⟨538038997426, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨239128443307, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r136984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 646375829266 835884417024 :=
  path (face J) hinv route13r136984 (by decide +kernel)

/-- Row (2,12), `t = 137083 + 177147z`: buyer `646842969874 + 835884417024z`. -/
def route13r137083 : Chain :=
  ⟨⟨646842969874, 835884417024⟩, 19,
    [⟨⟨478602526411, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r137083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 646842969874 835884417024 :=
  path (face J) hinv route13r137083 (by decide +kernel)

/-- Row (2,12), `t = 137165 + 177147z`: buyer `647229894418 + 835884417024z`. -/
def route13r137165 : Chain :=
  ⟨⟨647229894418, 835884417024⟩, 19,
    [⟨⟨127847880379, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨21307980043, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨5992869394, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨239444406964, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r137165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 647229894418 835884417024 :=
  path (face J) hinv route13r137165 (by decide +kernel)

/-- Row (2,12), `t = 137333 + 177147z`: buyer `648022617874 + 835884417024z`. -/
def route13r137333 : Chain :=
  ⟨⟨648022617874, 835884417024⟩, 19,
    [⟨⟨67426221682, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9481812427, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨479475354196, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r137333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648022617874 835884417024 :=
  path (face J) hinv route13r137333 (by decide +kernel)

/-- Row (2,12), `t = 137342 + 177147z`: buyer `648065085202 + 835884417024z`. -/
def route13r137342 : Chain :=
  ⟨⟨648065085202, 835884417024⟩, 19,
    [⟨⟨303437881684, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨479506775995, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r137342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648065085202 835884417024 :=
  path (face J) hinv route13r137342 (by decide +kernel)

/-- Row (2,12), `t = 137504 + 177147z`: buyer `648829497106 + 835884417024z`. -/
def route13r137504 : Chain :=
  ⟨⟨648829497106, 835884417024⟩, 19,
    [⟨⟨547449888178, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨151897897810, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨202530530548, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨480072368395, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r137504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648829497106 835884417024 :=
  path (face J) hinv route13r137504 (by decide +kernel)

/-- Row (2,12), `t = 137513 + 177147z`: buyer `648871964434 + 835884417024z`. -/
def route13r137513 : Chain :=
  ⟨⟨648871964434, 835884417024⟩, 19,
    [⟨⟨547485719986, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨120025947547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨151907839867, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r137513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 648871964434 835884417024 :=
  path (face J) hinv route13r137513 (by decide +kernel)

/-- Row (2,12), `t = 137541 + 177147z`: buyer `649004085010 + 835884417024z`. -/
def route13r137541 : Chain :=
  ⟨⟨649004085010, 835884417024⟩, 19,
    [⟨⟨576892520011, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨480201546907, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r137541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 649004085010 835884417024 :=
  path (face J) hinv route13r137541 (by decide +kernel)

/-- Row (2,12), `t = 137731 + 177147z`: buyer `649900617490 + 835884417024z`. -/
def route13r137731 : Chain :=
  ⟨⟨649900617490, 835884417024⟩, 19,
    [⟨⟨304297317010, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨3008799154, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨480864896020, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r137731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 649900617490 835884417024 :=
  path (face J) hinv route13r137731 (by decide +kernel)

/-- Row (2,12), `t = 137828 + 177147z`: buyer `650358320914 + 835884417024z`. -/
def route13r137828 : Chain :=
  ⟨⟨650358320914, 835884417024⟩, 19,
    [⟨⟨481203553195, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r137828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 650358320914 835884417024 :=
  path (face J) hinv route13r137828 (by decide +kernel)

/-- Row (2,12), `t = 137939 + 177147z`: buyer `650882084626 + 835884417024z`. -/
def route13r137939 : Chain :=
  ⟨⟨650882084626, 835884417024⟩, 19,
    [⟨⟨171425734219, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨481591088731, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r137939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 650882084626 835884417024 :=
  path (face J) hinv route13r137939 (by decide +kernel)

/-- Row (2,12), `t = 137977 + 177147z`: buyer `651061391122 + 835884417024z`. -/
def route13r137977 : Chain :=
  ⟨⟨651061391122, 835884417024⟩, 19,
    [⟨⟨549333048754, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨120430939636, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨541939228372, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨57157652980, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨609681631924, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r137977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651061391122 835884417024 :=
  path (face J) hinv route13r137977 (by decide +kernel)

/-- Row (2,12), `t = 137981 + 177147z`: buyer `651080265490 + 835884417024z`. -/
def route13r137981 : Chain :=
  ⟨⟨651080265490, 835884417024⟩, 19,
    [⟨⟨481737723796, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨203233102228, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r137981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651080265490 835884417024 :=
  path (face J) hinv route13r137981 (by decide +kernel)

/-- Row (2,12), `t = 138178 + 177147z`: buyer `652009828114 + 835884417024z`. -/
def route13r138178 : Chain :=
  ⟨⟨652009828114, 835884417024⟩, 19,
    [⟨⟨241212756043, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨135682175179, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨171722753083, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r138178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 652009828114 835884417024 :=
  path (face J) hinv route13r138178 (by decide +kernel)

/-- Row (2,12), `t = 138203 + 177147z`: buyer `652127792914 + 835884417024z`. -/
def route13r138203 : Chain :=
  ⟨⟨652127792914, 835884417024⟩, 19,
    [⟨⟨550232825266, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨203560085332, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨1789102315, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨135706723570, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨482512794868, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 652127792914 835884417024 :=
  path (face J) hinv route13r138203 (by decide +kernel)

/-- Row (2,12), `t = 138212 + 177147z`: buyer `652170260242 + 835884417024z`. -/
def route13r138212 : Chain :=
  ⟨⟨652170260242, 835884417024⟩, 19,
    [⟨⟨482544216667, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r138212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 652170260242 835884417024 :=
  path (face J) hinv route13r138212 (by decide +kernel)

/-- Row (2,12), `t = 138332 + 177147z`: buyer `652736491282 + 835884417024z`. -/
def route13r138332 : Chain :=
  ⟨⟨652736491282, 835884417024⟩, 19,
    [⟨⟨57304712539, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨120740793499, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r138332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 652736491282 835884417024 :=
  path (face J) hinv route13r138332 (by decide +kernel)

/-- Row (2,12), `t = 138448 + 177147z`: buyer `653283847954 + 835884417024z`. -/
def route13r138448 : Chain :=
  ⟨⟨653283847954, 835884417024⟩, 19,
    [⟨⟨129043723051, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨38235177163, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨145174188466, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨483368166091, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 653283847954 835884417024 :=
  path (face J) hinv route13r138448 (by decide +kernel)

/-- Row (2,12), `t = 138476 + 177147z`: buyer `653415968530 + 835884417024z`. -/
def route13r138476 : Chain :=
  ⟨⟨653415968530, 835884417024⟩, 19,
    [⟨⟨551319723442, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨483465922795, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨6050147851, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨45324930187, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨483465922804, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 653415968530 835884417024 :=
  path (face J) hinv route13r138476 (by decide +kernel)

/-- Row (2,12), `t = 138605 + 177147z`: buyer `654024666898 + 835884417024z`. -/
def route13r138605 : Chain :=
  ⟨⟨654024666898, 835884417024⟩, 19,
    [⟨⟨387570172978, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨153114142411, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨483916301938, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 654024666898 835884417024 :=
  path (face J) hinv route13r138605 (by decide +kernel)

/-- Row (2,12), `t = 138675 + 177147z`: buyer `654354968338 + 835884417024z`. -/
def route13r138675 : Chain :=
  ⟨⟨654354968338, 835884417024⟩, 19,
    [⟨⟨581648860747, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨121040173396, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨484160693716, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 654354968338 835884417024 :=
  path (face J) hinv route13r138675 (by decide +kernel)

/-- Row (2,12), `t = 138920 + 177147z`: buyer `655511023378 + 835884417024z`. -/
def route13r138920 : Chain :=
  ⟨⟨655511023378, 835884417024⟩, 19,
    [⟨⟨553087425970, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨230193171442, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨485016064939, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r138920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 655511023378 835884417024 :=
  path (face J) hinv route13r138920 (by decide +kernel)

/-- Row (2,12), `t = 139046 + 177147z`: buyer `656105565970 + 835884417024z`. -/
def route13r139046 : Chain :=
  ⟨⟨656105565970, 835884417024⟩, 19,
    [⟨⟨121363992532, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨121363992370, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨614405212210, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r139046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656105565970 835884417024 :=
  path (face J) hinv route13r139046 (by decide +kernel)

/-- Row (2,12), `t = 139073 + 177147z`: buyer `656232967954 + 835884417024z`. -/
def route13r139073 : Chain :=
  ⟨⟨656232967954, 835884417024⟩, 19,
    [⟨⟨230446693819, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨121387558834, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨485550235540, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656232967954 835884417024 :=
  path (face J) hinv route13r139073 (by decide +kernel)

/-- Row (2,12), `t = 139088 + 177147z`: buyer `656303746834 + 835884417024z`. -/
def route13r139088 : Chain :=
  ⟨⟨656303746834, 835884417024⟩, 19,
    [⟨⟨182100976948, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨485602605172, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨51215899762, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨273151465426, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r139088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656303746834 835884417024 :=
  path (face J) hinv route13r139088 (by decide +kernel)

/-- Row (2,12), `t = 139115 + 177147z`: buyer `656431148818 + 835884417024z`. -/
def route13r139115 : Chain :=
  ⟨⟨656431148818, 835884417024⟩, 19,
    [⟨⟨172887216148, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨3794506795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨121424217652, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r139115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656431148818 835884417024 :=
  path (face J) hinv route13r139115 (by decide +kernel)

/-- Row (2,12), `t = 139147 + 177147z`: buyer `656582143762 + 835884417024z`. -/
def route13r139147 : Chain :=
  ⟨⟨656582143762, 835884417024⟩, 19,
    [⟨⟨553991183794, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨485808592555, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨485808592564, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656582143762 835884417024 :=
  path (face J) hinv route13r139147 (by decide +kernel)

/-- Row (2,12), `t = 139150 + 177147z`: buyer `656596299538 + 835884417024z`. -/
def route13r139150 : Chain :=
  ⟨⟨656596299538, 835884417024⟩, 19,
    [⟨⟨242909533243, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨172930712635, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r139150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656596299538 835884417024 :=
  path (face J) hinv route13r139150 (by decide +kernel)

/-- Row (2,12), `t = 139163 + 177147z`: buyer `656657641234 + 835884417024z`. -/
def route13r139163 : Chain :=
  ⟨⟨656657641234, 835884417024⟩, 19,
    [⟨⟨242932226770, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨273298755115, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨115297912315, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r139163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656657641234 835884417024 :=
  path (face J) hinv route13r139163 (by decide +kernel)

/-- Row (2,12), `t = 139193 + 177147z`: buyer `656799198994 + 835884417024z`. -/
def route13r139193 : Chain :=
  ⟨⟨656799198994, 835884417024⟩, 19,
    [⟨⟨307527379867, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨485969192875, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 656799198994 835884417024 :=
  path (face J) hinv route13r139193 (by decide +kernel)

/-- Row (2,12), `t = 139270 + 177147z`: buyer `657162530578 + 835884417024z`. -/
def route13r139270 : Chain :=
  ⟨⟨657162530578, 835884417024⟩, 19,
    [⟨⟨307697499442, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨146036117899, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨76924374859, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨243119011915, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r139270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657162530578 835884417024 :=
  path (face J) hinv route13r139270 (by decide +kernel)

/-- Row (2,12), `t = 139346 + 177147z`: buyer `657521143570 + 835884417024z`. -/
def route13r139346 : Chain :=
  ⟨⟨657521143570, 835884417024⟩, 19,
    [⟨⟨173174292955, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨121625840683, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨486503363476, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657521143570 835884417024 :=
  path (face J) hinv route13r139346 (by decide +kernel)

/-- Row (2,12), `t = 139594 + 177147z`: buyer `658691354386 + 835884417024z`. -/
def route13r139594 : Chain :=
  ⟨⟨658691354386, 835884417024⟩, 19,
    [⟨⟨308413327339, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨243684604315, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r139594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 658691354386 835884417024 :=
  path (face J) hinv route13r139594 (by decide +kernel)

/-- Row (2,12), `t = 139790 + 177147z`: buyer `659616198418 + 835884417024z`. -/
def route13r139790 : Chain :=
  ⟨⟨659616198418, 835884417024⟩, 19,
    [⟨⟨231634769266, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨488053505611, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 659616198418 835884417024 :=
  path (face J) hinv route13r139790 (by decide +kernel)

/-- Row (2,12), `t = 139818 + 177147z`: buyer `659748318994 + 835884417024z`. -/
def route13r139818 : Chain :=
  ⟨⟨659748318994, 835884417024⟩, 19,
    [⟨⟨586442950219, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨1608896980, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨488151262324, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 659748318994 835884417024 :=
  path (face J) hinv route13r139818 (by decide +kernel)

/-- Row (2,12), `t = 139864 + 177147z`: buyer `659965374226 + 835884417024z`. -/
def route13r139864 : Chain :=
  ⟨⟨659965374226, 835884417024⟩, 19,
    [⟨⟨130363530706, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨586635888178, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨146658972043, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨244155931282, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨3055395250, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨488311862635, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r139864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 659965374226 835884417024 :=
  path (face J) hinv route13r139864 (by decide +kernel)

/-- Row (2,12), `t = 139892 + 177147z`: buyer `660097494802 + 835884417024z`. -/
def route13r139892 : Chain :=
  ⟨⟨660097494802, 835884417024⟩, 19,
    [⟨⟨488409619339, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨115901892091, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r139892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 660097494802 835884417024 :=
  path (face J) hinv route13r139892 (by decide +kernel)

/-- Row (2,12), `t = 140017 + 177147z`: buyer `660687318802 + 835884417024z`. -/
def route13r140017 : Chain :=
  ⟨⟨660687318802, 835884417024⟩, 19,
    [⟨⟨137487946843, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨366634524907, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨29001363787, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨488846033236, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r140017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 660687318802 835884417024 :=
  path (face J) hinv route13r140017 (by decide +kernel)

/-- Row (2,12), `t = 140063 + 177147z`: buyer `660904374034 + 835884417024z`. -/
def route13r140063 : Chain :=
  ⟨⟨660904374034, 835884417024⟩, 19,
    [⟨⟨21758168692, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨489006633547, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r140063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 660904374034 835884417024 :=
  path (face J) hinv route13r140063 (by decide +kernel)

/-- Row (2,12), `t = 140072 + 177147z`: buyer `660946841362 + 835884417024z`. -/
def route13r140072 : Chain :=
  ⟨⟨660946841362, 835884417024⟩, 19,
    [⟨⟨557673897394, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨309469394395, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨122259513835, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r140072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 660946841362 835884417024 :=
  path (face J) hinv route13r140072 (by decide +kernel)

/-- Row (2,12), `t = 140489 + 177147z`: buyer `662914494226 + 835884417024z`. -/
def route13r140489 : Chain :=
  ⟨⟨662914494226, 835884417024⟩, 19,
    [⟨⟨490493932075, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨68975709490, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨490493932084, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r140489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 662914494226 835884417024 :=
  path (face J) hinv route13r140489 (by decide +kernel)

/-- Row (2,12), `t = 140561 + 177147z`: buyer `663254232850 + 835884417024z`. -/
def route13r140561 : Chain :=
  ⟨⟨663254232850, 835884417024⟩, 19,
    [⟨⟨174684242395, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨245372653243, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨155274882130, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r140561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 663254232850 835884417024 :=
  path (face J) hinv route13r140561 (by decide +kernel)

/-- Row (2,12), `t = 140663 + 177147z`: buyer `663735529234 + 835884417024z`. -/
def route13r140663 : Chain :=
  ⟨⟨663735529234, 835884417024⟩, 19,
    [⟨⟨245550710107, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r140663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 663735529234 835884417024 :=
  path (face J) hinv route13r140663 (by decide +kernel)

/-- Row (2,12), `t = 140987 + 177147z`: buyer `665264353042 + 835884417024z`. -/
def route13r140987 : Chain :=
  ⟨⟨665264353042, 835884417024⟩, 19,
    [⟨⟨246116302507, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r140987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 665264353042 835884417024 :=
  path (face J) hinv route13r140987 (by decide +kernel)

/-- Row (2,12), `t = 141035 + 177147z`: buyer `665490845458 + 835884417024z`. -/
def route13r141035 : Chain :=
  ⟨⟨665490845458, 835884417024⟩, 19,
    [⟨⟨17310944107, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨492400187956, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r141035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 665490845458 835884417024 :=
  path (face J) hinv route13r141035 (by decide +kernel)

/-- Row (2,12), `t = 141086 + 177147z`: buyer `665731493650 + 835884417024z`. -/
def route13r141086 : Chain :=
  ⟨⟨665731493650, 835884417024⟩, 19,
    [⟨⟨561710947762, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨175336689682, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨369433682866, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨541162612, 679477248⟩, true, 23, 23⟩,
     ⟨⟨492578244820, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r141086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 665731493650 835884417024 :=
  path (face J) hinv route13r141086 (by decide +kernel)

/-- Row (2,12), `t = 141206 + 177147z`: buyer `666297724690 + 835884417024z`. -/
def route13r141206 : Chain :=
  ⟨⟨666297724690, 835884417024⟩, 19,
    [⟨⟨492997202155, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r141206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 666297724690 835884417024 :=
  path (face J) hinv route13r141206 (by decide +kernel)

/-- Row (2,12), `t = 141207 + 177147z`: buyer `666302443282 + 835884417024z`. -/
def route13r141207 : Chain :=
  ⟨⟨666302443282, 835884417024⟩, 19,
    [⟨⟨123250173364, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨23109407506, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨467965502002, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r141207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 666302443282 835884417024 :=
  path (face J) hinv route13r141207 (by decide +kernel)

/-- Row (2,12), `t = 141362 + 177147z`: buyer `667033825042 + 835884417024z`. -/
def route13r141362 : Chain :=
  ⟨⟨667033825042, 835884417024⟩, 19,
    [⟨⟨562809789874, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨246770923339, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨185078192500, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨185078192491, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨277617288763, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r141362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 667033825042 835884417024 :=
  path (face J) hinv route13r141362 (by decide +kernel)

/-- Row (2,12), `t = 141449 + 177147z`: buyer `667444342546 + 835884417024z`. -/
def route13r141449 : Chain :=
  ⟨⟨667444342546, 835884417024⟩, 19,
    [⟨⟨555576289588, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨19531978930, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨87893905195, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨246922795378, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r141449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 667444342546 835884417024 :=
  path (face J) hinv route13r141449 (by decide +kernel)

/-- Row (2,12), `t = 141755 + 177147z`: buyer `668888231698 + 835884417024z`. -/
def route13r141755 : Chain :=
  ⟨⟨668888231698, 835884417024⟩, 19,
    [⟨⟨352336187890, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨247456965979, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r141755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 668888231698 835884417024 :=
  path (face J) hinv route13r141755 (by decide +kernel)

/-- Row (2,12), `t = 141862 + 177147z`: buyer `669393121042 + 835884417024z`. -/
def route13r141862 : Chain :=
  ⟨⟨669393121042, 835884417024⟩, 19,
    [⟨⟨44075267227, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨148754026891, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨185732813332, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨247643751124, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r141862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 669393121042 835884417024 :=
  path (face J) hinv route13r141862 (by decide +kernel)

/-- Row (2,12), `t = 141877 + 177147z`: buyer `669463899922 + 835884417024z`. -/
def route13r141877 : Chain :=
  ⟨⟨669463899922, 835884417024⟩, 19,
    [⟨⟨61917483988, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15479370964, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨495339871915, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r141877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 669463899922 835884417024 :=
  path (face J) hinv route13r141877 (by decide +kernel)

/-- Row (2,12), `t = 141914 + 177147z`: buyer `669638487826 + 835884417024z`. -/
def route13r141914 : Chain :=
  ⟨⟨669638487826, 835884417024⟩, 19,
    [⟨⟨117577128178, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨495469050427, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r141914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 669638487826 835884417024 :=
  path (face J) hinv route13r141914 (by decide +kernel)

/-- Row (2,12), `t = 142018 + 177147z`: buyer `670129221394 + 835884417024z`. -/
def route13r142018 : Chain :=
  ⟨⟨670129221394, 835884417024⟩, 19,
    [⟨⟨61979018347, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨470653170580, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r142018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670129221394 835884417024 :=
  path (face J) hinv route13r142018 (by decide +kernel)

/-- Row (2,12), `t = 142028 + 177147z`: buyer `670176407314 + 835884417024z`. -/
def route13r142028 : Chain :=
  ⟨⟨670176407314, 835884417024⟩, 19,
    [⟨⟨78447718459, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨470686310731, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨185950147474, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨5810942098, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨247933529947, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r142028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670176407314 835884417024 :=
  path (face J) hinv route13r142028 (by decide +kernel)

/-- Row (2,12), `t = 142066 + 177147z`: buyer `670355713810 + 835884417024z`. -/
def route13r142066 : Chain :=
  ⟨⟨670355713810, 835884417024⟩, 19,
    [⟨⟨247999864852, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨69749961931, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨176554591291, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r142066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670355713810 835884417024 :=
  path (face J) hinv route13r142066 (by decide +kernel)

/-- Row (2,12), `t = 142097 + 177147z`: buyer `670501990162 + 835884417024z`. -/
def route13r142097 : Chain :=
  ⟨⟨670501990162, 835884417024⟩, 19,
    [⟨⟨248053980178, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨117728744500, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r142097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670501990162 835884417024 :=
  path (face J) hinv route13r142097 (by decide +kernel)

/-- Row (2,12), `t = 142104 + 177147z`: buyer `670535020306 + 835884417024z`. -/
def route13r142104 : Chain :=
  ⟨⟨670535020306, 835884417024⟩, 19,
    [⟨⟨596031129163, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨279074474740, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨496132399540, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r142104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670535020306 835884417024 :=
  path (face J) hinv route13r142104 (by decide +kernel)

/-- Row (2,12), `t = 142113 + 177147z`: buyer `670577487634 + 835884417024z`. -/
def route13r142113 : Chain :=
  ⟨⟨670577487634, 835884417024⟩, 19,
    [⟨⟨596068877899, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨496163821339, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r142113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670577487634 835884417024 :=
  path (face J) hinv route13r142113 (by decide +kernel)

/-- Row (2,12), `t = 142136 + 177147z`: buyer `670686015250 + 835884417024z`. -/
def route13r142136 : Chain :=
  ⟨⟨670686015250, 835884417024⟩, 19,
    [⟨⟨62030515186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨209352988756, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r142136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670686015250 835884417024 :=
  path (face J) hinv route13r142136 (by decide +kernel)

/-- Row (2,12), `t = 142229 + 177147z`: buyer `671124844306 + 835884417024z`. -/
def route13r142229 : Chain :=
  ⟨⟨671124844306, 835884417024⟩, 19,
    [⟨⟨566261587378, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨496568813419, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨209489967892, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨186213305044, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨186213305035, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r142229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 671124844306 835884417024 :=
  path (face J) hinv route13r142229 (by decide +kernel)

/-- Row (2,12), `t = 142386 + 177147z`: buyer `671865663250 + 835884417024z`. -/
def route13r142386 : Chain :=
  ⟨⟨671865663250, 835884417024⟩, 19,
    [⟨⟨497116949275, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r142386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 671865663250 835884417024 :=
  path (face J) hinv route13r142386 (by decide +kernel)

/-- Row (2,12), `t = 142510 + 177147z`: buyer `672450768658 + 835884417024z`. -/
def route13r142510 : Chain :=
  ⟨⟨672450768658, 835884417024⟩, 19,
    [⟨⟨248774935915, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨149433504139, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨29517729211, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨373162403890, 463856467968⟩, false, 34, 34⟩], 19⟩

theorem row13r142510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 672450768658 835884417024 :=
  path (face J) hinv route13r142510 (by decide +kernel)

/-- Row (2,12), `t = 142699 + 177147z`: buyer `673342582546 + 835884417024z`. -/
def route13r142699 : Chain :=
  ⟨⟨673342582546, 835884417024⟩, 19,
    [⟨⟨249104864818, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5541914260, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨249104864827, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r142699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673342582546 835884417024 :=
  path (face J) hinv route13r142699 (by decide +kernel)

/-- Row (2,12), `t = 142705 + 177147z`: buyer `673370894098 + 835884417024z`. -/
def route13r142705 : Chain :=
  ⟨⟨673370894098, 835884417024⟩, 19,
    [⟨⟨177348712843, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨498230677522, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r142705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673370894098 835884417024 :=
  path (face J) hinv route13r142705 (by decide +kernel)

/-- Row (2,12), `t = 142742 + 177147z`: buyer `673545482002 + 835884417024z`. -/
def route13r142742 : Chain :=
  ⟨⟨673545482002, 835884417024⟩, 19,
    [⟨⟨473052519595, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨657759259, 816293376⟩, false, 9, 9⟩,
     ⟨⟨11680309108, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨62294982004, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r142742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673545482002 835884417024 :=
  path (face J) hinv route13r142742 (by decide +kernel)

/-- Row (2,12), `t = 142775 + 177147z`: buyer `673701195538 + 835884417024z`. -/
def route13r142775 : Chain :=
  ⟨⟨673701195538, 835884417024⟩, 19,
    [⟨⟨498475069291, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨186928150987, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨498475069300, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r142775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 673701195538 835884417024 :=
  path (face J) hinv route13r142775 (by decide +kernel)

/-- Row (2,12), `t = 142868 + 177147z`: buyer `674140024594 + 835884417024z`. -/
def route13r142868 : Chain :=
  ⟨⟨674140024594, 835884417024⟩, 19,
    [⟨⟨568805645746, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨561149731378, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨280574865172, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨124699940308, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r142868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 674140024594 835884417024 :=
  path (face J) hinv route13r142868 (by decide +kernel)

/-- Row (2,12), `t = 142931 + 177147z`: buyer `674437295890 + 835884417024z`. -/
def route13r142931 : Chain :=
  ⟨⟨674437295890, 835884417024⟩, 19,
    [⟨⟨569056468402, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨78946478164, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨93566196370, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨249509856916, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r142931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 674437295890 835884417024 :=
  path (face J) hinv route13r142931 (by decide +kernel)

/-- Row (2,12), `t = 142949 + 177147z`: buyer `674522230546 + 835884417024z`. -/
def route13r142949 : Chain :=
  ⟨⟨674522230546, 835884417024⟩, 19,
    [⟨⟨249541278715, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r142949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 674522230546 835884417024 :=
  path (face J) hinv route13r142949 (by decide +kernel)

/-- Row (2,12), `t = 143042 + 177147z`: buyer `674961059602 + 835884417024z`. -/
def route13r143042 : Chain :=
  ⟨⟨674961059602, 835884417024⟩, 19,
    [⟨⟨177767521867, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨124851812338, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨105343716619, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨561833155540, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r143042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 674961059602 835884417024 :=
  path (face J) hinv route13r143042 (by decide +kernel)

/-- Row (2,12), `t = 143204 + 177147z`: buyer `675725471506 + 835884417024z`. -/
def route13r143204 : Chain :=
  ⟨⟨675725471506, 835884417024⟩, 19,
    [⟨⟨140617361746, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4943579122, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨249986420884, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r143204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675725471506 835884417024 :=
  path (face J) hinv route13r143204 (by decide +kernel)

/-- Row (2,12), `t = 143219 + 177147z`: buyer `675796250386 + 835884417024z`. -/
def route13r143219 : Chain :=
  ⟨⟨675796250386, 835884417024⟩, 19,
    [⟨⟨355974979627, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨13184258482, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17579011339, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨500025211435, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r143219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675796250386 835884417024 :=
  path (face J) hinv route13r143219 (by decide +kernel)

/-- Row (2,12), `t = 143247 + 177147z`: buyer `675928370962 + 835884417024z`. -/
def route13r143247 : Chain :=
  ⟨⟨675928370962, 835884417024⟩, 19,
    [⟨⟨570314562994, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨500122968139, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨39560508244, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨500122968148, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r143247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675928370962 835884417024 :=
  path (face J) hinv route13r143247 (by decide +kernel)

/-- Row (2,12), `t = 143302 + 177147z`: buyer `676187893522 + 835884417024z`. -/
def route13r143302 : Chain :=
  ⟨⟨676187893522, 835884417024⟩, 19,
    [⟨⟨125078747563, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨118727092459, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨26383798324, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨500314990258, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r143302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 676187893522 835884417024 :=
  path (face J) hinv route13r143302 (by decide +kernel)

/-- Row (2,12), `t = 143446 + 177147z`: buyer `676867370770 + 835884417024z`. -/
def route13r143446 : Chain :=
  ⟨⟨676867370770, 835884417024⟩, 19,
    [⟨⟨140854989106, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨281709978283, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨500817739060, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r143446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 676867370770 835884417024 :=
  path (face J) hinv route13r143446 (by decide +kernel)

/-- Row (2,12), `t = 143617 + 177147z`: buyer `677674250002 + 835884417024z`. -/
def route13r143617 : Chain :=
  ⟨⟨677674250002, 835884417024⟩, 19,
    [⟨⟨66930790123, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨501414753259, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r143617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 677674250002 835884417024 :=
  path (face J) hinv route13r143617 (by decide +kernel)

/-- Row (2,12), `t = 143710 + 177147z`: buyer `678113079058 + 835884417024z`. -/
def route13r143710 : Chain :=
  ⟨⟨678113079058, 835884417024⟩, 19,
    [⟨⟨125434861291, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨47038072978, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨423342656884, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r143710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 678113079058 835884417024 :=
  path (face J) hinv route13r143710 (by decide +kernel)

/-- Row (2,12), `t = 143773 + 177147z`: buyer `678410350354 + 835884417024z`. -/
def route13r143773 : Chain :=
  ⟨⟨678410350354, 835884417024⟩, 19,
    [⟨⟨250979698891, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨59558658994, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨501959397835, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨635292362836, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r143773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 678410350354 835884417024 :=
  path (face J) hinv route13r143773 (by decide +kernel)

/-- Row (2,12), `t = 143797 + 177147z`: buyer `678523596562 + 835884417024z`. -/
def route13r143797 : Chain :=
  ⟨⟨678523596562, 835884417024⟩, 19,
    [⟨⟨44676450802, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨502043189266, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r143797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 678523596562 835884417024 :=
  path (face J) hinv route13r143797 (by decide +kernel)

/-- Row (2,12), `t = 144163 + 177147z`: buyer `680250601234 + 835884417024z`. -/
def route13r144163 : Chain :=
  ⟨⟨680250601234, 835884417024⟩, 19,
    [⟨⟨159253913044, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6635579698, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨503321009131, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r144163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 680250601234 835884417024 :=
  path (face J) hinv route13r144163 (by decide +kernel)

/-- Row (2,12), `t = 144314 + 177147z`: buyer `680963108626 + 835884417024z`. -/
def route13r144314 : Chain :=
  ⟨⟨680963108626, 835884417024⟩, 19,
    [⟨⟨67255615666, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨251924098555, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r144314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 680963108626 835884417024 :=
  path (face J) hinv route13r144314 (by decide +kernel)

/-- Row (2,12), `t = 144339 + 177147z`: buyer `681081073426 + 835884417024z`. -/
def route13r144339 : Chain :=
  ⟨⟨681081073426, 835884417024⟩, 19,
    [⟨⟨503935479883, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨35432963506, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨503935479892, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r144339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 681081073426 835884417024 :=
  path (face J) hinv route13r144339 (by decide +kernel)

/-- Row (2,12), `t = 144362 + 177147z`: buyer `681189601042 + 835884417024z`. -/
def route13r144362 : Chain :=
  ⟨⟨681189601042, 835884417024⟩, 19,
    [⟨⟨574753725874, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨212631657202, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨239210614450, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨2803249387, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨504015780043, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r144362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 681189601042 835884417024 :=
  path (face J) hinv route13r144362 (by decide +kernel)

/-- Row (2,12), `t = 144421 + 177147z`: buyer `681467997970 + 835884417024z`. -/
def route13r144421 : Chain :=
  ⟨⟨681467997970, 835884417024⟩, 19,
    [⟨⟨119654188939, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨19942364827, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨358962566932, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨252110883700, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r144421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 681467997970 835884417024 :=
  path (face J) hinv route13r144421 (by decide +kernel)

/-- Row (2,12), `t = 144575 + 177147z`: buyer `682194661138 + 835884417024z`. -/
def route13r144575 : Chain :=
  ⟨⟨682194661138, 835884417024⟩, 19,
    [⟨⟨504759429307, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨106472692018, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨638836152724, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r144575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 682194661138 835884417024 :=
  path (face J) hinv route13r144575 (by decide +kernel)

/-- Row (2,12), `t = 144580 + 177147z`: buyer `682218254098 + 835884417024z`. -/
def route13r144580 : Chain :=
  ⟨⟨682218254098, 835884417024⟩, 19,
    [⟨⟨504776885851, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨16844895163, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨425905497451, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r144580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 682218254098 835884417024 :=
  path (face J) hinv route13r144580 (by decide +kernel)

/-- Row (2,12), `t = 144589 + 177147z`: buyer `682260721426 + 835884417024z`. -/
def route13r144589 : Chain :=
  ⟨⟨682260721426, 835884417024⟩, 19,
    [⟨⟨159724503595, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨303226987348, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨504808307668, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r144589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 682260721426 835884417024 :=
  path (face J) hinv route13r144589 (by decide +kernel)

/-- Row (2,12), `t = 144679 + 177147z`: buyer `682685394706 + 835884417024z`. -/
def route13r144679 : Chain :=
  ⟨⟨682685394706, 835884417024⟩, 19,
    [⟨⟨359603829307, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨7892539435, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨119867943124, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨252561262834, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r144679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 682685394706 835884417024 :=
  path (face J) hinv route13r144679 (by decide +kernel)

/-- Row (2,12), `t = 144940 + 177147z`: buyer `683916947218 + 835884417024z`. -/
def route13r144940 : Chain :=
  ⟨⟨683916947218, 835884417024⟩, 19,
    [⟨⟨284643988786, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨80056121842, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨126508439467, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r144940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 683916947218 835884417024 :=
  path (face J) hinv route13r144940 (by decide +kernel)

/-- Row (2,12), `t = 144983 + 177147z`: buyer `684119846674 + 835884417024z`. -/
def route13r144983 : Chain :=
  ⟨⟨684119846674, 835884417024⟩, 19,
    [⟨⟨577226120626, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨126545971060, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨379637914546, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨569456869780, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r144983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 684119846674 835884417024 :=
  path (face J) hinv route13r144983 (by decide +kernel)

/-- Row (2,12), `t = 145029 + 177147z`: buyer `684336901906 + 835884417024z`. -/
def route13r145029 : Chain :=
  ⟨⟨684336901906, 835884417024⟩, 19,
    [⟨⟨569637545131, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨71204693140, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨126586121140, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r145029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 684336901906 835884417024 :=
  path (face J) hinv route13r145029 (by decide +kernel)

/-- Row (2,12), `t = 145061 + 177147z`: buyer `684487896850 + 835884417024z`. -/
def route13r145061 : Chain :=
  ⟨⟨684487896850, 835884417024⟩, 19,
    [⟨⟨577536662962, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨240368863636, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨379842154930, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨506456206516, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r145061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 684487896850 835884417024 :=
  path (face J) hinv route13r145061 (by decide +kernel)

/-- Row (2,12), `t = 145190 + 177147z`: buyer `685096595218 + 835884417024z`. -/
def route13r145190 : Chain :=
  ⟨⟨685096595218, 835884417024⟩, 19,
    [⟨⟨180436963348, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨17820934651, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨506906585650, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r145190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 685096595218 835884417024 :=
  path (face J) hinv route13r145190 (by decide +kernel)

/-- Row (2,12), `t = 145426 + 177147z`: buyer `686210182930 + 835884417024z`. -/
def route13r145426 : Chain :=
  ⟨⟨686210182930, 835884417024⟩, 19,
    [⟨⟨71399606491, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2510142418, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨63466316884, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r145426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 686210182930 835884417024 :=
  path (face J) hinv route13r145426 (by decide +kernel)

/-- Row (2,12), `t = 145623 + 177147z`: buyer `687139745554 + 835884417024z`. -/
def route13r145623 : Chain :=
  ⟨⟨687139745554, 835884417024⟩, 19,
    [⟨⟨610790884939, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨285985306891, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨241300102699, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨254209161682, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r145623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 687139745554 835884417024 :=
  path (face J) hinv route13r145623 (by decide +kernel)

/-- Row (2,12), `t = 145658 + 177147z`: buyer `687304896274 + 835884417024z`. -/
def route13r145658 : Chain :=
  ⟨⟨687304896274, 835884417024⟩, 19,
    [⟨⟨482716196011, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨15891891220, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨508540519252, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r145658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 687304896274 835884417024 :=
  path (face J) hinv route13r145658 (by decide +kernel)

/-- Row (2,12), `t = 145667 + 177147z`: buyer `687347363602 + 835884417024z`. -/
def route13r145667 : Chain :=
  ⟨⟨687347363602, 835884417024⟩, 19,
    [⟨⟨643661362891, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨508571941051, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r145667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 687347363602 835884417024 :=
  path (face J) hinv route13r145667 (by decide +kernel)

/-- Row (2,12), `t = 145931 + 177147z`: buyer `688593071890 + 835884417024z`. -/
def route13r145931 : Chain :=
  ⟨⟨688593071890, 835884417024⟩, 19,
    [⟨⟨509493647179, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨382120235506, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨15921676468, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨509493647188, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r145931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 688593071890 835884417024 :=
  path (face J) hinv route13r145931 (by decide +kernel)

/-- Row (2,12), `t = 145999 + 177147z`: buyer `688913936146 + 835884417024z`. -/
def route13r145999 : Chain :=
  ⟨⟨688913936146, 835884417024⟩, 19,
    [⟨⟨127432764082, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨573447438388, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r145999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 688913936146 835884417024 :=
  path (face J) hinv route13r145999 (by decide +kernel)

/-- Row (2,12), `t = 146036 + 177147z`: buyer `689088524050 + 835884417024z`. -/
def route13r146036 : Chain :=
  ⟨⟨689088524050, 835884417024⟩, 19,
    [⟨⟨120992223700, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨254930117563, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨254930117428, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r146036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 689088524050 835884417024 :=
  path (face J) hinv route13r146036 (by decide +kernel)

/-- Row (2,12), `t = 146056 + 177147z`: buyer `689182895890 + 835884417024z`. -/
def route13r146056 : Chain :=
  ⟨⟨689182895890, 835884417024⟩, 19,
    [⟨⟨581498068402, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨509930061067, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨47805943060, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨95611886452, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r146056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 689182895890 835884417024 :=
  path (face J) hinv route13r146056 (by decide +kernel)

/-- Row (2,12), `t = 146121 + 177147z`: buyer `689489604370 + 835884417024z`. -/
def route13r146121 : Chain :=
  ⟨⟨689489604370, 835884417024⟩, 19,
    [⟨⟨322833724219, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨430444965682, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨127539249076, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r146121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 689489604370 835884417024 :=
  path (face J) hinv route13r146121 (by decide +kernel)

/-- Row (2,12), `t = 146378 + 177147z`: buyer `690702282514 + 835884417024z`. -/
def route13r146378 : Chain :=
  ⟨⟨690702282514, 835884417024⟩, 19,
    [⟨⟨255527131627, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r146378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 690702282514 835884417024 :=
  path (face J) hinv route13r146378 (by decide +kernel)

/-- Row (2,12), `t = 146805 + 177147z`: buyer `692717121298 + 835884417024z`. -/
def route13r146805 : Chain :=
  ⟨⟨692717121298, 835884417024⟩, 19,
    [⟨⟨128136263275, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨243258687316, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨192204394930, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨108114972148, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨288306592372, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r146805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 692717121298 835884417024 :=
  path (face J) hinv route13r146805 (by decide +kernel)

/-- Row (2,12), `t = 146930 + 177147z`: buyer `693306945298 + 835884417024z`. -/
def route13r146930 : Chain :=
  ⟨⟨693306945298, 835884417024⟩, 19,
    [⟨⟨162310542292, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨512981466994, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r146930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 693306945298 835884417024 :=
  path (face J) hinv route13r146930 (by decide +kernel)

/-- Row (2,12), `t = 146965 + 177147z`: buyer `693472096018 + 835884417024z`. -/
def route13r146965 : Chain :=
  ⟨⟨693472096018, 835884417024⟩, 19,
    [⟨⟨432931215538, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨256551831442, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r146965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 693472096018 835884417024 :=
  path (face J) hinv route13r146965 (by decide +kernel)

/-- Row (2,12), `t = 147046 + 177147z`: buyer `693854301970 + 835884417024z`. -/
def route13r147046 : Chain :=
  ⟨⟨693854301970, 835884417024⟩, 19,
    [⟨⟨433169824852, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨513386459083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r147046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 693854301970 835884417024 :=
  path (face J) hinv route13r147046 (by decide +kernel)

/-- Row (2,12), `t = 147095 + 177147z`: buyer `694085512978 + 835884417024z`. -/
def route13r147095 : Chain :=
  ⟨⟨694085512978, 835884417024⟩, 19,
    [⟨⟨243739219915, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨192584074996, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨256778766667, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨288876112498, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r147095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 694085512978 835884417024 :=
  path (face J) hinv route13r147095 (by decide +kernel)

/-- Row (2,12), `t = 147121 + 177147z`: buyer `694208196370 + 835884417024z`. -/
def route13r147121 : Chain :=
  ⟨⟨694208196370, 835884417024⟩, 19,
    [⟨⟨585738165682, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨128412076852, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨238068658, 286654464⟩, true, 17, 17⟩,
     ⟨⟨513648307540, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨487564604308, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r147121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 694208196370 835884417024 :=
  path (face J) hinv route13r147121 (by decide +kernel)

/-- Row (2,12), `t = 147197 + 177147z`: buyer `694566809362 + 835884417024z`. -/
def route13r147197 : Chain :=
  ⟨⟨694566809362, 835884417024⟩, 19,
    [⟨⟨578152852948, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨6775228747, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨433614639538, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨256956823531, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r147197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 694566809362 835884417024 :=
  path (face J) hinv route13r147197 (by decide +kernel)

/-- Row (2,12), `t = 147277 + 177147z`: buyer `694944296722 + 835884417024z`. -/
def route13r147277 : Chain :=
  ⟨⟨694944296722, 835884417024⟩, 19,
    [⟨⟨586359250354, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨72308383867, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨64274118994, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r147277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 694944296722 835884417024 :=
  path (face J) hinv route13r147277 (by decide +kernel)

/-- Row (2,12), `t = 147356 + 177147z`: buyer `695317065490 + 835884417024z`. -/
def route13r147356 : Chain :=
  ⟨⟨695317065490, 835884417024⟩, 19,
    [⟨⟨514468765531, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r147356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 695317065490 835884417024 :=
  path (face J) hinv route13r147356 (by decide +kernel)

/-- Row (2,12), `t = 147378 + 177147z`: buyer `695420874514 + 835884417024z`. -/
def route13r147378 : Chain :=
  ⟨⟨695420874514, 835884417024⟩, 19,
    [⟨⟨618151888459, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨679121947, 816293376⟩, false, 9, 9⟩,
     ⟨⟨96477295060, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨257272787188, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r147378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 695420874514 835884417024 :=
  path (face J) hinv route13r147378 (by decide +kernel)

/-- Row (2,12), `t = 147544 + 177147z`: buyer `696204160786 + 835884417024z`. -/
def route13r147544 : Chain :=
  ⟨⟨696204160786, 835884417024⟩, 19,
    [⟨⟨64390641499, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨257562566011, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r147544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 696204160786 835884417024 :=
  path (face J) hinv route13r147544 (by decide +kernel)

/-- Row (2,12), `t = 147713 + 177147z`: buyer `697001602834 + 835884417024z`. -/
def route13r147713 : Chain :=
  ⟨⟨697001602834, 835884417024⟩, 19,
    [⟨⟨435134669275, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨515715163732, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨128928790900, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r147713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 697001602834 835884417024 :=
  path (face J) hinv route13r147713 (by decide +kernel)

/-- Row (2,12), `t = 147776 + 177147z`: buyer `697298874130 + 835884417024z`. -/
def route13r147776 : Chain :=
  ⟨⟨697298874130, 835884417024⟩, 19,
    [⟨⟨137738049211, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨96737834260, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨257967558100, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r147776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 697298874130 835884417024 :=
  path (face J) hinv route13r147776 (by decide +kernel)

/-- Row (2,12), `t = 147898 + 177147z`: buyer `697874542354 + 835884417024z`. -/
def route13r147898 : Chain :=
  ⟨⟨697874542354, 835884417024⟩, 19,
    [⟨⟨588831645106, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨516361056148, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4538329588, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨183802348603, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r147898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 697874542354 835884417024 :=
  path (face J) hinv route13r147898 (by decide +kernel)

/-- Row (2,12), `t = 148049 + 177147z`: buyer `698587049746 + 835884417024z`. -/
def route13r148049 : Chain :=
  ⟨⟨698587049746, 835884417024⟩, 19,
    [⟨⟨258444122059, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨258444122068, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r148049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 698587049746 835884417024 :=
  path (face J) hinv route13r148049 (by decide +kernel)

/-- Row (2,12), `t = 148085 + 177147z`: buyer `698756919058 + 835884417024z`. -/
def route13r148085 : Chain :=
  ⟨⟨698756919058, 835884417024⟩, 19,
    [⟨⟨32313370708, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨75819979, 90699264⟩, false, 9, 9⟩,
     ⟨⟨64626741307, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4313314315, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨581640672754, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r148085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 698756919058 835884417024 :=
  path (face J) hinv route13r148085 (by decide +kernel)

/-- Row (2,12), `t = 148448 + 177147z`: buyer `700469767954 + 835884417024z`. -/
def route13r148448 : Chain :=
  ⟨⟨700469767954, 835884417024⟩, 19,
    [⟨⟨518281277275, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨655949741554, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨145766609227, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨491962305970, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨163987435387, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r148448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 700469767954 835884417024 :=
  path (face J) hinv route13r148448 (by decide +kernel)

/-- Row (2,12), `t = 148548 + 177147z`: buyer `700941627154 + 835884417024z`. -/
def route13r148548 : Chain :=
  ⟨⟨700941627154, 835884417024⟩, 19,
    [⟨⟨623059224139, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨518630407444, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨30768356692, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2163400084, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨656391610612, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r148548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 700941627154 835884417024 :=
  path (face J) hinv route13r148548 (by decide +kernel)

/-- Row (2,12), `t = 148619 + 177147z`: buyer `701276647186 + 835884417024z`. -/
def route13r148619 : Chain :=
  ⟨⟨701276647186, 835884417024⟩, 19,
    [⟨⟨591702171058, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨184698376210, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨291869038900, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨48644839828, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨518878291474, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r148619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 701276647186 835884417024 :=
  path (face J) hinv route13r148619 (by decide +kernel)

/-- Row (2,12), `t = 148636 + 177147z`: buyer `701356863250 + 835884417024z`. -/
def route13r148636 : Chain :=
  ⟨⟨701356863250, 835884417024⟩, 19,
    [⟨⟨259468821874, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2164681675, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨656780455387, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r148636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 701356863250 835884417024 :=
  path (face J) hinv route13r148636 (by decide +kernel)

/-- Row (2,12), `t = 148888 + 177147z`: buyer `702545948434 + 835884417024z`. -/
def route13r148888 : Chain :=
  ⟨⟨702545948434, 835884417024⟩, 19,
    [⟨⟨73099329490, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨156121321906, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨123355118539, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨519817454164, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r148888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 702545948434 835884417024 :=
  path (face J) hinv route13r148888 (by decide +kernel)

/-- Row (2,12), `t = 148934 + 177147z`: buyer `702763003666 + 835884417024z`. -/
def route13r148934 : Chain :=
  ⟨⟨702763003666, 835884417024⟩, 19,
    [⟨⟨329048612596, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨519978054475, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r148934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 702763003666 835884417024 :=
  path (face J) hinv route13r148934 (by decide +kernel)

/-- Row (2,12), `t = 148978 + 177147z`: buyer `702970621714 + 835884417024z`. -/
def route13r148978 : Chain :=
  ⟨⟨702970621714, 835884417024⟩, 19,
    [⟨⟨164572911892, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨260065836082, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r148978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 702970621714 835884417024 :=
  path (face J) hinv route13r148978 (by decide +kernel)

/-- Row (2,12), `t = 149096 + 177147z`: buyer `703527415570 + 835884417024z`. -/
def route13r149096 : Chain :=
  ⟨⟨703527415570, 835884417024⟩, 19,
    [⟨⟨520543646875, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r149096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 703527415570 835884417024 :=
  path (face J) hinv route13r149096 (by decide +kernel)

/-- Row (2,12), `t = 149330 + 177147z`: buyer `704631566098 + 835884417024z`. -/
def route13r149330 : Chain :=
  ⟨⟨704631566098, 835884417024⟩, 19,
    [⟨⟨32585038354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨586530690580, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨146632672459, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨260680306834, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r149330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 704631566098 835884417024 :=
  path (face J) hinv route13r149330 (by decide +kernel)

/-- Row (2,12), `t = 149642 + 177147z`: buyer `706103766802 + 835884417024z`. -/
def route13r149642 : Chain :=
  ⟨⟨706103766802, 835884417024⟩, 19,
    [⟨⟨522449902747, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r149642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 706103766802 835884417024 :=
  path (face J) hinv route13r149642 (by decide +kernel)

/-- Row (2,12), `t = 149961 + 177147z`: buyer `707608997650 + 835884417024z`. -/
def route13r149961 : Chain :=
  ⟨⟨707608997650, 835884417024⟩, 19,
    [⟨⟨65445453874, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨523563630994, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r149961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 707608997650 835884417024 :=
  path (face J) hinv route13r149961 (by decide +kernel)

/-- Row (2,12), `t = 150031 + 177147z`: buyer `707939299090 + 835884417024z`. -/
def route13r150031 : Chain :=
  ⟨⟨707939299090, 835884417024⟩, 19,
    [⟨⟨139839861547, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨62151049522, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨298661891860, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨523808022772, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 707939299090 835884417024 :=
  path (face J) hinv route13r150031 (by decide +kernel)

/-- Row (2,12), `t = 150062 + 177147z`: buyer `708085575442 + 835884417024z`. -/
def route13r150062 : Chain :=
  ⟨⟨708085575442, 835884417024⟩, 19,
    [⟨⟨221027169403, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨589405785067, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨98234297515, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨261958126708, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 708085575442 835884417024 :=
  path (face J) hinv route13r150062 (by decide +kernel)

/-- Row (2,12), `t = 150085 + 177147z`: buyer `708194103058 + 835884417024z`. -/
def route13r150085 : Chain :=
  ⟨⟨708194103058, 835884417024⟩, 19,
    [⟨⟨261998276779, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨157376467378, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨221061045970, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨186520257595, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r150085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 708194103058 835884417024 :=
  path (face J) hinv route13r150085 (by decide +kernel)

/-- Row (2,12), `t = 150160 + 177147z`: buyer `708547997458 + 835884417024z`. -/
def route13r150160 : Chain :=
  ⟨⟨708547997458, 835884417024⟩, 19,
    [⟨⟨248817952468, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨524258401906, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 708547997458 835884417024 :=
  path (face J) hinv route13r150160 (by decide +kernel)

/-- Row (2,12), `t = 150205 + 177147z`: buyer `708760334098 + 835884417024z`. -/
def route13r150205 : Chain :=
  ⟨⟨708760334098, 835884417024⟩, 19,
    [⟨⟨262207755451, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r150205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 708760334098 835884417024 :=
  path (face J) hinv route13r150205 (by decide +kernel)

/-- Row (2,12), `t = 150230 + 177147z`: buyer `708878298898 + 835884417024z`. -/
def route13r150230 : Chain :=
  ⟨⟨708878298898, 835884417024⟩, 19,
    [⟨⟨186700457323, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨393377094514, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨147516410827, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨524502793684, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 708878298898 835884417024 :=
  path (face J) hinv route13r150230 (by decide +kernel)

/-- Row (2,12), `t = 150313 + 177147z`: buyer `709269942034 + 835884417024z`. -/
def route13r150313 : Chain :=
  ⟨⟨709269942034, 835884417024⟩, 19,
    [⟨⟨524792572507, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709269942034 835884417024 :=
  path (face J) hinv route13r150313 (by decide +kernel)

/-- Row (2,12), `t = 150320 + 177147z`: buyer `709302972178 + 835884417024z`. -/
def route13r150320 : Chain :=
  ⟨⟨709302972178, 835884417024⟩, 19,
    [⟨⟨65602126459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨262408505842, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709302972178 835884417024 :=
  path (face J) hinv route13r150320 (by decide +kernel)

/-- Row (2,12), `t = 150335 + 177147z`: buyer `709373751058 + 835884417024z`. -/
def route13r150335 : Chain :=
  ⟨⟨709373751058, 835884417024⟩, 19,
    [⟨⟨280246420171, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨221429270260, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨262434690676, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709373751058 835884417024 :=
  path (face J) hinv route13r150335 (by decide +kernel)

/-- Row (2,12), `t = 150427 + 177147z`: buyer `709807861522 + 835884417024z`. -/
def route13r150427 : Chain :=
  ⟨⟨709807861522, 835884417024⟩, 19,
    [⟨⟨560835841204, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨262595290987, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709807861522 835884417024 :=
  path (face J) hinv route13r150427 (by decide +kernel)

/-- Row (2,12), `t = 150433 + 177147z`: buyer `709836173074 + 835884417024z`. -/
def route13r150433 : Chain :=
  ⟨⟨709836173074, 835884417024⟩, 19,
    [⟨⟨249270315922, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨525211529842, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709836173074 835884417024 :=
  path (face J) hinv route13r150433 (by decide +kernel)

/-- Row (2,12), `t = 150452 + 177147z`: buyer `709925826322 + 835884417024z`. -/
def route13r150452 : Chain :=
  ⟨⟨709925826322, 835884417024⟩, 19,
    [⟨⟨525277864756, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨249301799092, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r150452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709925826322 835884417024 :=
  path (face J) hinv route13r150452 (by decide +kernel)

/-- Row (2,12), `t = 150577 + 177147z`: buyer `710515650322 + 835884417024z`. -/
def route13r150577 : Chain :=
  ⟨⟨710515650322, 835884417024⟩, 19,
    [⟨⟨591428563444, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨5847865435, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨525714278644, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r150577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710515650322 835884417024 :=
  path (face J) hinv route13r150577 (by decide +kernel)

/-- Row (2,12), `t = 150593 + 177147z`: buyer `710591147794 + 835884417024z`. -/
def route13r150593 : Chain :=
  ⟨⟨710591147794, 835884417024⟩, 19,
    [⟨⟨421091050546, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨16430316850, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨105272762644, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨262885069810, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710591147794 835884417024 :=
  path (face J) hinv route13r150593 (by decide +kernel)

/-- Row (2,12), `t = 150626 + 177147z`: buyer `710746861330 + 835884417024z`. -/
def route13r150626 : Chain :=
  ⟨⟨710746861330, 835884417024⟩, 19,
    [⟨⟨295810510996, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨262942676443, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r150626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710746861330 835884417024 :=
  path (face J) hinv route13r150626 (by decide +kernel)

/-- Row (2,12), `t = 150670 + 177147z`: buyer `710954479378 + 835884417024z`. -/
def route13r150670 : Chain :=
  ⟨⟨710954479378, 835884417024⟩, 19,
    [⟨⟨561741810868, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨31207878388, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨131509742644, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r150670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 710954479378 835884417024 :=
  path (face J) hinv route13r150670 (by decide +kernel)

/-- Row (2,12), `t = 151006 + 177147z`: buyer `712539926290 + 835884417024z`. -/
def route13r151006 : Chain :=
  ⟨⟨712539926290, 835884417024⟩, 19,
    [⟨⟨263606025547, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨131803012756, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨197704520020, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨263606025556, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r151006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 712539926290 835884417024 :=
  path (face J) hinv route13r151006 (by decide +kernel)

/-- Row (2,12), `t = 151104 + 177147z`: buyer `713002348306 + 835884417024z`. -/
def route13r151104 : Chain :=
  ⟨⟨713002348306, 835884417024⟩, 19,
    [⟨⟨633779865163, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨65944274932, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨105629977531, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨527554199602, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r151104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 713002348306 835884417024 :=
  path (face J) hinv route13r151104 (by decide +kernel)

/-- Row (2,12), `t = 151382 + 177147z`: buyer `714314116882 + 835884417024z`. -/
def route13r151382 : Chain :=
  ⟨⟨714314116882, 835884417024⟩, 19,
    [⟨⟨594590382100, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨396393588235, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨528524784091, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r151382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 714314116882 835884417024 :=
  path (face J) hinv route13r151382 (by decide +kernel)

/-- Row (2,12), `t = 151496 + 177147z`: buyer `714852036370 + 835884417024z`. -/
def route13r151496 : Chain :=
  ⟨⟨714852036370, 835884417024⟩, 19,
    [⟨⟨603156405682, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨211808010772, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨264461396779, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨167354477650, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r151496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 714852036370 835884417024 :=
  path (face J) hinv route13r151496 (by decide +kernel)

/-- Row (2,12), `t = 151570 + 177147z`: buyer `715201212178 + 835884417024z`. -/
def route13r151570 : Chain :=
  ⟨⟨715201212178, 835884417024⟩, 19,
    [⟨⟨141274313515, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41859055819, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨158933602738, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨264590575291, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r151570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 715201212178 835884417024 :=
  path (face J) hinv route13r151570 (by decide +kernel)

/-- Row (2,12), `t = 151585 + 177147z`: buyer `715271991058 + 835884417024z`. -/
def route13r151585 : Chain :=
  ⟨⟨715271991058, 835884417024⟩, 19,
    [⟨⟨167452793515, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨264616759954, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨24807821266, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨529233520276, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨669811174066, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r151585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 715271991058 835884417024 :=
  path (face J) hinv route13r151585 (by decide +kernel)

/-- Row (2,12), `t = 151655 + 177147z`: buyer `715602292498 + 835884417024z`. -/
def route13r151655 : Chain :=
  ⟨⟨715602292498, 835884417024⟩, 19,
    [⟨⟨83765060299, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2208649051, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨529477912027, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r151655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 715602292498 835884417024 :=
  path (face J) hinv route13r151655 (by decide +kernel)

/-- Row (2,12), `t = 151775 + 177147z`: buyer `716168523538 + 835884417024z`. -/
def route13r151775 : Chain :=
  ⟨⟨716168523538, 835884417024⟩, 19,
    [⟨⟨335325362635, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨33118554331, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨529896869362, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r151775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 716168523538 835884417024 :=
  path (face J) hinv route13r151775 (by decide +kernel)

/-- Row (2,12), `t = 151950 + 177147z`: buyer `716994277138 + 835884417024z`. -/
def route13r151950 : Chain :=
  ⟨⟨716994277138, 835884417024⟩, 19,
    [⟨⟨637328246347, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨198940443058, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨33156740530, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨265253924404, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r151950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 716994277138 835884417024 :=
  path (face J) hinv route13r151950 (by decide +kernel)

/-- Row (2,12), `t = 152029 + 177147z`: buyer `717367045906 + 835884417024z`. -/
def route13r152029 : Chain :=
  ⟨⟨717367045906, 835884417024⟩, 19,
    [⟨⟨605278444978, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨265391831188, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨39853724779, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨8856383275, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨188936176699, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r152029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 717367045906 835884417024 :=
  path (face J) hinv route13r152029 (by decide +kernel)

/-- Row (2,12), `t = 152345 + 177147z`: buyer `718858120978 + 835884417024z`. -/
def route13r152345 : Chain :=
  ⟨⟨718858120978, 835884417024⟩, 19,
    [⟨⟨252438517099, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨531886916683, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨448779585970, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨112194896491, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r152345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 718858120978 835884417024 :=
  path (face J) hinv route13r152345 (by decide +kernel)

/-- Row (2,12), `t = 152562 + 177147z`: buyer `719882055442 + 835884417024z`. -/
def route13r152562 : Chain :=
  ⟨⟨719882055442, 835884417024⟩, 19,
    [⟨⟨639895160395, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨42133014676, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨532644531211, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r152562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 719882055442 835884417024 :=
  path (face J) hinv route13r152562 (by decide +kernel)

/-- Row (2,12), `t = 152599 + 177147z`: buyer `720056643346 + 835884417024z`. -/
def route13r152599 : Chain :=
  ⟨⟨720056643346, 835884417024⟩, 19,
    [⟨⟨337145863186, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨17779176379, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨532773709723, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r152599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 720056643346 835884417024 :=
  path (face J) hinv route13r152599 (by decide +kernel)

/-- Row (2,12), `t = 152673 + 177147z`: buyer `720405819154 + 835884417024z`. -/
def route13r152673 : Chain :=
  ⟨⟨720405819154, 835884417024⟩, 19,
    [⟨⟨533032066747, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨337309354738, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r152673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 720405819154 835884417024 :=
  path (face J) hinv route13r152673 (by decide +kernel)

/-- Row (2,12), `t = 152863 + 177147z`: buyer `721302351634 + 835884417024z`. -/
def route13r152863 : Chain :=
  ⟨⟨721302351634, 835884417024⟩, 19,
    [⟨⟨225152753563, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨675458260939, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨533695415860, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r152863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 721302351634 835884417024 :=
  path (face J) hinv route13r152863 (by decide +kernel)

/-- Row (2,12), `t = 153014 + 177147z`: buyer `722014859026 + 835884417024z`. -/
def route13r153014 : Chain :=
  ⟨⟨722014859026, 835884417024⟩, 19,
    [⟨⟨267111301915, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨676125483220, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨66777825394, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨705092635, 816293376⟩, true, 9, 9⟩,
     ⟨⟨126773528059, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r153014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722014859026 835884417024 :=
  path (face J) hinv route13r153014 (by decide +kernel)

/-- Row (2,12), `t = 153042 + 177147z`: buyer `722146979602 + 835884417024z`. -/
def route13r153042 : Chain :=
  ⟨⟨722146979602, 835884417024⟩, 19,
    [⟨⟨450832804210, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨705221659, 816293376⟩, false, 9, 9⟩,
     ⟨⟨18784700146, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨55033300, 63700992⟩, true, 18, 18⟩,
     ⟨⟨267160180276, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r153042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722146979602 835884417024 :=
  path (face J) hinv route13r153042 (by decide +kernel)

/-- Row (2,12), `t = 153113 + 177147z`: buyer `722481999634 + 835884417024z`. -/
def route13r153113 : Chain :=
  ⟨⟨722481999634, 835884417024⟩, 19,
    [⟨⟨534568243636, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨100231545682, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r153113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722481999634 835884417024 :=
  path (face J) hinv route13r153113 (by decide +kernel)

/-- Row (2,12), `t = 153185 + 177147z`: buyer `722821738258 + 835884417024z`. -/
def route13r153185 : Chain :=
  ⟨⟨722821738258, 835884417024⟩, 19,
    [⟨⟨23796600436, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨267409809019, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r153185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722821738258 835884417024 :=
  path (face J) hinv route13r153185 (by decide +kernel)

/-- Row (2,12), `t = 153458 + 177147z`: buyer `724109913874 + 835884417024z`. -/
def route13r153458 : Chain :=
  ⟨⟨724109913874, 835884417024⟩, 19,
    [⟨⟨508565536219, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨150686084683, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨267886372978, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨267886372987, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r153458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 724109913874 835884417024 :=
  path (face J) hinv route13r153458 (by decide +kernel)

/-- Row (2,12), `t = 153682 + 177147z`: buyer `725166878482 + 835884417024z`. -/
def route13r153682 : Chain :=
  ⟨⟨725166878482, 835884417024⟩, 19,
    [⟨⟨536554799659, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨10610580754, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨84884646034, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨509307876244, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r153682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 725166878482 835884417024 :=
  path (face J) hinv route13r153682 (by decide +kernel)

/-- Row (2,12), `t = 153686 + 177147z`: buyer `725185752850 + 835884417024z`. -/
def route13r153686 : Chain :=
  ⟨⟨725185752850, 835884417024⟩, 19,
    [⟨⟨611875478962, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨95497712308, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨134142191227, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r153686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 725185752850 835884417024 :=
  path (face J) hinv route13r153686 (by decide +kernel)

/-- Row (2,12), `t = 153788 + 177147z`: buyer `725667049234 + 835884417024z`. -/
def route13r153788 : Chain :=
  ⟨⟨725667049234, 835884417024⟩, 19,
    [⟨⟨254829581074, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨67115609803, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨143341639444, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨536924878642, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r153788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 725667049234 835884417024 :=
  path (face J) hinv route13r153788 (by decide +kernel)

/-- Row (2,12), `t = 153932 + 177147z`: buyer `726346526482 + 835884417024z`. -/
def route13r153932 : Chain :=
  ⟨⟨726346526482, 835884417024⟩, 19,
    [⟨⟨143475857083, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨100767680020, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨537427627444, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r153932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 726346526482 835884417024 :=
  path (face J) hinv route13r153932 (by decide +kernel)

/-- Row (2,12), `t = 153992 + 177147z`: buyer `726629642002 + 835884417024z`. -/
def route13r153992 : Chain :=
  ⟨⟨726629642002, 835884417024⟩, 19,
    [⟨⟨537637106107, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r153992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 726629642002 835884417024 :=
  path (face J) hinv route13r153992 (by decide +kernel)

/-- Row (2,12), `t = 154066 + 177147z`: buyer `726978817810 + 835884417024z`. -/
def route13r154066 : Chain :=
  ⟨⟨726978817810, 835884417024⟩, 19,
    [⟨⟨71800377067, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨287201508274, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨537895463131, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r154066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 726978817810 835884417024 :=
  path (face J) hinv route13r154066 (by decide +kernel)

/-- Row (2,12), `t = 154097 + 177147z`: buyer `727125094162 + 835884417024z`. -/
def route13r154097 : Chain :=
  ⟨⟨727125094162, 835884417024⟩, 19,
    [⟨⟨134500923442, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨255341596852, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r154097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 727125094162 835884417024 :=
  path (face J) hinv route13r154097 (by decide +kernel)

/-- Row (2,12), `t = 154316 + 177147z`: buyer `728158465810 + 835884417024z`. -/
def route13r154316 : Chain :=
  ⟨⟨728158465810, 835884417024⟩, 19,
    [⟨⟨345590834356, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨538768290907, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨170469654292, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨227292872779, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨454585745458, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r154316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 728158465810 835884417024 :=
  path (face J) hinv route13r154316 (by decide +kernel)

/-- Row (2,12), `t = 154415 + 177147z`: buyer `728625606418 + 835884417024z`. -/
def route13r154415 : Chain :=
  ⟨⟨728625606418, 835884417024⟩, 19,
    [⟨⟨614777855410, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨606503172043, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨269556965362, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨67389241339, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r154415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 728625606418 835884417024 :=
  path (face J) hinv route13r154415 (by decide +kernel)

/-- Row (2,12), `t = 154533 + 177147z`: buyer `729182400274 + 835884417024z`. -/
def route13r154533 : Chain :=
  ⟨⟨729182400274, 835884417024⟩, 19,
    [⟨⟨648162133579, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨712092187, 816293376⟩, false, 9, 9⟩,
     ⟨⟨16004003284, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨24006004948, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨539525905426, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r154533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 729182400274 835884417024 :=
  path (face J) hinv route13r154533 (by decide +kernel)

/-- Row (2,12), `t = 154603 + 177147z`: buyer `729512701714 + 835884417024z`. -/
def route13r154603 : Chain :=
  ⟨⟨729512701714, 835884417024⟩, 19,
    [⟨⟨28464449266, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨539770297204, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r154603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 729512701714 835884417024 :=
  path (face J) hinv route13r154603 (by decide +kernel)

/-- Row (2,12), `t = 154626 + 177147z`: buyer `729621229330 + 835884417024z`. -/
def route13r154626 : Chain :=
  ⟨⟨729621229330, 835884417024⟩, 19,
    [⟨⟨539850597355, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨162138051019, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨192163616020, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨202443974011, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r154626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 729621229330 835884417024 :=
  path (face J) hinv route13r154626 (by decide +kernel)

/-- Row (2,12), `t = 154721 + 177147z`: buyer `730069495570 + 835884417024z`. -/
def route13r154721 : Chain :=
  ⟨⟨730069495570, 835884417024⟩, 19,
    [⟨⟨615996136882, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨270091135954, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r154721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 730069495570 835884417024 :=
  path (face J) hinv route13r154721 (by decide +kernel)

/-- Row (2,12), `t = 154811 + 177147z`: buyer `730494168850 + 835884417024z`. -/
def route13r154811 : Chain :=
  ⟨⟨730494168850, 835884417024⟩, 19,
    [⟨⟨616354454962, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨57005489170, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨202686183730, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨540496489915, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r154811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 730494168850 835884417024 :=
  path (face J) hinv route13r154811 (by decide +kernel)

/-- Row (2,12), `t = 155009 + 177147z`: buyer `731428450066 + 835884417024z`. -/
def route13r155009 : Chain :=
  ⟨⟨731428450066, 835884417024⟩, 19,
    [⟨⟨270593884756, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2006662411, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨171235192699, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r155009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731428450066 835884417024 :=
  path (face J) hinv route13r155009 (by decide +kernel)

/-- Row (2,12), `t = 155047 + 177147z`: buyer `731607756562 + 835884417024z`. -/
def route13r155047 : Chain :=
  ⟨⟨731607756562, 835884417024⟩, 19,
    [⟨⟨228369560347, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨3010731508, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨541320439339, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731607756562 835884417024 :=
  path (face J) hinv route13r155047 (by decide +kernel)

/-- Row (2,12), `t = 155075 + 177147z`: buyer `731739877138 + 835884417024z`. -/
def route13r155075 : Chain :=
  ⟨⟨731739877138, 835884417024⟩, 19,
    [⟨⟨617405521330, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨541418196043, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨541418196052, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731739877138 835884417024 :=
  path (face J) hinv route13r155075 (by decide +kernel)

/-- Row (2,12), `t = 155084 + 177147z`: buyer `731782344466 + 835884417024z`. -/
def route13r155084 : Chain :=
  ⟨⟨731782344466, 835884417024⟩, 19,
    [⟨⟨114212028763, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨541449617842, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨406087213618, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨541449617851, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731782344466 835884417024 :=
  path (face J) hinv route13r155084 (by decide +kernel)

/-- Row (2,12), `t = 155198 + 177147z`: buyer `732320263954 + 835884417024z`. -/
def route13r155198 : Chain :=
  ⟨⟨732320263954, 835884417024⟩, 19,
    [⟨⟨270923813659, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r155198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 732320263954 835884417024 :=
  path (face J) hinv route13r155198 (by decide +kernel)

/-- Row (2,12), `t = 155219 + 177147z`: buyer `732419354386 + 835884417024z`. -/
def route13r155219 : Chain :=
  ⟨⟨732419354386, 835884417024⟩, 19,
    [⟨⟨217013142034, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨541920944827, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨128600380459, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2260553563, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨128600380468, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r155219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 732419354386 835884417024 :=
  path (face J) hinv route13r155219 (by decide +kernel)

/-- Row (2,12), `t = 155283 + 177147z`: buyer `732721344274 + 835884417024z`. -/
def route13r155283 : Chain :=
  ⟨⟨732721344274, 835884417024⟩, 19,
    [⟨⟨304956218674, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨542144388763, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r155283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 732721344274 835884417024 :=
  path (face J) hinv route13r155283 (by decide +kernel)

/-- Row (2,12), `t = 155348 + 177147z`: buyer `733028052754 + 835884417024z`. -/
def route13r155348 : Chain :=
  ⟨⟨733028052754, 835884417024⟩, 19,
    [⟨⟨618492419506, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨542371323979, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨542371323988, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 733028052754 835884417024 :=
  path (face J) hinv route13r155348 (by decide +kernel)

/-- Row (2,12), `t = 155375 + 177147z`: buyer `733155454738 + 835884417024z`. -/
def route13r155375 : Chain :=
  ⟨⟨733155454738, 835884417024⟩, 19,
    [⟨⟨618599914930, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨386188881499, 440301256704⟩, false, 26, 26⟩,
     ⟨⟨305136894043, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨686558011636, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨33904099378, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨203424596020, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r155375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 733155454738 835884417024 :=
  path (face J) hinv route13r155375 (by decide +kernel)

/-- Row (2,12), `t = 155555 + 177147z`: buyer `734004801298 + 835884417024z`. -/
def route13r155555 : Chain :=
  ⟨⟨734004801298, 835884417024⟩, 19,
    [⟨⟨271547012692, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨25457532436, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨257757515956, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r155555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 734004801298 835884417024 :=
  path (face J) hinv route13r155555 (by decide +kernel)

/-- Row (2,12), `t = 155801 + 177147z`: buyer `735165574930 + 835884417024z`. -/
def route13r155801 : Chain :=
  ⟨⟨735165574930, 835884417024⟩, 19,
    [⟨⟨620295953842, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨458960249179, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨101991166507, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨543952887922, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735165574930 835884417024 :=
  path (face J) hinv route13r155801 (by decide +kernel)

/-- Row (2,12), `t = 155875 + 177147z`: buyer `735514750738 + 835884417024z`. -/
def route13r155875 : Chain :=
  ⟨⟨735514750738, 835884417024⟩, 19,
    [⟨⟨204079216843, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨86095919602, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨544211244946, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r155875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735514750738 835884417024 :=
  path (face J) hinv route13r155875 (by decide +kernel)

/-- Row (2,12), `t = 155945 + 177147z`: buyer `735845052178 + 835884417024z`. -/
def route13r155945 : Chain :=
  ⟨⟨735845052178, 835884417024⟩, 19,
    [⟨⟨620869262770, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨544455636715, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨689076665227, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r155945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735845052178 835884417024 :=
  path (face J) hinv route13r155945 (by decide +kernel)

/-- Row (2,12), `t = 155954 + 177147z`: buyer `735887519506 + 835884417024z`. -/
def route13r155954 : Chain :=
  ⟨⟨735887519506, 835884417024⟩, 19,
    [⟨⟨612547940827, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨290720995444, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨544487058523, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r155954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735887519506 835884417024 :=
  path (face J) hinv route13r155954 (by decide +kernel)

/-- Row (2,12), `t = 156074 + 177147z`: buyer `736453750546 + 835884417024z`. -/
def route13r156074 : Chain :=
  ⟨⟨736453750546, 835884417024⟩, 19,
    [⟨⟨436417037362, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨306509633803, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨109104259348, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨544906015858, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r156074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 736453750546 835884417024 :=
  path (face J) hinv route13r156074 (by decide +kernel)

/-- Row (2,12), `t = 156272 + 177147z`: buyer `737388031762 + 835884417024z`. -/
def route13r156272 : Chain :=
  ⟨⟨737388031762, 835884417024⟩, 19,
    [⟨⟨272798647723, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2275888987, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨172630394290, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨153449239348, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r156272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 737388031762 835884417024 :=
  path (face J) hinv route13r156272 (by decide +kernel)

/-- Row (2,12), `t = 156382 + 177147z`: buyer `737907076882 + 835884417024z`. -/
def route13r156382 : Chain :=
  ⟨⟨737907076882, 835884417024⟩, 19,
    [⟨⟨21593988532, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4048872850, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨272990669842, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r156382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 737907076882 835884417024 :=
  path (face J) hinv route13r156382 (by decide +kernel)

/-- Row (2,12), `t = 156403 + 177147z`: buyer `738006167314 + 835884417024z`. -/
def route13r156403 : Chain :=
  ⟨⟨738006167314, 835884417024⟩, 19,
    [⟨⟨546054657202, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨194371994683, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r156403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 738006167314 835884417024 :=
  path (face J) hinv route13r156403 (by decide +kernel)

/-- Row (2,12), `t = 156620 + 177147z`: buyer `739030101778 + 835884417024z`. -/
def route13r156620 : Chain :=
  ⟨⟨739030101778, 835884417024⟩, 19,
    [⟨⟨136703067931, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r156620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 739030101778 835884417024 :=
  path (face J) hinv route13r156620 (by decide +kernel)

/-- Row (2,12), `t = 156739 + 177147z`: buyer `739591614226 + 835884417024z`. -/
def route13r156739 : Chain :=
  ⟨⟨739591614226, 835884417024⟩, 19,
    [⟨⟨76953900619, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨273613868875, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r156739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 739591614226 835884417024 :=
  path (face J) hinv route13r156739 (by decide +kernel)

/-- Row (2,12), `t = 156745 + 177147z`: buyer `739619925778 + 835884417024z`. -/
def route13r156745 : Chain :=
  ⟨⟨739619925778, 835884417024⟩, 19,
    [⟨⟨230870539243, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨102609128530, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨164359983538, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨547248685618, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r156745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 739619925778 835884417024 :=
  path (face J) hinv route13r156745 (by decide +kernel)

/-- Row (2,12), `t = 156827 + 177147z`: buyer `740006850322 + 835884417024z`. -/
def route13r156827 : Chain :=
  ⟨⟨740006850322, 835884417024⟩, 19,
    [⟨⟨624380779954, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨230991316786, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨57747829195, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨136883743282, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r156827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 740006850322 835884417024 :=
  path (face J) hinv route13r156827 (by decide +kernel)

/-- Row (2,12), `t = 156857 + 177147z`: buyer `740148408082 + 835884417024z`. -/
def route13r156857 : Chain :=
  ⟨⟨740148408082, 835884417024⟩, 19,
    [⟨⟨616094676523, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨10829789236, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨136909928116, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r156857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 740148408082 835884417024 :=
  path (face J) hinv route13r156857 (by decide +kernel)

/-- Row (2,12), `t = 157088 + 177147z`: buyer `741238402834 + 835884417024z`. -/
def route13r157088 : Chain :=
  ⟨⟨741238402834, 835884417024⟩, 19,
    [⟨⟨625419902386, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨97611641524, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨548446205332, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r157088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 741238402834 835884417024 :=
  path (face J) hinv route13r157088 (by decide +kernel)

/-- Row (2,12), `t = 157245 + 177147z`: buyer `741979221778 + 835884417024z`. -/
def route13r157245 : Chain :=
  ⟨⟨741979221778, 835884417024⟩, 19,
    [⟨⟨137248585291, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨57901746763, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨57901746772, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨521115722290, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r157245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 741979221778 835884417024 :=
  path (face J) hinv route13r157245 (by decide +kernel)

/-- Row (2,12), `t = 157327 + 177147z`: buyer `742366146322 + 835884417024z`. -/
def route13r157327 : Chain :=
  ⟨⟨742366146322, 835884417024⟩, 19,
    [⟨⟨626371435954, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨137320157170, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨521387471764, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r157327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 742366146322 835884417024 :=
  path (face J) hinv route13r157327 (by decide +kernel)

/-- Row (2,12), `t = 157349 + 177147z`: buyer `742469955346 + 835884417024z`. -/
def route13r157349 : Chain :=
  ⟨⟨742469955346, 835884417024⟩, 19,
    [⟨⟨618027117211, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨586642927636, 660451885056⟩, false, 25, 25⟩,
     ⟨⟨51502259764, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨68669679691, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r157349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 742469955346 835884417024 :=
  path (face J) hinv route13r157349 (by decide +kernel)

/-- Row (2,12), `t = 157375 + 177147z`: buyer `742592638738 + 835884417024z`. -/
def route13r157375 : Chain :=
  ⟨⟨742592638738, 835884417024⟩, 19,
    [⟨⟨549448211611, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨206043079339, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨214870555, 241864704⟩, false, 12, 12⟩,
     ⟨⟨195579954235, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r157375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 742592638738 835884417024 :=
  path (face J) hinv route13r157375 (by decide +kernel)

/-- Row (2,12), `t = 157484 + 177147z`: buyer `743106965266 + 835884417024z`. -/
def route13r157484 : Chain :=
  ⟨⟨743106965266, 835884417024⟩, 19,
    [⟨⟨626996501938, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨231959010034, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨206185786507, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨154639340020, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨274914382267, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r157484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743106965266 835884417024 :=
  path (face J) hinv route13r157484 (by decide +kernel)

/-- Row (2,12), `t = 157487 + 177147z`: buyer `743121121042 + 835884417024z`. -/
def route13r157487 : Chain :=
  ⟨⟨743121121042, 835884417024⟩, 19,
    [⟨⟨412379428852, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨97859571499, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨68729904811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨38660571442, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨154642285819, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r157487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743121121042 835884417024 :=
  path (face J) hinv route13r157487 (by decide +kernel)

/-- Row (2,12), `t = 157560 + 177147z`: buyer `743465578258 + 835884417024z`. -/
def route13r157560 : Chain :=
  ⟨⟨743465578258, 835884417024⟩, 19,
    [⟨⟨627299081650, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨391619728459, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨550094104180, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r157560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743465578258 835884417024 :=
  path (face J) hinv route13r157560 (by decide +kernel)

/-- Row (2,12), `t = 157591 + 177147z`: buyer `743611854610 + 835884417024z`. -/
def route13r157591 : Chain :=
  ⟨⟨743611854610, 835884417024⟩, 19,
    [⟨⟨58029152500, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2581985611, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨25790734450, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨275101167412, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r157591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743611854610 835884417024 :=
  path (face J) hinv route13r157591 (by decide +kernel)

/-- Row (2,12), `t = 157606 + 177147z`: buyer `743682633490 + 835884417024z`. -/
def route13r157606 : Chain :=
  ⟨⟨743682633490, 835884417024⟩, 19,
    [⟨⟨627482222002, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨154759135636, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34390919026, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨550254704491, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r157606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743682633490 835884417024 :=
  path (face J) hinv route13r157606 (by decide +kernel)

/-- Row (2,12), `t = 157660 + 177147z`: buyer `743937437458 + 835884417024z`. -/
def route13r157660 : Chain :=
  ⟨⟨743937437458, 835884417024⟩, 19,
    [⟨⟨275221617643, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨137610808795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨696654719668, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r157660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743937437458 835884417024 :=
  path (face J) hinv route13r157660 (by decide +kernel)

/-- Row (2,12), `t = 157712 + 177147z`: buyer `744182804242 + 835884417024z`. -/
def route13r157712 : Chain :=
  ⟨⟨744182804242, 835884417024⟩, 19,
    [⟨⟨464589661042, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨464589661204, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨12249922699, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨137656195867, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r157712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 744182804242 835884417024 :=
  path (face J) hinv route13r157712 (by decide +kernel)

/-- Row (2,12), `t = 157805 + 177147z`: buyer `744621633298 + 835884417024z`. -/
def route13r157805 : Chain :=
  ⟨⟨744621633298, 835884417024⟩, 19,
    [⟨⟨697295429812, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨550949475403, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r157805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 744621633298 835884417024 :=
  path (face J) hinv route13r157805 (by decide +kernel)

/-- Row (2,12), `t = 157861 + 177147z`: buyer `744885874450 + 835884417024z`. -/
def route13r157861 : Chain :=
  ⟨⟨744885874450, 835884417024⟩, 19,
    [⟨⟨551144988811, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨165530194354, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨9196121899, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨196183934011, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r157861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 744885874450 835884417024 :=
  path (face J) hinv route13r157861 (by decide +kernel)

/-- Row (2,12), `t = 158041 + 177147z`: buyer `745735221010 + 835884417024z`. -/
def route13r158041 : Chain :=
  ⟨⟨745735221010, 835884417024⟩, 19,
    [⟨⟨589222890676, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨165718938034, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨10911535003, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨551773424827, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r158041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 745735221010 835884417024 :=
  path (face J) hinv route13r158041 (by decide +kernel)

/-- Row (2,12), `t = 158057 + 177147z`: buyer `745810718482 + 835884417024z`. -/
def route13r158057 : Chain :=
  ⟨⟨745810718482, 835884417024⟩, 19,
    [⟨⟨196427514331, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨620807946004, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨34489330363, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨174602234962, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r158057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 745810718482 835884417024 :=
  path (face J) hinv route13r158057 (by decide +kernel)

/-- Row (2,12), `t = 158206 + 177147z`: buyer `746513788690 + 835884417024z`. -/
def route13r158206 : Chain :=
  ⟨⟨746513788690, 835884417024⟩, 19,
    [⟨⟨699067324747, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨276174745579, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r158206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 746513788690 835884417024 :=
  path (face J) hinv route13r158206 (by decide +kernel)

/-- Row (2,12), `t = 158240 + 177147z`: buyer `746674220818 + 835884417024z`. -/
def route13r158240 : Chain :=
  ⟨⟨746674220818, 835884417024⟩, 19,
    [⟨⟨552468195739, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r158240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 746674220818 835884417024 :=
  path (face J) hinv route13r158240 (by decide +kernel)

/-- Row (2,12), `t = 158354 + 177147z`: buyer `747212140306 + 835884417024z`. -/
def route13r158354 : Chain :=
  ⟨⟨747212140306, 835884417024⟩, 19,
    [⟨⟨295194919627, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨276433102324, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨276433102603, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨233240430322, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r158354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 747212140306 835884417024 :=
  path (face J) hinv route13r158354 (by decide +kernel)

/-- Row (2,12), `t = 158360 + 177147z`: buyer `747240451858 + 835884417024z`. -/
def route13r158360 : Chain :=
  ⟨⟨747240451858, 835884417024⟩, 19,
    [⟨⟨138221788267, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨552887152660, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨621998047243, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨310999023604, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r158360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 747240451858 835884417024 :=
  path (face J) hinv route13r158360 (by decide +kernel)

/-- Row (2,12), `t = 158380 + 177147z`: buyer `747334823698 + 835884417024z`. -/
def route13r158380 : Chain :=
  ⟨⟨747334823698, 835884417024⟩, 19,
    [⟨⟨138239244820, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1366867531, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨24603615595, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨466557451282, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r158380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 747334823698 835884417024 :=
  path (face J) hinv route13r158380 (by decide +kernel)

/-- Row (2,12), `t = 158467 + 177147z`: buyer `747745341202 + 835884417024z`. -/
def route13r158467 : Chain :=
  ⟨⟨747745341202, 835884417024⟩, 19,
    [⟨⟨69157590418, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3461783986, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨311209156891, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r158467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 747745341202 835884417024 :=
  path (face J) hinv route13r158467 (by decide +kernel)

/-- Row (2,12), `t = 158629 + 177147z`: buyer `748509753106 + 835884417024z`. -/
def route13r158629 : Chain :=
  ⟨⟨748509753106, 835884417024⟩, 19,
    [⟨⟨49284592795, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨166335500683, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨467290953874, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨58411369234, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨553826315764, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r158629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 748509753106 835884417024 :=
  path (face J) hinv route13r158629 (by decide +kernel)

/-- Row (2,12), `t = 158729 + 177147z`: buyer `748981612306 + 835884417024z`. -/
def route13r158729 : Chain :=
  ⟨⟨748981612306, 835884417024⟩, 19,
    [⟨⟨277087723435, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨175344574987, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨701378299954, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r158729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 748981612306 835884417024 :=
  path (face J) hinv route13r158729 (by decide +kernel)

/-- Row (2,12), `t = 158771 + 177147z`: buyer `749179793170 + 835884417024z`. -/
def route13r158771 : Chain :=
  ⟨⟨749179793170, 835884417024⟩, 19,
    [⟨⟨394629685291, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨138580520338, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨554322081970, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨311806171090, 347892350976⟩, true, 32, 32⟩], 19⟩

theorem row13r158771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 749179793170 835884417024 :=
  path (face J) hinv route13r158771 (by decide +kernel)

/-- Row (2,12), `t = 158846 + 177147z`: buyer `749533687570 + 835884417024z`. -/
def route13r158846 : Chain :=
  ⟨⟨749533687570, 835884417024⟩, 19,
    [⟨⟨69322991284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨207968973778, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨131605366267, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r158846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 749533687570 835884417024 :=
  path (face J) hinv route13r158846 (by decide +kernel)

/-- Row (2,12), `t = 158919 + 177147z`: buyer `749878144786 + 835884417024z`. -/
def route13r158919 : Chain :=
  ⟨⟨749878144786, 835884417024⟩, 19,
    [⟨⟨624193645483, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨21944307826, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨34677424756, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨702217851211, 782757789696⟩, true, 30, 30⟩,
     ⟨⟨624193645492, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r158919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 749878144786 835884417024 :=
  path (face J) hinv route13r158919 (by decide +kernel)

/-- Row (2,12), `t = 158933 + 177147z`: buyer `749944205074 + 835884417024z`. -/
def route13r158933 : Chain :=
  ⟨⟨749944205074, 835884417024⟩, 19,
    [⟨⟨355930550452, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨526709784628, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨19507769803, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨277443837172, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r158933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 749944205074 835884417024 :=
  path (face J) hinv route13r158933 (by decide +kernel)

/-- Row (2,12), `t = 158999 + 177147z`: buyer `750255632146 + 835884417024z`. -/
def route13r158999 : Chain :=
  ⟨⟨750255632146, 835884417024⟩, 19,
    [⟨⟨633028189618, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨117095224402, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨555118100875, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r158999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 750255632146 835884417024 :=
  path (face J) hinv route13r158999 (by decide +kernel)

/-- Row (2,12), `t = 159050 + 177147z`: buyer `750496280338 + 835884417024z`. -/
def route13r159050 : Chain :=
  ⟨⟨750496280338, 835884417024⟩, 19,
    [⟨⟨555296157739, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r159050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 750496280338 835884417024 :=
  path (face J) hinv route13r159050 (by decide +kernel)

/-- Row (2,12), `t = 159184 + 177147z`: buyer `751128571666 + 835884417024z`. -/
def route13r159184 : Chain :=
  ⟨⟨751128571666, 835884417024⟩, 19,
    [⟨⟨148371075883, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨555763993435, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r159184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 751128571666 835884417024 :=
  path (face J) hinv route13r159184 (by decide +kernel)

/-- Row (2,12), `t = 159383 + 177147z`: buyer `752067571474 + 835884417024z`. -/
def route13r159383 : Chain :=
  ⟨⟨752067571474, 835884417024⟩, 19,
    [⟨⟨556458764347, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨176067030907, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r159383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 752067571474 835884417024 :=
  path (face J) hinv route13r159383 (by decide +kernel)

/-- Row (2,12), `t = 159464 + 177147z`: buyer `752449777426 + 835884417024z`. -/
def route13r159464 : Chain :=
  ⟨⟨752449777426, 835884417024⟩, 19,
    [⟨⟨234875345851, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨74316027403, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨278370780274, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r159464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 752449777426 835884417024 :=
  path (face J) hinv route13r159464 (by decide +kernel)

/-- Row (2,12), `t = 159600 + 177147z`: buyer `753091505938 + 835884417024z`. -/
def route13r159600 : Chain :=
  ⟨⟨753091505938, 835884417024⟩, 19,
    [⟨⟨669414671947, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨235075659796, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨139304094715, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r159600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 753091505938 835884417024 :=
  path (face J) hinv route13r159600 (by decide +kernel)

/-- Row (2,12), `t = 159725 + 177147z`: buyer `753681329938 + 835884417024z`. -/
def route13r159725 : Chain :=
  ⟨⟨753681329938, 835884417024⟩, 19,
    [⟨⟨313679695915, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨69706599058, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨49625108146, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨139413198187, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r159725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 753681329938 835884417024 :=
  path (face J) hinv route13r159725 (by decide +kernel)

/-- Row (2,12), `t = 159980 + 177147z`: buyer `754884570898 + 835884417024z`. -/
def route13r159980 : Chain :=
  ⟨⟨754884570898, 835884417024⟩, 19,
    [⟨⟨397634671090, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨69817884436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨104726826955, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨558543077083, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r159980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 754884570898 835884417024 :=
  path (face J) hinv route13r159980 (by decide +kernel)

/-- Row (2,12), `t = 159998 + 177147z`: buyer `754969505554 + 835884417024z`. -/
def route13r159998 : Chain :=
  ⟨⟨754969505554, 835884417024⟩, 19,
    [⟨⟨132559803442, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2330152795, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨139651480171, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r159998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 754969505554 835884417024 :=
  path (face J) hinv route13r159998 (by decide +kernel)

/-- Row (2,12), `t = 160330 + 177147z`: buyer `756536078098 + 835884417024z`. -/
def route13r160330 : Chain :=
  ⟨⟨756536078098, 835884417024⟩, 19,
    [⟨⟨34985314747, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨177113155915, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨3502481842, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨629735665492, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨139941258994, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r160330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 756536078098 835884417024 :=
  path (face J) hinv route13r160330 (by decide +kernel)

/-- Row (2,12), `t = 160391 + 177147z`: buyer `756823912210 + 835884417024z`. -/
def route13r160391 : Chain :=
  ⟨⟨756823912210, 835884417024⟩, 19,
    [⟨⟨104995876114, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7382522539, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨139994501554, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨314987628466, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨472481442523, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r160391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 756823912210 835884417024 :=
  path (face J) hinv route13r160391 (by decide +kernel)

/-- Row (2,12), `t = 160484 + 177147z`: buyer `757262741266 + 835884417024z`. -/
def route13r160484 : Chain :=
  ⟨⟨757262741266, 835884417024⟩, 19,
    [⟨⟨224374145554, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨39396283444, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨70037837236, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r160484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 757262741266 835884417024 :=
  path (face J) hinv route13r160484 (by decide +kernel)

/-- Row (2,12), `t = 160762 + 177147z`: buyer `758574509842 + 835884417024z`. -/
def route13r160762 : Chain :=
  ⟨⟨758574509842, 835884417024⟩, 19,
    [⟨⟨420954961771, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨168572113291, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨118393582996, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨561273282379, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r160762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 758574509842 835884417024 :=
  path (face J) hinv route13r160762 (by decide +kernel)

/-- Row (2,12), `t = 160890 + 177147z`: buyer `759178489618 + 835884417024z`. -/
def route13r160890 : Chain :=
  ⟨⟨759178489618, 835884417024⟩, 19,
    [⟨⟨280860085099, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨4388438827, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨52661265940, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨533195317810, 587068342272⟩, false, 28, 28⟩], 19⟩

theorem row13r160890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 759178489618 835884417024 :=
  path (face J) hinv route13r160890 (by decide +kernel)

/-- Row (2,12), `t = 161033 + 177147z`: buyer `759853248274 + 835884417024z`. -/
def route13r161033 : Chain :=
  ⟨⟨759853248274, 835884417024⟩, 19,
    [⟨⟨70277428459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨133417305595, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r161033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 759853248274 835884417024 :=
  path (face J) hinv route13r161033 (by decide +kernel)

/-- Row (2,12), `t = 161045 + 177147z`: buyer `759909871378 + 835884417024z`. -/
def route13r161045 : Chain :=
  ⟨⟨759909871378, 835884417024⟩, 19,
    [⟨⟨562261323412, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨79067998603, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨316271994427, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r161045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 759909871378 835884417024 :=
  path (face J) hinv route13r161045 (by decide +kernel)

/-- Row (2,12), `t = 161188 + 177147z`: buyer `760584630034 + 835884417024z`. -/
def route13r161188 : Chain :=
  ⟨⟨760584630034, 835884417024⟩, 19,
    [⟨⟨133545723787, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨158276413387, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨562760580916, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r161188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 760584630034 835884417024 :=
  path (face J) hinv route13r161188 (by decide +kernel)

/-- Row (2,12), `t = 161219 + 177147z`: buyer `760730906386 + 835884417024z`. -/
def route13r161219 : Chain :=
  ⟨⟨760730906386, 835884417024⟩, 19,
    [⟨⟨641866702258, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨100178555572, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨281434405780, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r161219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 760730906386 835884417024 :=
  path (face J) hinv route13r161219 (by decide +kernel)

/-- Row (2,12), `t = 161387 + 177147z`: buyer `761523629842 + 835884417024z`. -/
def route13r161387 : Chain :=
  ⟨⟨761523629842, 835884417024⟩, 19,
    [⟨⟨563455351819, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨267421192372, 293534171136⟩, false, 27, 27⟩], 19⟩

theorem row13r161387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 761523629842 835884417024 :=
  path (face J) hinv route13r161387 (by decide +kernel)

/-- Row (2,12), `t = 161421 + 177147z`: buyer `761684061970 + 835884417024z`. -/
def route13r161421 : Chain :=
  ⟨⟨761684061970, 835884417024⟩, 19,
    [⟨⟨89159176891, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨634020813460, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨70446757051, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨356636707570, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r161421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 761684061970 835884417024 :=
  path (face J) hinv route13r161421 (by decide +kernel)

/-- Row (2,12), `t = 161516 + 177147z`: buyer `762132328210 + 835884417024z`. -/
def route13r161516 : Chain :=
  ⟨⟨762132328210, 835884417024⟩, 19,
    [⟨⟨643049151922, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨211464649108, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1045449010, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨563905730962, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r161516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762132328210 835884417024 :=
  path (face J) hinv route13r161516 (by decide +kernel)

/-- Row (2,12), `t = 161672 + 177147z`: buyer `762868428562 + 835884417024z`. -/
def route13r161672 : Chain :=
  ⟨⟨762868428562, 835884417024⟩, 19,
    [⟨⟨267893439931, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨282225187540, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨301380119956, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨141112593874, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r161672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762868428562 835884417024 :=
  path (face J) hinv route13r161672 (by decide +kernel)

/-- Row (2,12), `t = 161750 + 177147z`: buyer `763236478738 + 835884417024z`. -/
def route13r161750 : Chain :=
  ⟨⟨763236478738, 835884417024⟩, 19,
    [⟨⟨238242388114, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨714727164340, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨150762761227, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨134011343323, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨282361348882, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r161750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763236478738 835884417024 :=
  path (face J) hinv route13r161750 (by decide +kernel)

/-- Row (2,12), `t = 161762 + 177147z`: buyer `763293101842 + 835884417024z`. -/
def route13r161762 : Chain :=
  ⟨⟨763293101842, 835884417024⟩, 19,
    [⟨⟨564764593492, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨4412223316, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨211786722226, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨745403419, 816293376⟩, true, 9, 9⟩,
     ⟨⟨134021285371, 146767085568⟩, false, 26, 26⟩], 19⟩

theorem row13r161762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763293101842 835884417024 :=
  path (face J) hinv route13r161762 (by decide +kernel)

/-- Row (2,12), `t = 161831 + 177147z`: buyer `763618684690 + 835884417024z`. -/
def route13r161831 : Chain :=
  ⟨⟨763618684690, 835884417024⟩, 19,
    [⟨⟨79453897588, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨423754120468, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨565005493963, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r161831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763618684690 835884417024 :=
  path (face J) hinv route13r161831 (by decide +kernel)

/-- Row (2,12), `t = 161868 + 177147z`: buyer `763793272594 + 835884417024z`. -/
def route13r161868 : Chain :=
  ⟨⟨763793272594, 835884417024⟩, 19,
    [⟨⟨678927353419, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨565134672475, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r161868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763793272594 835884417024 :=
  path (face J) hinv route13r161868 (by decide +kernel)

/-- Row (2,12), `t = 161905 + 177147z`: buyer `763967860498 + 835884417024z`. -/
def route13r161905 : Chain :=
  ⟨⟨763967860498, 835884417024⟩, 19,
    [⟨⟨565263850987, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r161905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763967860498 835884417024 :=
  path (face J) hinv route13r161905 (by decide +kernel)

/-- Row (2,12), `t = 161913 + 177147z`: buyer `764005609234 + 835884417024z`. -/
def route13r161913 : Chain :=
  ⟨⟨764005609234, 835884417024⟩, 19,
    [⟨⟨679116097099, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨746099227, 816293376⟩, false, 9, 9⟩,
     ⟨⟨141322945195, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨282645890740, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r161913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764005609234 835884417024 :=
  path (face J) hinv route13r161913 (by decide +kernel)

/-- Row (2,12), `t = 161945 + 177147z`: buyer `764156604178 + 835884417024z`. -/
def route13r161945 : Chain :=
  ⟨⟨764156604178, 835884417024⟩, 19,
    [⟨⟨644757134770, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨226416771604, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨159019735348, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨141350875858, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r161945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764156604178 835884417024 :=
  path (face J) hinv route13r161945 (by decide +kernel)

/-- Row (2,12), `t = 162011 + 177147z`: buyer `764468031250 + 835884417024z`. -/
def route13r162011 : Chain :=
  ⟨⟨764468031250, 835884417024⟩, 19,
    [⟨⟨645019901362, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨178970110651, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨238626814132, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨35834438962, 39182082048⟩, true, 13, 13⟩,
     ⟨⟨44742527659, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨141408482491, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r162011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764468031250 835884417024 :=
  path (face J) hinv route13r162011 (by decide +kernel)

/-- Row (2,12), `t = 162056 + 177147z`: buyer `764680367890 + 835884417024z`. -/
def route13r162056 : Chain :=
  ⟨⟨764680367890, 835884417024⟩, 19,
    [⟨⟨134264865691, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨282895519483, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r162056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764680367890 835884417024 :=
  path (face J) hinv route13r162056 (by decide +kernel)

/-- Row (2,12), `t = 162058 + 177147z`: buyer `764689805074 + 835884417024z`. -/
def route13r162058 : Chain :=
  ⟨⟨764689805074, 835884417024⟩, 19,
    [⟨⟨134266522699, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨67133261332, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨238696040395, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨565798021588, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r162058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764689805074 835884417024 :=
  path (face J) hinv route13r162058 (by decide +kernel)

/-- Row (2,12), `t = 162104 + 177147z`: buyer `764906860306 + 835884417024z`. -/
def route13r162104 : Chain :=
  ⟨⟨764906860306, 835884417024⟩, 19,
    [⟨⟨226639069714, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨424468966411, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨141489655444, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨565958621899, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r162104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 764906860306 835884417024 :=
  path (face J) hinv route13r162104 (by decide +kernel)

/-- Row (2,12), `t = 162155 + 177147z`: buyer `765147508498 + 835884417024z`. -/
def route13r162155 : Chain :=
  ⟨⟨765147508498, 835884417024⟩, 19,
    [⟨⟨566136678763, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r162155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 765147508498 835884417024 :=
  path (face J) hinv route13r162155 (by decide +kernel)

/-- Row (2,12), `t = 162428 + 177147z`: buyer `766435684114 + 835884417024z`. -/
def route13r162428 : Chain :=
  ⟨⟨766435684114, 835884417024⟩, 19,
    [⟨⟨538292277451, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨567089806699, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r162428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 766435684114 835884417024 :=
  path (face J) hinv route13r162428 (by decide +kernel)

/-- Row (2,12), `t = 162436 + 177147z`: buyer `766473432850 + 835884417024z`. -/
def route13r162436 : Chain :=
  ⟨⟨766473432850, 835884417024⟩, 19,
    [⟨⟨283558868596, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨425338302898, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨106334575723, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r162436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 766473432850 835884417024 :=
  path (face J) hinv route13r162436 (by decide +kernel)

/-- Row (2,12), `t = 162653 + 177147z`: buyer `767497367314 + 835884417024z`. -/
def route13r162653 : Chain :=
  ⟨⟨767497367314, 835884417024⟩, 19,
    [⟨⟨22459913812, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨283937675851, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r162653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 767497367314 835884417024 :=
  path (face J) hinv route13r162653 (by decide +kernel)

/-- Row (2,12), `t = 162926 + 177147z`: buyer `768785542930 + 835884417024z`. -/
def route13r162926 : Chain :=
  ⟨⟨768785542930, 835884417024⟩, 19,
    [⟨⟨364872826036, 396718580736⟩, false, 10, 10⟩,
     ⟨⟨319966019794, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨213310679860, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨284414239819, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r162926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 768785542930 835884417024 :=
  path (face J) hinv route13r162926 (by decide +kernel)

/-- Row (2,12), `t = 162932 + 177147z`: buyer `768813854482 + 835884417024z`. -/
def route13r162932 : Chain :=
  ⟨⟨768813854482, 835884417024⟩, 19,
    [⟨⟨455593395250, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨296610283, 322486272⟩, true, 14, 14⟩,
     ⟨⟨113898348820, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨568849427506, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r162932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 768813854482 835884417024 :=
  path (face J) hinv route13r162932 (by decide +kernel)

/-- Row (2,12), `t = 163002 + 177147z`: buyer `769144155922 + 835884417024z`. -/
def route13r163002 : Chain :=
  ⟨⟨769144155922, 835884417024⟩, 19,
    [⟨⟨683683694155, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨527533714, 573308928⟩, true, 18, 18⟩,
     ⟨⟨569093819284, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r163002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 769144155922 835884417024 :=
  path (face J) hinv route13r163002 (by decide +kernel)

/-- Row (2,12), `t = 163084 + 177147z`: buyer `769531080466 + 835884417024z`. -/
def route13r163084 : Chain :=
  ⟨⟨769531080466, 835884417024⟩, 19,
    [⟨⟨284690053387, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨142345026676, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨53379385003, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨53379385012, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r163084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 769531080466 835884417024 :=
  path (face J) hinv route13r163084 (by decide +kernel)

/-- Row (2,12), `t = 163247 + 177147z`: buyer `770300210962 + 835884417024z`. -/
def route13r163247 : Chain :=
  ⟨⟨770300210962, 835884417024⟩, 19,
    [⟨⟨152158066363, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨569949190507, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r163247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 770300210962 835884417024 :=
  path (face J) hinv route13r163247 (by decide +kernel)

/-- Row (2,12), `t = 163673 + 177147z`: buyer `772310331154 + 835884417024z`. -/
def route13r163673 : Chain :=
  ⟨⟨772310331154, 835884417024⟩, 19,
    [⟨⟨76277563570, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨19069390891, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨285718244500, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨571436489044, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r163673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 772310331154 835884417024 :=
  path (face J) hinv route13r163673 (by decide +kernel)

/-- Row (2,12), `t = 163847 + 177147z`: buyer `773131366162 + 835884417024z`. -/
def route13r163847 : Chain :=
  ⟨⟨773131366162, 835884417024⟩, 19,
    [⟨⟨286021988587, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r163847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 773131366162 835884417024 :=
  path (face J) hinv route13r163847 (by decide +kernel)

/-- Row (2,12), `t = 163946 + 177147z`: buyer `773598506770 + 835884417024z`. -/
def route13r163946 : Chain :=
  ⟨⟨773598506770, 835884417024⟩, 19,
    [⟨⟨652723740082, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨572389616971, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨572389616980, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r163946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 773598506770 835884417024 :=
  path (face J) hinv route13r163946 (by decide +kernel)

/-- Row (2,12), `t = 164117 + 177147z`: buyer `774405386002 + 835884417024z`. -/
def route13r164117 : Chain :=
  ⟨⟨774405386002, 835884417024⟩, 19,
    [⟨⟨362593102546, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨5665517227, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨572986631179, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r164117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 774405386002 835884417024 :=
  path (face J) hinv route13r164117 (by decide +kernel)

/-- Row (2,12), `t = 164422 + 177147z`: buyer `775844556562 + 835884417024z`. -/
def route13r164422 : Chain :=
  ⟨⟨775844556562, 835884417024⟩, 19,
    [⟨⟨143512870267, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨172409901490, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨9578327851, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨204337660987, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r164422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 775844556562 835884417024 :=
  path (face J) hinv route13r164422 (by decide +kernel)

/-- Row (2,12), `t = 164441 + 177147z`: buyer `775934209810 + 835884417024z`. -/
def route13r164441 : Chain :=
  ⟨⟨775934209810, 835884417024⟩, 19,
    [⟨⟨574117815979, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r164441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 775934209810 835884417024 :=
  path (face J) hinv route13r164441 (by decide +kernel)

/-- Row (2,12), `t = 164543 + 177147z`: buyer `776415506194 + 835884417024z`. -/
def route13r164543 : Chain :=
  ⟨⟨776415506194, 835884417024⟩, 19,
    [⟨⟨153366025915, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨143618482315, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨45441785458, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨574473929716, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r164543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 776415506194 835884417024 :=
  path (face J) hinv route13r164543 (by decide +kernel)

/-- Row (2,12), `t = 164666 + 177147z`: buyer `776995893010 + 835884417024z`. -/
def route13r164666 : Chain :=
  ⟨⟨776995893010, 835884417024⟩, 19,
    [⟨⟨646766281099, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨3368574379, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨287451680491, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r164666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 776995893010 835884417024 :=
  path (face J) hinv route13r164666 (by decide +kernel)

/-- Row (2,12), `t = 164939 + 177147z`: buyer `778284068626 + 835884417024z`. -/
def route13r164939 : Chain :=
  ⟨⟨778284068626, 835884417024⟩, 19,
    [⟨⟨647838550036, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨215946183124, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨287928244459, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r164939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 778284068626 835884417024 :=
  path (face J) hinv route13r164939 (by decide +kernel)

/-- Row (2,12), `t = 165013 + 177147z`: buyer `778633244434 + 835884417024z`. -/
def route13r165013 : Chain :=
  ⟨⟨778633244434, 835884417024⟩, 19,
    [⟨⟨273429506962, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨288057422971, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r165013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 778633244434 835884417024 :=
  path (face J) hinv route13r165013 (by decide +kernel)

/-- Row (2,12), `t = 165260 + 177147z`: buyer `779798736658 + 835884417024z`. -/
def route13r165260 : Chain :=
  ⟨⟨779798736658, 835884417024⟩, 19,
    [⟨⟨72122149972, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36061075099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12836193202, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨576977199787, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r165260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 779798736658 835884417024 :=
  path (face J) hinv route13r165260 (by decide +kernel)

/-- Row (2,12), `t = 165314 + 177147z`: buyer `780053540626 + 835884417024z`. -/
def route13r165314 : Chain :=
  ⟨⟨780053540626, 835884417024⟩, 19,
    [⟨⟨273928266667, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨577165730779, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨288582865291, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r165314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 780053540626 835884417024 :=
  path (face J) hinv route13r165314 (by decide +kernel)

/-- Row (2,12), `t = 165413 + 177147z`: buyer `780520681234 + 835884417024z`. -/
def route13r165413 : Chain :=
  ⟨⟨780520681234, 835884417024⟩, 19,
    [⟨⟨137046155275, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨577511370388, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r165413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 780520681234 835884417024 :=
  path (face J) hinv route13r165413 (by decide +kernel)

/-- Row (2,12), `t = 165514 + 177147z`: buyer `780997259026 + 835884417024z`. -/
def route13r165514 : Chain :=
  ⟨⟨780997259026, 835884417024⟩, 19,
    [⟨⟨365679557938, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨173554946443, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨433397994571, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨144465998203, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r165514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 780997259026 835884417024 :=
  path (face J) hinv route13r165514 (by decide +kernel)

/-- Row (2,12), `t = 165533 + 177147z`: buyer `781086912274 + 835884417024z`. -/
def route13r165533 : Chain :=
  ⟨⟨781086912274, 835884417024⟩, 19,
    [⟨⟨659042082226, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨325085809339, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨694299477835, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨548582303467, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨577930327723, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r165533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 781086912274 835884417024 :=
  path (face J) hinv route13r165533 (by decide +kernel)

/-- Row (2,12), `t = 165559 + 177147z`: buyer `781209595666 + 835884417024z`. -/
def route13r165559 : Chain :=
  ⟨⟨781209595666, 835884417024⟩, 19,
    [⟨⟨289010550898, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨289010550907, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r165559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 781209595666 835884417024 :=
  path (face J) hinv route13r165559 (by decide +kernel)

/-- Row (2,12), `t = 165682 + 177147z`: buyer `781789982482 + 835884417024z`. -/
def route13r165682 : Chain :=
  ⟨⟨781789982482, 835884417024⟩, 19,
    [⟨⟨659635297714, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨144612633268, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨231641476372, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨54229737403, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨650756849716, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r165682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 781789982482 835884417024 :=
  path (face J) hinv route13r165682 (by decide +kernel)

/-- Row (2,12), `t = 165684 + 177147z`: buyer `781799419666 + 835884417024z`. -/
def route13r165684 : Chain :=
  ⟨⟨781799419666, 835884417024⟩, 19,
    [⟨⟨694932817483, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨61009191028, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3389399506, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨289228757851, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r165684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 781799419666 835884417024 :=
  path (face J) hinv route13r165684 (by decide +kernel)

/-- Row (2,12), `t = 166243 + 177147z`: buyer `784437112594 + 835884417024z`. -/
def route13r166243 : Chain :=
  ⟨⟨784437112594, 835884417024⟩, 19,
    [⟨⟨661868813746, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨652960303435, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨61215028363, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨435306868948, 463856467968⟩, false, 34, 34⟩,
     ⟨⟨72551144827, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r166243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 784437112594 835884417024 :=
  path (face J) hinv route13r166243 (by decide +kernel)

/-- Row (2,12), `t = 166361 + 177147z`: buyer `784993906450 + 835884417024z`. -/
def route13r166361 : Chain :=
  ⟨⟨784993906450, 835884417024⟩, 19,
    [⟨⟨465181574194, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨45943859179, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨580821133330, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r166361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 784993906450 835884417024 :=
  path (face J) hinv route13r166361 (by decide +kernel)

/-- Row (2,12), `t = 166431 + 177147z`: buyer `785324207890 + 835884417024z`. -/
def route13r166431 : Chain :=
  ⟨⟨785324207890, 835884417024⟩, 19,
    [⟨⟨217899571915, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨217899571924, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨581065525108, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r166431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 785324207890 835884417024 :=
  path (face J) hinv route13r166431 (by decide +kernel)

/-- Row (2,12), `t = 166468 + 177147z`: buyer `785498795794 + 835884417024z`. -/
def route13r166468 : Chain :=
  ⟨⟨785498795794, 835884417024⟩, 19,
    [⟨⟨145298675899, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨145298675890, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨183893636692, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r166468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 785498795794 835884417024 :=
  path (face J) hinv route13r166468 (by decide +kernel)

/-- Row (2,12), `t = 166480 + 177147z`: buyer `785555418898 + 835884417024z`. -/
def route13r166480 : Chain :=
  ⟨⟨785555418898, 835884417024⟩, 19,
    [⟨⟨245209190347, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨68965084747, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨290618299675, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r166480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 785555418898 835884417024 :=
  path (face J) hinv route13r166480 (by decide +kernel)

/-- Row (2,12), `t = 166607 + 177147z`: buyer `786154680082 + 835884417024z`. -/
def route13r166607 : Chain :=
  ⟨⟨786154680082, 835884417024⟩, 19,
    [⟨⟨663318011314, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨654389995339, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨290839997611, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨145419998932, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨654389995348, 695784701952⟩, false, 33, 33⟩], 19⟩

theorem row13r166607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 786154680082 835884417024 :=
  path (face J) hinv route13r166607 (by decide +kernel)

/-- Row (2,12), `t = 166735 + 177147z`: buyer `786758659858 + 835884417024z`. -/
def route13r166735 : Chain :=
  ⟨⟨786758659858, 835884417024⟩, 19,
    [⟨⟨163723186036, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨654892744114, 695784701952⟩, false, 33, 33⟩,
     ⟨⟨54574395346, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨291063441844, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r166735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 786758659858 835884417024 :=
  path (face J) hinv route13r166735 (by decide +kernel)

/-- Row (2,12), `t = 166829 + 177147z`: buyer `787202207506 + 835884417024z`. -/
def route13r166829 : Chain :=
  ⟨⟨787202207506, 835884417024⟩, 19,
    [⟨⟨233245098514, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨163815487570, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨17277414706, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨582455066932, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r166829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787202207506 835884417024 :=
  path (face J) hinv route13r166829 (by decide +kernel)

/-- Row (2,12), `t = 166838 + 177147z`: buyer `787244674834 + 835884417024z`. -/
def route13r166838 : Chain :=
  ⟨⟨787244674834, 835884417024⟩, 19,
    [⟨⟨664237694386, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨327648649906, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨582486488731, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r166838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787244674834 835884417024 :=
  path (face J) hinv route13r166838 (by decide +kernel)

/-- Row (2,12), `t = 166880 + 177147z`: buyer `787442855698 + 835884417024z`. -/
def route13r166880 : Chain :=
  ⟨⟨787442855698, 835884417024⟩, 19,
    [⟨⟨582633123787, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨163865566171, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨138261571444, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨737395047307, 782757789696⟩, true, 30, 30⟩], 19⟩

theorem row13r166880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787442855698 835884417024 :=
  path (face J) hinv route13r166880 (by decide +kernel)

/-- Row (2,12), `t = 167026 + 177147z`: buyer `788131770130 + 835884417024z`. -/
def route13r167026 : Chain :=
  ⟨⟨788131770130, 835884417024⟩, 19,
    [⟨⟨77840174827, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨291571427611, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r167026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 788131770130 835884417024 :=
  path (face J) hinv route13r167026 (by decide +kernel)

/-- Row (2,12), `t = 167111 + 177147z`: buyer `788532850450 + 835884417024z`. -/
def route13r167111 : Chain :=
  ⟨⟨788532850450, 835884417024⟩, 19,
    [⟨⟨665324592562, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨328184784370, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨583439616667, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r167111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 788532850450 835884417024 :=
  path (face J) hinv route13r167111 (by decide +kernel)

/-- Row (2,12), `t = 167503 + 177147z`: buyer `790382538514 + 835884417024z`. -/
def route13r167503 : Chain :=
  ⟨⟨790382538514, 835884417024⟩, 19,
    [⟨⟨292404105307, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨117093709396, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨46259243218, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨246715963858, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r167503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 790382538514 835884417024 :=
  path (face J) hinv route13r167503 (by decide +kernel)

/-- Row (2,12), `t = 167773 + 177147z`: buyer `791656558354 + 835884417024z`. -/
def route13r167773 : Chain :=
  ⟨⟨791656558354, 835884417024⟩, 19,
    [⟨⟨185335234507, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨234564906196, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨585750864628, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r167773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 791656558354 835884417024 :=
  path (face J) hinv route13r167773 (by decide +kernel)

/-- Row (2,12), `t = 167819 + 177147z`: buyer `791873613586 + 835884417024z`. -/
def route13r167819 : Chain :=
  ⟨⟨791873613586, 835884417024⟩, 19,
    [⟨⟨585911464939, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r167819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 791873613586 835884417024 :=
  path (face J) hinv route13r167819 (by decide +kernel)

/-- Row (2,12), `t = 167972 + 177147z`: buyer `792595558162 + 835884417024z`. -/
def route13r167972 : Chain :=
  ⟨⟨792595558162, 835884417024⟩, 19,
    [⟨⟨668752502194, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨586445635531, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨586445635540, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r167972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 792595558162 835884417024 :=
  path (face J) hinv route13r167972 (by decide +kernel)

/-- Row (2,12), `t = 168169 + 177147z`: buyer `793525120786 + 835884417024z`. -/
def route13r168169 : Chain :=
  ⟨⟨793525120786, 835884417024⟩, 19,
    [⟨⟨247696913179, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨293566711915, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r168169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 793525120786 835884417024 :=
  path (face J) hinv route13r168169 (by decide +kernel)

/-- Row (2,12), `t = 168175 + 177147z`: buyer `793553432338 + 835884417024z`. -/
def route13r168175 : Chain :=
  ⟨⟨793553432338, 835884417024⟩, 19,
    [⟨⟨495411501115, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨146788592923, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r168175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 793553432338 835884417024 :=
  path (face J) hinv route13r168175 (by decide +kernel)

/-- Row (2,12), `t = 168231 + 177147z`: buyer `793817673490 + 835884417024z`. -/
def route13r168231 : Chain :=
  ⟨⟨793817673490, 835884417024⟩, 19,
    [⟨⟨705615709771, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨587349884116, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨27532025803, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2450054548, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨743364698356, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r168231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 793817673490 835884417024 :=
  path (face J) hinv route13r168231 (by decide +kernel)

/-- Row (2,12), `t = 168319 + 177147z`: buyer `794232909586 + 835884417024z`. -/
def route13r168319 : Chain :=
  ⟨⟨794232909586, 835884417024⟩, 19,
    [⟨⟨587657120491, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨2451336139, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨743753543131, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r168319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 794232909586 835884417024 :=
  path (face J) hinv route13r168319 (by decide +kernel)

/-- Row (2,12), `t = 168335 + 177147z`: buyer `794308407058 + 835884417024z`. -/
def route13r168335 : Chain :=
  ⟨⟨794308407058, 835884417024⟩, 19,
    [⟨⟨670197718450, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨73464122683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23244507595, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨293856490738, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r168335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 794308407058 835884417024 :=
  path (face J) hinv route13r168335 (by decide +kernel)

/-- Row (2,12), `t = 168412 + 177147z`: buyer `794671738642 + 835884417024z`. -/
def route13r168412 : Chain :=
  ⟨⟨794671738642, 835884417024⟩, 19,
    [⟨⟨670504279474, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨558123361012, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨104648130226, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1090084690, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨146995453108, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r168412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 794671738642 835884417024 :=
  path (face J) hinv route13r168412 (by decide +kernel)

/-- Row (2,12), `t = 168442 + 177147z`: buyer `794813296402 + 835884417024z`. -/
def route13r168442 : Chain :=
  ⟨⟨794813296402, 835884417024⟩, 19,
    [⟨⟨418667086171, 440301256704⟩, true, 26, 26⟩,
     ⟨⟨93037130290, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨588086551954, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨294043275883, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r168442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 794813296402 835884417024 :=
  path (face J) hinv route13r168442 (by decide +kernel)

/-- Row (2,12), `t = 168490 + 177147z`: buyer `795039788818 + 835884417024z`. -/
def route13r168490 : Chain :=
  ⟨⟨795039788818, 835884417024⟩, 19,
    [⟨⟨628179586228, 660451885056⟩, true, 25, 25⟩,
     ⟨⟨176675508658, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨496339426036, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨588254134699, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r168490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 795039788818 835884417024 :=
  path (face J) hinv route13r168490 (by decide +kernel)

/-- Row (2,12), `t = 168632 + 177147z`: buyer `795709828882 + 835884417024z`. -/
def route13r168632 : Chain :=
  ⟨⟨795709828882, 835884417024⟩, 19,
    [⟨⟨147187475218, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨745136593300, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r168632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 795709828882 835884417024 :=
  path (face J) hinv route13r168632 (by decide +kernel)

/-- Row (2,12), `t = 168685 + 177147z`: buyer `795959914258 + 835884417024z`. -/
def route13r168685 : Chain :=
  ⟨⟨795959914258, 835884417024⟩, 19,
    [⟨⟨671591177650, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨82818975988, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨39306662443, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨147233735092, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r168685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 795959914258 835884417024 :=
  path (face J) hinv route13r168685 (by decide +kernel)

/-- Row (2,12), `t = 168717 + 177147z`: buyer `796110909202 + 835884417024z`. -/
def route13r168717 : Chain :=
  ⟨⟨796110909202, 835884417024⟩, 19,
    [⟨⟨707654141515, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨497008120690, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨27611562187, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨589046662324, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r168717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 796110909202 835884417024 :=
  path (face J) hinv route13r168717 (by decide +kernel)

/-- Row (2,12), `t = 168748 + 177147z`: buyer `796257185554 + 835884417024z`. -/
def route13r168748 : Chain :=
  ⟨⟨796257185554, 835884417024⟩, 19,
    [⟨⟨294577446475, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨165699813682, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨294577446484, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r168748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 796257185554 835884417024 :=
  path (face J) hinv route13r168748 (by decide +kernel)

/-- Row (2,12), `t = 168781 + 177147z`: buyer `796412899090 + 835884417024z`. -/
def route13r168781 : Chain :=
  ⟨⟨796412899090, 835884417024⟩, 19,
    [⟨⟨157316128210, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨294635053108, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3687096754, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨441952579675, 463856467968⟩, true, 34, 34⟩], 19⟩

theorem row13r168781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 796412899090 835884417024 :=
  path (face J) hinv route13r168781 (by decide +kernel)

/-- Row (2,12), `t = 168796 + 177147z`: buyer `796483677970 + 835884417024z`. -/
def route13r168796 : Chain :=
  ⟨⟨796483677970, 835884417024⟩, 19,
    [⟨⟨672033103282, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨589322475892, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨230464027, 241864704⟩, false, 12, 12⟩,
     ⟨⟨209773478971, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r168796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 796483677970 835884417024 :=
  path (face J) hinv route13r168796 (by decide +kernel)

/-- Row (2,12), `t = 169115 + 177147z`: buyer `797988908818 + 835884417024z`. -/
def route13r169115 : Chain :=
  ⟨⟨797988908818, 835884417024⟩, 19,
    [⟨⟨472882316338, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨31136284180, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨590436204148, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r169115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 797988908818 835884417024 :=
  path (face J) hinv route13r169115 (by decide +kernel)

/-- Row (2,12), `t = 169437 + 177147z`: buyer `799508295442 + 835884417024z`. -/
def route13r169437 : Chain :=
  ⟨⟨799508295442, 835884417024⟩, 19,
    [⟨⟨710674040395, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨295780203163, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r169437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 799508295442 835884417024 :=
  path (face J) hinv route13r169437 (by decide +kernel)

/-- Row (2,12), `t = 169483 + 177147z`: buyer `799725350674 + 835884417024z`. -/
def route13r169483 : Chain :=
  ⟨⟨799725350674, 835884417024⟩, 19,
    [⟨⟨249632299666, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨35104542139, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨295860503314, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨249632299675, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r169483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 799725350674 835884417024 :=
  path (face J) hinv route13r169483 (by decide +kernel)

/-- Row (2,12), `t = 169517 + 177147z`: buyer `799885782802 + 835884417024z`. -/
def route13r169517 : Chain :=
  ⟨⟨799885782802, 835884417024⟩, 19,
    [⟨⟨147959927803, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨561785350996, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨591839711218, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r169517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 799885782802 835884417024 :=
  path (face J) hinv route13r169517 (by decide +kernel)

/-- Row (2,12), `t = 169633 + 177147z`: buyer `800433139474 + 835884417024z`. -/
def route13r169633 : Chain :=
  ⟨⟨800433139474, 835884417024⟩, 19,
    [⟨⟨158110249771, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨46847481364, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨592244703307, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r169633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 800433139474 835884417024 :=
  path (face J) hinv route13r169633 (by decide +kernel)

/-- Row (2,12), `t = 169795 + 177147z`: buyer `801197551378 + 835884417024z`. -/
def route13r169795 : Chain :=
  ⟨⟨801197551378, 835884417024⟩, 19,
    [⟨⟨592810295707, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r169795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 801197551378 835884417024 :=
  path (face J) hinv route13r169795 (by decide +kernel)

/-- Row (2,12), `t = 169809 + 177147z`: buyer `801263611666 + 835884417024z`. -/
def route13r169809 : Chain :=
  ⟨⟨801263611666, 835884417024⟩, 19,
    [⟨⟨592859174059, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨316548587467, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨333483285547, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨592859174068, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r169809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 801263611666 835884417024 :=
  path (face J) hinv route13r169809 (by decide +kernel)

/-- Row (2,12), `t = 169823 + 177147z`: buyer `801329671954 + 835884417024z`. -/
def route13r169823 : Chain :=
  ⟨⟨801329671954, 835884417024⟩, 19,
    [⟨⟨676121910706, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨592908052411, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨500266169227, 521838526464⟩, true, 31, 31⟩], 19⟩

theorem row13r169823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 801329671954 835884417024 :=
  path (face J) hinv route13r169823 (by decide +kernel)

/-- Row (2,12), `t = 170017 + 177147z`: buyer `802245078802 + 835884417024z`. -/
def route13r170017 : Chain :=
  ⟨⟨802245078802, 835884417024⟩, 19,
    [⟨⟨148396341691, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨74198170738, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨37099085428, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨751256479828, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r170017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 802245078802 835884417024 :=
  path (face J) hinv route13r170017 (by decide +kernel)

/-- Row (2,12), `t = 170254 + 177147z`: buyer `803363385106 + 835884417024z`. -/
def route13r170254 : Chain :=
  ⟨⟨803363385106, 835884417024⟩, 19,
    [⟨⟨677837856178, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨148603201876, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨37150800427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨784534555, 816293376⟩, true, 9, 9⟩,
     ⟨⟨211585418299, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r170254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 803363385106 835884417024 :=
  path (face J) hinv route13r170254 (by decide +kernel)

/-- Row (2,12), `t = 170318 + 177147z`: buyer `803665374994 + 835884417024z`. -/
def route13r170318 : Chain :=
  ⟨⟨803665374994, 835884417024⟩, 19,
    [⟨⟨594636251419, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨188146626427, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r170318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 803665374994 835884417024 :=
  path (face J) hinv route13r170318 (by decide +kernel)

/-- Row (2,12), `t = 170341 + 177147z`: buyer `803773902610 + 835884417024z`. -/
def route13r170341 : Chain :=
  ⟨⟨803773902610, 835884417024⟩, 19,
    [⟨⟨594716551579, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r170341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 803773902610 835884417024 :=
  path (face J) hinv route13r170341 (by decide +kernel)

/-- Row (2,12), `t = 170348 + 177147z`: buyer `803806932754 + 835884417024z`. -/
def route13r170348 : Chain :=
  ⟨⟨803806932754, 835884417024⟩, 19,
    [⟨⟨111513935764, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨62726588875, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨31363294420, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨297370495378, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r170348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 803806932754 835884417024 :=
  path (face J) hinv route13r170348 (by decide +kernel)

/-- Row (2,12), `t = 170543 + 177147z`: buyer `804727058194 + 835884417024z`. -/
def route13r170543 : Chain :=
  ⟨⟨804727058194, 835884417024⟩, 19,
    [⟨⟨188395177771, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨211944575035, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨317916862228, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨148855449106, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r170543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 804727058194 835884417024 :=
  path (face J) hinv route13r170543 (by decide +kernel)

/-- Row (2,12), `t = 170621 + 177147z`: buyer `805095108370 + 835884417024z`. -/
def route13r170621 : Chain :=
  ⟨⟨805095108370, 835884417024⟩, 19,
    [⟨⟨111692647252, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨736255243, 764411904⟩, false, 20, 20⟩,
     ⟨⟨297847059346, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r170621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805095108370 835884417024 :=
  path (face J) hinv route13r170621 (by decide +kernel)

/-- Row (2,12), `t = 170761 + 177147z`: buyer `805755711250 + 835884417024z`. -/
def route13r170761 : Chain :=
  ⟨⟨805755711250, 835884417024⟩, 19,
    [⟨⟨377271992827, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨70738498603, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨159161622004, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨298091451124, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r170761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805755711250 835884417024 :=
  path (face J) hinv route13r170761 (by decide +kernel)

/-- Row (2,12), `t = 170779 + 177147z`: buyer `805840645906 + 835884417024z`. -/
def route13r170779 : Chain :=
  ⟨⟨805840645906, 835884417024⟩, 19,
    [⟨⟨53059466395, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨335388232027, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨754623522100, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨298122872923, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r170779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805840645906 835884417024 :=
  path (face J) hinv route13r170779 (by decide +kernel)

/-- Row (2,12), `t = 170927 + 177147z`: buyer `806538997522 + 835884417024z`. -/
def route13r170927 : Chain :=
  ⟨⟨806538997522, 835884417024⟩, 19,
    [⟨⟨94409686036, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4978635787, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨298381229947, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r170927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 806538997522 835884417024 :=
  path (face J) hinv route13r170927 (by decide +kernel)

/-- Row (2,12), `t = 170933 + 177147z`: buyer `806567309074 + 835884417024z`. -/
def route13r170933 : Chain :=
  ⟨⟨806567309074, 835884417024⟩, 19,
    [⟨⟨141619500082, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨74597925970, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r170933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 806567309074 835884417024 :=
  path (face J) hinv route13r170933 (by decide +kernel)

/-- Row (2,12), `t = 170984 + 177147z`: buyer `806807957266 + 835884417024z`. -/
def route13r170984 : Chain :=
  ⟨⟨806807957266, 835884417024⟩, 19,
    [⟨⟨149240366155, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨74620183051, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨70830876907, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨596961464626, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r170984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 806807957266 835884417024 :=
  path (face J) hinv route13r170984 (by decide +kernel)

/-- Row (2,12), `t = 171103 + 177147z`: buyer `807369469714 + 835884417024z`. -/
def route13r171103 : Chain :=
  ⟨⟨807369469714, 835884417024⟩, 19,
    [⟨⟨298688465323, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r171103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 807369469714 835884417024 :=
  path (face J) hinv route13r171103 (by decide +kernel)

/-- Row (2,12), `t = 171268 + 177147z`: buyer `808148037394 + 835884417024z`. -/
def route13r171268 : Chain :=
  ⟨⟨808148037394, 835884417024⟩, 19,
    [⟨⟨189196065451, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨112116186802, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨252261420562, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨298976498443, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨756784261810, 782757789696⟩, false, 30, 30⟩], 19⟩

theorem row13r171268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 808148037394 835884417024 :=
  path (face J) hinv route13r171268 (by decide +kernel)

/-- Row (2,12), `t = 171292 + 177147z`: buyer `808261283602 + 835884417024z`. -/
def route13r171292 : Chain :=
  ⟨⟨808261283602, 835884417024⟩, 19,
    [⟨⟨283833866386, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨35479233298, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨299018394226, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r171292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 808261283602 835884417024 :=
  path (face J) hinv route13r171292 (by decide +kernel)

/-- Row (2,12), `t = 171410 + 177147z`: buyer `808818077458 + 835884417024z`. -/
def route13r171410 : Chain :=
  ⟨⟨808818077458, 835884417024⟩, 19,
    [⟨⟨479299601458, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨598448763163, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r171410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 808818077458 835884417024 :=
  path (face J) hinv route13r171410 (by decide +kernel)

/-- Row (2,12), `t = 171484 + 177147z`: buyer `809167253266 + 835884417024z`. -/
def route13r171484 : Chain :=
  ⟨⟨809167253266, 835884417024⟩, 19,
    [⟨⟨189434674747, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨598707120187, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r171484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 809167253266 835884417024 :=
  path (face J) hinv route13r171484 (by decide +kernel)

/-- Row (2,12), `t = 171524 + 177147z`: buyer `809355996946 + 835884417024z`. -/
def route13r171524 : Chain :=
  ⟨⟨809355996946, 835884417024⟩, 19,
    [⟨⟨224567539732, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨5921214427, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨336851309611, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨299423386315, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r171524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 809355996946 835884417024 :=
  path (face J) hinv route13r171524 (by decide +kernel)

/-- Row (2,12), `t = 171683 + 177147z`: buyer `810106253074 + 835884417024z`. -/
def route13r171683 : Chain :=
  ⟨⟨810106253074, 835884417024⟩, 19,
    [⟨⟨505745345611, 521838526464⟩, true, 31, 31⟩,
     ⟨⟨379309009204, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨599401891099, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r171683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 810106253074 835884417024 :=
  path (face J) hinv route13r171683 (by decide +kernel)

/-- Row (2,12), `t = 171955 + 177147z`: buyer `811389710098 + 835884417024z`. -/
def route13r171955 : Chain :=
  ⟨⟨811389710098, 835884417024⟩, 19,
    [⟨⟨300175763860, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨31659162571, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨213699347515, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r171955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 811389710098 835884417024 :=
  path (face J) hinv route13r171955 (by decide +kernel)

/-- Row (2,12), `t = 172172 + 177147z`: buyer `812413644562 + 835884417024z`. -/
def route13r172172 : Chain :=
  ⟨⟨812413644562, 835884417024⟩, 19,
    [⟨⟨300554571115, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r172172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 812413644562 835884417024 :=
  path (face J) hinv route13r172172 (by decide +kernel)

/-- Row (2,12), `t = 172280 + 177147z`: buyer `812923252498 + 835884417024z`. -/
def route13r172280 : Chain :=
  ⟨⟨812923252498, 835884417024⟩, 19,
    [⟨⟨142735495636, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨601486203835, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r172280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 812923252498 835884417024 :=
  path (face J) hinv route13r172280 (by decide +kernel)

/-- Row (2,12), `t = 172345 + 177147z`: buyer `813229960978 + 835884417024z`. -/
def route13r172345 : Chain :=
  ⟨⟨813229960978, 835884417024⟩, 19,
    [⟨⟨686162779570, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨601713139051, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨601713139060, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r172345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 813229960978 835884417024 :=
  path (face J) hinv route13r172345 (by decide +kernel)

/-- Row (2,12), `t = 172361 + 177147z`: buyer `813305458450 + 835884417024z`. -/
def route13r172361 : Chain :=
  ⟨⟨813305458450, 835884417024⟩, 19,
    [⟨⟨126935648443, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨300884499595, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨53550976690, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨300884500018, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r172361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 813305458450 835884417024 :=
  path (face J) hinv route13r172361 (by decide +kernel)

/-- Row (2,12), `t = 172451 + 177147z`: buyer `813730131730 + 835884417024z`. -/
def route13r172451 : Chain :=
  ⟨⟨813730131730, 835884417024⟩, 19,
    [⟨⟨686584798642, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨150520804507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨84667952404, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨508007715220, 521838526464⟩, false, 31, 31⟩], 19⟩

theorem row13r172451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 813730131730 835884417024 :=
  path (face J) hinv route13r172451 (by decide +kernel)

/-- Row (2,12), `t = 172468 + 177147z`: buyer `813810347794 + 835884417024z`. -/
def route13r172468 : Chain :=
  ⟨⟨813810347794, 835884417024⟩, 19,
    [⟨⟨160752661291, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨571565017522, 587068342272⟩, false, 28, 28⟩,
     ⟨⟨180846743986, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨301071285163, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r172468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 813810347794 835884417024 :=
  path (face J) hinv route13r172468 (by decide +kernel)

/-- Row (2,12), `t = 172544 + 177147z`: buyer `814168960786 + 835884417024z`. -/
def route13r172544 : Chain :=
  ⟨⟨814168960786, 835884417024⟩, 19,
    [⟨⟨84713612338, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨602407909972, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r172544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814168960786 835884417024 :=
  path (face J) hinv route13r172544 (by decide +kernel)

/-- Row (2,12), `t = 172553 + 177147z`: buyer `814211428114 + 835884417024z`. -/
def route13r172553 : Chain :=
  ⟨⟨814211428114, 835884417024⟩, 19,
    [⟨⟨150609832939, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2512998235, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨602439331771, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r172553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814211428114 835884417024 :=
  path (face J) hinv route13r172553 (by decide +kernel)

/-- Row (2,12), `t = 172622 + 177147z`: buyer `814537010962 + 835884417024z`. -/
def route13r172622 : Chain :=
  ⟨⟨814537010962, 835884417024⟩, 19,
    [⟨⟨95345896114, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨84751907698, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨150670058059, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r172622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814537010962 835884417024 :=
  path (face J) hinv route13r172622 (by decide +kernel)

/-- Row (2,12), `t = 172649 + 177147z`: buyer `814664412946 + 835884417024z`. -/
def route13r172649 : Chain :=
  ⟨⟨814664412946, 835884417024⟩, 19,
    [⟨⟨95360809195, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5297822731, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨301387248820, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r172649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814664412946 835884417024 :=
  path (face J) hinv route13r172649 (by decide +kernel)

/-- Row (2,12), `t = 172711 + 177147z`: buyer `814956965650 + 835884417024z`. -/
def route13r172711 : Chain :=
  ⟨⟨814956965650, 835884417024⟩, 19,
    [⟨⟨160979153707, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨235809307, 241864704⟩, true, 12, 12⟩,
     ⟨⟨2649862612, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨150747739732, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r172711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814956965650 835884417024 :=
  path (face J) hinv route13r172711 (by decide +kernel)

/-- Row (2,12), `t = 172757 + 177147z`: buyer `815174020882 + 835884417024z`. -/
def route13r172757 : Chain :=
  ⟨⟨815174020882, 835884417024⟩, 19,
    [⟨⟨603151559227, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨107348019211, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨84818188018, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r172757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 815174020882 835884417024 :=
  path (face J) hinv route13r172757 (by decide +kernel)

/-- Row (2,12), `t = 172792 + 177147z`: buyer `815339171602 + 835884417024z`. -/
def route13r172792 : Chain :=
  ⟨⟨815339171602, 835884417024⟩, 19,
    [⟨⟨301636877563, 309237645312⟩, true, 35, 35⟩], 19⟩

theorem row13r172792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 815339171602 835884417024 :=
  path (face J) hinv route13r172792 (by decide +kernel)

/-- Row (2,12), `t = 172817 + 177147z`: buyer `815457136402 + 835884417024z`. -/
def route13r172817 : Chain :=
  ⟨⟨815457136402, 835884417024⟩, 19,
    [⟨⟨214770603826, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨241616929339, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨53692650964, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨113130194635, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨603361037908, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r172817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 815457136402 835884417024 :=
  path (face J) hinv route13r172817 (by decide +kernel)

/-- Row (2,12), `t = 172940 + 177147z`: buyer `816037523218 + 835884417024z`. -/
def route13r172940 : Chain :=
  ⟨⟨816037523218, 835884417024⟩, 19,
    [⟨⟨301895234587, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r172940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 816037523218 835884417024 :=
  path (face J) hinv route13r172940 (by decide +kernel)

/-- Row (2,12), `t = 173039 + 177147z`: buyer `816504663826 + 835884417024z`. -/
def route13r173039 : Chain :=
  ⟨⟨816504663826, 835884417024⟩, 19,
    [⟨⟨75517013620, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30240913483, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨604136108980, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 816504663826 835884417024 :=
  path (face J) hinv route13r173039 (by decide +kernel)

/-- Row (2,12), `t = 173158 + 177147z`: buyer `817066176274 + 835884417024z`. -/
def route13r173158 : Chain :=
  ⟨⟨817066176274, 835884417024⟩, 19,
    [⟨⟨151137893746, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨151137893755, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨143462922571, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨382567793554, 391378894848⟩, false, 29, 29⟩], 19⟩

theorem row13r173158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817066176274 835884417024 :=
  path (face J) hinv route13r173158 (by decide +kernel)

/-- Row (2,12), `t = 173213 + 177147z`: buyer `817325698834 + 835884417024z`. -/
def route13r173213 : Chain :=
  ⟨⟨817325698834, 835884417024⟩, 19,
    [⟨⟨689618558386, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨382689307540, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨95672326834, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨302371798555, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r173213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817325698834 835884417024 :=
  path (face J) hinv route13r173213 (by decide +kernel)

/-- Row (2,12), `t = 173252 + 177147z`: buyer `817509723922 + 835884417024z`. -/
def route13r173252 : Chain :=
  ⟨⟨817509723922, 835884417024⟩, 19,
    [⟨⟨689773829554, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨604879758235, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨302439879019, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨765550944532, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨340244864011, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r173252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817509723922 835884417024 :=
  path (face J) hinv route13r173252 (by decide +kernel)

/-- Row (2,12), `t = 173298 + 177147z`: buyer `817726779154 + 835884417024z`. -/
def route13r173298 : Chain :=
  ⟨⟨817726779154, 835884417024⟩, 19,
    [⟨⟨605040358555, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817726779154 835884417024 :=
  path (face J) hinv route13r173298 (by decide +kernel)

/-- Row (2,12), `t = 173344 + 177147z`: buyer `817943834386 + 835884417024z`. -/
def route13r173344 : Chain :=
  ⟨⟨817943834386, 835884417024⟩, 19,
    [⟨⟨226950359563, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨287234048818, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨605200958866, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 817943834386 835884417024 :=
  path (face J) hinv route13r173344 (by decide +kernel)

/-- Row (2,12), `t = 173423 + 177147z`: buyer `818316603154 + 835884417024z`. -/
def route13r173423 : Chain :=
  ⟨⟨818316603154, 835884417024⟩, 19,
    [⟨⟨605476772443, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r173423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 818316603154 835884417024 :=
  path (face J) hinv route13r173423 (by decide +kernel)

/-- Row (2,12), `t = 173460 + 177147z`: buyer `818491191058 + 835884417024z`. -/
def route13r173460 : Chain :=
  ⟨⟨818491191058, 835884417024⟩, 19,
    [⟨⟨727547725387, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨605605950955, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r173460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 818491191058 835884417024 :=
  path (face J) hinv route13r173460 (by decide +kernel)

/-- Row (2,12), `t = 173687 + 177147z`: buyer `819562311442 + 835884417024z`. -/
def route13r173687 : Chain :=
  ⟨⟨819562311442, 835884417024⟩, 19,
    [⟨⟨606398478571, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨2529513307, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨511648716475, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨227399429467, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r173687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 819562311442 835884417024 :=
  path (face J) hinv route13r173687 (by decide +kernel)

/-- Row (2,12), `t = 173696 + 177147z`: buyer `819604778770 + 835884417024z`. -/
def route13r173696 : Chain :=
  ⟨⟨819604778770, 835884417024⟩, 19,
    [⟨⟨161897240251, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨303214950100, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1686429586, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨606429900379, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 819604778770 835884417024 :=
  path (face J) hinv route13r173696 (by decide +kernel)

/-- Row (2,12), `t = 173810 + 177147z`: buyer `820142698258 + 835884417024z`. -/
def route13r173810 : Chain :=
  ⟨⟨820142698258, 835884417024⟩, 19,
    [⟨⟨682681398580, 695784701952⟩, true, 33, 33⟩,
     ⟨⟨303413954923, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r173810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820142698258 835884417024 :=
  path (face J) hinv route13r173810 (by decide +kernel)

/-- Row (2,12), `t = 173816 + 177147z`: buyer `820171009810 + 835884417024z`. -/
def route13r173816 : Chain :=
  ⟨⟨820171009810, 835884417024⟩, 19,
    [⟨⟨151712214427, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨606848857714, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820171009810 835884417024 :=
  path (face J) hinv route13r173816 (by decide +kernel)

/-- Row (2,12), `t = 173884 + 177147z`: buyer `820491874066 + 835884417024z`. -/
def route13r173884 : Chain :=
  ⟨⟨820491874066, 835884417024⟩, 19,
    [⟨⟨162072468946, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨729326110258, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨182331527563, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨128057259412, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3798573490, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨303543133435, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r173884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820491874066 835884417024 :=
  path (face J) hinv route13r173884 (by decide +kernel)

/-- Row (2,12), `t = 173900 + 177147z`: buyer `820567371538 + 835884417024z`. -/
def route13r173900 : Chain :=
  ⟨⟨820567371538, 835884417024⟩, 19,
    [⟨⟨607142127835, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨72038836459, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨113839148971, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r173900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820567371538 835884417024 :=
  path (face J) hinv route13r173900 (by decide +kernel)

/-- Row (2,12), `t = 173969 + 177147z`: buyer `820892954386 + 835884417024z`. -/
def route13r173969 : Chain :=
  ⟨⟨820892954386, 835884417024⟩, 19,
    [⟨⟨607383028315, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r173969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820892954386 835884417024 :=
  path (face J) hinv route13r173969 (by decide +kernel)

/-- Row (2,12), `t = 173991 + 177147z`: buyer `820996763410 + 835884417024z`. -/
def route13r173991 : Chain :=
  ⟨⟨820996763410, 835884417024⟩, 19,
    [⟨⟨729774900811, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨113898719467, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨455594877874, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨303729918580, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r173991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820996763410 835884417024 :=
  path (face J) hinv route13r173991 (by decide +kernel)

/-- Row (2,12), `t = 174053 + 177147z`: buyer `821289316114 + 835884417024z`. -/
def route13r174053 : Chain :=
  ⟨⟨821289316114, 835884417024⟩, 19,
    [⟨⟨692962860466, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨192272578804, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨151919074612, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r174053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 821289316114 835884417024 :=
  path (face J) hinv route13r174053 (by decide +kernel)

/-- Row (2,12), `t = 174089 + 177147z`: buyer `821459185426 + 835884417024z`. -/
def route13r174089 : Chain :=
  ⟨⟨821459185426, 835884417024⟩, 19,
    [⟨⟨576937041067, 587068342272⟩, true, 28, 28⟩,
     ⟨⟨151950496411, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r174089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 821459185426 835884417024 :=
  path (face J) hinv route13r174089 (by decide +kernel)

/-- Row (2,12), `t = 174326 + 177147z`: buyer `822577491730 + 835884417024z`. -/
def route13r174326 : Chain :=
  ⟨⟨822577491730, 835884417024⟩, 19,
    [⟨⟨487453328434, 495338913792⟩, true, 23, 23⟩,
     ⟨⟨608629425931, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨114118017364, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨152157356596, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r174326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 822577491730 835884417024 :=
  path (face J) hinv route13r174326 (by decide +kernel)

/-- Row (2,12), `t = 174389 + 177147z`: buyer `822874763026 + 835884417024z`. -/
def route13r174389 : Chain :=
  ⟨⟨822874763026, 835884417024⟩, 19,
    [⟨⟨216724217419, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨731444234059, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨171238887892, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨304424689492, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r174389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 822874763026 835884417024 :=
  path (face J) hinv route13r174389 (by decide +kernel)

/-- Row (2,12), `t = 174662 + 177147z`: buyer `824162938642 + 835884417024z`. -/
def route13r174662 : Chain :=
  ⟨⟨824162938642, 835884417024⟩, 19,
    [⟨⟨304901253451, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨171506955124, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨304901253460, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r174662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 824162938642 835884417024 :=
  path (face J) hinv route13r174662 (by decide +kernel)

/-- Row (2,12), `t = 174920 + 177147z`: buyer `825380335378 + 835884417024z`. -/
def route13r174920 : Chain :=
  ⟨⟨825380335378, 835884417024⟩, 19,
    [⟨⟨108692060626, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨305351632594, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r174920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 825380335378 835884417024 :=
  path (face J) hinv route13r174920 (by decide +kernel)

/-- Row (2,12), `t = 174964 + 177147z`: buyer `825587953426 + 835884417024z`. -/
def route13r174964 : Chain :=
  ⟨⟨825587953426, 835884417024⟩, 19,
    [⟨⟨81539550955, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨610856882875, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r174964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 825587953426 835884417024 :=
  path (face J) hinv route13r174964 (by decide +kernel)

/-- Row (2,12), `t = 175193 + 177147z`: buyer `826668510994 + 835884417024z`. -/
def route13r175193 : Chain :=
  ⟨⟨826668510994, 835884417024⟩, 19,
    [⟨⟨774127622539, 782757789696⟩, false, 30, 30⟩,
     ⟨⟨16127658802, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨305828196562, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 826668510994 835884417024 :=
  path (face J) hinv route13r175193 (by decide +kernel)

/-- Row (2,12), `t = 175226 + 177147z`: buyer `826824224530 + 835884417024z`. -/
def route13r175226 : Chain :=
  ⟨⟨826824224530, 835884417024⟩, 19,
    [⟨⟨244984955410, 247669456896⟩, false, 22, 22⟩,
     ⟨⟨305885803186, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨611771606452, 618475290624⟩, false, 36, 36⟩,
     ⟨⟨305885803195, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 826824224530 835884417024 :=
  path (face J) hinv route13r175226 (by decide +kernel)

/-- Row (2,12), `t = 175277 + 177147z`: buyer `827064872722 + 835884417024z`. -/
def route13r175277 : Chain :=
  ⟨⟨827064872722, 835884417024⟩, 19,
    [⟨⟨697835986354, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨387249396274, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨344221684948, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨638167339, 644972544⟩, true, 15, 15⟩,
     ⟨⟨54456946354, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨305974831627, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 827064872722 835884417024 :=
  path (face J) hinv route13r175277 (by decide +kernel)

/-- Row (2,12), `t = 175333 + 177147z`: buyer `827329113874 + 835884417024z`. -/
def route13r175333 : Chain :=
  ⟨⟨827329113874, 835884417024⟩, 19,
    [⟨⟨306072588331, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨306072588052, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨306072588340, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 827329113874 835884417024 :=
  path (face J) hinv route13r175333 (by decide +kernel)

/-- Row (2,12), `t = 175431 + 177147z`: buyer `827791535890 + 835884417024z`. -/
def route13r175431 : Chain :=
  ⟨⟨827791535890, 835884417024⟩, 19,
    [⟨⟨735814698571, 743008370688⟩, true, 22, 22⟩,
     ⟨⟨145346113099, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨504674002, 509607936⟩, true, 21, 21⟩,
     ⟨⟨27252396244, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨612487325170, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 827791535890 835884417024 :=
  path (face J) hinv route13r175431 (by decide +kernel)

/-- Row (2,12), `t = 175547 + 177147z`: buyer `828338892562 + 835884417024z`. -/
def route13r175547 : Chain :=
  ⟨⟨828338892562, 835884417024⟩, 19,
    [⟨⟨72721109908, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨612892317259, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 828338892562 835884417024 :=
  path (face J) hinv route13r175547 (by decide +kernel)

/-- Row (2,12), `t = 175550 + 177147z`: buyer `828353048338 + 835884417024z`. -/
def route13r175550 : Chain :=
  ⟨⟨828353048338, 835884417024⟩, 19,
    [⟨⟨48481568443, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨153225697780, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨306451395595, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 828353048338 835884417024 :=
  path (face J) hinv route13r175550 (by decide +kernel)

/-- Row (2,12), `t = 175606 + 177147z`: buyer `828617289490 + 835884417024z`. -/
def route13r175606 : Chain :=
  ⟨⟨828617289490, 835884417024⟩, 19,
    [⟨⟨306549152299, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27279581554, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨306549152434, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨306549152308, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r175606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 828617289490 835884417024 :=
  path (face J) hinv route13r175606 (by decide +kernel)

/-- Row (2,12), `t = 175709 + 177147z`: buyer `829103304466 + 835884417024z`. -/
def route13r175709 : Chain :=
  ⟨⟨829103304466, 835884417024⟩, 19,
    [⟨⟨613457909659, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r175709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 829103304466 835884417024 :=
  path (face J) hinv route13r175709 (by decide +kernel)

/-- Row (2,12), `t = 175723 + 177147z`: buyer `829169364754 + 835884417024z`. -/
def route13r175723 : Chain :=
  ⟨⟨829169364754, 835884417024⟩, 19,
    [⟨⟨613506788011, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨460130091058, 463856467968⟩, true, 34, 34⟩,
     ⟨⟨613506788020, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 829169364754 835884417024 :=
  path (face J) hinv route13r175723 (by decide +kernel)

/-- Row (2,12), `t = 175783 + 177147z`: buyer `829452480274 + 835884417024z`. -/
def route13r175783 : Chain :=
  ⟨⟨829452480274, 835884417024⟩, 19,
    [⟨⟨153429066667, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨613716266683, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 829452480274 835884417024 :=
  path (face J) hinv route13r175783 (by decide +kernel)

/-- Row (2,12), `t = 175945 + 177147z`: buyer `830216892178 + 835884417024z`. -/
def route13r175945 : Chain :=
  ⟨⟨830216892178, 835884417024⟩, 19,
    [⟨⟨307140929524, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨614281859092, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨614281859083, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 830216892178 835884417024 :=
  path (face J) hinv route13r175945 (by decide +kernel)

/-- Row (2,12), `t = 175982 + 177147z`: buyer `830391480082 + 835884417024z`. -/
def route13r175982 : Chain :=
  ⟨⟨830391480082, 835884417024⟩, 19,
    [⟨⟨700642811314, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨614411037586, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨76801379707, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨614411037595, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r175982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 830391480082 835884417024 :=
  path (face J) hinv route13r175982 (by decide +kernel)

/-- Row (2,12), `t = 176047 + 177147z`: buyer `830698188562 + 835884417024z`. -/
def route13r176047 : Chain :=
  ⟨⟨830698188562, 835884417024⟩, 19,
    [⟨⟨518600789524, 521838526464⟩, false, 31, 31⟩,
     ⟨⟨307318986388, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨345733865236, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨614637972820, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r176047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 830698188562 835884417024 :=
  path (face J) hinv route13r176047 (by decide +kernel)

/-- Row (2,12), `t = 176255 + 177147z`: buyer `831679655698 + 835884417024z`. -/
def route13r176255 : Chain :=
  ⟨⟨831679655698, 835884417024⟩, 19,
    [⟨⟨615364165522, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨615364165531, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r176255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 831679655698 835884417024 :=
  path (face J) hinv route13r176255 (by decide +kernel)

/-- Row (2,12), `t = 176329 + 177147z`: buyer `832028831506 + 835884417024z`. -/
def route13r176329 : Chain :=
  ⟨⟨832028831506, 835884417024⟩, 19,
    [⟨⟨153905630635, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨219135165499, 220150628352⟩, false, 25, 25⟩], 19⟩

theorem row13r176329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 832028831506 835884417024 :=
  path (face J) hinv route13r176329 (by decide +kernel)

/-- Row (2,12), `t = 176375 + 177147z`: buyer `832245886738 + 835884417024z`. -/
def route13r176375 : Chain :=
  ⟨⟨832245886738, 835884417024⟩, 19,
    [⟨⟨153945780715, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨812740123, 816293376⟩, false, 9, 9⟩,
     ⟨⟨109596166066, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨346378006612, 347892350976⟩, false, 32, 32⟩], 19⟩

theorem row13r176375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 832245886738 835884417024 :=
  path (face J) hinv route13r176375 (by decide +kernel)

/-- Row (2,12), `t = 176402 + 177147z`: buyer `832373288722 + 835884417024z`. -/
def route13r176402 : Chain :=
  ⟨⟨832373288722, 835884417024⟩, 19,
    [⟨⟨115477010299, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨307938694132, 309237645312⟩, false, 35, 35⟩], 19⟩

theorem row13r176402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 832373288722 835884417024 :=
  path (face J) hinv route13r176402 (by decide +kernel)

/-- Row (2,12), `t = 176690 + 177147z`: buyer `833732243218 + 835884417024z`. -/
def route13r176690 : Chain :=
  ⟨⟨833732243218, 835884417024⟩, 19,
    [⟨⟨616882885867, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r176690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 833732243218 835884417024 :=
  path (face J) hinv route13r176690 (by decide +kernel)

/-- Row (2,12), `t = 176773 + 177147z`: buyer `834123886354 + 835884417024z`. -/
def route13r176773 : Chain :=
  ⟨⟨834123886354, 835884417024⟩, 19,
    [⟨⟨390554576875, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨154293166171, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r176773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 834123886354 835884417024 :=
  path (face J) hinv route13r176773 (by decide +kernel)

/-- Row (2,12), `t = 176843 + 177147z`: buyer `834454187794 + 835884417024z`. -/
def route13r176843 : Chain :=
  ⟨⟨834454187794, 835884417024⟩, 19,
    [⟨⟨704070720946, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨617417056459, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨86824273483, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨19294284628, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨617417056468, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r176843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 834454187794 835884417024 :=
  path (face J) hinv route13r176843 (by decide +kernel)

/-- Row (2,12), `t = 176879 + 177147z`: buyer `834624057106 + 835884417024z`. -/
def route13r176879 : Chain :=
  ⟨⟨834624057106, 835884417024⟩, 19,
    [⟨⟨308771371828, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨86841949042, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨659456045524, 660451885056⟩, false, 25, 25⟩,
     ⟨⟨195394383739, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r176879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 834624057106 835884417024 :=
  path (face J) hinv route13r176879 (by decide +kernel)

/-- Row (2,12), `t = 176897 + 177147z`: buyer `834708991762 + 835884417024z`. -/
def route13r176897 : Chain :=
  ⟨⟨834708991762, 835884417024⟩, 19,
    [⟨⟨308802793627, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38600349202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨347403142603, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨173701571419, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r176897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 834708991762 835884417024 :=
  path (face J) hinv route13r176897 (by decide +kernel)

/-- Row (2,12), `t = 176926 + 177147z`: buyer `834845830930 + 835884417024z`. -/
def route13r176926 : Chain :=
  ⟨⟨834845830930, 835884417024⟩, 19,
    [⟨⟨173730047419, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨185521295755, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨164907818452, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨347460094738, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨617706835291, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r176926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 834845830930 835884417024 :=
  path (face J) hinv route13r176926 (by decide +kernel)

/-- Row (2,12), `t = 177014 + 177147z`: buyer `835261067026 + 835884417024z`. -/
def route13r177014 : Chain :=
  ⟨⟨835261067026, 835884417024⟩, 19,
    [⟨⟨704751525298, 705277476864⟩, false, 14, 14⟩,
     ⟨⟨109993226932, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨618014070667, 618475290624⟩, true, 36, 36⟩], 19⟩

theorem row13r177014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 835261067026 835884417024 :=
  path (face J) hinv route13r177014 (by decide +kernel)

/-- Row (2,12), `t = 177065 + 177147z`: buyer `835501715218 + 835884417024z`. -/
def route13r177065 : Chain :=
  ⟨⟨835501715218, 835884417024⟩, 19,
    [⟨⟨618192127531, 618475290624⟩, true, 36, 36⟩,
     ⟨⟨618192127540, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r177065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 835501715218 835884417024 :=
  path (face J) hinv route13r177065 (by decide +kernel)

/-- Row (2,12), `t = 177125 + 177147z`: buyer `835784830738 + 835884417024z`. -/
def route13r177125 : Chain :=
  ⟨⟨835784830738, 835884417024⟩, 19,
    [⟨⟨260888177611, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨21740681467, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨618401606203, 618475290624⟩, false, 36, 36⟩], 19⟩

theorem row13r177125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 835784830738 835884417024 :=
  path (face J) hinv route13r177125 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row13B
