import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,9): 911 new classes

Formalizes the 911 new exact face-price Bottom-helper paths of
n-ac65923a6a on row (2,9) (t mod 177147 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 911 whole ternary progressions only (each 1/177147
of its row parameter, not lifts of the 2707 mod-59049 classes,
whose 8121 lifts are excluded; parents 306, 13257, 13905, 19609, 20016, 21927, 23598, 24651, 27892, 29147, 30069, 40383, 49143, 49629, 50450, 50956, 53271, 54601, 55994 mod 59049
have all three lifts paid by separate certificates without a mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row9
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 57 + 177147z`: buyer `17051410 + 52242776064z`. -/
def route9r57 : Chain :=
  ⟨⟨17051410, 52242776064⟩, 15,
    [⟨⟨15156811, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨35083, 107495424⟩, true, 14, 14⟩,
     ⟨⟨12616363, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2526130, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨8981812, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r57_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17051410 52242776064 :=
  path (face J) hinv route9r57 (by decide +kernel)

/-- Row (2,9), `t = 306 + 177147z`: buyer `90484498 + 52242776064z`. -/
def route9r306 : Chain :=
  ⟨⟨90484498, 52242776064⟩, 15,
    [⟨⟨50212468, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨84733588, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨66950002, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨744724, 429981696⟩, false, 16, 16⟩,
     ⟨⟨20107666, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90484498 52242776064 :=
  path (face J) hinv route9r306 (by decide +kernel)

/-- Row (2,9), `t = 847 + 177147z`: buyer `250031890 + 52242776064z`. -/
def route9r847 : Chain :=
  ⟨⟨250031890, 52242776064⟩, 15,
    [⟨⟨184999915, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨98778034, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨65852020, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250031890 52242776064 :=
  path (face J) hinv route9r847 (by decide +kernel)

/-- Row (2,9), `t = 1163 + 177147z`: buyer `343224082 + 52242776064z`. -/
def route9r1163 : Chain :=
  ⟨⟨343224082, 52242776064⟩, 15,
    [⟨⟨241057243, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨214272946, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨45198226, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨253953307, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r1163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 343224082 52242776064 :=
  path (face J) hinv route9r1163 (by decide +kernel)

/-- Row (2,9), `t = 1482 + 177147z`: buyer `437301010 + 52242776064z`. -/
def route9r1482 : Chain :=
  ⟨⟨437301010, 52242776064⟩, 15,
    [⟨⟨76782619, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨323561323, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r1482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 437301010 52242776064 :=
  path (face J) hinv route9r1482 (by decide +kernel)

/-- Row (2,9), `t = 1709 + 177147z`: buyer `504246034 + 52242776064z`. -/
def route9r1709 : Chain :=
  ⟨⟨504246034, 52242776064⟩, 15,
    [⟨⟨373094299, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r1709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 504246034 52242776064 :=
  path (face J) hinv route9r1709 (by decide +kernel)

/-- Row (2,9), `t = 2079 + 177147z`: buyer `613363474 + 52242776064z`. -/
def route9r2079 : Chain :=
  ⟨⟨613363474, 52242776064⟩, 15,
    [⟨⟨226915435, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨191459899, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨136302994, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r2079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 613363474 52242776064 :=
  path (face J) hinv route9r2079 (by decide +kernel)

/-- Row (2,9), `t = 2264 + 177147z`: buyer `667922194 + 52242776064z`. -/
def route9r2264 : Chain :=
  ⟨⟨667922194, 52242776064⟩, 15,
    [⟨⟨312735403, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨123549787, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r2264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 667922194 52242776064 :=
  path (face J) hinv route9r2264 (by decide +kernel)

/-- Row (2,9), `t = 2487 + 177147z`: buyer `733687570 + 52242776064z`. -/
def route9r2487 : Chain :=
  ⟨⟨733687570, 52242776064⟩, 15,
    [⟨⟨652166731, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨38169739, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨305358283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨271429588, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨386469172, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r2487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 733687570 52242776064 :=
  path (face J) hinv route9r2487 (by decide +kernel)

/-- Row (2,9), `t = 2622 + 177147z`: buyer `773500690 + 52242776064z`. -/
def route9r2622 : Chain :=
  ⟨⟨773500690, 52242776064⟩, 15,
    [⟨⟨687556171, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨286158619, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r2622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 773500690 52242776064 :=
  path (face J) hinv route9r2622 (by decide +kernel)

/-- Row (2,9), `t = 2801 + 177147z`: buyer `826289938 + 52242776064z`. -/
def route9r2801 : Chain :=
  ⟨⟨826289938, 52242776064⟩, 15,
    [⟨⟨611376283, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r2801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 826289938 52242776064 :=
  path (face J) hinv route9r2801 (by decide +kernel)

/-- Row (2,9), `t = 2807 + 177147z`: buyer `828059410 + 52242776064z`. -/
def route9r2807 : Chain :=
  ⟨⟨828059410, 52242776064⟩, 15,
    [⟨⟨387715060, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9573211, 603979776⟩, true, 26, 26⟩,
     ⟨⟨229757131, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10769851, 679477248⟩, false, 23, 23⟩,
     ⟨⟨145393147, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r2807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 828059410 52242776064 :=
  path (face J) hinv route9r2807 (by decide +kernel)

/-- Row (2,9), `t = 2893 + 177147z`: buyer `853421842 + 52242776064z`. -/
def route9r2893 : Chain :=
  ⟨⟨853421842, 52242776064⟩, 15,
    [⟨⟨631451323, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨399590290, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r2893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 853421842 52242776064 :=
  path (face J) hinv route9r2893 (by decide +kernel)

/-- Row (2,9), `t = 3169 + 177147z`: buyer `934817554 + 52242776064z`. -/
def route9r3169 : Chain :=
  ⟨⟨934817554, 52242776064⟩, 15,
    [⟨⟨691676443, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨583601995, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r3169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 934817554 52242776064 :=
  path (face J) hinv route9r3169 (by decide +kernel)

/-- Row (2,9), `t = 3178 + 177147z`: buyer `937471762 + 52242776064z`. -/
def route9r3178 : Chain :=
  ⟨⟨937471762, 52242776064⟩, 15,
    [⟨⟨173410075, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r3178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 937471762 52242776064 :=
  path (face J) hinv route9r3178 (by decide +kernel)

/-- Row (2,9), `t = 3356 + 177147z`: buyer `989966098 + 52242776064z`. -/
def route9r3356 : Chain :=
  ⟨⟨989966098, 52242776064⟩, 15,
    [⟨⟨586646578, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨231761611, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨732481138, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r3356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 989966098 52242776064 :=
  path (face J) hinv route9r3356 (by decide +kernel)

/-- Row (2,9), `t = 3426 + 177147z`: buyer `1010609938 + 52242776064z`. -/
def route9r3426 : Chain :=
  ⟨⟨1010609938, 52242776064⟩, 15,
    [⟨⟨598879963, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨78864850, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨373877803, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨373877812, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r3426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1010609938 52242776064 :=
  path (face J) hinv route9r3426 (by decide +kernel)

/-- Row (2,9), `t = 3827 + 177147z`: buyer `1128869650 + 52242776064z`. -/
def route9r3827 : Chain :=
  ⟨⟨1128869650, 52242776064⟩, 15,
    [⟨⟨234915922, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨417628306, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨704747764, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r3827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1128869650 52242776064 :=
  path (face J) hinv route9r3827 (by decide +kernel)

/-- Row (2,9), `t = 3871 + 177147z`: buyer `1141845778 + 52242776064z`. -/
def route9r3871 : Chain :=
  ⟨⟨1141845778, 52242776064⟩, 15,
    [⟨⟨534636523, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5286322, 241864704⟩, true, 12, 12⟩,
     ⟨⟨422428843, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨633643282, 28991029248⟩, true, 30, 30⟩], 15⟩

theorem row9r3871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1141845778 52242776064 :=
  path (face J) hinv route9r3871 (by decide +kernel)

/-- Row (2,9), `t = 3893 + 177147z`: buyer `1148333842 + 52242776064z`. -/
def route9r3893 : Chain :=
  ⟨⟨1148333842, 52242776064⟩, 15,
    [⟨⟨849658267, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r3893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1148333842 52242776064 :=
  path (face J) hinv route9r3893 (by decide +kernel)

/-- Row (2,9), `t = 3972 + 177147z`: buyer `1171631890 + 52242776064z`. -/
def route9r3972 : Chain :=
  ⟨⟨1171631890, 52242776064⟩, 15,
    [⟨⟨1041450571, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨81271540, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨81271666, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨433448308, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r3972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1171631890 52242776064 :=
  path (face J) hinv route9r3972 (by decide +kernel)

/-- Row (2,9), `t = 4334 + 177147z`: buyer `1278390034 + 52242776064z`. -/
def route9r4334 : Chain :=
  ⟨⟨1278390034, 52242776064⟩, 15,
    [⟨⟨1197138907, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨37410571, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨399046132, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨354707668, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨472943764, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r4334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1278390034 52242776064 :=
  path (face J) hinv route9r4334 (by decide +kernel)

/-- Row (2,9), `t = 4476 + 177147z`: buyer `1320267538 + 52242776064z`. -/
def route9r4476 : Chain :=
  ⟨⟨1320267538, 52242776064⟩, 15,
    [⟨⟨1173571147, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨244218196, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨976872916, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r4476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1320267538 52242776064 :=
  path (face J) hinv route9r4476 (by decide +kernel)

/-- Row (2,9), `t = 4509 + 177147z`: buyer `1329999634 + 52242776064z`. -/
def route9r4509 : Chain :=
  ⟨⟨1329999634, 52242776064⟩, 15,
    [⟨⟨1245468340, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨553541554, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨23064139, 905969664⟩, false, 25, 25⟩,
     ⟨⟨492036427, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨295555474, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r4509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1329999634 52242776064 :=
  path (face J) hinv route9r4509 (by decide +kernel)

/-- Row (2,9), `t = 4568 + 177147z`: buyer `1347399442 + 52242776064z`. -/
def route9r4568 : Chain :=
  ⟨⟨1347399442, 52242776064⟩, 15,
    [⟨⟨996947956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨236580427, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨118290187, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨373855483, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r4568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1347399442 52242776064 :=
  path (face J) hinv route9r4568 (by decide +kernel)

/-- Row (2,9), `t = 4968 + 177147z`: buyer `1465364242 + 52242776064z`. -/
def route9r4968 : Chain :=
  ⟨⟨1465364242, 52242776064⟩, 15,
    [⟨⟨1372229524, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨128646514, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨542115316, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨325636498, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r4968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1465364242 52242776064 :=
  path (face J) hinv route9r4968 (by decide +kernel)

/-- Row (2,9), `t = 4980 + 177147z`: buyer `1468903186 + 52242776064z`. -/
def route9r4980 : Chain :=
  ⟨⟨1468903186, 52242776064⟩, 15,
    [⟨⟨1305691723, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16982002, 603979776⟩, false, 26, 26⟩,
     ⟨⟨377803, 13436928⟩, true, 11, 11⟩,
     ⟨⟨4533652, 161243136⟩, false, 13, 13⟩,
     ⟨⟨1375543540, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r4980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1468903186 52242776064 :=
  path (face J) hinv route9r4980 (by decide +kernel)

/-- Row (2,9), `t = 5058 + 177147z`: buyer `1491906322 + 52242776064z`. -/
def route9r5058 : Chain :=
  ⟨⟨1491906322, 52242776064⟩, 15,
    [⟨⟨620926516, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨551934676, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1047813490, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨331534738, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r5058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1491906322 52242776064 :=
  path (face J) hinv route9r5058 (by decide +kernel)

/-- Row (2,9), `t = 5114 + 177147z`: buyer `1508421394 + 52242776064z`. -/
def route9r5114 : Chain :=
  ⟨⟨1508421394, 52242776064⟩, 15,
    [⟨⟨1116088948, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨470850004, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨37244971, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨1059412555, 36691771392⟩, false, 24, 24⟩], 15⟩

theorem row9r5114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1508421394 52242776064 :=
  path (face J) hinv route9r5114 (by decide +kernel)

/-- Row (2,9), `t = 5120 + 177147z`: buyer `1510190866 + 52242776064z`. -/
def route9r5120 : Chain :=
  ⟨⟨1510190866, 52242776064⟩, 15,
    [⟨⟨1193237227, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨447463954, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨353551762, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4661083, 161243136⟩, true, 13, 13⟩,
     ⟨⟨1117398187, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r5120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1510190866 52242776064 :=
  path (face J) hinv route9r5120 (by decide +kernel)

/-- Row (2,9), `t = 5295 + 177147z`: buyer `1561800466 + 52242776064z`. -/
def route9r5295 : Chain :=
  ⟨⟨1561800466, 52242776064⟩, 15,
    [⟨⟨1388267083, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨162503956, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1155584404, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r5295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1561800466 52242776064 :=
  path (face J) hinv route9r5295 (by decide +kernel)

/-- Row (2,9), `t = 5967 + 177147z`: buyer `1759981330 + 52242776064z`. -/
def route9r5967 : Chain :=
  ⟨⟨1759981330, 52242776064⟩, 15,
    [⟨⟨325554868, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨40694347, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨391106962, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r5967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1759981330 52242776064 :=
  path (face J) hinv route9r5967 (by decide +kernel)

/-- Row (2,9), `t = 6114 + 177147z`: buyer `1803333394 + 52242776064z`. -/
def route9r6114 : Chain :=
  ⟨⟨1803333394, 52242776064⟩, 15,
    [⟨⟨1602963019, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨41696722, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7421131, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1334295892, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r6114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1803333394 52242776064 :=
  path (face J) hinv route9r6114 (by decide +kernel)

/-- Row (2,9), `t = 6132 + 177147z`: buyer `1808641810 + 52242776064z`. -/
def route9r6132 : Chain :=
  ⟨⟨1808641810, 52242776064⟩, 15,
    [⟨⟨1607681611, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨167277844, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨669111796, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨952700212, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r6132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1808641810 52242776064 :=
  path (face J) hinv route9r6132 (by decide +kernel)

/-- Row (2,9), `t = 6390 + 177147z`: buyer `1884729106 + 52242776064z`. -/
def route9r6390 : Chain :=
  ⟨⟨1884729106, 52242776064⟩, 15,
    [⟨⟨1394521012, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨784418068, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨418828690, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r6390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1884729106 52242776064 :=
  path (face J) hinv route9r6390 (by decide +kernel)

/-- Row (2,9), `t = 7104 + 177147z`: buyer `2095296274 + 52242776064z`. -/
def route9r7104 : Chain :=
  ⟨⟨2095296274, 52242776064⟩, 15,
    [⟨⟨1862485579, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨122632795, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨490531186, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1550320786, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1103695156, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r7104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2095296274 52242776064 :=
  path (face J) hinv route9r7104 (by decide +kernel)

/-- Row (2,9), `t = 7442 + 177147z`: buyer `2194976530 + 52242776064z`. -/
def route9r7442 : Chain :=
  ⟨⟨2194976530, 52242776064⟩, 15,
    [⟨⟨1624074715, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨289050418, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨342578260, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r7442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2194976530 52242776064 :=
  path (face J) hinv route9r7442 (by decide +kernel)

/-- Row (2,9), `t = 7905 + 177147z`: buyer `2331520786 + 52242776064z`. -/
def route9r7905 : Chain :=
  ⟨⟨2331520786, 52242776064⟩, 15,
    [⟨⟨215638066, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1725104530, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r7905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2331520786 52242776064 :=
  path (face J) hinv route9r7905 (by decide +kernel)

/-- Row (2,9), `t = 8028 + 177147z`: buyer `2367794962 + 52242776064z`. -/
def route9r8028 : Chain :=
  ⟨⟨2367794962, 52242776064⟩, 15,
    [⟨⟨1751943988, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨61591771, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨875971531, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨526176658, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r8028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2367794962 52242776064 :=
  path (face J) hinv route9r8028 (by decide +kernel)

/-- Row (2,9), `t = 8034 + 177147z`: buyer `2369564434 + 52242776064z`. -/
def route9r8034 : Chain :=
  ⟨⟨2369564434, 52242776064⟩, 15,
    [⟨⟨1753253227, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨832110418, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r8034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2369564434 52242776064 :=
  path (face J) hinv route9r8034 (by decide +kernel)

/-- Row (2,9), `t = 8168 + 177147z`: buyer `2409082642 + 52242776064z`. -/
def route9r8168 : Chain :=
  ⟨⟨2409082642, 52242776064⟩, 15,
    [⟨⟨1268981803, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨501326002, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨178450516, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨891246475, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r8168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2409082642 52242776064 :=
  path (face J) hinv route9r8168 (by decide +kernel)

/-- Row (2,9), `t = 8319 + 177147z`: buyer `2453614354 + 52242776064z`. -/
def route9r8319 : Chain :=
  ⟨⟨2453614354, 52242776064⟩, 15,
    [⟨⟨2180990539, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5048587, 107495424⟩, true, 14, 14⟩,
     ⟨⟨226930267, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨907721074, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1292438836, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r8319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2453614354 52242776064 :=
  path (face J) hinv route9r8319 (by decide +kernel)

/-- Row (2,9), `t = 8373 + 177147z`: buyer `2469539602 + 52242776064z`. -/
def route9r8373 : Chain :=
  ⟨⟨2469539602, 52242776064⟩, 15,
    [⟨⟨2195146315, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨456806260, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2055628594, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨694558027, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨365857723, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨913612690, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r8373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2469539602 52242776064 :=
  path (face J) hinv route9r8373 (by decide +kernel)

/-- Row (2,9), `t = 8442 + 177147z`: buyer `2489888530 + 52242776064z`. -/
def route9r8442 : Chain :=
  ⟨⟨2489888530, 52242776064⟩, 15,
    [⟨⟨1842281659, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨553308562, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r8442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2489888530 52242776064 :=
  path (face J) hinv route9r8442 (by decide +kernel)

/-- Row (2,9), `t = 8735 + 177147z`: buyer `2576297746 + 52242776064z`. -/
def route9r8735 : Chain :=
  ⟨⟨2576297746, 52242776064⟩, 15,
    [⟨⟨1809416251, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨12565387, 254803968⟩, false, 20, 20⟩,
     ⟨⟨134030836, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨953108146, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r8735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2576297746 52242776064 :=
  path (face J) hinv route9r8735 (by decide +kernel)

/-- Row (2,9), `t = 8896 + 177147z`: buyer `2623778578 + 52242776064z`. -/
def route9r8896 : Chain :=
  ⟨⟨2623778578, 52242776064⟩, 15,
    [⟨⟨921381778, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨28793179, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1941347611, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r8896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2623778578 52242776064 :=
  path (face J) hinv route9r8896 (by decide +kernel)

/-- Row (2,9), `t = 8942 + 177147z`: buyer `2637344530 + 52242776064z`. -/
def route9r8942 : Chain :=
  ⟨⟨2637344530, 52242776064⟩, 15,
    [⟨⟨823240603, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨25726258, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1951385131, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r8942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2637344530 52242776064 :=
  path (face J) hinv route9r8942 (by decide +kernel)

/-- Row (2,9), `t = 9215 + 177147z`: buyer `2717855506 + 52242776064z`. -/
def route9r9215 : Chain :=
  ⟨⟨2717855506, 52242776064⟩, 15,
    [⟨⟨357906898, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2010955627, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r9215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2717855506 52242776064 :=
  path (face J) hinv route9r9215 (by decide +kernel)

/-- Row (2,9), `t = 9571 + 177147z`: buyer `2822844178 + 52242776064z`. -/
def route9r9571 : Chain :=
  ⟨⟨2822844178, 52242776064⟩, 15,
    [⟨⟨1486930267, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨522159220, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2088637300, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r9571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2822844178 52242776064 :=
  path (face J) hinv route9r9571 (by decide +kernel)

/-- Row (2,9), `t = 10245 + 177147z`: buyer `3021614866 + 52242776064z`. -/
def route9r10245 : Chain :=
  ⟨⟨3021614866, 52242776064⟩, 15,
    [⟨⟨2685879883, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨139731787, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9325972, 161243136⟩, false, 13, 13⟩,
     ⟨⟨1676781586, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r10245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3021614866 52242776064 :=
  path (face J) hinv route9r10245 (by decide +kernel)

/-- Row (2,9), `t = 10251 + 177147z`: buyer `3023384338 + 52242776064z`. -/
def route9r10251 : Chain :=
  ⟨⟨3023384338, 52242776064⟩, 15,
    [⟨⟨1118509012, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨353903275, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨104860180, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨671863186, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r10251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3023384338 52242776064 :=
  path (face J) hinv route9r10251 (by decide +kernel)

/-- Row (2,9), `t = 10764 + 177147z`: buyer `3174674194 + 52242776064z`. -/
def route9r10764 : Chain :=
  ⟨⟨3174674194, 52242776064⟩, 15,
    [⟨⟨2348958187, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨705483154, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r10764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3174674194 52242776064 :=
  path (face J) hinv route9r10764 (by decide +kernel)

/-- Row (2,9), `t = 11089 + 177147z`: buyer `3270520594 + 52242776064z`. -/
def route9r11089 : Chain :=
  ⟨⟨3270520594, 52242776064⟩, 15,
    [⟨⟨1148495572, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2419875442, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r11089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3270520594 52242776064 :=
  path (face J) hinv route9r11089 (by decide +kernel)

/-- Row (2,9), `t = 11358 + 177147z`: buyer `3349851922 + 52242776064z`. -/
def route9r11358 : Chain :=
  ⟨⟨3349851922, 52242776064⟩, 15,
    [⟨⟨1239286555, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨744411538, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r11358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3349851922 52242776064 :=
  path (face J) hinv route9r11358 (by decide +kernel)

/-- Row (2,9), `t = 11516 + 177147z`: buyer `3396448018 + 52242776064z`. -/
def route9r11516 : Chain :=
  ⟨⟨3396448018, 52242776064⟩, 15,
    [⟨⟨2827181035, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2513048788, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨314131348, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨628262452, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r11516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3396448018 52242776064 :=
  path (face J) hinv route9r11516 (by decide +kernel)

/-- Row (2,9), `t = 11574 + 177147z`: buyer `3413552914 + 52242776064z`. -/
def route9r11574 : Chain :=
  ⟨⟨3413552914, 52242776064⟩, 15,
    [⟨⟨2525705812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨88794379, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨399574450, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨758567314, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r11574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3413552914 52242776064 :=
  path (face J) hinv route9r11574 (by decide +kernel)

/-- Row (2,9), `t = 11663 + 177147z`: buyer `3439800082 + 52242776064z`. -/
def route9r11663 : Chain :=
  ⟨⟨3439800082, 52242776064⟩, 15,
    [⟨⟨679466683, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨636281524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨452977876, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨2545126228, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r11663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3439800082 52242776064 :=
  path (face J) hinv route9r11663 (by decide +kernel)

/-- Row (2,9), `t = 11755 + 177147z`: buyer `3466931986 + 52242776064z`. -/
def route9r11755 : Chain :=
  ⟨⟨3466931986, 52242776064⟩, 15,
    [⟨⟨811645714, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨28534420, 429981696⟩, true, 16, 16⟩,
     ⟨⟨2565201268, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r11755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3466931986 52242776064 :=
  path (face J) hinv route9r11755 (by decide +kernel)

/-- Row (2,9), `t = 11945 + 177147z`: buyer `3522965266 + 52242776064z`. -/
def route9r11945 : Chain :=
  ⟨⟨3522965266, 52242776064⟩, 15,
    [⟨⟨1391788747, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2606660587, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r11945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3522965266 52242776064 :=
  path (face J) hinv route9r11945 (by decide +kernel)

/-- Row (2,9), `t = 12209 + 177147z`: buyer `3600822034 + 52242776064z`. -/
def route9r12209 : Chain :=
  ⟨⟨3600822034, 52242776064⟩, 15,
    [⟨⟨948364651, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨20814580, 301989888⟩, true, 25, 25⟩,
     ⟨⟨280996948, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2247975595, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2664267220, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r12209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3600822034 52242776064 :=
  path (face J) hinv route9r12209 (by decide +kernel)

/-- Row (2,9), `t = 12708 + 177147z`: buyer `3747983122 + 52242776064z`. -/
def route9r12708 : Chain :=
  ⟨⟨3747983122, 52242776064⟩, 15,
    [⟨⟨1386576244, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10832626, 150994944⟩, false, 24, 24⟩,
     ⟨⟨832885138, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r12708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3747983122 52242776064 :=
  path (face J) hinv route9r12708 (by decide +kernel)

/-- Row (2,9), `t = 12764 + 177147z`: buyer `3764498194 + 52242776064z`. -/
def route9r12764 : Chain :=
  ⟨⟨3764498194, 52242776064⟩, 15,
    [⟨⟨1762618267, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2785372075, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r12764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3764498194 52242776064 :=
  path (face J) hinv route9r12764 (by decide +kernel)

/-- Row (2,9), `t = 12942 + 177147z`: buyer `3816992530 + 52242776064z`. -/
def route9r12942 : Chain :=
  ⟨⟨3816992530, 52242776064⟩, 15,
    [⟨⟨2824212916, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1588619764, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨848220562, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r12942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3816992530 52242776064 :=
  path (face J) hinv route9r12942 (by decide +kernel)

/-- Row (2,9), `t = 13212 + 177147z`: buyer `3896618770 + 52242776064z`. -/
def route9r13212 : Chain :=
  ⟨⟨3896618770, 52242776064⟩, 15,
    [⟨⟨2883128788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1441564372, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2883128626, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨456119956, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨865915282, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r13212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3896618770 52242776064 :=
  path (face J) hinv route9r13212 (by decide +kernel)

/-- Row (2,9), `t = 13220 + 177147z`: buyer `3898978066 + 52242776064z`. -/
def route9r13220 : Chain :=
  ⟨⟨3898978066, 52242776064⟩, 15,
    [⟨⟨3080674027, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨152132050, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨721218610, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r13220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3898978066 52242776064 :=
  path (face J) hinv route9r13220 (by decide +kernel)

/-- Row (2,9), `t = 13257 + 177147z`: buyer `3909889810 + 52242776064z`. -/
def route9r13257 : Chain :=
  ⟨⟨3909889810, 52242776064⟩, 15,
    [⟨⟨3661387444, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2440924948, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨180809236, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨723236914, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨868864402, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r13257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3909889810 52242776064 :=
  path (face J) hinv route9r13257 (by decide +kernel)

/-- Row (2,9), `t = 13537 + 177147z`: buyer `3992465170 + 52242776064z`. -/
def route9r13537 : Chain :=
  ⟨⟨3992465170, 52242776064⟩, 15,
    [⟨⟨2954046043, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r13537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3992465170 52242776064 :=
  path (face J) hinv route9r13537 (by decide +kernel)

/-- Row (2,9), `t = 13665 + 177147z`: buyer `4030213906 + 52242776064z`. -/
def route9r13665 : Chain :=
  ⟨⟨4030213906, 52242776064⟩, 15,
    [⟨⟨3582412363, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨186373522, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1490988340, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2122911028, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r13665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4030213906 52242776064 :=
  path (face J) hinv route9r13665 (by decide +kernel)

/-- Row (2,9), `t = 13761 + 177147z`: buyer `4058525458 + 52242776064z`. -/
def route9r13761 : Chain :=
  ⟨⟨4058525458, 52242776064⟩, 15,
    [⟨⟨3002924404, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨211143115, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨105571531, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨901894546, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r13761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4058525458 52242776064 :=
  path (face J) hinv route9r13761 (by decide +kernel)

/-- Row (2,9), `t = 13889 + 177147z`: buyer `4096274194 + 52242776064z`. -/
def route9r13889 : Chain :=
  ⟨⟨4096274194, 52242776064⟩, 15,
    [⟨⟨1618281163, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1278641908, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1515427444, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r13889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4096274194 52242776064 :=
  path (face J) hinv route9r13889 (by decide +kernel)

/-- Row (2,9), `t = 13905 + 177147z`: buyer `4100992786 + 52242776064z`. -/
def route9r13905 : Chain :=
  ⟨⟨4100992786, 52242776064⟩, 15,
    [⟨⟨3413639476, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1517173138, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1517173003, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨911331730, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r13905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4100992786 52242776064 :=
  path (face J) hinv route9r13905 (by decide +kernel)

/-- Row (2,9), `t = 14031 + 177147z`: buyer `4138151698 + 52242776064z`. -/
def route9r14031 : Chain :=
  ⟨⟨4138151698, 52242776064⟩, 15,
    [⟨⟨3061840276, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨60549076, 764411904⟩, false, 20, 20⟩,
     ⟨⟨4041163, 51018336⟩, true, 5, 5⟩,
     ⟨⟨919589266, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r14031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4138151698 52242776064 :=
  path (face J) hinv route9r14031 (by decide +kernel)

/-- Row (2,9), `t = 14118 + 177147z`: buyer `4163809042 + 52242776064z`. -/
def route9r14118 : Chain :=
  ⟨⟨4163809042, 52242776064⟩, 15,
    [⟨⟨2467442395, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨487396027, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3465927316, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨385103035, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1949584114, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r14118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4163809042 52242776064 :=
  path (face J) hinv route9r14118 (by decide +kernel)

/-- Row (2,9), `t = 14393 + 177147z`: buyer `4244909842 + 52242776064z`. -/
def route9r14393 : Chain :=
  ⟨⟨4244909842, 52242776064⟩, 15,
    [⟨⟨3975114475, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3450619, 42467328⟩, true, 19, 19⟩,
     ⟨⟨3140831188, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r14393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4244909842 52242776064 :=
  path (face J) hinv route9r14393 (by decide +kernel)

/-- Row (2,9), `t = 14629 + 177147z`: buyer `4314509074 + 52242776064z`. -/
def route9r14629 : Chain :=
  ⟨⟨4314509074, 52242776064⟩, 15,
    [⟨⟨3192328027, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r14629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4314509074 52242776064 :=
  path (face J) hinv route9r14629 (by decide +kernel)

/-- Row (2,9), `t = 14723 + 177147z`: buyer `4342230802 + 52242776064z`. -/
def route9r14723 : Chain :=
  ⟨⟨4342230802, 52242776064⟩, 15,
    [⟨⟨2573173810, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨25100299, 301989888⟩, true, 25, 25⟩,
     ⟨⟨200802484, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1807222258, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1606419739, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r14723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4342230802 52242776064 :=
  path (face J) hinv route9r14723 (by decide +kernel)

/-- Row (2,9), `t = 14850 + 177147z`: buyer `4379684626 + 52242776064z`. -/
def route9r14850 : Chain :=
  ⟨⟨4379684626, 52242776064⟩, 15,
    [⟨⟨3240551764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1780084, 21233664⟩, false, 18, 18⟩,
     ⟨⟨3240544690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27035083, 322486272⟩, true, 14, 14⟩,
     ⟨⟨973263250, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r14850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4379684626 52242776064 :=
  path (face J) hinv route9r14850 (by decide +kernel)

/-- Row (2,9), `t = 14939 + 177147z`: buyer `4405931794 + 52242776064z`. -/
def route9r14939 : Chain :=
  ⟨⟨4405931794, 52242776064⟩, 15,
    [⟨⟨2610922546, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨652730635, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨458433586, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3259972180, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r14939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4405931794 52242776064 :=
  path (face J) hinv route9r14939 (by decide +kernel)

/-- Row (2,9), `t = 15003 + 177147z`: buyer `4424806162 + 52242776064z`. -/
def route9r15003 : Chain :=
  ⟨⟨4424806162, 52242776064⟩, 15,
    [⟨⟨3273937426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4143577204, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨57549682, 679477248⟩, true, 23, 23⟩,
     ⟨⟨460397332, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨983290258, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r15003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4424806162 52242776064 :=
  path (face J) hinv route9r15003 (by decide +kernel)

/-- Row (2,9), `t = 15083 + 177147z`: buyer `4448399122 + 52242776064z`. -/
def route9r15083 : Chain :=
  ⟨⟨4448399122, 52242776064⟩, 15,
    [⟨⟨3514784491, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨822848491, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13729627, 161243136⟩, true, 13, 13⟩,
     ⟨⟨3291393979, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r15083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4448399122 52242776064 :=
  path (face J) hinv route9r15083 (by decide +kernel)

/-- Row (2,9), `t = 15269 + 177147z`: buyer `4503252754 + 52242776064z`. -/
def route9r15269 : Chain :=
  ⟨⟨4503252754, 52242776064⟩, 15,
    [⟨⟨4217037787, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨131782411, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1665990235, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r15269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4503252754 52242776064 :=
  path (face J) hinv route9r15269 (by decide +kernel)

/-- Row (2,9), `t = 15361 + 177147z`: buyer `4530384658 + 52242776064z`. -/
def route9r15361 : Chain :=
  ⟨⟨4530384658, 52242776064⟩, 15,
    [⟨⟨3771062452, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨104751730, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨397729243, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1676027755, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r15361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4530384658 52242776064 :=
  path (face J) hinv route9r15361 (by decide +kernel)

/-- Row (2,9), `t = 15457 + 177147z`: buyer `4558696210 + 52242776064z`. -/
def route9r15457 : Chain :=
  ⟨⟨4558696210, 52242776064⟩, 15,
    [⟨⟨1600859026, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3373003378, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r15457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4558696210 52242776064 :=
  path (face J) hinv route9r15457 (by decide +kernel)

/-- Row (2,9), `t = 15721 + 177147z`: buyer `4636552978 + 52242776064z`. -/
def route9r15721 : Chain :=
  ⟨⟨4636552978, 52242776064⟩, 15,
    [⟨⟨3430610011, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1221149755, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r15721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4636552978 52242776064 :=
  path (face J) hinv route9r15721 (by decide +kernel)

/-- Row (2,9), `t = 15761 + 177147z`: buyer `4648349458 + 52242776064z`. -/
def route9r15761 : Chain :=
  ⟨⟨4648349458, 52242776064⟩, 15,
    [⟨⟨3439338292, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨181371403, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1632342196, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r15761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4648349458 52242776064 :=
  path (face J) hinv route9r15761 (by decide +kernel)

/-- Row (2,9), `t = 16073 + 177147z`: buyer `4740362002 + 52242776064z`. -/
def route9r16073 : Chain :=
  ⟨⟨4740362002, 52242776064⟩, 15,
    [⟨⟨2809103410, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨27401707, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1315282123, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1753709428, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r16073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4740362002 52242776064 :=
  path (face J) hinv route9r16073 (by decide +kernel)

/-- Row (2,9), `t = 16187 + 177147z`: buyer `4773981970 + 52242776064z`. -/
def route9r16187 : Chain :=
  ⟨⟨4773981970, 52242776064⟩, 15,
    [⟨⟨2514690091, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨993457675, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3532294603, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨496728946, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨883073611, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r16187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4773981970 52242776064 :=
  path (face J) hinv route9r16187 (by decide +kernel)

/-- Row (2,9), `t = 16264 + 177147z`: buyer `4796690194 + 52242776064z`. -/
def route9r16264 : Chain :=
  ⟨⟨4796690194, 52242776064⟩, 15,
    [⟨⟨2994550075, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨210554299, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1996366699, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨22206898, 241864704⟩, false, 12, 12⟩,
     ⟨⟨3549096379, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r16264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4796690194 52242776064 :=
  path (face J) hinv route9r16264 (by decide +kernel)

/-- Row (2,9), `t = 16453 + 177147z`: buyer `4852428562 + 52242776064z`. -/
def route9r16453 : Chain :=
  ⟨⟨4852428562, 52242776064⟩, 15,
    [⟨⟨4039129684, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1346376619, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨22464946, 241864704⟩, false, 12, 12⟩,
     ⟨⟨1795168747, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r16453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4852428562 52242776064 :=
  path (face J) hinv route9r16453 (by decide +kernel)

/-- Row (2,9), `t = 16641 + 177147z`: buyer `4907872018 + 52242776064z`. -/
def route9r16641 : Chain :=
  ⟨⟨4907872018, 52242776064⟩, 15,
    [⟨⟨3631360402, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨574492564, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1090638226, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r16641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4907872018 52242776064 :=
  path (face J) hinv route9r16641 (by decide +kernel)

/-- Row (2,9), `t = 17067 + 177147z`: buyer `5033504530 + 52242776064z`. -/
def route9r17067 : Chain :=
  ⟨⟨5033504530, 52242776064⟩, 15,
    [⟨⟨4474226251, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨174577330, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1862158258, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨745704370, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨2651393332, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r17067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5033504530 52242776064 :=
  path (face J) hinv route9r17067 (by decide +kernel)

/-- Row (2,9), `t = 17086 + 177147z`: buyer `5039107858 + 52242776064z`. -/
def route9r17086 : Chain :=
  ⟨⟨5039107858, 52242776064⟩, 15,
    [⟨⟨3728462491, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r17086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5039107858 52242776064 :=
  path (face J) hinv route9r17086 (by decide +kernel)

/-- Row (2,9), `t = 17396 + 177147z`: buyer `5130530578 + 52242776064z`. -/
def route9r17396 : Chain :=
  ⟨⟨5130530578, 52242776064⟩, 15,
    [⟨⟨3040314418, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1979371, 20155392⟩, true, 10, 10⟩,
     ⟨⟨3796106644, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r17396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5130530578 52242776064 :=
  path (face J) hinv route9r17396 (by decide +kernel)

/-- Row (2,9), `t = 17432 + 177147z`: buyer `5141147410 + 52242776064z`. -/
def route9r17432 : Chain :=
  ⟨⟨5141147410, 52242776064⟩, 15,
    [⟨⟨4062141163, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1901981044, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨118873819, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2852971570, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r17432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5141147410 52242776064 :=
  path (face J) hinv route9r17432 (by decide +kernel)

/-- Row (2,9), `t = 17545 + 177147z`: buyer `5174472466 + 52242776064z`. -/
def route9r17545 : Chain :=
  ⟨⟨5174472466, 52242776064⟩, 15,
    [⟨⟨1615198843, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1914309739, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r17545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5174472466 52242776064 :=
  path (face J) hinv route9r17545 (by decide +kernel)

/-- Row (2,9), `t = 17761 + 177147z`: buyer `5238173458 + 52242776064z`. -/
def route9r17761 : Chain :=
  ⟨⟨5238173458, 52242776064⟩, 15,
    [⟨⟨1453407067, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨43112539, 429981696⟩, true, 16, 16⟩,
     ⟨⟨3875752180, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r17761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5238173458 52242776064 :=
  path (face J) hinv route9r17761 (by decide +kernel)

/-- Row (2,9), `t = 17999 + 177147z`: buyer `5308362514 + 52242776064z`. -/
def route9r17999 : Chain :=
  ⟨⟨5308362514, 52242776064⟩, 15,
    [⟨⟨1963842715, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r17999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5308362514 52242776064 :=
  path (face J) hinv route9r17999 (by decide +kernel)

/-- Row (2,9), `t = 18017 + 177147z`: buyer `5313670930 + 52242776064z`. -/
def route9r18017 : Chain :=
  ⟨⟨5313670930, 52242776064⟩, 15,
    [⟨⟨3148842034, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨122862898, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨787210516, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨1965806578, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r18017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5313670930 52242776064 :=
  path (face J) hinv route9r18017 (by decide +kernel)

/-- Row (2,9), `t = 18320 + 177147z`: buyer `5403029266 + 52242776064z`. -/
def route9r18320 : Chain :=
  ⟨⟨5403029266, 52242776064⟩, 15,
    [⟨⟨5059626859, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1686542194, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨249858100, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨999432532, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2998297396, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r18320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5403029266 52242776064 :=
  path (face J) hinv route9r18320 (by decide +kernel)

/-- Row (2,9), `t = 18791 + 177147z`: buyer `5541932818 + 52242776064z`. -/
def route9r18791 : Chain :=
  ⟨⟨5541932818, 52242776064⟩, 15,
    [⟨⟨1094702779, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨81089083, 764411904⟩, true, 20, 20⟩,
     ⟨⟨2050252660, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5189702059, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r18791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5541932818 52242776064 :=
  path (face J) hinv route9r18791 (by decide +kernel)

/-- Row (2,9), `t = 18815 + 177147z`: buyer `5549010706 + 52242776064z`. -/
def route9r18815 : Chain :=
  ⟨⟨5549010706, 52242776064⟩, 15,
    [⟨⟨1948623787, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨216513739, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨365366962, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨5196330100, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨2052871147, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r18815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5549010706 52242776064 :=
  path (face J) hinv route9r18815 (by decide +kernel)

/-- Row (2,9), `t = 19071 + 177147z`: buyer `5624508178 + 52242776064z`. -/
def route9r19071 : Chain :=
  ⟨⟨5624508178, 52242776064⟩, 15,
    [⟨⟨1040400820, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨246891979, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1249890706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r19071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5624508178 52242776064 :=
  path (face J) hinv route9r19071 (by decide +kernel)

/-- Row (2,9), `t = 19180 + 177147z`: buyer `5656653586 + 52242776064z`. -/
def route9r19180 : Chain :=
  ⟨⟨5656653586, 52242776064⟩, 15,
    [⟨⟨2648565739, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2092693915, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r19180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5656653586 52242776064 :=
  path (face J) hinv route9r19180 (by decide +kernel)

/-- Row (2,9), `t = 19609 + 177147z`: buyer `5783170834 + 52242776064z`. -/
def route9r19609 : Chain :=
  ⟨⟨5783170834, 52242776064⟩, 15,
    [⟨⟨4061705716, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨380784907, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨4278998548, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1069749460, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1523139643, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r19609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5783170834 52242776064 :=
  path (face J) hinv route9r19609 (by decide +kernel)

/-- Row (2,9), `t = 19632 + 177147z`: buyer `5789953810 + 52242776064z`. -/
def route9r19632 : Chain :=
  ⟨⟨5789953810, 52242776064⟩, 15,
    [⟨⟨5146625611, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4284017371, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r19632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5789953810 52242776064 :=
  path (face J) hinv route9r19632 (by decide +kernel)

/-- Row (2,9), `t = 20016 + 177147z`: buyer `5903200018 + 52242776064z`. -/
def route9r20016 : Chain :=
  ⟨⟨5903200018, 52242776064⟩, 15,
    [⟨⟨4913784946, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨921334699, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5247289108, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨545976082, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1311822226, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r20016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5903200018 52242776064 :=
  path (face J) hinv route9r20016 (by decide +kernel)

/-- Row (2,9), `t = 21186 + 177147z`: buyer `6248247058 + 52242776064z`. -/
def route9r21186 : Chain :=
  ⟨⟨6248247058, 52242776064⟩, 15,
    [⟨⟨2311555483, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2925562411, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2311555474, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4623111028, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1388499346, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r21186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6248247058 52242776064 :=
  path (face J) hinv route9r21186 (by decide +kernel)

/-- Row (2,9), `t = 21270 + 177147z`: buyer `6273019666 + 52242776064z`. -/
def route9r21270 : Chain :=
  ⟨⟨6273019666, 52242776064⟩, 15,
    [⟨⟨5576017483, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4641440347, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r21270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6273019666 52242776064 :=
  path (face J) hinv route9r21270 (by decide +kernel)

/-- Row (2,9), `t = 21275 + 177147z`: buyer `6274494226 + 52242776064z`. -/
def route9r21275 : Chain :=
  ⟨⟨6274494226, 52242776064⟩, 15,
    [⟨⟨2321265691, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r21275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6274494226 52242776064 :=
  path (face J) hinv route9r21275 (by decide +kernel)

/-- Row (2,9), `t = 21321 + 177147z`: buyer `6288060178 + 52242776064z`. -/
def route9r21321 : Chain :=
  ⟨⟨6288060178, 52242776064⟩, 15,
    [⟨⟨1163142226, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3489426676, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1397346706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r21321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6288060178 52242776064 :=
  path (face J) hinv route9r21321 (by decide +kernel)

/-- Row (2,9), `t = 21433 + 177147z`: buyer `6321090322 + 52242776064z`. -/
def route9r21433 : Chain :=
  ⟨⟨6321090322, 52242776064⟩, 15,
    [⟨⟨5261634091, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1169252020, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r21433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6321090322 52242776064 :=
  path (face J) hinv route9r21433 (by decide +kernel)

/-- Row (2,9), `t = 21862 + 177147z`: buyer `6447607570 + 52242776064z`. -/
def route9r21862 : Chain :=
  ⟨⟨6447607570, 52242776064⟩, 15,
    [⟨⟨4770618859, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r21862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6447607570 52242776064 :=
  path (face J) hinv route9r21862 (by decide +kernel)

/-- Row (2,9), `t = 21927 + 177147z`: buyer `6466776850 + 52242776064z`. -/
def route9r21927 : Chain :=
  ⟨⟨6466776850, 52242776064⟩, 15,
    [⟨⟨5748246091, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨149525074, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4037177044, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨3406368052, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r21927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6466776850 52242776064 :=
  path (face J) hinv route9r21927 (by decide +kernel)

/-- Row (2,9), `t = 22316 + 177147z`: buyer `6581497618 + 52242776064z`. -/
def route9r22316 : Chain :=
  ⟨⟨6581497618, 52242776064⟩, 15,
    [⟨⟨2311198066, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4869684811, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r22316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6581497618 52242776064 :=
  path (face J) hinv route9r22316 (by decide +kernel)

/-- Row (2,9), `t = 22413 + 177147z`: buyer `6610104082 + 52242776064z`. -/
def route9r22413 : Chain :=
  ⟨⟨6610104082, 52242776064⟩, 15,
    [⟨⟨5875648075, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6455179, 51018336⟩, false, 5, 5⟩,
     ⟨⟨2751103252, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1222712722, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3481865524, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r22413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6610104082 52242776064 :=
  path (face J) hinv route9r22413 (by decide +kernel)

/-- Row (2,9), `t = 22473 + 177147z`: buyer `6627798802 + 52242776064z`. -/
def route9r22473 : Chain :=
  ⟨⟨6627798802, 52242776064⟩, 15,
    [⟨⟨1838978740, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨306496459, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2451971476, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3103276402, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1472844178, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r22473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6627798802 52242776064 :=
  path (face J) hinv route9r22473 (by decide +kernel)

/-- Row (2,9), `t = 22490 + 177147z`: buyer `6632812306 + 52242776064z`. -/
def route9r22490 : Chain :=
  ⟨⟨6632812306, 52242776064⟩, 15,
    [⟨⟨3105624052, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨306728299, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1226913211, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨86267323, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1164609019, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r22490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6632812306 52242776064 :=
  path (face J) hinv route9r22490 (by decide +kernel)

/-- Row (2,9), `t = 22681 + 177147z`: buyer `6689140498 + 52242776064z`. -/
def route9r22681 : Chain :=
  ⟨⟨6689140498, 52242776064⟩, 15,
    [⟨⟨4949330347, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r22681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6689140498 52242776064 :=
  path (face J) hinv route9r22681 (by decide +kernel)

/-- Row (2,9), `t = 22764 + 177147z`: buyer `6713618194 + 52242776064z`. -/
def route9r22764 : Chain :=
  ⟨⟨6713618194, 52242776064⟩, 15,
    [⟨⟨5967660619, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨931395250, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4967441524, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r22764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6713618194 52242776064 :=
  path (face J) hinv route9r22764 (by decide +kernel)

/-- Row (2,9), `t = 23408 + 177147z`: buyer `6903541522 + 52242776064z`. -/
def route9r23408 : Chain :=
  ⟨⟨6903541522, 52242776064⟩, 15,
    [⟨⟨1363662523, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3636433396, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5107966795, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r23408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6903541522 52242776064 :=
  path (face J) hinv route9r23408 (by decide +kernel)

/-- Row (2,9), `t = 23583 + 177147z`: buyer `6955151122 + 52242776064z`. -/
def route9r23583 : Chain :=
  ⟨⟨6955151122, 52242776064⟩, 15,
    [⟨⟨6182356555, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨101767186, 764411904⟩, true, 20, 20⟩,
     ⟨⟨5146153012, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r23583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6955151122 52242776064 :=
  path (face J) hinv route9r23583 (by decide +kernel)

/-- Row (2,9), `t = 23598 + 177147z`: buyer `6959574802 + 52242776064z`. -/
def route9r23598 : Chain :=
  ⟨⟨6959574802, 52242776064⟩, 15,
    [⟨⟨3862069588, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1287356491, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1448276059, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1374730795, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1546572178, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r23598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6959574802 52242776064 :=
  path (face J) hinv route9r23598 (by decide +kernel)

/-- Row (2,9), `t = 23948 + 177147z`: buyer `7062794002 + 52242776064z`. -/
def route9r23948 : Chain :=
  ⟨⟨7062794002, 52242776064⟩, 15,
    [⟨⟨5225798548, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1306449748, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3919349620, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨979837147, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1240106491, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r23948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7062794002 52242776064 :=
  path (face J) hinv route9r23948 (by decide +kernel)

/-- Row (2,9), `t = 24174 + 177147z`: buyer `7129444114 + 52242776064z`. -/
def route9r24174 : Chain :=
  ⟨⟨7129444114, 52242776064⟩, 15,
    [⟨⟨2637556660, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1483625620, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1584320914, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r24174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7129444114 52242776064 :=
  path (face J) hinv route9r24174 (by decide +kernel)

/-- Row (2,9), `t = 24651 + 177147z`: buyer `7270117138 + 52242776064z`. -/
def route9r24651 : Chain :=
  ⟨⟨7270117138, 52242776064⟩, 15,
    [⟨⟨6808047508, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨638254450, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨141834322, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨672399730, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1615581586, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r24651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7270117138 52242776064 :=
  path (face J) hinv route9r24651 (by decide +kernel)

/-- Row (2,9), `t = 24824 + 177147z`: buyer `7321136914 + 52242776064z`. -/
def route9r24824 : Chain :=
  ⟨⟨7321136914, 52242776064⟩, 15,
    [⟨⟨2892301003, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨856978075, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2708473915, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r24824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7321136914 52242776064 :=
  path (face J) hinv route9r24824 (by decide +kernel)

/-- Row (2,9), `t = 25221 + 177147z`: buyer `7438216978 + 52242776064z`. -/
def route9r25221 : Chain :=
  ⟨⟨7438216978, 52242776064⟩, 15,
    [⟨⟨6611748427, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3095761492, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5503575988, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r25221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7438216978 52242776064 :=
  path (face J) hinv route9r25221 (by decide +kernel)

/-- Row (2,9), `t = 25236 + 177147z`: buyer `7442640658 + 52242776064z`. -/
def route9r25236 : Chain :=
  ⟨⟨7442640658, 52242776064⟩, 15,
    [⟨⟨4130136820, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5506849099, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2753424523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨653400532, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1653920146, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r25236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7442640658 52242776064 :=
  path (face J) hinv route9r25236 (by decide +kernel)

/-- Row (2,9), `t = 25374 + 177147z`: buyer `7483338514 + 52242776064z`. -/
def route9r25374 : Chain :=
  ⟨⟨7483338514, 52242776064⟩, 15,
    [⟨⟨6651856459, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1313946955, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5536961650, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r25374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7483338514 52242776064 :=
  path (face J) hinv route9r25374 (by decide +kernel)

/-- Row (2,9), `t = 25466 + 177147z`: buyer `7510470418 + 52242776064z`. -/
def route9r25466 : Chain :=
  ⟨⟨7510470418, 52242776064⟩, 15,
    [⟨⟨5557036690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨694629586, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r25466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7510470418 52242776064 :=
  path (face J) hinv route9r25466 (by decide +kernel)

/-- Row (2,9), `t = 26301 + 177147z`: buyer `7756721938 + 52242776064z`. -/
def route9r26301 : Chain :=
  ⟨⟨7756721938, 52242776064⟩, 15,
    [⟨⟨6894863947, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2152214740, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5739239476, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1149143986, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨4085845300, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r26301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7756721938 52242776064 :=
  path (face J) hinv route9r26301 (by decide +kernel)

/-- Row (2,9), `t = 26494 + 177147z`: buyer `7813639954 + 52242776064z`. -/
def route9r26494 : Chain :=
  ⟨⟨7813639954, 52242776064⟩, 15,
    [⟨⟨7317025435, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4115826802, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨361334539, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5781353428, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r26494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7813639954 52242776064 :=
  path (face J) hinv route9r26494 (by decide +kernel)

/-- Row (2,9), `t = 26684 + 177147z`: buyer `7869673234 + 52242776064z`. -/
def route9r26684 : Chain :=
  ⟨⟨7869673234, 52242776064⟩, 15,
    [⟨⟨4663510066, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨818833042, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨5822812747, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r26684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7869673234 52242776064 :=
  path (face J) hinv route9r26684 (by decide +kernel)

/-- Row (2,9), `t = 26787 + 177147z`: buyer `7900049170 + 52242776064z`. -/
def route9r26787 : Chain :=
  ⟨⟨7900049170, 52242776064⟩, 15,
    [⟨⟨7022265931, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16255243, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2922644116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2465980948, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4161342772, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r26787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7900049170 52242776064 :=
  path (face J) hinv route9r26787 (by decide +kernel)

/-- Row (2,9), `t = 27003 + 177147z`: buyer `7963750162 + 52242776064z`. -/
def route9r27003 : Chain :=
  ⟨⟨7963750162, 52242776064⟩, 15,
    [⟨⟨5892420763, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r27003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7963750162 52242776064 :=
  path (face J) hinv route9r27003 (by decide +kernel)

/-- Row (2,9), `t = 27012 + 177147z`: buyer `7966404370 + 52242776064z`. -/
def route9r27012 : Chain :=
  ⟨⟨7966404370, 52242776064⟩, 15,
    [⟨⟨7081248331, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨7779691, 51018336⟩, false, 5, 5⟩,
     ⟨⟨207224434, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨368399035, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5894384626, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r27012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7966404370 52242776064 :=
  path (face J) hinv route9r27012 (by decide +kernel)

/-- Row (2,9), `t = 27030 + 177147z`: buyer `7971712786 + 52242776064z`. -/
def route9r27030 : Chain :=
  ⟨⟨7971712786, 52242776064⟩, 15,
    [⟨⟨7085966923, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨233282836, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨5898312370, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4199091508, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r27030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7971712786 52242776064 :=
  path (face J) hinv route9r27030 (by decide +kernel)

/-- Row (2,9), `t = 27837 + 177147z`: buyer `8209706770 + 52242776064z`. -/
def route9r27837 : Chain :=
  ⟨⟨8209706770, 52242776064⟩, 15,
    [⟨⟨1518601339, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨120123739, 764411904⟩, true, 20, 20⟩,
     ⟨⟨6074405227, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨320329963, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1824379282, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r27837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8209706770 52242776064 :=
  path (face J) hinv route9r27837 (by decide +kernel)

/-- Row (2,9), `t = 27892 + 177147z`: buyer `8225926930 + 52242776064z`. -/
def route9r27892 : Chain :=
  ⟨⟨8225926930, 52242776064⟩, 15,
    [⟨⟨4332998548, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2567702836, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1521601723, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4564804978, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨6847207579, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r27892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8225926930 52242776064 :=
  path (face J) hinv route9r27892 (by decide +kernel)

/-- Row (2,9), `t = 27928 + 177147z`: buyer `8236543762 + 52242776064z`. -/
def route9r27928 : Chain :=
  ⟨⟨8236543762, 52242776064⟩, 15,
    [⟨⟨3856525291, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1523565460, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3047131090, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r27928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8236543762 52242776064 :=
  path (face J) hinv route9r27928 (by decide +kernel)

/-- Row (2,9), `t = 28002 + 177147z`: buyer `8258367250 + 52242776064z`. -/
def route9r28002 : Chain :=
  ⟨⟨8258367250, 52242776064⟩, 15,
    [⟨⟨7340770891, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16992523, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2291403979, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3055204756, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4350086452, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r28002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8258367250 52242776064 :=
  path (face J) hinv route9r28002 (by decide +kernel)

/-- Row (2,9), `t = 28095 + 177147z`: buyer `8285794066 + 52242776064z`. -/
def route9r28095 : Chain :=
  ⟨⟨8285794066, 52242776064⟩, 15,
    [⟨⟨6130702747, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r28095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8285794066 52242776064 :=
  path (face J) hinv route9r28095 (by decide +kernel)

/-- Row (2,9), `t = 28314 + 177147z`: buyer `8350379794 + 52242776064z`. -/
def route9r28314 : Chain :=
  ⟨⟨8350379794, 52242776064⟩, 15,
    [⟨⟨6950801332, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨772311259, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨325818802, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1855639954, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r28314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8350379794 52242776064 :=
  path (face J) hinv route9r28314 (by decide +kernel)

/-- Row (2,9), `t = 28368 + 177147z`: buyer `8366305042 + 52242776064z`. -/
def route9r28368 : Chain :=
  ⟨⟨8366305042, 52242776064⟩, 15,
    [⟨⟨6190273243, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1859178898, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r28368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8366305042 52242776064 :=
  path (face J) hinv route9r28368 (by decide +kernel)

/-- Row (2,9), `t = 28877 + 177147z`: buyer `8516415250 + 52242776064z`. -/
def route9r28877 : Chain :=
  ⟨⟨8516415250, 52242776064⟩, 15,
    [⟨⟨2990675314, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3544504075, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨70093963, 429981696⟩, false, 16, 16⟩,
     ⟨⟨787667572, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r28877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8516415250 52242776064 :=
  path (face J) hinv route9r28877 (by decide +kernel)

/-- Row (2,9), `t = 29147 + 177147z`: buyer `8596041490 + 52242776064z`. -/
def route9r29147 : Chain :=
  ⟨⟨8596041490, 52242776064⟩, 15,
    [⟨⟨6037274683, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2012424724, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨795032020, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6360256756, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4770192340, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r29147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8596041490 52242776064 :=
  path (face J) hinv route9r29147 (by decide +kernel)

/-- Row (2,9), `t = 29187 + 177147z`: buyer `8607837970 + 52242776064z`. -/
def route9r29187 : Chain :=
  ⟨⟨8607837970, 52242776064⟩, 15,
    [⟨⟨6368984731, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1912852882, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r29187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8607837970 52242776064 :=
  path (face J) hinv route9r29187 (by decide +kernel)

/-- Row (2,9), `t = 29497 + 177147z`: buyer `8699260690 + 52242776064z`. -/
def route9r29497 : Chain :=
  ⟨⟨8699260690, 52242776064⟩, 15,
    [⟨⟨4582326619, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨226287730, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨6436628884, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r29497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8699260690 52242776064 :=
  path (face J) hinv route9r29497 (by decide +kernel)

/-- Row (2,9), `t = 29595 + 177147z`: buyer `8728162066 + 52242776064z`. -/
def route9r29595 : Chain :=
  ⟨⟨8728162066, 52242776064⟩, 15,
    [⟨⟨7758366283, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6458013163, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r29595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8728162066 52242776064 :=
  path (face J) hinv route9r29595 (by decide +kernel)

/-- Row (2,9), `t = 29831 + 177147z`: buyer `8797761298 + 52242776064z`. -/
def route9r29831 : Chain :=
  ⟨⟨8797761298, 52242776064⟩, 15,
    [⟨⟨2059649650, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6509510002, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r29831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8797761298 52242776064 :=
  path (face J) hinv route9r29831 (by decide +kernel)

/-- Row (2,9), `t = 29862 + 177147z`: buyer `8806903570 + 52242776064z`. -/
def route9r29862 : Chain :=
  ⟨⟨8806903570, 52242776064⟩, 15,
    [⟨⟨6516274420, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1374526612, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1957089682, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r29862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8806903570 52242776064 :=
  path (face J) hinv route9r29862 (by decide +kernel)

/-- Row (2,9), `t = 29925 + 177147z`: buyer `8825483026 + 52242776064z`. -/
def route9r29925 : Chain :=
  ⟨⟨8825483026, 52242776064⟩, 15,
    [⟨⟨7346274139, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨245152306, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨3265010731, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2448757972, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1961218450, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r29925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8825483026 52242776064 :=
  path (face J) hinv route9r29925 (by decide +kernel)

/-- Row (2,9), `t = 30006 + 177147z`: buyer `8849370898 + 52242776064z`. -/
def route9r30006 : Chain :=
  ⟨⟨8849370898, 52242776064⟩, 15,
    [⟨⟨6547696219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨245815858, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨2762309332, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3273848020, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1966526866, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r30006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8849370898 52242776064 :=
  path (face J) hinv route9r30006 (by decide +kernel)

/-- Row (2,9), `t = 30069 + 177147z`: buyer `8867950354 + 52242776064z`. -/
def route9r30069 : Chain :=
  ⟨⟨8867950354, 52242776064⟩, 15,
    [⟨⟨4921082443, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1640360818, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6561442612, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8660107, 51018336⟩, true, 5, 5⟩,
     ⟨⟨1970655634, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r30069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8867950354 52242776064 :=
  path (face J) hinv route9r30069 (by decide +kernel)

/-- Row (2,9), `t = 30281 + 177147z`: buyer `8930471698 + 52242776064z`. -/
def route9r30281 : Chain :=
  ⟨⟨8930471698, 52242776064⟩, 15,
    [⟨⟨4704116779, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨619472116, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2787624523, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6607703179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3303851563, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r30281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8930471698 52242776064 :=
  path (face J) hinv route9r30281 (by decide +kernel)

/-- Row (2,9), `t = 30358 + 177147z`: buyer `8953179922 + 52242776064z`. -/
def route9r30358 : Chain :=
  ⟨⟨8953179922, 52242776064⟩, 15,
    [⟨⟨3312252532, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4968378802, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1242094699, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r30358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8953179922 52242776064 :=
  path (face J) hinv route9r30358 (by decide +kernel)

/-- Row (2,9), `t = 30469 + 177147z`: buyer `8985915154 + 52242776064z`. -/
def route9r30469 : Chain :=
  ⟨⟨8985915154, 52242776064⟩, 15,
    [⟨⟨4733321563, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨415545364, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨623318059, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6648726034, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r30469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8985915154 52242776064 :=
  path (face J) hinv route9r30469 (by decide +kernel)

/-- Row (2,9), `t = 30554 + 177147z`: buyer `9010982674 + 52242776064z`. -/
def route9r30554 : Chain :=
  ⟨⟨9010982674, 52242776064⟩, 15,
    [⟨⟨7119788779, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2500227604, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1666818379, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3333636811, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r30554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9010982674 52242776064 :=
  path (face J) hinv route9r30554 (by decide +kernel)

/-- Row (2,9), `t = 30656 + 177147z`: buyer `9041063698 + 52242776064z`. -/
def route9r30656 : Chain :=
  ⟨⟨9041063698, 52242776064⟩, 15,
    [⟨⟨3571778251, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨418095604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1672382683, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2822145778, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r30656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9041063698 52242776064 :=
  path (face J) hinv route9r30656 (by decide +kernel)

/-- Row (2,9), `t = 30675 + 177147z`: buyer `9046667026 + 52242776064z`. -/
def route9r30675 : Chain :=
  ⟨⟨9046667026, 52242776064⟩, 15,
    [⟨⟨8041481803, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨418354795, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨125648155, 725594112⟩, false, 12, 12⟩,
     ⟨⟨6353763499, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4765322548, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r30675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9046667026 52242776064 :=
  path (face J) hinv route9r30675 (by decide +kernel)

/-- Row (2,9), `t = 30681 + 177147z`: buyer `9048436498 + 52242776064z`. -/
def route9r30681 : Chain :=
  ⟨⟨9048436498, 52242776064⟩, 15,
    [⟨⟨6694985908, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨74472724, 429981696⟩, false, 16, 16⟩,
     ⟨⟨2010763666, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r30681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9048436498 52242776064 :=
  path (face J) hinv route9r30681 (by decide +kernel)

/-- Row (2,9), `t = 30736 + 177147z`: buyer `9064656658 + 52242776064z`. -/
def route9r30736 : Chain :=
  ⟨⟨9064656658, 52242776064⟩, 15,
    [⟨⟨6706987291, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3581098930, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2387399284, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r30736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9064656658 52242776064 :=
  path (face J) hinv route9r30736 (by decide +kernel)

/-- Row (2,9), `t = 30767 + 177147z`: buyer `9073798930 + 52242776064z`. -/
def route9r30767 : Chain :=
  ⟨⟨9073798930, 52242776064⟩, 15,
    [⟨⟨4779614251, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6713750836, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨118015147, 679477248⟩, true, 23, 23⟩,
     ⟨⟨6713751691, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3776485330, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r30767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9073798930 52242776064 :=
  path (face J) hinv route9r30767 (by decide +kernel)

/-- Row (2,9), `t = 31500 + 177147z`: buyer `9289969426 + 52242776064z`. -/
def route9r31500 : Chain :=
  ⟨⟨9289969426, 52242776064⟩, 15,
    [⟨⟨6873697396, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2174880907, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨181240075, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨859212082, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2064437650, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r31500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9289969426 52242776064 :=
  path (face J) hinv route9r31500 (by decide +kernel)

/-- Row (2,9), `t = 31865 + 177147z`: buyer `9397612306 + 52242776064z`. -/
def route9r31865 : Chain :=
  ⟨⟨9397612306, 52242776064⟩, 15,
    [⟨⟨6953342932, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨366680242, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1466720731, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨7822510795, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r31865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9397612306 52242776064 :=
  path (face J) hinv route9r31865 (by decide +kernel)

/-- Row (2,9), `t = 32135 + 177147z`: buyer `9477238546 + 52242776064z`. -/
def route9r32135 : Chain :=
  ⟨⟨9477238546, 52242776064⟩, 15,
    [⟨⟨2496062827, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7012258363, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨657399259, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨936023563, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨7012258804, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r32135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9477238546 52242776064 :=
  path (face J) hinv route9r32135 (by decide +kernel)

/-- Row (2,9), `t = 32302 + 177147z`: buyer `9526488850 + 52242776064z`. -/
def route9r32302 : Chain :=
  ⟨⟨9526488850, 52242776064⟩, 15,
    [⟨⟨4460505067, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨44104114, 241864704⟩, true, 12, 12⟩,
     ⟨⟨1115126290, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3524349682, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r32302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9526488850 52242776064 :=
  path (face J) hinv route9r32302 (by decide +kernel)

/-- Row (2,9), `t = 32376 + 177147z`: buyer `9548312338 + 52242776064z`. -/
def route9r32376 : Chain :=
  ⟨⟨9548312338, 52242776064⟩, 15,
    [⟨⟨8487388747, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1676521234, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3532423339, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5029563700, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r32376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9548312338 52242776064 :=
  path (face J) hinv route9r32376 (by decide +kernel)

/-- Row (2,9), `t = 32408 + 177147z`: buyer `9557749522 + 52242776064z`. -/
def route9r32408 : Chain :=
  ⟨⟨9557749522, 52242776064⟩, 15,
    [⟨⟨5663851570, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨3535914196, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7071829300, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r32408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9557749522 52242776064 :=
  path (face J) hinv route9r32408 (by decide +kernel)

/-- Row (2,9), `t = 32411 + 177147z`: buyer `9558634258 + 52242776064z`. -/
def route9r32411 : Chain :=
  ⟨⟨9558634258, 52242776064⟩, 15,
    [⟨⟨7072483924, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2517500404, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨8951112523, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨5967408331, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨7956544411, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r32411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9558634258 52242776064 :=
  path (face J) hinv route9r32411 (by decide +kernel)

/-- Row (2,9), `t = 32644 + 177147z`: buyer `9627348754 + 52242776064z`. -/
def route9r32644 : Chain :=
  ⟨⟨9627348754, 52242776064⟩, 15,
    [⟨⟨7123326139, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r32644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9627348754 52242776064 :=
  path (face J) hinv route9r32644 (by decide +kernel)

/-- Row (2,9), `t = 32681 + 177147z`: buyer `9638260498 + 52242776064z`. -/
def route9r32681 : Chain :=
  ⟨⟨9638260498, 52242776064⟩, 15,
    [⟨⟨3807707851, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨376069906, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2256419476, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2674274932, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7131399796, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r32681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9638260498 52242776064 :=
  path (face J) hinv route9r32681 (by decide +kernel)

/-- Row (2,9), `t = 33105 + 177147z`: buyer `9763303186 + 52242776064z`. -/
def route9r33105 : Chain :=
  ⟨⟨9763303186, 52242776064⟩, 15,
    [⟨⟨8678491723, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3611959444, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7223919508, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5142809908, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r33105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9763303186 52242776064 :=
  path (face J) hinv route9r33105 (by decide +kernel)

/-- Row (2,9), `t = 33107 + 177147z`: buyer `9763893010 + 52242776064z`. -/
def route9r33107 : Chain :=
  ⟨⟨9763893010, 52242776064⟩, 15,
    [⟨⟨2571560299, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1806088852, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3428747083, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨7224355954, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r33107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9763893010 52242776064 :=
  path (face J) hinv route9r33107 (by decide +kernel)

/-- Row (2,9), `t = 33371 + 177147z`: buyer `9841749778 + 52242776064z`. -/
def route9r33371 : Chain :=
  ⟨⟨9841749778, 52242776064⟩, 15,
    [⟨⟨1944049339, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3640981204, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20250514, 107495424⟩, false, 14, 14⟩,
     ⟨⟨7281962587, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r33371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9841749778 52242776064 :=
  path (face J) hinv route9r33371 (by decide +kernel)

/-- Row (2,9), `t = 33411 + 177147z`: buyer `9853546258 + 52242776064z`. -/
def route9r33411 : Chain :=
  ⟨⟨9853546258, 52242776064⟩, 15,
    [⟨⟨8758707787, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨7290690706, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨911336338, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9227280628, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r33411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9853546258 52242776064 :=
  path (face J) hinv route9r33411 (by decide +kernel)

/-- Row (2,9), `t = 34110 + 177147z`: buyer `10059689746 + 52242776064z`. -/
def route9r34110 : Chain :=
  ⟨⟨10059689746, 52242776064⟩, 15,
    [⟨⟨7443217522, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1395603307, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨165591604, 859963392⟩, true, 17, 17⟩,
     ⟨⟨36798130, 191102976⟩, false, 18, 18⟩,
     ⟨⟨2235486610, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r34110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10059689746 52242776064 :=
  path (face J) hinv route9r34110 (by decide +kernel)

/-- Row (2,9), `t = 34169 + 177147z`: buyer `10077089554 + 52242776064z`. -/
def route9r34169 : Chain :=
  ⟨⟨10077089554, 52242776064⟩, 15,
    [⟨⟨5308096555, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5038544818, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨2796034420, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1864022932, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r34169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10077089554 52242776064 :=
  path (face J) hinv route9r34169 (by decide +kernel)

/-- Row (2,9), `t = 34227 + 177147z`: buyer `10094194450 + 52242776064z`. -/
def route9r34227 : Chain :=
  ⟨⟨10094194450, 52242776064⟩, 15,
    [⟨⟨8402341204, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1867186900, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2243154322, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r34227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10094194450 52242776064 :=
  path (face J) hinv route9r34227 (by decide +kernel)

/-- Row (2,9), `t = 34308 + 177147z`: buyer `10118082322 + 52242776064z`. -/
def route9r34308 : Chain :=
  ⟨⟨10118082322, 52242776064⟩, 15,
    [⟨⟨3743211250, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨666211186, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2807408395, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2248462738, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r34308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10118082322 52242776064 :=
  path (face J) hinv route9r34308 (by decide +kernel)

/-- Row (2,9), `t = 34659 + 177147z`: buyer `10221596434 + 52242776064z`. -/
def route9r34659 : Chain :=
  ⟨⟨10221596434, 52242776064⟩, 15,
    [⟨⟨7563013138, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨283933234, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨4038161554, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2271465874, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r34659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10221596434 52242776064 :=
  path (face J) hinv route9r34659 (by decide +kernel)

/-- Row (2,9), `t = 34929 + 177147z`: buyer `10301222674 + 52242776064z`. -/
def route9r34929 : Chain :=
  ⟨⟨10301222674, 52242776064⟩, 15,
    [⟨⟨7621929010, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨952741108, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2289160594, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r34929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10301222674 52242776064 :=
  path (face J) hinv route9r34929 (by decide +kernel)

/-- Row (2,9), `t = 35009 + 177147z`: buyer `10324815634 + 52242776064z`. -/
def route9r35009 : Chain :=
  ⟨⟨10324815634, 52242776064⟩, 15,
    [⟨⟨8157879019, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1208574667, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨31866715, 161243136⟩, true, 13, 13⟩,
     ⟨⟨7639385563, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r35009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10324815634 52242776064 :=
  path (face J) hinv route9r35009 (by decide +kernel)

/-- Row (2,9), `t = 35103 + 177147z`: buyer `10352537362 + 52242776064z`. -/
def route9r35103 : Chain :=
  ⟨⟨10352537362, 52242776064⟩, 15,
    [⟨⟨9202255435, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3829948507, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r35103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10352537362 52242776064 :=
  path (face J) hinv route9r35103 (by decide +kernel)

/-- Row (2,9), `t = 35109 + 177147z`: buyer `10354306834 + 52242776064z`. -/
def route9r35109 : Chain :=
  ⟨⟨10354306834, 52242776064⟩, 15,
    [⟨⟨3830603131, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨287619634, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨9696214171, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r35109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10354306834 52242776064 :=
  path (face J) hinv route9r35109 (by decide +kernel)

/-- Row (2,9), `t = 35141 + 177147z`: buyer `10363744018 + 52242776064z`. -/
def route9r35141 : Chain :=
  ⟨⟨10363744018, 52242776064⟩, 15,
    [⟨⟨5459091499, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7668188875, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r35141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10363744018 52242776064 :=
  path (face J) hinv route9r35141 (by decide +kernel)

/-- Row (2,9), `t = 35195 + 177147z`: buyer `10379669266 + 52242776064z`. -/
def route9r35195 : Chain :=
  ⟨⟨10379669266, 52242776064⟩, 15,
    [⟨⟨8639968564, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3839986027, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r35195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10379669266 52242776064 :=
  path (face J) hinv route9r35195 (by decide +kernel)

/-- Row (2,9), `t = 35429 + 177147z`: buyer `10448678674 + 52242776064z`. -/
def route9r35429 : Chain :=
  ⟨⟨10448678674, 52242776064⟩, 15,
    [⟨⟨4348705771, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3865515796, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨966379060, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r35429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10448678674 52242776064 :=
  path (face J) hinv route9r35429 (by decide +kernel)

/-- Row (2,9), `t = 35560 + 177147z`: buyer `10487312146 + 52242776064z`. -/
def route9r35560 : Chain :=
  ⟨⟨10487312146, 52242776064⟩, 15,
    [⟨⟨3879808795, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r35560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10487312146 52242776064 :=
  path (face J) hinv route9r35560 (by decide +kernel)

/-- Row (2,9), `t = 35739 + 177147z`: buyer `10540101394 + 52242776064z`. -/
def route9r35739 : Chain :=
  ⟨⟨10540101394, 52242776064⟩, 15,
    [⟨⟨7798676635, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2342244754, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r35739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10540101394 52242776064 :=
  path (face J) hinv route9r35739 (by decide +kernel)

/-- Row (2,9), `t = 35748 + 177147z`: buyer `10542755602 + 52242776064z`. -/
def route9r35748 : Chain :=
  ⟨⟨10542755602, 52242776064⟩, 15,
    [⟨⟨7800640498, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3900320308, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30471211, 150994944⟩, true, 24, 24⟩,
     ⟨⟨65078731, 322486272⟩, true, 14, 14⟩,
     ⟨⟨2342834578, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r35748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10542755602 52242776064 :=
  path (face J) hinv route9r35748 (by decide +kernel)

/-- Row (2,9), `t = 35828 + 177147z`: buyer `10566348562 + 52242776064z`. -/
def route9r35828 : Chain :=
  ⟨⟨10566348562, 52242776064⟩, 15,
    [⟨⟨9894779083, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2473694740, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨7818097051, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r35828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10566348562 52242776064 :=
  path (face J) hinv route9r35828 (by decide +kernel)

/-- Row (2,9), `t = 36014 + 177147z`: buyer `10621202194 + 52242776064z`. -/
def route9r36014 : Chain :=
  ⟨⟨10621202194, 52242776064⟩, 15,
    [⟨⟨7459609771, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨552563659, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨7858683604, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3929341771, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r36014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10621202194 52242776064 :=
  path (face J) hinv route9r36014 (by decide +kernel)

/-- Row (2,9), `t = 36147 + 177147z`: buyer `10660425490 + 52242776064z`. -/
def route9r36147 : Chain :=
  ⟨⟨10660425490, 52242776064⟩, 15,
    [⟨⟨7887705067, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r36147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10660425490 52242776064 :=
  path (face J) hinv route9r36147 (by decide +kernel)

/-- Row (2,9), `t = 36275 + 177147z`: buyer `10698174226 + 52242776064z`. -/
def route9r36275 : Chain :=
  ⟨⟨10698174226, 52242776064⟩, 15,
    [⟨⟨3957817780, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10018226251, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r36275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10698174226 52242776064 :=
  path (face J) hinv route9r36275 (by decide +kernel)

/-- Row (2,9), `t = 36647 + 177147z`: buyer `10807881490 + 52242776064z`. -/
def route9r36647 : Chain :=
  ⟨⟨10807881490, 52242776064⟩, 15,
    [⟨⟨7996808539, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r36647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10807881490 52242776064 :=
  path (face J) hinv route9r36647 (by decide +kernel)

/-- Row (2,9), `t = 36741 + 177147z`: buyer `10835603218 + 52242776064z`. -/
def route9r36741 : Chain :=
  ⟨⟨10835603218, 52242776064⟩, 15,
    [⟨⟨9631647307, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4008659995, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r36741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10835603218 52242776064 :=
  path (face J) hinv route9r36741 (by decide +kernel)

/-- Row (2,9), `t = 36787 + 177147z`: buyer `10849169170 + 52242776064z`. -/
def route9r36787 : Chain :=
  ⟨⟨10849169170, 52242776064⟩, 15,
    [⟨⟨5714788699, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1693270738, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2857394395, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2006839378, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r36787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10849169170 52242776064 :=
  path (face J) hinv route9r36787 (by decide +kernel)

/-- Row (2,9), `t = 37322 + 177147z`: buyer `11006947090 + 52242776064z`. -/
def route9r37322 : Chain :=
  ⟨⟨11006947090, 52242776064⟩, 15,
    [⟨⟨6522635314, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10748971, 51018336⟩, false, 5, 5⟩,
     ⟨⟨1527018292, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8144098228, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r37322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11006947090 52242776064 :=
  path (face J) hinv route9r37322 (by decide +kernel)

/-- Row (2,9), `t = 37567 + 177147z`: buyer `11079200530 + 52242776064z`. -/
def route9r37567 : Chain :=
  ⟨⟨11079200530, 52242776064⟩, 15,
    [⟨⟨4611126898, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8197558930, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨51292594, 241864704⟩, true, 12, 12⟩,
     ⟨⟨3074084596, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1024694866, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r37567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11079200530 52242776064 :=
  path (face J) hinv route9r37567 (by decide +kernel)

/-- Row (2,9), `t = 37739 + 177147z`: buyer `11129925394 + 52242776064z`. -/
def route9r37739 : Chain :=
  ⟨⟨11129925394, 52242776064⟩, 15,
    [⟨⟨8235090523, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r37739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11129925394 52242776064 :=
  path (face J) hinv route9r37739 (by decide +kernel)

/-- Row (2,9), `t = 37776 + 177147z`: buyer `11140837138 + 52242776064z`. -/
def route9r37776 : Chain :=
  ⟨⟨11140837138, 52242776064⟩, 15,
    [⟨⟨9902966347, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10879723, 51018336⟩, false, 5, 5⟩,
     ⟨⟨1738792306, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4121581780, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8243164180, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r37776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11140837138 52242776064 :=
  path (face J) hinv route9r37776 (by decide +kernel)

/-- Row (2,9), `t = 37925 + 177147z`: buyer `11184779026 + 52242776064z`. -/
def route9r37925 : Chain :=
  ⟨⟨11184779026, 52242776064⟩, 15,
    [⟨⟨2618475931, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4137838507, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r37925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11184779026 52242776064 :=
  path (face J) hinv route9r37925 (by decide +kernel)

/-- Row (2,9), `t = 38091 + 177147z`: buyer `11233734418 + 52242776064z`. -/
def route9r38091 : Chain :=
  ⟨⟨11233734418, 52242776064⟩, 15,
    [⟨⟨9985541707, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1558481131, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6233924530, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4155949684, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r38091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11233734418 52242776064 :=
  path (face J) hinv route9r38091 (by decide +kernel)

/-- Row (2,9), `t = 38294 + 177147z`: buyer `11293601554 + 52242776064z`. -/
def route9r38294 : Chain :=
  ⟨⟨11293601554, 52242776064⟩, 15,
    [⟨⟨6692504626, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨881317396, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1673126164, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨8356195378, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r38294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11293601554 52242776064 :=
  path (face J) hinv route9r38294 (by decide +kernel)

/-- Row (2,9), `t = 38331 + 177147z`: buyer `11304513298 + 52242776064z`. -/
def route9r38331 : Chain :=
  ⟨⟨11304513298, 52242776064⟩, 15,
    [⟨⟨8364269035, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2512114066, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r38331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11304513298 52242776064 :=
  path (face J) hinv route9r38331 (by decide +kernel)

/-- Row (2,9), `t = 38474 + 177147z`: buyer `11346685714 + 52242776064z`. -/
def route9r38474 : Chain :=
  ⟨⟨11346685714, 52242776064⟩, 15,
    [⟨⟨2241320635, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨315185707, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨196768882, 905969664⟩, true, 25, 25⟩,
     ⟨⟨4197736306, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10625520043, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r38474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11346685714 52242776064 :=
  path (face J) hinv route9r38474 (by decide +kernel)

/-- Row (2,9), `t = 38498 + 177147z`: buyer `11353763602 + 52242776064z`. -/
def route9r38498 : Chain :=
  ⟨⟨11353763602, 52242776064⟩, 15,
    [⟨⟨3987055531, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨443006155, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨747572914, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨1050088699, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r38498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11353763602 52242776064 :=
  path (face J) hinv route9r38498 (by decide +kernel)

/-- Row (2,9), `t = 38659 + 177147z`: buyer `11401244434 + 52242776064z`. -/
def route9r38659 : Chain :=
  ⟨⟨11401244434, 52242776064⟩, 15,
    [⟨⟨1054480114, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6326880715, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨93837403, 429981696⟩, false, 16, 16⟩,
     ⟨⟨8435840914, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r38659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11401244434 52242776064 :=
  path (face J) hinv route9r38659 (by decide +kernel)

/-- Row (2,9), `t = 38831 + 177147z`: buyer `11451969298 + 52242776064z`. -/
def route9r38831 : Chain :=
  ⟨⟨11451969298, 52242776064⟩, 15,
    [⟨⟨8473372507, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r38831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11451969298 52242776064 :=
  path (face J) hinv route9r38831 (by decide +kernel)

/-- Row (2,9), `t = 38871 + 177147z`: buyer `11463765778 + 52242776064z`. -/
def route9r38871 : Chain :=
  ⟨⟨11463765778, 52242776064⟩, 15,
    [⟨⟨8482100788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨596397691, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨849167794, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨2547503506, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r38871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11463765778 52242776064 :=
  path (face J) hinv route9r38871 (by decide +kernel)

/-- Row (2,9), `t = 39083 + 177147z`: buyer `11526287122 + 52242776064z`. -/
def route9r39083 : Chain :=
  ⟨⟨11526287122, 52242776064⟩, 15,
    [⟨⟨4047639922, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2132090155, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨94866571, 429981696⟩, false, 16, 16⟩,
     ⟨⟨2132090164, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r39083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11526287122 52242776064 :=
  path (face J) hinv route9r39083 (by decide +kernel)

/-- Row (2,9), `t = 39414 + 177147z`: buyer `11623902994 + 52242776064z`. -/
def route9r39414 : Chain :=
  ⟨⟨11623902994, 52242776064⟩, 15,
    [⟨⟨10332358219, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨7972498, 35831808⟩, true, 14, 14⟩,
     ⟨⟨8600587156, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r39414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11623902994 52242776064 :=
  path (face J) hinv route9r39414 (by decide +kernel)

/-- Row (2,9), `t = 39650 + 177147z`: buyer `11693502226 + 52242776064z`. -/
def route9r39650 : Chain :=
  ⟨⟨11693502226, 52242776064⟩, 15,
    [⟨⟨8652083995, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r39650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11693502226 52242776064 :=
  path (face J) hinv route9r39650 (by decide +kernel)

/-- Row (2,9), `t = 39659 + 177147z`: buyer `11696156434 + 52242776064z`. -/
def route9r39659 : Chain :=
  ⟨⟨11696156434, 52242776064⟩, 15,
    [⟨⟨8214584491, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2163511963, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r39659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11696156434 52242776064 :=
  path (face J) hinv route9r39659 (by decide +kernel)

/-- Row (2,9), `t = 39699 + 177147z`: buyer `11707952914 + 52242776064z`. -/
def route9r39699 : Chain :=
  ⟨⟨11707952914, 52242776064⟩, 15,
    [⟨⟨9745623154, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1624270546, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨192723508, 859963392⟩, true, 17, 17⟩,
     ⟨⟨67677931, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2601767314, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r39699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11707952914 52242776064 :=
  path (face J) hinv route9r39699 (by decide +kernel)

/-- Row (2,9), `t = 39729 + 177147z`: buyer `11716800274 + 52242776064z`. -/
def route9r39729 : Chain :=
  ⟨⟨11716800274, 52242776064⟩, 15,
    [⟨⟨10414933579, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3250995634, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨541832626, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4334661172, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r39729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11716800274 52242776064 :=
  path (face J) hinv route9r39729 (by decide +kernel)

/-- Row (2,9), `t = 39923 + 177147z`: buyer `11774013202 + 52242776064z`. -/
def route9r39923 : Chain :=
  ⟨⟨11774013202, 52242776064⟩, 15,
    [⟨⟨8711654491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1837614619, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r39923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11774013202 52242776064 :=
  path (face J) hinv route9r39923 (by decide +kernel)

/-- Row (2,9), `t = 40152 + 177147z`: buyer `11841548050 + 52242776064z`. -/
def route9r40152 : Chain :=
  ⟨⟨11841548050, 52242776064⟩, 15,
    [⟨⟨10525820491, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2190405970, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6237523252, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r40152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11841548050 52242776064 :=
  path (face J) hinv route9r40152 (by decide +kernel)

/-- Row (2,9), `t = 40175 + 177147z`: buyer `11848331026 + 52242776064z`. -/
def route9r40175 : Chain :=
  ⟨⟨11848331026, 52242776064⟩, 15,
    [⟨⟨2340411067, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨11570635, 51018336⟩, false, 5, 5⟩,
     ⟨⟨2191660507, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2191660660, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r40175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11848331026 52242776064 :=
  path (face J) hinv route9r40175 (by decide +kernel)

/-- Row (2,9), `t = 40233 + 177147z`: buyer `11865435922 + 52242776064z`. -/
def route9r40233 : Chain :=
  ⟨⟨11865435922, 52242776064⟩, 15,
    [⟨⟨10547054155, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨86807026, 382205952⟩, true, 19, 19⟩,
     ⟨⟨4389649867, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8779298644, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r40233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11865435922 52242776064 :=
  path (face J) hinv route9r40233 (by decide +kernel)

/-- Row (2,9), `t = 40383 + 177147z`: buyer `11909672722 + 52242776064z`. -/
def route9r40383 : Chain :=
  ⟨⟨11909672722, 52242776064⟩, 15,
    [⟨⟨11152725076, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨464696875, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨5576362516, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2203007419, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2646593938, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r40383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11909672722 52242776064 :=
  path (face J) hinv route9r40383 (by decide +kernel)

/-- Row (2,9), `t = 40655 + 177147z`: buyer `11989888786 + 52242776064z`. -/
def route9r40655 : Chain :=
  ⟨⟨11989888786, 52242776064⟩, 15,
    [⟨⟨4435690987, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r40655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11989888786 52242776064 :=
  path (face J) hinv route9r40655 (by decide +kernel)

/-- Row (2,9), `t = 40685 + 177147z`: buyer `11998736146 + 52242776064z`. -/
def route9r40685 : Chain :=
  ⟨⟨11998736146, 52242776064⟩, 15,
    [⟨⟨4213547947, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1109740987, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨790040242, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨11236127860, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3329223067, 14495514624⟩, true, 29, 29⟩], 15⟩

theorem row9r40685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11998736146 52242776064 :=
  path (face J) hinv route9r40685 (by decide +kernel)

/-- Row (2,9), `t = 41696 + 177147z`: buyer `12296892178 + 52242776064z`. -/
def route9r41696 : Chain :=
  ⟨⟨12296892178, 52242776064⟩, 15,
    [⟨⟨7287047218, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9098535403, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r41696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12296892178 52242776064 :=
  path (face J) hinv route9r41696 (by decide +kernel)

/-- Row (2,9), `t = 41747 + 177147z`: buyer `12311932690 + 52242776064z`. -/
def route9r41747 : Chain :=
  ⟨⟨12311932690, 52242776064⟩, 15,
    [⟨⟨3843139483, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4554831979, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r41747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12311932690 52242776064 :=
  path (face J) hinv route9r41747 (by decide +kernel)

/-- Row (2,9), `t = 41813 + 177147z`: buyer `12331396882 + 52242776064z`. -/
def route9r41813 : Chain :=
  ⟨⟨12331396882, 52242776064⟩, 15,
    [⟨⟨9743325931, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2566143451, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7698430450, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨4562032852, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2281016404, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r41813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12331396882 52242776064 :=
  path (face J) hinv route9r41813 (by decide +kernel)

/-- Row (2,9), `t = 41853 + 177147z`: buyer `12343193362 + 52242776064z`. -/
def route9r41853 : Chain :=
  ⟨⟨12343193362, 52242776064⟩, 15,
    [⟨⟨10971727435, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨12053899, 51018336⟩, false, 5, 5⟩,
     ⟨⟨3424797460, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨9132793876, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6501764404, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r41853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12343193362 52242776064 :=
  path (face J) hinv route9r41853 (by decide +kernel)

/-- Row (2,9), `t = 42236 + 177147z`: buyer `12456144658 + 52242776064z`. -/
def route9r42236 : Chain :=
  ⟨⟨12456144658, 52242776064⟩, 15,
    [⟨⟨7381419058, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1845354763, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨324012907, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨9216367156, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r42236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12456144658 52242776064 :=
  path (face J) hinv route9r42236 (by decide +kernel)

/-- Row (2,9), `t = 42291 + 177147z`: buyer `12472364818 + 52242776064z`. -/
def route9r42291 : Chain :=
  ⟨⟨12472364818, 52242776064⟩, 15,
    [⟨⟨9228368539, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2771636626, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r42291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12472364818 52242776064 :=
  path (face J) hinv route9r42291 (by decide +kernel)

/-- Row (2,9), `t = 42515 + 177147z`: buyer `12538425106 + 52242776064z`. -/
def route9r42515 : Chain :=
  ⟨⟨12538425106, 52242776064⟩, 15,
    [⟨⟨9277246891, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r42515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12538425106 52242776064 :=
  path (face J) hinv route9r42515 (by decide +kernel)

/-- Row (2,9), `t = 42715 + 177147z`: buyer `12597407506 + 52242776064z`. -/
def route9r42715 : Chain :=
  ⟨⟨12597407506, 52242776064⟩, 15,
    [⟨⟨3495333106, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5898374578, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2330222068, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10485999316, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r42715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12597407506 52242776064 :=
  path (face J) hinv route9r42715 (by decide +kernel)

/-- Row (2,9), `t = 42866 + 177147z`: buyer `12641939218 + 52242776064z`. -/
def route9r42866 : Chain :=
  ⟨⟨12641939218, 52242776064⟩, 15,
    [⟨⟨9988692715, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨11838450610, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7015378132, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4676918770, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1169229691, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r42866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12641939218 52242776064 :=
  path (face J) hinv route9r42866 (by decide +kernel)

/-- Row (2,9), `t = 42966 + 177147z`: buyer `12671430418 + 52242776064z`. -/
def route9r42966 : Chain :=
  ⟨⟨12671430418, 52242776064⟩, 15,
    [⟨⟨9375658228, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4687829236, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6674663188, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4687828939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2815873426, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r42966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12671430418 52242776064 :=
  path (face J) hinv route9r42966 (by decide +kernel)

/-- Row (2,9), `t = 43334 + 177147z`: buyer `12779958034 + 52242776064z`. -/
def route9r43334 : Chain :=
  ⟨⟨12779958034, 52242776064⟩, 15,
    [⟨⟨2524436155, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9455958379, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r43334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12779958034 52242776064 :=
  path (face J) hinv route9r43334 (by decide +kernel)

/-- Row (2,9), `t = 43451 + 177147z`: buyer `12814462738 + 52242776064z`. -/
def route9r43451 : Chain :=
  ⟨⟨12814462738, 52242776064⟩, 15,
    [⟨⟨7593755698, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9481488139, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1777779028, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2370372148, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r43451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12814462738 52242776064 :=
  path (face J) hinv route9r43451 (by decide +kernel)

/-- Row (2,9), `t = 43785 + 177147z`: buyer `12912963346 + 52242776064z`. -/
def route9r43785 : Chain :=
  ⟨⟨12912963346, 52242776064⟩, 15,
    [⟨⟨9554369716, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4030749748, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2869547410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r43785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12912963346 52242776064 :=
  path (face J) hinv route9r43785 (by decide +kernel)

/-- Row (2,9), `t = 43839 + 177147z`: buyer `12928888594 + 52242776064z`. -/
def route9r43839 : Chain :=
  ⟨⟨12928888594, 52242776064⟩, 15,
    [⟨⟨4783076443, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2873086354, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r43839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12928888594 52242776064 :=
  path (face J) hinv route9r43839 (by decide +kernel)

/-- Row (2,9), `t = 43966 + 177147z`: buyer `12966342418 + 52242776064z`. -/
def route9r43966 : Chain :=
  ⟨⟨12966342418, 52242776064⟩, 15,
    [⟨⟨9593865172, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4796932564, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10793098315, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r43966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12966342418 52242776064 :=
  path (face J) hinv route9r43966 (by decide +kernel)

/-- Row (2,9), `t = 44156 + 177147z`: buyer `13022375698 + 52242776064z`. -/
def route9r44156 : Chain :=
  ⟨⟨13022375698, 52242776064⟩, 15,
    [⟨⟨9635324491, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4817662219, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨321540139, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨6097353778, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r44156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13022375698 52242776064 :=
  path (face J) hinv route9r44156 (by decide +kernel)

/-- Row (2,9), `t = 44346 + 177147z`: buyer `13078408978 + 52242776064z`. -/
def route9r44346 : Chain :=
  ⟨⟨13078408978, 52242776064⟩, 15,
    [⟨⟨11625252427, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2419195915, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12247179508, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r44346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13078408978 52242776064 :=
  path (face J) hinv route9r44346 (by decide +kernel)

/-- Row (2,9), `t = 44424 + 177147z`: buyer `13101412114 + 52242776064z`. -/
def route9r44424 : Chain :=
  ⟨⟨13101412114, 52242776064⟩, 15,
    [⟨⟨5452764724, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨255598354, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨4846902004, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3684772180, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨2911424914, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r44424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13101412114 52242776064 :=
  path (face J) hinv route9r44424 (by decide +kernel)

/-- Row (2,9), `t = 44512 + 177147z`: buyer `13127364370 + 52242776064z`. -/
def route9r44512 : Chain :=
  ⟨⟨13127364370, 52242776064⟩, 15,
    [⟨⟨9713006164, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4856503060, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨768313963, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨10927131931, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r44512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13127364370 52242776064 :=
  path (face J) hinv route9r44512 (by decide +kernel)

/-- Row (2,9), `t = 44883 + 177147z`: buyer `13236776722 + 52242776064z`. -/
def route9r44883 : Chain :=
  ⟨⟨13236776722, 52242776064⟩, 15,
    [⟨⟨9793960939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2941505938, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r44883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13236776722 52242776064 :=
  path (face J) hinv route9r44883 (by decide +kernel)

/-- Row (2,9), `t = 44972 + 177147z`: buyer `13263023890 + 52242776064z`. -/
def route9r44972 : Chain :=
  ⟨⟨13263023890, 52242776064⟩, 15,
    [⟨⟨9813381355, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r44972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13263023890 52242776064 :=
  path (face J) hinv route9r44972 (by decide +kernel)

/-- Row (2,9), `t = 45066 + 177147z`: buyer `13290745618 + 52242776064z`. -/
def route9r45066 : Chain :=
  ⟨⟨13290745618, 52242776064⟩, 15,
    [⟨⟨11813996107, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4916946187, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨691445611, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨153654580, 603979776⟩, true, 26, 26⟩,
     ⟨⟨11063129428, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨2458473202, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r45066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13290745618 52242776064 :=
  path (face J) hinv route9r45066 (by decide +kernel)

/-- Row (2,9), `t = 45189 + 177147z`: buyer `13327019794 + 52242776064z`. -/
def route9r45189 : Chain :=
  ⟨⟨13327019794, 52242776064⟩, 15,
    [⟨⟨4930366132, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1386665515, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨173333170, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2961559954, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r45189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13327019794 52242776064 :=
  path (face J) hinv route9r45189 (by decide +kernel)

/-- Row (2,9), `t = 45208 + 177147z`: buyer `13332623122 + 52242776064z`. -/
def route9r45208 : Chain :=
  ⟨⟨13332623122, 52242776064⟩, 15,
    [⟨⟨4681963675, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨616554802, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5548993300, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨130054546, 509607936⟩, false, 21, 21⟩,
     ⟨⟨9864878194, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r45208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13332623122 52242776064 :=
  path (face J) hinv route9r45208 (by decide +kernel)

/-- Row (2,9), `t = 45278 + 177147z`: buyer `13353266962 + 52242776064z`. -/
def route9r45278 : Chain :=
  ⟨⟨13353266962, 52242776064⟩, 15,
    [⟨⟨2637682363, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3126141874, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4940076340, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r45278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13353266962 52242776064 :=
  path (face J) hinv route9r45278 (by decide +kernel)

/-- Row (2,9), `t = 45702 + 177147z`: buyer `13478309650 + 52242776064z`. -/
def route9r45702 : Chain :=
  ⟨⟨13478309650, 52242776064⟩, 15,
    [⟨⟨9972672427, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6310831771, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2995179922, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r45702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13478309650 52242776064 :=
  path (face J) hinv route9r45702 (by decide +kernel)

/-- Row (2,9), `t = 45768 + 177147z`: buyer `13497773842 + 52242776064z`. -/
def route9r45768 : Chain :=
  ⟨⟨13497773842, 52242776064⟩, 15,
    [⟨⟨11998021195, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨592494868, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4993537042, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r45768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13497773842 52242776064 :=
  path (face J) hinv route9r45768 (by decide +kernel)

/-- Row (2,9), `t = 45984 + 177147z`: buyer `13561474834 + 52242776064z`. -/
def route9r45984 : Chain :=
  ⟨⟨13561474834, 52242776064⟩, 15,
    [⟨⟨12054644299, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5644241227, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2508551668, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5017103380, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7143492916, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r45984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13561474834 52242776064 :=
  path (face J) hinv route9r45984 (by decide +kernel)

/-- Row (2,9), `t = 46053 + 177147z`: buyer `13581823762 + 52242776064z`. -/
def route9r46053 : Chain :=
  ⟨⟨13581823762, 52242776064⟩, 15,
    [⟨⟨11305420948, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1256157883, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3018183058, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r46053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13581823762 52242776064 :=
  path (face J) hinv route9r46053 (by decide +kernel)

/-- Row (2,9), `t = 46058 + 177147z`: buyer `13583298322 + 52242776064z`. -/
def route9r46058 : Chain :=
  ⟨⟨13583298322, 52242776064⟩, 15,
    [⟨⟨10050354100, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5653324180, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r46058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13583298322 52242776064 :=
  path (face J) hinv route9r46058 (by decide +kernel)

/-- Row (2,9), `t = 46064 + 177147z`: buyer `13585067794 + 52242776064z`. -/
def route9r46064 : Chain :=
  ⟨⟨13585067794, 52242776064⟩, 15,
    [⟨⟨10051663339, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r46064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13585067794 52242776064 :=
  path (face J) hinv route9r46064 (by decide +kernel)

/-- Row (2,9), `t = 46328 + 177147z`: buyer `13662924562 + 52242776064z`. -/
def route9r46328 : Chain :=
  ⟨⟨13662924562, 52242776064⟩, 15,
    [⟨⟨12794544811, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨177702004, 679477248⟩, true, 23, 23⟩,
     ⟨⟨14056507, 53747712⟩, false, 13, 13⟩,
     ⟨⟨10109269972, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11372928715, 43486543872⟩, true, 29, 29⟩], 15⟩

theorem row9r46328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13662924562 52242776064 :=
  path (face J) hinv route9r46328 (by decide +kernel)

/-- Row (2,9), `t = 46383 + 177147z`: buyer `13679144722 + 52242776064z`. -/
def route9r46383 : Chain :=
  ⟨⟨13679144722, 52242776064⟩, 15,
    [⟨⟨3202433515, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10121271355, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r46383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13679144722 52242776064 :=
  path (face J) hinv route9r46383 (by decide +kernel)

/-- Row (2,9), `t = 46470 + 177147z`: buyer `13704802066 + 52242776064z`. -/
def route9r46470 : Chain :=
  ⟨⟨13704802066, 52242776064⟩, 15,
    [⟨⟨12182046283, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5070127636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2138960116, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9625320523, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7218990388, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r46470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13704802066 52242776064 :=
  path (face J) hinv route9r46470 (by decide +kernel)

/-- Row (2,9), `t = 46727 + 177147z`: buyer `13780594450 + 52242776064z`. -/
def route9r46727 : Chain :=
  ⟨⟨13780594450, 52242776064⟩, 15,
    [⟨⟨11470876363, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨238976587, 905969664⟩, true, 25, 25⟩,
     ⟨⟨10196334514, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4083139090, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨7258913947, 27518828544⟩, true, 22, 22⟩], 15⟩

theorem row9r46727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13780594450 52242776064 :=
  path (face J) hinv route9r46727 (by decide +kernel)

/-- Row (2,9), `t = 46827 + 177147z`: buyer `13810085650 + 52242776064z`. -/
def route9r46827 : Chain :=
  ⟨⟨13810085650, 52242776064⟩, 15,
    [⟨⟨5109077620, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10218155275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7663616434, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1616544091, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3068907922, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r46827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13810085650 52242776064 :=
  path (face J) hinv route9r46827 (by decide +kernel)

/-- Row (2,9), `t = 46837 + 177147z`: buyer `13813034770 + 52242776064z`. -/
def route9r46837 : Chain :=
  ⟨⟨13813034770, 52242776064⟩, 15,
    [⟨⟨6467557204, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨202111156, 764411904⟩, false, 20, 20⟩,
     ⟨⟨10220337307, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r46837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13813034770 52242776064 :=
  path (face J) hinv route9r46837 (by decide +kernel)

/-- Row (2,9), `t = 47239 + 177147z`: buyer `13931589394 + 52242776064z`. -/
def route9r47239 : Chain :=
  ⟨⟨13931589394, 52242776064⟩, 15,
    [⟨⟨9784600507, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1932760594, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨10308056500, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r47239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13931589394 52242776064 :=
  path (face J) hinv route9r47239 (by decide +kernel)

/-- Row (2,9), `t = 47331 + 177147z`: buyer `13958721298 + 52242776064z`. -/
def route9r47331 : Chain :=
  ⟨⟨13958721298, 52242776064⟩, 15,
    [⟨⟨10328131540, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1936524619, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3101938066, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r47331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13958721298 52242776064 :=
  path (face J) hinv route9r47331 (by decide +kernel)

/-- Row (2,9), `t = 47575 + 177147z`: buyer `14030679826 + 52242776064z`. -/
def route9r47575 : Chain :=
  ⟨⟨14030679826, 52242776064⟩, 15,
    [⟨⟨7390646164, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5190687028, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨973253899, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2595343474, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11679045787, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r47575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14030679826 52242776064 :=
  path (face J) hinv route9r47575 (by decide +kernel)

/-- Row (2,9), `t = 47646 + 177147z`: buyer `14051618578 + 52242776064z`. -/
def route9r47646 : Chain :=
  ⟨⟨14051618578, 52242776064⟩, 15,
    [⟨⟨5198433364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5848237396, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1949412475, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3122581906, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r47646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14051618578 52242776064 :=
  path (face J) hinv route9r47646 (by decide +kernel)

/-- Row (2,9), `t = 47941 + 177147z`: buyer `14138617618 + 52242776064z`. -/
def route9r47941 : Chain :=
  ⟨⟨14138617618, 52242776064⟩, 15,
    [⟨⟨10461237778, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨43637707, 161243136⟩, false, 13, 13⟩,
     ⟨⟨13240004059, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r47941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14138617618 52242776064 :=
  path (face J) hinv route9r47941 (by decide +kernel)

/-- Row (2,9), `t = 48150 + 177147z`: buyer `14200254226 + 52242776064z`. -/
def route9r48150 : Chain :=
  ⟨⟨14200254226, 52242776064⟩, 15,
    [⟨⟨10506843028, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨985016539, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨5253421195, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3155612050, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r48150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14200254226 52242776064 :=
  path (face J) hinv route9r48150 (by decide +kernel)

/-- Row (2,9), `t = 48465 + 177147z`: buyer `14293151506 + 52242776064z`. -/
def route9r48465 : Chain :=
  ⟨⟨14293151506, 52242776064⟩, 15,
    [⟨⟨5287789108, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3965841748, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨5948762644, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3176255890, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r48465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14293151506 52242776064 :=
  path (face J) hinv route9r48465 (by decide +kernel)

/-- Row (2,9), `t = 48554 + 177147z`: buyer `14319398674 + 52242776064z`. -/
def route9r48554 : Chain :=
  ⟨⟨14319398674, 52242776064⟩, 15,
    [⟨⟨8485569586, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6704647444, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨209520244, 764411904⟩, false, 20, 20⟩,
     ⟨⟨5297499316, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r48554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14319398674 52242776064 :=
  path (face J) hinv route9r48554 (by decide +kernel)

/-- Row (2,9), `t = 48860 + 177147z`: buyer `14409641746 + 52242776064z`. -/
def route9r48860 : Chain :=
  ⟨⟨14409641746, 52242776064⟩, 15,
    [⟨⟨11385395947, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨4269523474, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3373450642, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1897565995, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨5330884978, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r48860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14409641746 52242776064 :=
  path (face J) hinv route9r48860 (by decide +kernel)

/-- Row (2,9), `t = 48969 + 177147z`: buyer `14441787154 + 52242776064z`. -/
def route9r48969 : Chain :=
  ⟨⟨14441787154, 52242776064⟩, 15,
    [⟨⟨10685554516, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5342777362, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6761952658, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨125221339, 452984832⟩, false, 24, 24⟩,
     ⟨⟨3209286034, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r48969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14441787154 52242776064 :=
  path (face J) hinv route9r48969 (by decide +kernel)

/-- Row (2,9), `t = 49026 + 177147z`: buyer `14458597138 + 52242776064z`. -/
def route9r49026 : Chain :=
  ⟨⟨14458597138, 52242776064⟩, 15,
    [⟨⟨12852086347, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2674497970, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨564151924, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨5348996155, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r49026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14458597138 52242776064 :=
  path (face J) hinv route9r49026 (by decide +kernel)

/-- Row (2,9), `t = 49143 + 177147z`: buyer `14493101842 + 52242776064z`. -/
def route9r49143 : Chain :=
  ⟨⟨14493101842, 52242776064⟩, 15,
    [⟨⟨12882757195, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨29821195, 107495424⟩, true, 14, 14⟩,
     ⟨⟨188499403, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2680880626, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7634226484, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r49143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14493101842 52242776064 :=
  path (face J) hinv route9r49143 (by decide +kernel)

/-- Row (2,9), `t = 49521 + 177147z`: buyer `14604578578 + 52242776064z`. -/
def route9r49521 : Chain :=
  ⟨⟨14604578578, 52242776064⟩, 15,
    [⟨⟨12981847627, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨854771860, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨10806004747, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r49521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14604578578 52242776064 :=
  path (face J) hinv route9r49521 (by decide +kernel)

/-- Row (2,9), `t = 49629 + 177147z`: buyer `14636429074 + 52242776064z`. -/
def route9r49629 : Chain :=
  ⟨⟨14636429074, 52242776064⟩, 15,
    [⟨⟨13010159179, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2707392628, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨107079499, 382205952⟩, false, 19, 19⟩,
     ⟨⟨7709723956, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r49629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14636429074 52242776064 :=
  path (face J) hinv route9r49629 (by decide +kernel)

/-- Row (2,9), `t = 49880 + 177147z`: buyer `14710451986 + 52242776064z`. -/
def route9r49880 : Chain :=
  ⟨⟨14710451986, 52242776064⟩, 15,
    [⟨⟨10884341044, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2721085138, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5165810299, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r49880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14710451986 52242776064 :=
  path (face J) hinv route9r49880 (by decide +kernel)

/-- Row (2,9), `t = 50024 + 177147z`: buyer `14752919314 + 52242776064z`. -/
def route9r50024 : Chain :=
  ⟨⟨14752919314, 52242776064⟩, 15,
    [⟨⟨10915762843, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨431726923, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨5180723380, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r50024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14752919314 52242776064 :=
  path (face J) hinv route9r50024 (by decide +kernel)

/-- Row (2,9), `t = 50193 + 177147z`: buyer `14802759442 + 52242776064z`. -/
def route9r50193 : Chain :=
  ⟨⟨14802759442, 52242776064⟩, 15,
    [⟨⟨12321719794, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2738159947, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨684539668, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1369079947, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3289502098, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r50193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14802759442 52242776064 :=
  path (face J) hinv route9r50193 (by decide +kernel)

/-- Row (2,9), `t = 50436 + 177147z`: buyer `14874423058 + 52242776064z`. -/
def route9r50436 : Chain :=
  ⟨⟨14874423058, 52242776064⟩, 15,
    [⟨⟨13929043636, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2751416020, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨145094203, 509607936⟩, false, 21, 21⟩,
     ⟨⟨3305427346, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r50436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14874423058 52242776064 :=
  path (face J) hinv route9r50436 (by decide +kernel)

/-- Row (2,9), `t = 50450 + 177147z`: buyer `14878551826 + 52242776064z`. -/
def route9r50450 : Chain :=
  ⟨⟨14878551826, 52242776064⟩, 15,
    [⟨⟨7837261867, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5504359060, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨258016690, 905969664⟩, true, 25, 25⟩,
     ⟨⟨258016852, 905969664⟩, false, 25, 25⟩,
     ⟨⟨6192404434, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r50450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14878551826 52242776064 :=
  path (face J) hinv route9r50450 (by decide +kernel)

/-- Row (2,9), `t = 50601 + 177147z`: buyer `14923083538 + 52242776064z`. -/
def route9r50601 : Chain :=
  ⟨⟨14923083538, 52242776064⟩, 15,
    [⟨⟨13264963147, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2070312715, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨11041668235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7860718900, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r50601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14923083538 52242776064 :=
  path (face J) hinv route9r50601 (by decide +kernel)

/-- Row (2,9), `t = 50702 + 177147z`: buyer `14952869650 + 52242776064z`. -/
def route9r50702 : Chain :=
  ⟨⟨14952869650, 52242776064⟩, 15,
    [⟨⟨14002504363, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨164091835, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1382963284, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11063707147, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r50702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14952869650 52242776064 :=
  path (face J) hinv route9r50702 (by decide +kernel)

/-- Row (2,9), `t = 50760 + 177147z`: buyer `14969974546 + 52242776064z`. -/
def route9r50760 : Chain :=
  ⟨⟨14969974546, 52242776064⟩, 15,
    [⟨⟨11076363154, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2076818068, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨292052539, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨3326661010, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r50760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14969974546 52242776064 :=
  path (face J) hinv route9r50760 (by decide +kernel)

/-- Row (2,9), `t = 50956 + 177147z`: buyer `15027777298 + 52242776064z`. -/
def route9r50956 : Chain :=
  ⟨⟨15027777298, 52242776064⟩, 15,
    [⟨⟨10554488308, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨11119131739, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨694945684, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3957933115, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r50956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15027777298 52242776064 :=
  path (face J) hinv route9r50956 (by decide +kernel)

/-- Row (2,9), `t = 51011 + 177147z`: buyer `15043997458 + 52242776064z`. -/
def route9r51011 : Chain :=
  ⟨⟨15043997458, 52242776064⟩, 15,
    [⟨⟨8914961458, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨86961970, 301989888⟩, true, 25, 25⟩,
     ⟨⟨5565566548, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r51011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15043997458 52242776064 :=
  path (face J) hinv route9r51011 (by decide +kernel)

/-- Row (2,9), `t = 51297 + 177147z`: buyer `15128342290 + 52242776064z`. -/
def route9r51297 : Chain :=
  ⟨⟨15128342290, 52242776064⟩, 15,
    [⟨⟨11193540283, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7083412210, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r51297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15128342290 52242776064 :=
  path (face J) hinv route9r51297 (by decide +kernel)

/-- Row (2,9), `t = 51602 + 177147z`: buyer `15218290450 + 52242776064z`. -/
def route9r51602 : Chain :=
  ⟨⟨15218290450, 52242776064⟩, 15,
    [⟨⟨1407511675, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2815023250, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨351877906, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨12667605076, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r51602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15218290450 52242776064 :=
  path (face J) hinv route9r51602 (by decide +kernel)

/-- Row (2,9), `t = 51774 + 177147z`: buyer `15269015314 + 52242776064z`. -/
def route9r51774 : Chain :=
  ⟨⟨15269015314, 52242776064⟩, 15,
    [⟨⟨5648812498, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1412203051, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14911147, 51018336⟩, true, 5, 5⟩,
     ⟨⟨6354914059, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5361958738, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r51774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15269015314 52242776064 :=
  path (face J) hinv route9r51774 (by decide +kernel)

/-- Row (2,9), `t = 51978 + 177147z`: buyer `15329177362 + 52242776064z`. -/
def route9r51978 : Chain :=
  ⟨⟨15329177362, 52242776064⟩, 15,
    [⟨⟨13625935435, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨14969899, 51018336⟩, false, 5, 5⟩,
     ⟨⟨224295220, 764411904⟩, true, 20, 20⟩,
     ⟨⟨11342139211, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r51978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15329177362 52242776064 :=
  path (face J) hinv route9r51978 (by decide +kernel)

/-- Row (2,9), `t = 52024 + 177147z`: buyer `15342743314 + 52242776064z`. -/
def route9r52024 : Chain :=
  ⟨⟨15342743314, 52242776064⟩, 15,
    [⟨⟨11352176731, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r52024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15342743314 52242776064 :=
  path (face J) hinv route9r52024 (by decide +kernel)

/-- Row (2,9), `t = 52047 + 177147z`: buyer `15349526290 + 52242776064z`. -/
def route9r52047 : Chain :=
  ⟨⟨15349526290, 52242776064⟩, 15,
    [⟨⟨5678597746, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1419649435, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3411005842, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r52047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15349526290 52242776064 :=
  path (face J) hinv route9r52047 (by decide +kernel)

/-- Row (2,9), `t = 52478 + 177147z`: buyer `15476633362 + 52242776064z`. -/
def route9r52478 : Chain :=
  ⟨⟨15476633362, 52242776064⟩, 15,
    [⟨⟨11451242683, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r52478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15476633362 52242776064 :=
  path (face J) hinv route9r52478 (by decide +kernel)

/-- Row (2,9), `t = 52481 + 177147z`: buyer `15477518098 + 52242776064z`. -/
def route9r52481 : Chain :=
  ⟨⟨15477518098, 52242776064⟩, 15,
    [⟨⟨11451897307, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12883384468, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r52481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15477518098 52242776064 :=
  path (face J) hinv route9r52481 (by decide +kernel)

/-- Row (2,9), `t = 52623 + 177147z`: buyer `15519395602 + 52242776064z`. -/
def route9r52623 : Chain :=
  ⟨⟨15519395602, 52242776064⟩, 15,
    [⟨⟨14533023412, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4306081042, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨13795018516, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2870720443, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3448754578, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r52623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15519395602 52242776064 :=
  path (face J) hinv route9r52623 (by decide +kernel)

/-- Row (2,9), `t = 52922 + 177147z`: buyer `15607574290 + 52242776064z`. -/
def route9r52922 : Chain :=
  ⟨⟨15607574290, 52242776064⟩, 15,
    [⟨⟨10961698267, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4871865556, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨152245810, 509607936⟩, true, 21, 21⟩,
     ⟨⟨5774063284, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r52922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15607574290 52242776064 :=
  path (face J) hinv route9r52922 (by decide +kernel)

/-- Row (2,9), `t = 52934 + 177147z`: buyer `15611113234 + 52242776064z`. -/
def route9r52934 : Chain :=
  ⟨⟨15611113234, 52242776064⟩, 15,
    [⟨⟨5482091890, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12994588180, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1370522971, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨5775372523, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r52934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15611113234 52242776064 :=
  path (face J) hinv route9r52934 (by decide +kernel)

/-- Row (2,9), `t = 52955 + 177147z`: buyer `15617306386 + 52242776064z`. -/
def route9r52955 : Chain :=
  ⟨⟨15617306386, 52242776064⟩, 15,
    [⟨⟨2056600018, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨5777663698, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r52955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15617306386 52242776064 :=
  path (face J) hinv route9r52955 (by decide +kernel)

/-- Row (2,9), `t = 53031 + 177147z`: buyer `15639719698 + 52242776064z`. -/
def route9r53031 : Chain :=
  ⟨⟨15639719698, 52242776064⟩, 15,
    [⟨⟨13901973067, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4339466452, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2892977812, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4881900052, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨8238206260, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r53031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15639719698 52242776064 :=
  path (face J) hinv route9r53031 (by decide +kernel)

/-- Row (2,9), `t = 53271 + 177147z`: buyer `15710498578 + 52242776064z`. -/
def route9r53271 : Chain :=
  ⟨⟨15710498578, 52242776064⟩, 15,
    [⟨⟨13077315892, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨544888171, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1453035124, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5812140340, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3491221906, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r53271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15710498578 52242776064 :=
  path (face J) hinv route9r53271 (by decide +kernel)

/-- Row (2,9), `t = 53760 + 177147z`: buyer `15854710546 + 52242776064z`. -/
def route9r53760 : Chain :=
  ⟨⟨15854710546, 52242776064⟩, 15,
    [⟨⟨14093076043, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨733186450, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6598678699, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5865492043, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8351452468, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r53760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15854710546 52242776064 :=
  path (face J) hinv route9r53760 (by decide +kernel)

/-- Row (2,9), `t = 53797 + 177147z`: buyer `15865622290 + 52242776064z`. -/
def route9r53797 : Chain :=
  ⟨⟨15865622290, 52242776064⟩, 15,
    [⟨⟨8357200219, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨11739057643, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r53797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15865622290 52242776064 :=
  path (face J) hinv route9r53797 (by decide +kernel)

/-- Row (2,9), `t = 53910 + 177147z`: buyer `15898947346 + 52242776064z`. -/
def route9r53910 : Chain :=
  ⟨⟨15898947346, 52242776064⟩, 15,
    [⟨⟨13234179412, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5881866004, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨551423764, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨11763714187, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3533099410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r53910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15898947346 52242776064 :=
  path (face J) hinv route9r53910 (by decide +kernel)

/-- Row (2,9), `t = 54116 + 177147z`: buyer `15959699218 + 52242776064z`. -/
def route9r54116 : Chain :=
  ⟨⟨15959699218, 52242776064⟩, 15,
    [⟨⟨9457599538, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11531899, 37748736⟩, true, 22, 22⟩,
     ⟨⟨2952166420, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11808665659, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r54116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15959699218 52242776064 :=
  path (face J) hinv route9r54116 (by decide +kernel)

/-- Row (2,9), `t = 54504 + 177147z`: buyer `16074125074 + 52242776064z`. -/
def route9r54504 : Chain :=
  ⟨⟨16074125074, 52242776064⟩, 15,
    [⟨⟨5946664978, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨446503474, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨6350271634, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3572027794, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r54504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16074125074 52242776064 :=
  path (face J) hinv route9r54504 (by decide +kernel)

/-- Row (2,9), `t = 54601 + 177147z`: buyer `16102731538 + 52242776064z`. -/
def route9r54601 : Chain :=
  ⟨⟨16102731538, 52242776064⟩, 15,
    [⟨⟨11309463028, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨11914496011, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨88355179, 286654464⟩, false, 17, 17⟩,
     ⟨⟨4241048635, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r54601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16102731538 52242776064 :=
  path (face J) hinv route9r54601 (by decide +kernel)

/-- Row (2,9), `t = 55394 + 177147z`: buyer `16336596754 + 52242776064z`. -/
def route9r55394 : Chain :=
  ⟨⟨16336596754, 52242776064⟩, 15,
    [⟨⟨6043767067, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r55394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16336596754 52242776064 :=
  path (face J) hinv route9r55394 (by decide +kernel)

/-- Row (2,9), `t = 55440 + 177147z`: buyer `16350162706 + 52242776064z`. -/
def route9r55440 : Chain :=
  ⟨⟨16350162706, 52242776064⟩, 15,
    [⟨⟨3024392914, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9073178740, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3633369490, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r55440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16350162706 52242776064 :=
  path (face J) hinv route9r55440 (by decide +kernel)

/-- Row (2,9), `t = 55685 + 177147z`: buyer `16422416146 + 52242776064z`. -/
def route9r55685 : Chain :=
  ⟨⟨16422416146, 52242776064⟩, 15,
    [⟨⟨6487868107, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨5766993874, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6075516178, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r55685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16422416146 52242776064 :=
  path (face J) hinv route9r55685 (by decide +kernel)

/-- Row (2,9), `t = 55704 + 177147z`: buyer `16428019474 + 52242776064z`. -/
def route9r55704 : Chain :=
  ⟨⟨16428019474, 52242776064⟩, 15,
    [⟨⟨14602683979, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3038794363, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨13354075, 42467328⟩, false, 19, 19⟩,
     ⟨⟨3418643890, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8653442356, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r55704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16428019474 52242776064 :=
  path (face J) hinv route9r55704 (by decide +kernel)

/-- Row (2,9), `t = 55854 + 177147z`: buyer `16472256274 + 52242776064z`. -/
def route9r55854 : Chain :=
  ⟨⟨16472256274, 52242776064⟩, 15,
    [⟨⟨6093954667, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨642721780, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨4570466059, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨60255163, 191102976⟩, false, 18, 18⟩,
     ⟨⟨3660501394, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r55854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16472256274 52242776064 :=
  path (face J) hinv route9r55854 (by decide +kernel)

/-- Row (2,9), `t = 55981 + 177147z`: buyer `16509710098 + 52242776064z`. -/
def route9r55981 : Chain :=
  ⟨⟨16509710098, 52242776064⟩, 15,
    [⟨⟨12215621611, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r55981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16509710098 52242776064 :=
  path (face J) hinv route9r55981 (by decide +kernel)

/-- Row (2,9), `t = 55994 + 177147z`: buyer `16513543954 + 52242776064z`. -/
def route9r55994 : Chain :=
  ⟨⟨16513543954, 52242776064⟩, 15,
    [⟨⟨5798994859, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨152903179, 483729408⟩, false, 13, 13⟩,
     ⟨⟨143185051, 452984832⟩, true, 24, 24⟩,
     ⟨⟨6109229170, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9163843723, 28991029248⟩, true, 30, 30⟩], 15⟩

theorem row9r55994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16513543954 52242776064 :=
  path (face J) hinv route9r55994 (by decide +kernel)

/-- Row (2,9), `t = 56039 + 177147z`: buyer `16526814994 + 52242776064z`. -/
def route9r56039 : Chain :=
  ⟨⟨16526814994, 52242776064⟩, 15,
    [⟨⟨8705482795, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4585604050, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨193673611, 612220032⟩, true, 7, 7⟩,
     ⟨⟨3057069394, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3057069403, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r56039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16526814994 52242776064 :=
  path (face J) hinv route9r56039 (by decide +kernel)

/-- Row (2,9), `t = 56124 + 177147z`: buyer `16551882514 + 52242776064z`. -/
def route9r56124 : Chain :=
  ⟨⟨16551882514, 52242776064⟩, 15,
    [⟨⟨6123412603, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨459774514, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨6539015314, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3678196114, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r56124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16551882514 52242776064 :=
  path (face J) hinv route9r56124 (by decide +kernel)

/-- Row (2,9), `t = 56213 + 177147z`: buyer `16578129682 + 52242776064z`. -/
def route9r56213 : Chain :=
  ⟨⟨16578129682, 52242776064⟩, 15,
    [⟨⟨3274692283, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6133122811, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r56213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16578129682 52242776064 :=
  path (face J) hinv route9r56213 (by decide +kernel)

/-- Row (2,9), `t = 56300 + 177147z`: buyer `16603787026 + 52242776064z`. -/
def route9r56300 : Chain :=
  ⟨⟨16603787026, 52242776064⟩, 15,
    [⟨⟨2915342578, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨12285229627, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r56300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16603787026 52242776064 :=
  path (face J) hinv route9r56300 (by decide +kernel)

/-- Row (2,9), `t = 56665 + 177147z`: buyer `16711429906 + 52242776064z`. -/
def route9r56665 : Chain :=
  ⟨⟨16711429906, 52242776064⟩, 15,
    [⟨⟨12364875163, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6182436628, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4636828180, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨13204092763, 41278242816⟩, true, 21, 21⟩], 15⟩

theorem row9r56665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16711429906 52242776064 :=
  path (face J) hinv route9r56665 (by decide +kernel)

/-- Row (2,9), `t = 56900 + 177147z`: buyer `16780734226 + 52242776064z`. -/
def route9r56900 : Chain :=
  ⟨⟨16780734226, 52242776064⟩, 15,
    [⟨⟨6629425867, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2328028660, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨776009611, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3104038450, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5238064882, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r56900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16780734226 52242776064 :=
  path (face J) hinv route9r56900 (by decide +kernel)

/-- Row (2,9), `t = 57254 + 177147z`: buyer `16885133074 + 52242776064z`. -/
def route9r57254 : Chain :=
  ⟨⟨16885133074, 52242776064⟩, 15,
    [⟨⟨7905979090, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨123530923, 382205952⟩, true, 19, 19⟩,
     ⟨⟨12493399051, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r57254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16885133074 52242776064 :=
  path (face J) hinv route9r57254 (by decide +kernel)

/-- Row (2,9), `t = 57527 + 177147z`: buyer `16965644050 + 52242776064z`. -/
def route9r57527 : Chain :=
  ⟨⟨16965644050, 52242776064⟩, 15,
    [⟨⟨13404953323, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3530522683, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨52363099, 161243136⟩, true, 13, 13⟩,
     ⟨⟨12552969547, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r57527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16965644050 52242776064 :=
  path (face J) hinv route9r57527 (by decide +kernel)

/-- Row (2,9), `t = 57736 + 177147z`: buyer `17027280658 + 52242776064z`. -/
def route9r57736 : Chain :=
  ⟨⟨17027280658, 52242776064⟩, 15,
    [⟨⟨14173396651, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4788922708, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨10630047538, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3149643700, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r57736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17027280658 52242776064 :=
  path (face J) hinv route9r57736 (by decide +kernel)

/-- Row (2,9), `t = 57762 + 177147z`: buyer `17034948370 + 52242776064z`. -/
def route9r57762 : Chain :=
  ⟨⟨17034948370, 52242776064⟩, 15,
    [⟨⟨6302124091, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1994031451, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3785544082, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r57762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17034948370 52242776064 :=
  path (face J) hinv route9r57762 (by decide +kernel)

/-- Row (2,9), `t = 57869 + 177147z`: buyer `17066503954 + 52242776064z`. -/
def route9r57869 : Chain :=
  ⟨⟨17066503954, 52242776064⟩, 15,
    [⟨⟨10113483826, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1578449467, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2528370964, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨6313798162, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r57869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17066503954 52242776064 :=
  path (face J) hinv route9r57869 (by decide +kernel)

/-- Row (2,9), `t = 58165 + 177147z`: buyer `17153797906 + 52242776064z`. -/
def route9r58165 : Chain :=
  ⟨⟨17153797906, 52242776064⟩, 15,
    [⟨⟨12692185579, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r58165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17153797906 52242776064 :=
  path (face J) hinv route9r58165 (by decide +kernel)

/-- Row (2,9), `t = 58337 + 177147z`: buyer `17204522770 + 52242776064z`. -/
def route9r58337 : Chain :=
  ⟨⟨17204522770, 52242776064⟩, 15,
    [⟨⟨13593697003, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨12729717172, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2386821970, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r58337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17204522770 52242776064 :=
  path (face J) hinv route9r58337 (by decide +kernel)

/-- Row (2,9), `t = 58620 + 177147z`: buyer `17287982866 + 52242776064z`. -/
def route9r58620 : Chain :=
  ⟨⟨17287982866, 52242776064⟩, 15,
    [⟨⟨15367095883, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6395734900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12791469835, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9106427188, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r58620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17287982866 52242776064 :=
  path (face J) hinv route9r58620 (by decide +kernel)

/-- Row (2,9), `t = 58975 + 177147z`: buyer `17392676626 + 52242776064z`. -/
def route9r58975 : Chain :=
  ⟨⟨17392676626, 52242776064⟩, 15,
    [⟨⟨12215432692, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1206462484, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨201077083, 603979776⟩, false, 26, 26⟩,
     ⟨⟨5032603, 15116544⟩, false, 8, 8⟩,
     ⟨⟨4580787259, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r58975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17392676626 52242776064 :=
  path (face J) hinv route9r58975 (by decide +kernel)

/-- Row (2,9), `t = 59106 + 177147z`: buyer `17431310098 + 52242776064z`. -/
def route9r59106 : Chain :=
  ⟨⟨17431310098, 52242776064⟩, 15,
    [⟨⟨15494497867, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨403047442, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1612189810, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5441140594, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨9181924660, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r59106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17431310098 52242776064 :=
  path (face J) hinv route9r59106 (by decide +kernel)

/-- Row (2,9), `t = 59340 + 177147z`: buyer `17500319506 + 52242776064z`. -/
def route9r59340 : Chain :=
  ⟨⟨17500319506, 52242776064⟩, 15,
    [⟨⟨15555839563, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨7283575540, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨12948578740, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r59340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17500319506 52242776064 :=
  path (face J) hinv route9r59340 (by decide +kernel)

/-- Row (2,9), `t = 59355 + 177147z`: buyer `17504743186 + 52242776064z`. -/
def route9r59355 : Chain :=
  ⟨⟨17504743186, 52242776064⟩, 15,
    [⟨⟨9713888884, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12951851851, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13830908203, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3889942930, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r59355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17504743186 52242776064 :=
  path (face J) hinv route9r59355 (by decide +kernel)

/-- Row (2,9), `t = 59382 + 177147z`: buyer `17512705810 + 52242776064z`. -/
def route9r59382 : Chain :=
  ⟨⟨17512705810, 52242776064⟩, 15,
    [⟨⟨14577461362, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3239435890, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨303697099, 905969664⟩, false, 25, 25⟩,
     ⟨⟨7288730578, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3891712402, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r59382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17512705810 52242776064 :=
  path (face J) hinv route9r59382 (by decide +kernel)

/-- Row (2,9), `t = 59400 + 177147z`: buyer `17518014226 + 52242776064z`. -/
def route9r59400 : Chain :=
  ⟨⟨17518014226, 52242776064⟩, 15,
    [⟨⟨6480835579, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10936410004, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨3645469963, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3892892050, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r59400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17518014226 52242776064 :=
  path (face J) hinv route9r59400 (by decide +kernel)

/-- Row (2,9), `t = 59484 + 177147z`: buyer `17542786834 + 52242776064z`. -/
def route9r59484 : Chain :=
  ⟨⟨17542786834, 52242776064⟩, 15,
    [⟨⟨15593588299, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨12980000539, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r59484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17542786834 52242776064 :=
  path (face J) hinv route9r59484 (by decide +kernel)

/-- Row (2,9), `t = 59489 + 177147z`: buyer `17544261394 + 52242776064z`. -/
def route9r59489 : Chain :=
  ⟨⟨17544261394, 52242776064⟩, 15,
    [⟨⟨10396599346, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨7301863819, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨256706164, 764411904⟩, false, 20, 20⟩,
     ⟨⟨6490545787, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r59489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17544261394 52242776064 :=
  path (face J) hinv route9r59489 (by decide +kernel)

/-- Row (2,9), `t = 60159 + 177147z`: buyer `17741852434 + 52242776064z`. -/
def route9r60159 : Chain :=
  ⟨⟨17741852434, 52242776064⟩, 15,
    [⟨⟨15770535499, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1846025074, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨86532427, 254803968⟩, true, 20, 20⟩,
     ⟨⟨13127290228, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r60159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17741852434 52242776064 :=
  path (face J) hinv route9r60159 (by decide +kernel)

/-- Row (2,9), `t = 60312 + 177147z`: buyer `17786973970 + 52242776064z`. -/
def route9r60312 : Chain :=
  ⟨⟨17786973970, 52242776064⟩, 15,
    [⟨⟨15810643531, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨9870506443, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8328240244, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨13160675890, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r60312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17786973970 52242776064 :=
  path (face J) hinv route9r60312 (by decide +kernel)

/-- Row (2,9), `t = 60435 + 177147z`: buyer `17823248146 + 52242776064z`. -/
def route9r60435 : Chain :=
  ⟨⟨17823248146, 52242776064⟩, 15,
    [⟨⟨13187515348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6593757652, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2472659092, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3960721810, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r60435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17823248146 52242776064 :=
  path (face J) hinv route9r60435 (by decide +kernel)

/-- Row (2,9), `t = 60581 + 177147z`: buyer `17866305298 + 52242776064z`. -/
def route9r60581 : Chain :=
  ⟨⟨17866305298, 52242776064⟩, 15,
    [⟨⟨6609686779, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r60581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17866305298 52242776064 :=
  path (face J) hinv route9r60581 (by decide +kernel)

/-- Row (2,9), `t = 60655 + 177147z`: buyer `17888128786 + 52242776064z`. -/
def route9r60655 : Chain :=
  ⟨⟨17888128786, 52242776064⟩, 15,
    [⟨⟨6281702290, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8375603122, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨15527890, 45349632⟩, false, 8, 8⟩,
     ⟨⟨6617760436, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r60655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17888128786 52242776064 :=
  path (face J) hinv route9r60655 (by decide +kernel)

/-- Row (2,9), `t = 60714 + 177147z`: buyer `17905528594 + 52242776064z`. -/
def route9r60714 : Chain :=
  ⟨⟨17905528594, 52242776064⟩, 15,
    [⟨⟨13248395083, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2095937524, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3726111115, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3979006354, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r60714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17905528594 52242776064 :=
  path (face J) hinv route9r60714 (by decide +kernel)

/-- Row (2,9), `t = 60953 + 177147z`: buyer `17976012562 + 52242776064z`. -/
def route9r60953 : Chain :=
  ⟨⟨17976012562, 52242776064⟩, 15,
    [⟨⟨6312564082, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3325136635, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r60953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17976012562 52242776064 :=
  path (face J) hinv route9r60953 (by decide +kernel)

/-- Row (2,9), `t = 61131 + 177147z`: buyer `18028506898 + 52242776064z`. -/
def route9r61131 : Chain :=
  ⟨⟨18028506898, 52242776064⟩, 15,
    [⟨⟨16025339467, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3165498955, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨10991314, 31850496⟩, true, 17, 17⟩,
     ⟨⟨593531092, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨13339387378, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r61131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18028506898 52242776064 :=
  path (face J) hinv route9r61131 (by decide +kernel)

/-- Row (2,9), `t = 61691 + 177147z`: buyer `18193657618 + 52242776064z`. -/
def route9r61691 : Chain :=
  ⟨⟨18193657618, 52242776064⟩, 15,
    [⟨⟨6730791634, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6388993684, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨74871019, 214990848⟩, true, 15, 15⟩,
     ⟨⟨7572140587, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r61691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18193657618 52242776064 :=
  path (face J) hinv route9r61691 (by decide +kernel)

/-- Row (2,9), `t = 61941 + 177147z`: buyer `18267385618 + 52242776064z`. -/
def route9r61941 : Chain :=
  ⟨⟨18267385618, 52242776064⟩, 15,
    [⟨⟨13516135003, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r61941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18267385618 52242776064 :=
  path (face J) hinv route9r61941 (by decide +kernel)

/-- Row (2,9), `t = 62045 + 177147z`: buyer `18298056466 + 52242776064z`. -/
def route9r62045 : Chain :=
  ⟨⟨18298056466, 52242776064⟩, 15,
    [⟨⟨3614430907, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1070942491, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3384707131, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r62045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18298056466 52242776064 :=
  path (face J) hinv route9r62045 (by decide +kernel)

/-- Row (2,9), `t = 62400 + 177147z`: buyer `18402750226 + 52242776064z`. -/
def route9r62400 : Chain :=
  ⟨⟨18402750226, 52242776064⟩, 15,
    [⟨⟨16358000203, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨851018203, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨605851867, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨2423407474, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6808145995, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r62400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18402750226 52242776064 :=
  path (face J) hinv route9r62400 (by decide +kernel)

/-- Row (2,9), `t = 62797 + 177147z`: buyer `18519830290 + 52242776064z`. -/
def route9r62797 : Chain :=
  ⟨⟨18519830290, 52242776064⟩, 15,
    [⟨⟨17342758315, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨406470898, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨13702920148, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r62797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18519830290 52242776064 :=
  path (face J) hinv route9r62797 (by decide +kernel)

/-- Row (2,9), `t = 62876 + 177147z`: buyer `18543128338 + 52242776064z`. -/
def route9r62876 : Chain :=
  ⟨⟨18543128338, 52242776064⟩, 15,
    [⟨⟨3858794578, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3430039627, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨964698580, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1929397195, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨11576383732, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r62876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18543128338 52242776064 :=
  path (face J) hinv route9r62876 (by decide +kernel)

/-- Row (2,9), `t = 62987 + 177147z`: buyer `18575863570 + 52242776064z`. -/
def route9r62987 : Chain :=
  ⟨⟨18575863570, 52242776064⟩, 15,
    [⟨⟨13046422699, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1718047378, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7731213490, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1932803371, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨13744379467, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r62987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18575863570 52242776064 :=
  path (face J) hinv route9r62987 (by decide +kernel)

/-- Row (2,9), `t = 63033 + 177147z`: buyer `18589429522 + 52242776064z`. -/
def route9r63033 : Chain :=
  ⟨⟨18589429522, 52242776064⟩, 15,
    [⟨⟨13754416987, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r63033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18589429522 52242776064 :=
  path (face J) hinv route9r63033 (by decide +kernel)

/-- Row (2,9), `t = 63035 + 177147z`: buyer `18590019346 + 52242776064z`. -/
def route9r63035 : Chain :=
  ⟨⟨18590019346, 52242776064⟩, 15,
    [⟨⟨14688410347, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1088030395, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3438713332, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨483569074, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨6877426699, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r63035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18590019346 52242776064 :=
  path (face J) hinv route9r63035 (by decide +kernel)

/-- Row (2,9), `t = 63683 + 177147z`: buyer `18781122322 + 52242776064z`. -/
def route9r63683 : Chain :=
  ⟨⟨18781122322, 52242776064⟩, 15,
    [⟨⟨14839405291, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1465620274, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨13896251659, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7816641355, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3474062875, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r63683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18781122322 52242776064 :=
  path (face J) hinv route9r63683 (by decide +kernel)

/-- Row (2,9), `t = 63714 + 177147z`: buyer `18790264594 + 52242776064z`. -/
def route9r63714 : Chain :=
  ⟨⟨18790264594, 52242776064⟩, 15,
    [⟨⟨16702457419, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨13903015915, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r63714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18790264594 52242776064 :=
  path (face J) hinv route9r63714 (by decide +kernel)

/-- Row (2,9), `t = 63852 + 177147z`: buyer `18830962450 + 52242776064z`. -/
def route9r63852 : Chain :=
  ⟨⟨18830962450, 52242776064⟩, 15,
    [⟨⟨13933128475, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r63852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18830962450 52242776064 :=
  path (face J) hinv route9r63852 (by decide +kernel)

/-- Row (2,9), `t = 63857 + 177147z`: buyer `18832437010 + 52242776064z`. -/
def route9r63857 : Chain :=
  ⟨⟨18832437010, 52242776064⟩, 15,
    [⟨⟨13226622427, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2204437051, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2479991698, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6967109755, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r63857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18832437010 52242776064 :=
  path (face J) hinv route9r63857 (by decide +kernel)

/-- Row (2,9), `t = 64070 + 177147z`: buyer `18895253266 + 52242776064z`. -/
def route9r64070 : Chain :=
  ⟨⟨18895253266, 52242776064⟩, 15,
    [⟨⟨3732395707, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3495174283, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1105895026, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨13980697588, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r64070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18895253266 52242776064 :=
  path (face J) hinv route9r64070 (by decide +kernel)

/-- Row (2,9), `t = 64107 + 177147z`: buyer `18906165010 + 52242776064z`. -/
def route9r64107 : Chain :=
  ⟨⟨18906165010, 52242776064⟩, 15,
    [⟨⟨7868683828, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1748596402, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨525171250, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨13278403954, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4201370002, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r64107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18906165010 52242776064 :=
  path (face J) hinv route9r64107 (by decide +kernel)

/-- Row (2,9), `t = 64125 + 177147z`: buyer `18911473426 + 52242776064z`. -/
def route9r64125 : Chain :=
  ⟨⟨18911473426, 52242776064⟩, 15,
    [⟨⟨13992698971, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4202549650, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r64125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18911473426 52242776064 :=
  path (face J) hinv route9r64125 (by decide +kernel)

/-- Row (2,9), `t = 64800 + 177147z`: buyer `19110539026 + 52242776064z`. -/
def route9r64800 : Chain :=
  ⟨⟨19110539026, 52242776064⟩, 15,
    [⟨⟨14139988660, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6710971195, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨15907487284, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1118495188, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨4246786450, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r64800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19110539026 52242776064 :=
  path (face J) hinv route9r64800 (by decide +kernel)

/-- Row (2,9), `t = 64845 + 177147z`: buyer `19123810066 + 52242776064z`. -/
def route9r64845 : Chain :=
  ⟨⟨19123810066, 52242776064⟩, 15,
    [⟨⟨7074903988, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3537451819, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4249735570, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r64845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19123810066 52242776064 :=
  path (face J) hinv route9r64845 (by decide +kernel)

/-- Row (2,9), `t = 65321 + 177147z`: buyer `19264188178 + 52242776064z`. -/
def route9r65321 : Chain :=
  ⟨⟨19264188178, 52242776064⟩, 15,
    [⟨⟨11415815218, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨14253674059, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2853953812, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨3563418619, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r65321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19264188178 52242776064 :=
  path (face J) hinv route9r65321 (by decide +kernel)

/-- Row (2,9), `t = 65480 + 177147z`: buyer `19311079186 + 52242776064z`. -/
def route9r65480 : Chain :=
  ⟨⟨19311079186, 52242776064⟩, 15,
    [⟨⟨7144184692, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨39734731, 107495424⟩, false, 14, 14⟩,
     ⟨⟨3013952914, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨13562788123, 36691771392⟩, true, 24, 24⟩], 15⟩

theorem row9r65480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19311079186 52242776064 :=
  path (face J) hinv route9r65480 (by decide +kernel)

/-- Row (2,9), `t = 65579 + 177147z`: buyer `19340275474 + 52242776064z`. -/
def route9r65579 : Chain :=
  ⟨⟨19340275474, 52242776064⟩, 15,
    [⟨⟨9055529074, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨8049359179, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6037019380, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨14309971867, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r65579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19340275474 52242776064 :=
  path (face J) hinv route9r65579 (by decide +kernel)

/-- Row (2,9), `t = 65711 + 177147z`: buyer `19379203858 + 52242776064z`. -/
def route9r65711 : Chain :=
  ⟨⟨19379203858, 52242776064⟩, 15,
    [⟨⟨14338775188, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6049170802, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨8065561042, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r65711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19379203858 52242776064 :=
  path (face J) hinv route9r65711 (by decide +kernel)

/-- Row (2,9), `t = 65849 + 177147z`: buyer `19419901714 + 52242776064z`. -/
def route9r65849 : Chain :=
  ⟨⟨19419901714, 52242776064⟩, 15,
    [⟨⟨12123749035, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14368887739, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r65849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19419901714 52242776064 :=
  path (face J) hinv route9r65849 (by decide +kernel)

/-- Row (2,9), `t = 65949 + 177147z`: buyer `19449392914 + 52242776064z`. -/
def route9r65949 : Chain :=
  ⟨⟨19449392914, 52242776064⟩, 15,
    [⟨⟨6071080123, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7195354219, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r65949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19449392914 52242776064 :=
  path (face J) hinv route9r65949 (by decide +kernel)

/-- Row (2,9), `t = 66026 + 177147z`: buyer `19472101138 + 52242776064z`. -/
def route9r66026 : Chain :=
  ⟨⟨19472101138, 52242776064⟩, 15,
    [⟨⟨7203755188, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3039084244, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1350704107, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨9117252658, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r66026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19472101138 52242776064 :=
  path (face J) hinv route9r66026 (by decide +kernel)

/-- Row (2,9), `t = 66153 + 177147z`: buyer `19509554962 + 52242776064z`. -/
def route9r66153 : Chain :=
  ⟨⟨19509554962, 52242776064⟩, 15,
    [⟨⟨17341826635, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨451100683, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3044929780, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨13702184011, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10276638004, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r66153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19509554962 52242776064 :=
  path (face J) hinv route9r66153 (by decide +kernel)

/-- Row (2,9), `t = 66194 + 177147z`: buyer `19521646354 + 52242776064z`. -/
def route9r66194 : Chain :=
  ⟨⟨19521646354, 52242776064⟩, 15,
    [⟨⟨15424510699, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨5784191506, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨6093633844, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3611042290, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨902760571, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r66194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19521646354 52242776064 :=
  path (face J) hinv route9r66194 (by decide +kernel)

/-- Row (2,9), `t = 66438 + 177147z`: buyer `19593604882 + 52242776064z`. -/
def route9r66438 : Chain :=
  ⟨⟨19593604882, 52242776064⟩, 15,
    [⟨⟨14497411636, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨453044116, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨40316059, 107495424⟩, false, 14, 14⟩,
     ⟨⟨4354134418, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r66438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19593604882 52242776064 :=
  path (face J) hinv route9r66438 (by decide +kernel)

/-- Row (2,9), `t = 66671 + 177147z`: buyer `19662319378 + 52242776064z`. -/
def route9r66671 : Chain :=
  ⟨⟨19662319378, 52242776064⟩, 15,
    [⟨⟨11651744818, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨14548253851, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r66671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19662319378 52242776064 :=
  path (face J) hinv route9r66671 (by decide +kernel)

/-- Row (2,9), `t = 66803 + 177147z`: buyer `19701247762 + 52242776064z`. -/
def route9r66803 : Chain :=
  ⟨⟨19701247762, 52242776064⟩, 15,
    [⟨⟨14577057172, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1024949332, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4612271995, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r66803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19701247762 52242776064 :=
  path (face J) hinv route9r66803 (by decide +kernel)

/-- Row (2,9), `t = 67346 + 177147z`: buyer `19861384978 + 52242776064z`. -/
def route9r67346 : Chain :=
  ⟨⟨19861384978, 52242776064⟩, 15,
    [⟨⟨11769709618, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨54489394, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3099841291, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨14695543540, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r67346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19861384978 52242776064 :=
  path (face J) hinv route9r67346 (by decide +kernel)

/-- Row (2,9), `t = 67480 + 177147z`: buyer `19900903186 + 52242776064z`. -/
def route9r67480 : Chain :=
  ⟨⟨19900903186, 52242776064⟩, 15,
    [⟨⟨7362391636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨345112084, 905969664⟩, false, 25, 25⟩,
     ⟨⟨5241390139, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r67480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19900903186 52242776064 :=
  path (face J) hinv route9r67480 (by decide +kernel)

/-- Row (2,9), `t = 67946 + 177147z`: buyer `20038332178 + 52242776064z`. -/
def route9r67946 : Chain :=
  ⟨⟨20038332178, 52242776064⟩, 15,
    [⟨⟨10555170859, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7413233851, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r67946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20038332178 52242776064 :=
  path (face J) hinv route9r67946 (by decide +kernel)

/-- Row (2,9), `t = 68076 + 177147z`: buyer `20076670738 + 52242776064z`. -/
def route9r68076 : Chain :=
  ⟨⟨20076670738, 52242776064⟩, 15,
    [⟨⟨14854834612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2785281490, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4461482386, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r68076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20076670738 52242776064 :=
  path (face J) hinv route9r68076 (by decide +kernel)

/-- Row (2,9), `t = 68097 + 177147z`: buyer `20082863890 + 52242776064z`. -/
def route9r68097 : Chain :=
  ⟨⟨20082863890, 52242776064⟩, 15,
    [⟨⟨17851434571, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨464356756, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨928713556, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2975239090, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨10578627892, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r68097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20082863890 52242776064 :=
  path (face J) hinv route9r68097 (by decide +kernel)

/-- Row (2,9), `t = 68168 + 177147z`: buyer `20103802642 + 52242776064z`. -/
def route9r68168 : Chain :=
  ⟨⟨20103802642, 52242776064⟩, 15,
    [⟨⟨14874909652, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16734273355, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r68168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20103802642 52242776064 :=
  path (face J) hinv route9r68168 (by decide +kernel)

/-- Row (2,9), `t = 68229 + 177147z`: buyer `20121792274 + 52242776064z`. -/
def route9r68229 : Chain :=
  ⟨⟨20121792274, 52242776064⟩, 15,
    [⟨⟨14888220274, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3140483986, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨116314219, 301989888⟩, false, 25, 25⟩,
     ⟨⟨4471509394, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r68229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20121792274 52242776064 :=
  path (face J) hinv route9r68229 (by decide +kernel)

/-- Row (2,9), `t = 68745 + 177147z`: buyer `20273966866 + 52242776064z`. -/
def route9r68745 : Chain :=
  ⟨⟨20273966866, 52242776064⟩, 15,
    [⟨⟨18021303883, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1054744795, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2812653019, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨527372434, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3750203764, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r68745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20273966866 52242776064 :=
  path (face J) hinv route9r68745 (by decide +kernel)

/-- Row (2,9), `t = 69048 + 177147z`: buyer `20363325202 + 52242776064z`. -/
def route9r69048 : Chain :=
  ⟨⟨20363325202, 52242776064⟩, 15,
    [⟨⟨15066931762, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3575453554, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18100733716, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨11300198347, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4525183378, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r69048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20363325202 52242776064 :=
  path (face J) hinv route9r69048 (by decide +kernel)

/-- Row (2,9), `t = 69291 + 177147z`: buyer `20434988818 + 52242776064z`. -/
def route9r69291 : Chain :=
  ⟨⟨20434988818, 52242776064⟩, 15,
    [⟨⟨17009950555, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨567638578, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨398670715, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1889994484, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4541108626, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r69291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20434988818 52242776064 :=
  path (face J) hinv route9r69291 (by decide +kernel)

/-- Row (2,9), `t = 69294 + 177147z`: buyer `20435873554 + 52242776064z`. -/
def route9r69294 : Chain :=
  ⟨⟨20435873554, 52242776064⟩, 15,
    [⟨⟨18165220939, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5670228754, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7560304948, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨63073684, 161243136⟩, false, 13, 13⟩,
     ⟨⟨11340458002, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r69294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20435873554 52242776064 :=
  path (face J) hinv route9r69294 (by decide +kernel)

/-- Row (2,9), `t = 69447 + 177147z`: buyer `20480995090 + 52242776064z`. -/
def route9r69447 : Chain :=
  ⟨⟨20480995090, 52242776064⟩, 15,
    [⟨⟨18205328971, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨355171771, 905969664⟩, true, 25, 25⟩,
     ⟨⟨674271451, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨2697085810, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨15153996331, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r69447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20480995090 52242776064 :=
  path (face J) hinv route9r69447 (by decide +kernel)

/-- Row (2,9), `t = 69548 + 177147z`: buyer `20510781202 + 52242776064z`. -/
def route9r69548 : Chain :=
  ⟨⟨20510781202, 52242776064⟩, 15,
    [⟨⟨14405377195, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨20030059, 51018336⟩, false, 5, 5⟩,
     ⟨⟨355688308, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1897004404, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r69548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20510781202 52242776064 :=
  path (face J) hinv route9r69548 (by decide +kernel)

/-- Row (2,9), `t = 69679 + 177147z`: buyer `20549414674 + 52242776064z`. -/
def route9r69679 : Chain :=
  ⟨⟨20549414674, 52242776064⟩, 15,
    [⟨⟨7602310171, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r69679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20549414674 52242776064 :=
  path (face J) hinv route9r69679 (by decide +kernel)

/-- Row (2,9), `t = 69867 + 177147z`: buyer `20604858130 + 52242776064z`. -/
def route9r69867 : Chain :=
  ⟨⟨20604858130, 52242776064⟩, 15,
    [⟨⟨15245643250, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5717116180, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4578857362, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r69867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20604858130 52242776064 :=
  path (face J) hinv route9r69867 (by decide +kernel)

/-- Row (2,9), `t = 70133 + 177147z`: buyer `20683304722 + 52242776064z`. -/
def route9r70133 : Chain :=
  ⟨⟨20683304722, 52242776064⟩, 15,
    [⟨⟨10894909483, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨89670034, 226492416⟩, true, 23, 23⟩,
     ⟨⟨2802187, 7077888⟩, false, 18, 18⟩,
     ⟨⟨15303686356, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7651843147, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r70133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20683304722 52242776064 :=
  path (face J) hinv route9r70133 (by decide +kernel)

/-- Row (2,9), `t = 70406 + 177147z`: buyer `20763815698 + 52242776064z`. -/
def route9r70406 : Chain :=
  ⟨⟨20763815698, 52242776064⟩, 15,
    [⟨⟨17283663892, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5761221076, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7681628395, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r70406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20763815698 52242776064 :=
  path (face J) hinv route9r70406 (by decide +kernel)

/-- Row (2,9), `t = 70677 + 177147z`: buyer `20843736850 + 52242776064z`. -/
def route9r70677 : Chain :=
  ⟨⟨20843736850, 52242776064⟩, 15,
    [⟨⟨15422390875, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4631941522, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r70677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20843736850 52242776064 :=
  path (face J) hinv route9r70677 (by decide +kernel)

/-- Row (2,9), `t = 71136 + 177147z`: buyer `20979101458 + 52242776064z`. -/
def route9r71136 : Chain :=
  ⟨⟨20979101458, 52242776064⟩, 15,
    [⟨⟨7761273931, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17053579, 42467328⟩, false, 19, 19⟩,
     ⟨⟨345334996, 859963392⟩, false, 17, 17⟩,
     ⟨⟨4662022546, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r71136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20979101458 52242776064 :=
  path (face J) hinv route9r71136 (by decide +kernel)

/-- Row (2,9), `t = 71177 + 177147z`: buyer `20991192850 + 52242776064z`. -/
def route9r71177 : Chain :=
  ⟨⟨20991192850, 52242776064⟩, 15,
    [⟨⟨13104698356, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15531494347, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4914261883, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r71177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20991192850 52242776064 :=
  path (face J) hinv route9r71177 (by decide +kernel)

/-- Row (2,9), `t = 71391 + 177147z`: buyer `21054304018 + 52242776064z`. -/
def route9r71391 : Chain :=
  ⟨⟨21054304018, 52242776064⟩, 15,
    [⟨⟨18714936907, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1232259220, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨7789095316, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r71391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21054304018 52242776064 :=
  path (face J) hinv route9r71391 (by decide +kernel)

/-- Row (2,9), `t = 71441 + 177147z`: buyer `21069049618 + 52242776064z`. -/
def route9r71441 : Chain :=
  ⟨⟨21069049618, 52242776064⟩, 15,
    [⟨⟨4161787579, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4384434610, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15589100980, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r71441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21069049618 52242776064 :=
  path (face J) hinv route9r71441 (by decide +kernel)

/-- Row (2,9), `t = 71590 + 177147z`: buyer `21112991506 + 52242776064z`. -/
def route9r71590 : Chain :=
  ⟨⟨21112991506, 52242776064⟩, 15,
    [⟨⟨7414164370, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7810806907, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r71590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21112991506 52242776064 :=
  path (face J) hinv route9r71590 (by decide +kernel)

/-- Row (2,9), `t = 71742 + 177147z`: buyer `21157818130 + 52242776064z`. -/
def route9r71742 : Chain :=
  ⟨⟨21157818130, 52242776064⟩, 15,
    [⟨⟨18806949451, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3913695154, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2935271188, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11741086036, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨11144858932, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r71742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21157818130 52242776064 :=
  path (face J) hinv route9r71742 (by decide +kernel)

/-- Row (2,9), `t = 71904 + 177147z`: buyer `21205593874 + 52242776064z`. -/
def route9r71904 : Chain :=
  ⟨⟨21205593874, 52242776064⟩, 15,
    [⟨⟨18849416779, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2941899508, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨15690130795, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r71904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21205593874 52242776064 :=
  path (face J) hinv route9r71904 (by decide +kernel)

/-- Row (2,9), `t = 72306 + 177147z`: buyer `21324148498 + 52242776064z`. -/
def route9r72306 : Chain :=
  ⟨⟨21324148498, 52242776064⟩, 15,
    [⟨⟨19968841396, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2808118315, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨493057810, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7888924603, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4738699666, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r72306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21324148498 52242776064 :=
  path (face J) hinv route9r72306 (by decide +kernel)

/-- Row (2,9), `t = 72450 + 177147z`: buyer `21366615826 + 52242776064z`. -/
def route9r72450 : Chain :=
  ⟨⟨21366615826, 52242776064⟩, 15,
    [⟨⟨15809271787, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4748136850, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r72450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21366615826 52242776064 :=
  path (face J) hinv route9r72450 (by decide +kernel)

/-- Row (2,9), `t = 72533 + 177147z`: buyer `21391093522 + 52242776064z`. -/
def route9r72533 : Chain :=
  ⟨⟨21391093522, 52242776064⟩, 15,
    [⟨⟨8450802379, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6016245076, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨11870537266, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2967634315, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨15827382964, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r72533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21391093522 52242776064 :=
  path (face J) hinv route9r72533 (by decide +kernel)

/-- Row (2,9), `t = 72572 + 177147z`: buyer `21402595090 + 52242776064z`. -/
def route9r72572 : Chain :=
  ⟨⟨21402595090, 52242776064⟩, 15,
    [⟨⟨20042302123, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨494871643, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2969229970, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7917946516, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r72572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21402595090 52242776064 :=
  path (face J) hinv route9r72572 (by decide +kernel)

/-- Row (2,9), `t = 72590 + 177147z`: buyer `21407903506 + 52242776064z`. -/
def route9r72590 : Chain :=
  ⟨⟨21407903506, 52242776064⟩, 15,
    [⟨⟨17819798356, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨61874299, 150994944⟩, false, 24, 24⟩,
     ⟨⟨4454949547, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7919910379, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r72590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21407903506 52242776064 :=
  path (face J) hinv route9r72590 (by decide +kernel)

/-- Row (2,9), `t = 72617 + 177147z`: buyer `21415866130 + 52242776064z`. -/
def route9r72617 : Chain :=
  ⟨⟨21415866130, 52242776064⟩, 15,
    [⟨⟨7520523634, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1980714043, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r72617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21415866130 52242776064 :=
  path (face J) hinv route9r72617 (by decide +kernel)

/-- Row (2,9), `t = 72714 + 177147z`: buyer `21444472594 + 52242776064z`. -/
def route9r72714 : Chain :=
  ⟨⟨21444472594, 52242776064⟩, 15,
    [⟨⟨19061753419, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨15866878258, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1983359764, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7933439188, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11295853876, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r72714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21444472594 52242776064 :=
  path (face J) hinv route9r72714 (by decide +kernel)

/-- Row (2,9), `t = 72954 + 177147z`: buyer `21515251474 + 52242776064z`. -/
def route9r72954 : Chain :=
  ⟨⟨21515251474, 52242776064⟩, 15,
    [⟨⟨17909154100, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7959623986, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4781166994, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r72954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21515251474 52242776064 :=
  path (face J) hinv route9r72954 (by decide +kernel)

/-- Row (2,9), `t = 73029 + 177147z`: buyer `21537369874 + 52242776064z`. -/
def route9r73029 : Chain :=
  ⟨⟨21537369874, 52242776064⟩, 15,
    [⟨⟨19144328779, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4481891092, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨31124251, 75497472⟩, true, 23, 23⟩,
     ⟨⟨17927569108, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨373491028, 905969664⟩, true, 25, 25⟩,
     ⟨⟨7967806804, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r73029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21537369874 52242776064 :=
  path (face J) hinv route9r73029 (by decide +kernel)

/-- Row (2,9), `t = 73134 + 177147z`: buyer `21568335634 + 52242776064z`. -/
def route9r73134 : Chain :=
  ⟨⟨21568335634, 52242776064⟩, 15,
    [⟨⟨15958525339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4792963474, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r73134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21568335634 52242776064 :=
  path (face J) hinv route9r73134 (by decide +kernel)

/-- Row (2,9), `t = 73315 + 177147z`: buyer `21621714706 + 52242776064z`. -/
def route9r73315 : Chain :=
  ⟨⟨21621714706, 52242776064⟩, 15,
    [⟨⟨15998020795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨100100530, 241864704⟩, true, 12, 12⟩,
     ⟨⟨632734219, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2530936882, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨20247495067, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r73315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21621714706 52242776064 :=
  path (face J) hinv route9r73315 (by decide +kernel)

/-- Row (2,9), `t = 73682 + 177147z`: buyer `21729947410 + 52242776064z`. -/
def route9r73682 : Chain :=
  ⟨⟨21729947410, 52242776064⟩, 15,
    [⟨⟨18087865588, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7630818292, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨11446227442, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8039051371, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r73682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21729947410 52242776064 :=
  path (face J) hinv route9r73682 (by decide +kernel)

/-- Row (2,9), `t = 73778 + 177147z`: buyer `21758258962 + 52242776064z`. -/
def route9r73778 : Chain :=
  ⟨⟨21758258962, 52242776064⟩, 15,
    [⟨⟨11461140523, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4024762651, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r73778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21758258962 52242776064 :=
  path (face J) hinv route9r73778 (by decide +kernel)

/-- Row (2,9), `t = 73848 + 177147z`: buyer `21778902802 + 52242776064z`. -/
def route9r73848 : Chain :=
  ⟨⟨21778902802, 52242776064⟩, 15,
    [⟨⟨19359024715, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨21268459, 51018336⟩, false, 5, 5⟩,
     ⟨⟨9064307476, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨566519284, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨8057162548, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r73848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21778902802 52242776064 :=
  path (face J) hinv route9r73848 (by decide +kernel)

/-- Row (2,9), `t = 74284 + 177147z`: buyer `21907484434 + 52242776064z`. -/
def route9r74284 : Chain :=
  ⟨⟨21907484434, 52242776064⟩, 15,
    [⟨⟨15386326516, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨16209463348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6078548692, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨6838367275, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5769872443, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r74284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21907484434 52242776064 :=
  path (face J) hinv route9r74284 (by decide +kernel)

/-- Row (2,9), `t = 74315 + 177147z`: buyer `21916626706 + 52242776064z`. -/
def route9r74315 : Chain :=
  ⟨⟨21916626706, 52242776064⟩, 15,
    [⟨⟨8658420427, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨16216227739, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r74315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21916626706 52242776064 :=
  path (face J) hinv route9r74315 (by decide +kernel)

/-- Row (2,9), `t = 74542 + 177147z`: buyer `21983571730 + 52242776064z`. -/
def route9r74542 : Chain :=
  ⟨⟨21983571730, 52242776064⟩, 15,
    [⟨⟨16265760715, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13724235604, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r74542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21983571730 52242776064 :=
  path (face J) hinv route9r74542 (by decide +kernel)

/-- Row (2,9), `t = 74628 + 177147z`: buyer `22008934162 + 52242776064z`. -/
def route9r74628 : Chain :=
  ⟨⟨22008934162, 52242776064⟩, 15,
    [⟨⟨16284526516, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨858754315, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨4890874258, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r74628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22008934162 52242776064 :=
  path (face J) hinv route9r74628 (by decide +kernel)

/-- Row (2,9), `t = 74781 + 177147z`: buyer `22054055698 + 52242776064z`. -/
def route9r74781 : Chain :=
  ⟨⟨22054055698, 52242776064⟩, 15,
    [⟨⟨4079478043, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4079478034, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2581544683, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4900901266, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r74781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22054055698 52242776064 :=
  path (face J) hinv route9r74781 (by decide +kernel)

/-- Row (2,9), `t = 74993 + 177147z`: buyer `22116577042 + 52242776064z`. -/
def route9r74993 : Chain :=
  ⟨⟨22116577042, 52242776064⟩, 15,
    [⟨⟨11649884203, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15980635, 37748736⟩, false, 22, 22⟩,
     ⟨⟨16364172043, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r74993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22116577042 52242776064 :=
  path (face J) hinv route9r74993 (by decide +kernel)

/-- Row (2,9), `t = 75440 + 177147z`: buyer `22248402706 + 52242776064z`. -/
def route9r75440 : Chain :=
  ⟨⟨22248402706, 52242776064⟩, 15,
    [⟨⟨5859661618, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4115427634, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18519424372, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r75440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22248402706 52242776064 :=
  path (face J) hinv route9r75440 (by decide +kernel)

/-- Row (2,9), `t = 75499 + 177147z`: buyer `22265802514 + 52242776064z`. -/
def route9r75499 : Chain :=
  ⟨⟨22265802514, 52242776064⟩, 15,
    [⟨⟨16474584763, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨96530770, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1303165396, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨5864244283, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r75499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22265802514 52242776064 :=
  path (face J) hinv route9r75499 (by decide +kernel)

/-- Row (2,9), `t = 75677 + 177147z`: buyer `22318296850 + 52242776064z`. -/
def route9r75677 : Chain :=
  ⟨⟨22318296850, 52242776064⟩, 15,
    [⟨⟨7837426603, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨16513425595, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r75677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22318296850 52242776064 :=
  path (face J) hinv route9r75677 (by decide +kernel)

/-- Row (2,9), `t = 75780 + 177147z`: buyer `22348672786 + 52242776064z`. -/
def route9r75780 : Chain :=
  ⟨⟨22348672786, 52242776064⟩, 15,
    [⟨⟨8267950459, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8267950450, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4966371730, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r75780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22348672786 52242776064 :=
  path (face J) hinv route9r75780 (by decide +kernel)

/-- Row (2,9), `t = 75866 + 177147z`: buyer `22374035218 + 52242776064z`. -/
def route9r75866 : Chain :=
  ⟨⟨22374035218, 52242776064⟩, 15,
    [⟨⟨18624000052, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3104000011, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨12416000059, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨8277333355, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r75866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22374035218 52242776064 :=
  path (face J) hinv route9r75866 (by decide +kernel)

/-- Row (2,9), `t = 76406 + 177147z`: buyer `22533287698 + 52242776064z`. -/
def route9r76406 : Chain :=
  ⟨⟨22533287698, 52242776064⟩, 15,
    [⟨⟨7912924075, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21101129650, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨17386795, 40310784⟩, true, 11, 11⟩,
     ⟨⟨16672498507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8336249227, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r76406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22533287698 52242776064 :=
  path (face J) hinv route9r76406 (by decide +kernel)

/-- Row (2,9), `t = 77151 + 177147z`: buyer `22752997138 + 52242776064z`. -/
def route9r77151 : Chain :=
  ⟨⟨22752997138, 52242776064⟩, 15,
    [⟨⟨20224886347, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1052191387, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨789143563, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨70225300, 161243136⟩, false, 13, 13⟩,
     ⟨⟨21306876148, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r77151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22752997138 52242776064 :=
  path (face J) hinv route9r77151 (by decide +kernel)

/-- Row (2,9), `t = 77180 + 177147z`: buyer `22761549586 + 52242776064z`. -/
def route9r77180 : Chain :=
  ⟨⟨22761549586, 52242776064⟩, 15,
    [⟨⟨11989622827, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨444060082, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨592080139, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨16841390635, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r77180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22761549586 52242776064 :=
  path (face J) hinv route9r77180 (by decide +kernel)

/-- Row (2,9), `t = 77229 + 177147z`: buyer `22776000274 + 52242776064z`. -/
def route9r77229 : Chain :=
  ⟨⟨22776000274, 52242776064⟩, 15,
    [⟨⟨16852082779, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5061333394, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r77229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22776000274 52242776064 :=
  path (face J) hinv route9r77229 (by decide +kernel)

/-- Row (2,9), `t = 77392 + 177147z`: buyer `22824070930 + 52242776064z`. -/
def route9r77392 : Chain :=
  ⟨⟨22824070930, 52242776064⟩, 15,
    [⟨⟨4221912628, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨527739067, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨9016916914, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6011277940, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r77392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22824070930 52242776064 :=
  path (face J) hinv route9r77392 (by decide +kernel)

/-- Row (2,9), `t = 77481 + 177147z`: buyer `22850318098 + 52242776064z`. -/
def route9r77481 : Chain :=
  ⟨⟨22850318098, 52242776064⟩, 15,
    [⟨⟨4226767732, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1585037899, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨5077848466, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r77481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22850318098 52242776064 :=
  path (face J) hinv route9r77481 (by decide +kernel)

/-- Row (2,9), `t = 77628 + 177147z`: buyer `22893670162 + 52242776064z`. -/
def route9r77628 : Chain :=
  ⟨⟨22893670162, 52242776064⟩, 15,
    [⟨⟨20349929035, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨99252811, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1339913044, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨16939147348, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r77628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22893670162 52242776064 :=
  path (face J) hinv route9r77628 (by decide +kernel)

/-- Row (2,9), `t = 77990 + 177147z`: buyer `23000428306 + 52242776064z`. -/
def route9r77990 : Chain :=
  ⟨⟨23000428306, 52242776064⟩, 15,
    [⟨⟨16153935931, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨17018137675, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨336540331, 764411904⟩, false, 20, 20⟩,
     ⟨⟨17018138260, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r77990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23000428306 52242776064 :=
  path (face J) hinv route9r77990 (by decide +kernel)

/-- Row (2,9), `t = 78183 + 177147z`: buyer `23057346322 + 52242776064z`. -/
def route9r78183 : Chain :=
  ⟨⟨23057346322, 52242776064⟩, 15,
    [⟨⟨17060252203, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨599774491, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨7197293899, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5123854738, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r78183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23057346322 52242776064 :=
  path (face J) hinv route9r78183 (by decide +kernel)

/-- Row (2,9), `t = 78415 + 177147z`: buyer `23125765906 + 52242776064z`. -/
def route9r78415 : Chain :=
  ⟨⟨23125765906, 52242776064⟩, 15,
    [⟨⟨8555438107, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6090736699, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r78415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23125765906 52242776064 :=
  path (face J) hinv route9r78415 (by decide +kernel)

/-- Row (2,9), `t = 78658 + 177147z`: buyer `23197429522 + 52242776064z`. -/
def route9r78658 : Chain :=
  ⟨⟨23197429522, 52242776064⟩, 15,
    [⟨⟨16292296180, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4073074066, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1072743787, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6712219, 15116544⟩, false, 8, 8⟩,
     ⟨⟨6109611067, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r78658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23197429522 52242776064 :=
  path (face J) hinv route9r78658 (by decide +kernel)

/-- Row (2,9), `t = 78723 + 177147z`: buyer `23216598802 + 52242776064z`. -/
def route9r78723 : Chain :=
  ⟨⟨23216598802, 52242776064⟩, 15,
    [⟨⟨17178083956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17178084244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8589041803, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5159244178, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r78723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23216598802 52242776064 :=
  path (face J) hinv route9r78723 (by decide +kernel)

/-- Row (2,9), `t = 78818 + 177147z`: buyer `23244615442 + 52242776064z`. -/
def route9r78818 : Chain :=
  ⟨⟨23244615442, 52242776064⟩, 15,
    [⟨⟨17198813611, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r78818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23244615442 52242776064 :=
  path (face J) hinv route9r78818 (by decide +kernel)

/-- Row (2,9), `t = 79002 + 177147z`: buyer `23298879250 + 52242776064z`. -/
def route9r79002 : Chain :=
  ⟨⟨23298879250, 52242776064⟩, 15,
    [⟨⟨17238963691, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5177528722, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r79002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23298879250 52242776064 :=
  path (face J) hinv route9r79002 (by decide +kernel)

/-- Row (2,9), `t = 79065 + 177147z`: buyer `23317458706 + 52242776064z`. -/
def route9r79065 : Chain :=
  ⟨⟨23317458706, 52242776064⟩, 15,
    [⟨⟨19409299570, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3639243691, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨20726630164, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1078294411, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5181657490, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r79065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23317458706 52242776064 :=
  path (face J) hinv route9r79065 (by decide +kernel)

/-- Row (2,9), `t = 79124 + 177147z`: buyer `23334858514 + 52242776064z`. -/
def route9r79124 : Chain :=
  ⟨⟨23334858514, 52242776064⟩, 15,
    [⟨⟨10925877970, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2048602132, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨8632792468, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r79124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23334858514 52242776064 :=
  path (face J) hinv route9r79124 (by decide +kernel)

/-- Row (2,9), `t = 79542 + 177147z`: buyer `23458131730 + 52242776064z`. -/
def route9r79542 : Chain :=
  ⟨⟨23458131730, 52242776064⟩, 15,
    [⟨⟨17356795444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨64357012, 143327232⟩, false, 16, 16⟩,
     ⟨⟨5212918162, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r79542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23458131730 52242776064 :=
  path (face J) hinv route9r79542 (by decide +kernel)

/-- Row (2,9), `t = 79596 + 177147z`: buyer `23474056978 + 52242776064z`. -/
def route9r79596 : Chain :=
  ⟨⟨23474056978, 52242776064⟩, 15,
    [⟨⟨8684289307, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5216457106, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r79596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23474056978 52242776064 :=
  path (face J) hinv route9r79596 (by decide +kernel)

/-- Row (2,9), `t = 79754 + 177147z`: buyer `23520653074 + 52242776064z`. -/
def route9r79754 : Chain :=
  ⟨⟨23520653074, 52242776064⟩, 15,
    [⟨⟨16519306411, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8701527538, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1376608852, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4350763828, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r79754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23520653074 52242776064 :=
  path (face J) hinv route9r79754 (by decide +kernel)

/-- Row (2,9), `t = 79775 + 177147z`: buyer `23526846226 + 52242776064z`. -/
def route9r79775 : Chain :=
  ⟨⟨23526846226, 52242776064⟩, 15,
    [⟨⟨17407637659, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9791796178, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨12392742043, 27518828544⟩, true, 22, 22⟩], 15⟩

theorem row9r79775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23526846226 52242776064 :=
  path (face J) hinv route9r79775 (by decide +kernel)

/-- Row (2,9), `t = 79821 + 177147z`: buyer `23540412178 + 52242776064z`. -/
def route9r79821 : Chain :=
  ⟨⟨23540412178, 52242776064⟩, 15,
    [⟨⟨17417675179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5231202706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r79821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23540412178 52242776064 :=
  path (face J) hinv route9r79821 (by decide +kernel)

/-- Row (2,9), `t = 79887 + 177147z`: buyer `23559876370 + 52242776064z`. -/
def route9r79887 : Chain :=
  ⟨⟨23559876370, 52242776064⟩, 15,
    [⟨⟨20942112331, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨258544594, 573308928⟩, true, 18, 18⟩,
     ⟨⟨8716038418, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r79887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23559876370 52242776064 :=
  path (face J) hinv route9r79887 (by decide +kernel)

/-- Row (2,9), `t = 79907 + 177147z`: buyer `23565774610 + 52242776064z`. -/
def route9r79907 : Chain :=
  ⟨⟨23565774610, 52242776064⟩, 15,
    [⟨⟨8275498354, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨459749908, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1225999819, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨17436440971, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r79907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23565774610 52242776064 :=
  path (face J) hinv route9r79907 (by decide +kernel)

/-- Row (2,9), `t = 80127 + 177147z`: buyer `23630655250 + 52242776064z`. -/
def route9r80127 : Chain :=
  ⟨⟨23630655250, 52242776064⟩, 15,
    [⟨⟨8742223252, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨675316, 1492992⟩, false, 11, 11⟩,
     ⟨⟨388981972, 859963392⟩, false, 17, 17⟩,
     ⟨⟨5251256722, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r80127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23630655250 52242776064 :=
  path (face J) hinv route9r80127 (by decide +kernel)

/-- Row (2,9), `t = 80946 + 177147z`: buyer `23872188178 + 52242776064z`. -/
def route9r80946 : Chain :=
  ⟨⟨23872188178, 52242776064⟩, 15,
    [⟨⟨8831578996, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨827960491, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨5304930706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r80946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23872188178 52242776064 :=
  path (face J) hinv route9r80946 (by decide +kernel)

/-- Row (2,9), `t = 80976 + 177147z`: buyer `23881035538 + 52242776064z`. -/
def route9r80976 : Chain :=
  ⟨⟨23881035538, 52242776064⟩, 15,
    [⟨⟨21227587147, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨931800763, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨552178162, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6626139058, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨12579310900, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r80976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23881035538 52242776064 :=
  path (face J) hinv route9r80976 (by decide +kernel)

/-- Row (2,9), `t = 81057 + 177147z`: buyer `23904923410 + 52242776064z`. -/
def route9r81057 : Chain :=
  ⟨⟨23904923410, 52242776064⟩, 15,
    [⟨⟨21248820811, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3147973300, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨466366411, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨786993364, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨17687378962, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r81057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23904923410 52242776064 :=
  path (face J) hinv route9r81057 (by decide +kernel)

/-- Row (2,9), `t = 81085 + 177147z`: buyer `23913180946 + 52242776064z`. -/
def route9r81085 : Chain :=
  ⟨⟨23913180946, 52242776064⟩, 15,
    [⟨⟨5598330427, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6635058283, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4423372075, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2488146859, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨17693488756, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r81085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23913180946 52242776064 :=
  path (face J) hinv route9r81085 (by decide +kernel)

/-- Row (2,9), `t = 81219 + 177147z`: buyer `23952699154 + 52242776064z`. -/
def route9r81219 : Chain :=
  ⟨⟨23952699154, 52242776064⟩, 15,
    [⟨⟨21291288139, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4430682100, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12617059636, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r81219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23952699154 52242776064 :=
  path (face J) hinv route9r81219 (by decide +kernel)

/-- Row (2,9), `t = 81275 + 177147z`: buyer `23969214226 + 52242776064z`. -/
def route9r81275 : Chain :=
  ⟨⟨23969214226, 52242776064⟩, 15,
    [⟨⟨17734948075, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r81275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23969214226 52242776064 :=
  path (face J) hinv route9r81275 (by decide +kernel)

/-- Row (2,9), `t = 81333 + 177147z`: buyer `23986319122 + 52242776064z`. -/
def route9r81333 : Chain :=
  ⟨⟨23986319122, 52242776064⟩, 15,
    [⟨⟨17747604082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2495756818, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨789673051, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3158692210, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨5330293138, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r81333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23986319122 52242776064 :=
  path (face J) hinv route9r81333 (by decide +kernel)

/-- Row (2,9), `t = 81502 + 177147z`: buyer `24036159250 + 52242776064z`. -/
def route9r81502 : Chain :=
  ⟨⟨24036159250, 52242776064⟩, 15,
    [⟨⟨16881362875, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14243649931, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨5001885298, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨17784481051, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r81502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24036159250 52242776064 :=
  path (face J) hinv route9r81502 (by decide +kernel)

/-- Row (2,9), `t = 81522 + 177147z`: buyer `24042057490 + 52242776064z`. -/
def route9r81522 : Chain :=
  ⟨⟨24042057490, 52242776064⟩, 15,
    [⟨⟨6670816948, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1780893172, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨1583016148, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨138975346, 301989888⟩, false, 25, 25⟩,
     ⟨⟨5342679442, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r81522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24042057490 52242776064 :=
  path (face J) hinv route9r81522 (by decide +kernel)

/-- Row (2,9), `t = 81612 + 177147z`: buyer `24068599570 + 52242776064z`. -/
def route9r81612 : Chain :=
  ⟨⟨24068599570, 52242776064⟩, 15,
    [⟨⟨4452120955, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3565718452, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨20034544276, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5348577682, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r81612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24068599570 52242776064 :=
  path (face J) hinv route9r81612 (by decide +kernel)

/-- Row (2,9), `t = 81765 + 177147z`: buyer `24113721106 + 52242776064z`. -/
def route9r81765 : Chain :=
  ⟨⟨24113721106, 52242776064⟩, 15,
    [⟨⟨8920934740, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4460467339, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5358604690, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r81765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24113721106 52242776064 :=
  path (face J) hinv route9r81765 (by decide +kernel)

/-- Row (2,9), `t = 81938 + 177147z`: buyer `24164740882 + 52242776064z`. -/
def route9r81938 : Chain :=
  ⟨⟨24164740882, 52242776064⟩, 15,
    [⟨⟨20114571691, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨558738091, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2234952370, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4469904820, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r81938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24164740882 52242776064 :=
  path (face J) hinv route9r81938 (by decide +kernel)

/-- Row (2,9), `t = 82269 + 177147z`: buyer `24262356754 + 52242776064z`. -/
def route9r82269 : Chain :=
  ⟨⟨24262356754, 52242776064⟩, 15,
    [⟨⟨17951845780, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨560994994, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨631119547, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨5391634834, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r82269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24262356754 52242776064 :=
  path (face J) hinv route9r82269 (by decide +kernel)

/-- Row (2,9), `t = 82326 + 177147z`: buyer `24279166738 + 52242776064z`. -/
def route9r82326 : Chain :=
  ⟨⟨24279166738, 52242776064⟩, 15,
    [⟨⟨21581481547, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨17964283636, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13473212779, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨8982141787, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r82326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24279166738 52242776064 :=
  path (face J) hinv route9r82326 (by decide +kernel)

/-- Row (2,9), `t = 82495 + 177147z`: buyer `24329006866 + 52242776064z`. -/
def route9r82495 : Chain :=
  ⟨⟨24329006866, 52242776064⟩, 15,
    [⟨⟨9000580276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6750435250, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1687608811, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6407639668, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r82495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24329006866 52242776064 :=
  path (face J) hinv route9r82495 (by decide +kernel)

/-- Row (2,9), `t = 82584 + 177147z`: buyer `24355254034 + 52242776064z`. -/
def route9r82584 : Chain :=
  ⟨⟨24355254034, 52242776064⟩, 15,
    [⟨⟨9010290484, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13515435883, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨633536020, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨5412278674, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r82584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24355254034 52242776064 :=
  path (face J) hinv route9r82584 (by decide +kernel)

/-- Row (2,9), `t = 82603 + 177147z`: buyer `24360857362 + 52242776064z`. -/
def route9r82603 : Chain :=
  ⟨⟨24360857362, 52242776064⟩, 15,
    [⟨⟨11406272491, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4506181723, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r82603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24360857362 52242776064 :=
  path (face J) hinv route9r82603 (by decide +kernel)

/-- Row (2,9), `t = 82647 + 177147z`: buyer `24373833490 + 52242776064z`. -/
def route9r82647 : Chain :=
  ⟨⟨24373833490, 52242776064⟩, 15,
    [⟨⟨13525746004, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4508582068, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨66869227, 143327232⟩, false, 16, 16⟩,
     ⟨⟨5416407442, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r82647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24373833490 52242776064 :=
  path (face J) hinv route9r82647 (by decide +kernel)

/-- Row (2,9), `t = 83088 + 177147z`: buyer `24503889682 + 52242776064z`. -/
def route9r83088 : Chain :=
  ⟨⟨24503889682, 52242776064⟩, 15,
    [⟨⟨18130557268, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3824414740, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨141644971, 301989888⟩, false, 25, 25⟩,
     ⟨⟨5445308818, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r83088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24503889682 52242776064 :=
  path (face J) hinv route9r83088 (by decide +kernel)

/-- Row (2,9), `t = 83183 + 177147z`: buyer `24531906322 + 52242776064z`. -/
def route9r83183 : Chain :=
  ⟨⟨24531906322, 52242776064⟩, 15,
    [⟨⟨11486361259, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5105049364, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨18151286923, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r83183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24531906322 52242776064 :=
  path (face J) hinv route9r83183 (by decide +kernel)

/-- Row (2,9), `t = 83255 + 177147z`: buyer `24553139986 + 52242776064z`. -/
def route9r83255 : Chain :=
  ⟨⟨24553139986, 52242776064⟩, 15,
    [⟨⟨12933341227, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13625247988, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨9083498635, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨35482411, 75497472⟩, false, 23, 23⟩,
     ⟨⟨1135437364, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r83255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24553139986 52242776064 :=
  path (face J) hinv route9r83255 (by decide +kernel)

/-- Row (2,9), `t = 83637 + 177147z`: buyer `24665796370 + 52242776064z`. -/
def route9r83637 : Chain :=
  ⟨⟨24665796370, 52242776064⟩, 15,
    [⟨⟨18250352884, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4562588116, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5481288082, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r83637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24665796370 52242776064 :=
  path (face J) hinv route9r83637 (by decide +kernel)

/-- Row (2,9), `t = 83700 + 177147z`: buyer `24684375826 + 52242776064z`. -/
def route9r83700 : Chain :=
  ⟨⟨24684375826, 52242776064⟩, 15,
    [⟨⟨23115501460, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9132049963, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1926291700, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨152372683, 322486272⟩, true, 14, 14⟩,
     ⟨⟨5485416850, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r83700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24684375826 52242776064 :=
  path (face J) hinv route9r83700 (by decide +kernel)

/-- Row (2,9), `t = 83712 + 177147z`: buyer `24687914770 + 52242776064z`. -/
def route9r83712 : Chain :=
  ⟨⟨24687914770, 52242776064⟩, 15,
    [⟨⟨21944813131, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2283339691, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6349771, 13436928⟩, true, 11, 11⟩,
     ⟨⟨76197268, 161243136⟩, false, 13, 13⟩,
     ⟨⟨23118815476, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r83712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24687914770 52242776064 :=
  path (face J) hinv route9r83712 (by decide +kernel)

/-- Row (2,9), `t = 84143 + 177147z`: buyer `24815021842 + 52242776064z`. -/
def route9r84143 : Chain :=
  ⟨⟨24815021842, 52242776064⟩, 15,
    [⟨⟨18360765595, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8714191483, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r84143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24815021842 52242776064 :=
  path (face J) hinv route9r84143 (by decide +kernel)

/-- Row (2,9), `t = 84232 + 177147z`: buyer `24841269010 + 52242776064z`. -/
def route9r84232 : Chain :=
  ⟨⟨24841269010, 52242776064⟩, 15,
    [⟨⟨18380186011, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r84232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24841269010 52242776064 :=
  path (face J) hinv route9r84232 (by decide +kernel)

/-- Row (2,9), `t = 84299 + 177147z`: buyer `24861028114 + 52242776064z`. -/
def route9r84299 : Chain :=
  ⟨⟨24861028114, 52242776064⟩, 15,
    [⟨⟨15520617460, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2455410187, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨9197402923, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17460694450, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5820231547, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r84299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24861028114 52242776064 :=
  path (face J) hinv route9r84299 (by decide +kernel)

/-- Row (2,9), `t = 84425 + 177147z`: buyer `24898187026 + 52242776064z`. -/
def route9r84425 : Chain :=
  ⟨⟨24898187026, 52242776064⟩, 15,
    [⟨⟨8743396267, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2302787476, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4605574987, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r84425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24898187026 52242776064 :=
  path (face J) hinv route9r84425 (by decide +kernel)

/-- Row (2,9), `t = 84456 + 177147z`: buyer `24907329298 + 52242776064z`. -/
def route9r84456 : Chain :=
  ⟨⟨24907329298, 52242776064⟩, 15,
    [⟨⟨18429064372, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7774761556, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5534962066, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r84456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24907329298 52242776064 :=
  path (face J) hinv route9r84456 (by decide +kernel)

/-- Row (2,9), `t = 84783 + 177147z`: buyer `25003765522 + 52242776064z`. -/
def route9r84783 : Chain :=
  ⟨⟨25003765522, 52242776064⟩, 15,
    [⟨⟨22225569355, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨9250209019, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r84783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25003765522 52242776064 :=
  path (face J) hinv route9r84783 (by decide +kernel)

/-- Row (2,9), `t = 84815 + 177147z`: buyer `25013202706 + 52242776064z`. -/
def route9r84815 : Chain :=
  ⟨⟨25013202706, 52242776064⟩, 15,
    [⟨⟨14822638642, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1156712500, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨18507400660, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r84815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25013202706 52242776064 :=
  path (face J) hinv route9r84815 (by decide +kernel)

/-- Row (2,9), `t = 84864 + 177147z`: buyer `25027653394 + 52242776064z`. -/
def route9r84864 : Chain :=
  ⟨⟨25027653394, 52242776064⟩, 15,
    [⟨⟨22246803019, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨51497227, 107495424⟩, true, 14, 14⟩,
     ⟨⟨3472142356, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨18518092948, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13183290676, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r84864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25027653394 52242776064 :=
  path (face J) hinv route9r84864 (by decide +kernel)

/-- Row (2,9), `t = 84907 + 177147z`: buyer `25040334610 + 52242776064z`. -/
def route9r84907 : Chain :=
  ⟨⟨25040334610, 52242776064⟩, 15,
    [⟨⟨18527475700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9263737819, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15632557588, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9263737675, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6947803387, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r84907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25040334610 52242776064 :=
  path (face J) hinv route9r84907 (by decide +kernel)

/-- Row (2,9), `t = 84968 + 177147z`: buyer `25058324242 + 52242776064z`. -/
def route9r84968 : Chain :=
  ⟨⟨25058324242, 52242776064⟩, 15,
    [⟨⟨4949792443, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨10429192306, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨18540786322, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r84968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25058324242 52242776064 :=
  path (face J) hinv route9r84968 (by decide +kernel)

/-- Row (2,9), `t = 85280 + 177147z`: buyer `25150336786 + 52242776064z`. -/
def route9r85280 : Chain :=
  ⟨⟨25150336786, 52242776064⟩, 15,
    [⟨⟨17663885371, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15701231026, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨581527090, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4652216722, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r85280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25150336786 52242776064 :=
  path (face J) hinv route9r85280 (by decide +kernel)

/-- Row (2,9), `t = 85428 + 177147z`: buyer `25193983762 + 52242776064z`. -/
def route9r85428 : Chain :=
  ⟨⟨25193983762, 52242776064⟩, 15,
    [⟨⟨23592720052, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3317726251, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨3495217780, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2330145163, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5598663058, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r85428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25193983762 52242776064 :=
  path (face J) hinv route9r85428 (by decide +kernel)

/-- Row (2,9), `t = 85870 + 177147z`: buyer `25324334866 + 52242776064z`. -/
def route9r85870 : Chain :=
  ⟨⟨25324334866, 52242776064⟩, 15,
    [⟨⟨18737608987, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r85870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25324334866 52242776064 :=
  path (face J) hinv route9r85870 (by decide +kernel)

/-- Row (2,9), `t = 85999 + 177147z`: buyer `25362378514 + 52242776064z`. -/
def route9r85999 : Chain :=
  ⟨⟨25362378514, 52242776064⟩, 15,
    [⟨⟨18765757684, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1319467339, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨109955611, 226492416⟩, false, 23, 23⟩,
     ⟨⟨11875206034, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r85999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25362378514 52242776064 :=
  path (face J) hinv route9r85999 (by decide +kernel)

/-- Row (2,9), `t = 86079 + 177147z`: buyer `25385971474 + 52242776064z`. -/
def route9r86079 : Chain :=
  ⟨⟨25385971474, 52242776064⟩, 15,
    [⟨⟨22565307979, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨742890772, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨9391607092, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15848336971, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨13372034356, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r86079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25385971474 52242776064 :=
  path (face J) hinv route9r86079 (by decide +kernel)

/-- Row (2,9), `t = 86255 + 177147z`: buyer `25437875986 + 52242776064z`. -/
def route9r86255 : Chain :=
  ⟨⟨25437875986, 52242776064⟩, 15,
    [⟨⟨5955277780, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨9410809330, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r86255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25437875986 52242776064 :=
  path (face J) hinv route9r86255 (by decide +kernel)

/-- Row (2,9), `t = 86941 + 177147z`: buyer `25640185618 + 52242776064z`. -/
def route9r86941 : Chain :=
  ⟨⟨25640185618, 52242776064⟩, 15,
    [⟨⟨13505941396, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6002640658, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨14228481556, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9485653780, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨21342722203, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r86941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25640185618 52242776064 :=
  path (face J) hinv route9r86941 (by decide +kernel)

/-- Row (2,9), `t = 87051 + 177147z`: buyer `25672625938 + 52242776064z`. -/
def route9r87051 : Chain :=
  ⟨⟨25672625938, 52242776064⟩, 15,
    [⟨⟨22820111947, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2374413931, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨356564251, 725594112⟩, false, 12, 12⟩,
     ⟨⟨8013647035, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨13523029300, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r87051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25672625938 52242776064 :=
  path (face J) hinv route9r87051 (by decide +kernel)

/-- Row (2,9), `t = 87074 + 177147z`: buyer `25679408914 + 52242776064z`. -/
def route9r87074 : Chain :=
  ⟨⟨25679408914, 52242776064⟩, 15,
    [⟨⟨5072475835, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4007882098, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨16031528596, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9500165074, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r87074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25679408914 52242776064 :=
  path (face J) hinv route9r87074 (by decide +kernel)

/-- Row (2,9), `t = 87545 + 177147z`: buyer `25818312466 + 52242776064z`. -/
def route9r87545 : Chain :=
  ⟨⟨25818312466, 52242776064⟩, 15,
    [⟨⟨12088684027, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10745496370, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨7163664148, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨19103105620, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r87545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25818312466 52242776064 :=
  path (face J) hinv route9r87545 (by decide +kernel)

/-- Row (2,9), `t = 87701 + 177147z`: buyer `25864318738 + 52242776064z`. -/
def route9r87701 : Chain :=
  ⟨⟨25864318738, 52242776064⟩, 15,
    [⟨⟨19137145906, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4036741714, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r87701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25864318738 52242776064 :=
  path (face J) hinv route9r87701 (by decide +kernel)

/-- Row (2,9), `t = 87780 + 177147z`: buyer `25887616786 + 52242776064z`. -/
def route9r87780 : Chain :=
  ⟨⟨25887616786, 52242776064⟩, 15,
    [⟨⟨23011214923, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3591446923, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨299287243, 603979776⟩, true, 26, 26⟩,
     ⟨⟨9577192114, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13636275508, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r87780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25887616786 52242776064 :=
  path (face J) hinv route9r87780 (by decide +kernel)

/-- Row (2,9), `t = 87875 + 177147z`: buyer `25915633426 + 52242776064z`. -/
def route9r87875 : Chain :=
  ⟨⟨25915633426, 52242776064⟩, 15,
    [⟨⟨9587556955, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r87875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25915633426 52242776064 :=
  path (face J) hinv route9r87875 (by decide +kernel)

/-- Row (2,9), `t = 88023 + 177147z`: buyer `25959280402 + 52242776064z`. -/
def route9r88023 : Chain :=
  ⟨⟨25959280402, 52242776064⟩, 15,
    [⟨⟨23074915915, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨53414155, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2400926059, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13674024244, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r88023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25959280402 52242776064 :=
  path (face J) hinv route9r88023 (by decide +kernel)

/-- Row (2,9), `t = 88100 + 177147z`: buyer `25981988626 + 52242776064z`. -/
def route9r88100 : Chain :=
  ⟨⟨25981988626, 52242776064⟩, 15,
    [⟨⟨12165320692, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19224210475, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4561995259, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r88100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25981988626 52242776064 :=
  path (face J) hinv route9r88100 (by decide +kernel)

/-- Row (2,9), `t = 88158 + 177147z`: buyer `25999093522 + 52242776064z`. -/
def route9r88158 : Chain :=
  ⟨⟨25999093522, 52242776064⟩, 15,
    [⟨⟨23110305355, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5410368532, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1803456235, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨21641474827, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4809216619, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r88158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25999093522 52242776064 :=
  path (face J) hinv route9r88158 (by decide +kernel)

/-- Row (2,9), `t = 88196 + 177147z`: buyer `26010300178 + 52242776064z`. -/
def route9r88196 : Chain :=
  ⟨⟨26010300178, 52242776064⟩, 15,
    [⟨⟨18267865147, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1804233547, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2405644795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨14433868756, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r88196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26010300178 52242776064 :=
  path (face J) hinv route9r88196 (by decide +kernel)

/-- Row (2,9), `t = 88244 + 177147z`: buyer `26024455954 + 52242776064z`. -/
def route9r88244 : Chain :=
  ⟨⟨26024455954, 52242776064⟩, 15,
    [⟨⟨15421899826, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨5415646411, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨42309739, 84934656⟩, false, 20, 20⟩,
     ⟨⟨19255632274, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r88244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26024455954 52242776064 :=
  path (face J) hinv route9r88244 (by decide +kernel)

/-- Row (2,9), `t = 88623 + 177147z`: buyer `26136227602 + 52242776064z`. -/
def route9r88623 : Chain :=
  ⟨⟨26136227602, 52242776064⟩, 15,
    [⟨⟨9669166354, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6883615531, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2719453051, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨23232202516, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10877811634, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5808050578, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r88623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26136227602 52242776064 :=
  path (face J) hinv route9r88623 (by decide +kernel)

/-- Row (2,9), `t = 88712 + 177147z`: buyer `26162474770 + 52242776064z`. -/
def route9r88712 : Chain :=
  ⟨⟨26162474770, 52242776064⟩, 15,
    [⟨⟨20671585003, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3629578708, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4083276052, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9678876562, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r88712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26162474770 52242776064 :=
  path (face J) hinv route9r88712 (by decide +kernel)

/-- Row (2,9), `t = 88781 + 177147z`: buyer `26182823698 + 52242776064z`. -/
def route9r88781 : Chain :=
  ⟨⟨26182823698, 52242776064⟩, 15,
    [⟨⟨19372809403, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r88781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26182823698 52242776064 :=
  path (face J) hinv route9r88781 (by decide +kernel)

/-- Row (2,9), `t = 88793 + 177147z`: buyer `26186362642 + 52242776064z`. -/
def route9r88793 : Chain :=
  ⟨⟨26186362642, 52242776064⟩, 15,
    [⟨⟨20690459371, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨24522025906, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨21797356402, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4843856971, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r88793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26186362642 52242776064 :=
  path (face J) hinv route9r88793 (by decide +kernel)

/-- Row (2,9), `t = 88974 + 177147z`: buyer `26239741714 + 52242776064z`. -/
def route9r88974 : Chain :=
  ⟨⟨26239741714, 52242776064⟩, 15,
    [⟨⟨21841788763, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨728881714, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨9707461723, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7280596180, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨5831053714, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r88974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26239741714 52242776064 :=
  path (face J) hinv route9r88974 (by decide +kernel)

/-- Row (2,9), `t = 89118 + 177147z`: buyer `26282209042 + 52242776064z`. -/
def route9r89118 : Chain :=
  ⟨⟨26282209042, 52242776064⟩, 15,
    [⟨⟨14584758859, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2050981714, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨730061362, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨9723172555, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨48069883, 95551488⟩, false, 17, 17⟩,
     ⟨⟨12305890162, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5840490898, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r89118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26282209042 52242776064 :=
  path (face J) hinv route9r89118 (by decide +kernel)

/-- Row (2,9), `t = 89281 + 177147z`: buyer `26330279698 + 52242776064z`. -/
def route9r89281 : Chain :=
  ⟨⟨26330279698, 52242776064⟩, 15,
    [⟨⟨8218931995, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨108355060, 214990848⟩, true, 15, 15⟩,
     ⟨⟨19481912875, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r89281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26330279698 52242776064 :=
  path (face J) hinv route9r89281 (by decide +kernel)

/-- Row (2,9), `t = 89442 + 177147z`: buyer `26377760530 + 52242776064z`. -/
def route9r89442 : Chain :=
  ⟨⟨26377760530, 52242776064⟩, 15,
    [⟨⟨9758522098, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13894458283, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨9262972171, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨13188880306, 26121388032⟩, true, 14, 14⟩,
     ⟨⟨5861724562, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r89442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26377760530 52242776064 :=
  path (face J) hinv route9r89442 (by decide +kernel)

/-- Row (2,9), `t = 89729 + 177147z`: buyer `26462400274 + 52242776064z`. -/
def route9r89729 : Chain :=
  ⟨⟨26462400274, 52242776064⟩, 15,
    [⟨⟨15681422386, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10209259, 20155392⟩, true, 10, 10⟩,
     ⟨⟨19579669588, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r89729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26462400274 52242776064 :=
  path (face J) hinv route9r89729 (by decide +kernel)

/-- Row (2,9), `t = 89784 + 177147z`: buyer `26478620434 + 52242776064z`. -/
def route9r89784 : Chain :=
  ⟨⟨26478620434, 52242776064⟩, 15,
    [⟨⟨19591670971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5884137874, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r89784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26478620434 52242776064 :=
  path (face J) hinv route9r89784 (by decide +kernel)

/-- Row (2,9), `t = 90008 + 177147z`: buyer `26544680722 + 52242776064z`. -/
def route9r90008 : Chain :=
  ⟨⟨26544680722, 52242776064⟩, 15,
    [⟨⟨20973574891, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨16571713492, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨19640549323, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r90008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26544680722 52242776064 :=
  path (face J) hinv route9r90008 (by decide +kernel)

/-- Row (2,9), `t = 90059 + 177147z`: buyer `26559721234 + 52242776064z`. -/
def route9r90059 : Chain :=
  ⟨⟨26559721234, 52242776064⟩, 15,
    [⟨⟨13990305835, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨9825838939, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r90059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26559721234 52242776064 :=
  path (face J) hinv route9r90059 (by decide +kernel)

/-- Row (2,9), `t = 91422 + 177147z`: buyer `26961686290 + 52242776064z`. -/
def route9r91422 : Chain :=
  ⟨⟨26961686290, 52242776064⟩, 15,
    [⟨⟨19949093947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9468027019, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9468027028, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2104005979, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨22442730418, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5991485842, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r91422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26961686290 52242776064 :=
  path (face J) hinv route9r91422 (by decide +kernel)

/-- Row (2,9), `t = 91697 + 177147z`: buyer `27042787090 + 52242776064z`. -/
def route9r91697 : Chain :=
  ⟨⟨27042787090, 52242776064⟩, 15,
    [⟨⟨10004550427, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r91697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27042787090 52242776064 :=
  path (face J) hinv route9r91697 (by decide +kernel)

/-- Row (2,9), `t = 91715 + 177147z`: buyer `27048095506 + 52242776064z`. -/
def route9r91715 : Chain :=
  ⟨⟨27048095506, 52242776064⟩, 15,
    [⟨⟨9498370987, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2501628571, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r91715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27048095506 52242776064 :=
  path (face J) hinv route9r91715 (by decide +kernel)

/-- Row (2,9), `t = 91965 + 177147z`: buyer `27121823506 + 52242776064z`. -/
def route9r91965 : Chain :=
  ⟨⟨27121823506, 52242776064⟩, 15,
    [⟨⟨24108287563, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨20067580315, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r91965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27121823506 52242776064 :=
  path (face J) hinv route9r91965 (by decide +kernel)

/-- Row (2,9), `t = 92637 + 177147z`: buyer `27320004370 + 52242776064z`. -/
def route9r92637 : Chain :=
  ⟨⟨27320004370, 52242776064⟩, 15,
    [⟨⟨22740992308, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5053553803, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3790165195, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨315847099, 603979776⟩, true, 26, 26⟩,
     ⟨⟨6071112082, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r92637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27320004370 52242776064 :=
  path (face J) hinv route9r92637 (by decide +kernel)

/-- Row (2,9), `t = 92871 + 177147z`: buyer `27389013778 + 52242776064z`. -/
def route9r92871 : Chain :=
  ⟨⟨27389013778, 52242776064⟩, 15,
    [⟨⟨25648239700, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7599478420, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1803391858, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2533159387, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6086447506, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r92871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27389013778 52242776064 :=
  path (face J) hinv route9r92871 (by decide +kernel)

/-- Row (2,9), `t = 93047 + 177147z`: buyer `27440918290 + 52242776064z`. -/
def route9r93047 : Chain :=
  ⟨⟨27440918290, 52242776064⟩, 15,
    [⟨⟨10151840116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨79311250, 150994944⟩, false, 24, 24⟩,
     ⟨⟨6424211323, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r93047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27440918290 52242776064 :=
  path (face J) hinv route9r93047 (by decide +kernel)

/-- Row (2,9), `t = 93158 + 177147z`: buyer `27473653522 + 52242776064z`. -/
def route9r93158 : Chain :=
  ⟨⟨27473653522, 52242776064⟩, 15,
    [⟨⟨16280683570, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1607968747, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨20327901202, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r93158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27473653522 52242776064 :=
  path (face J) hinv route9r93158 (by decide +kernel)

/-- Row (2,9), `t = 93430 + 177147z`: buyer `27553869586 + 52242776064z`. -/
def route9r93430 : Chain :=
  ⟨⟨27553869586, 52242776064⟩, 15,
    [⟨⟨10193626747, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7256986228, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r93430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27553869586 52242776064 :=
  path (face J) hinv route9r93430 (by decide +kernel)

/-- Row (2,9), `t = 93603 + 177147z`: buyer `27604889362 + 52242776064z`. -/
def route9r93603 : Chain :=
  ⟨⟨27604889362, 52242776064⟩, 15,
    [⟨⟨24537679435, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨20425003291, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r93603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27604889362 52242776064 :=
  path (face J) hinv route9r93603 (by decide +kernel)

/-- Row (2,9), `t = 94050 + 177147z`: buyer `27736715026 + 52242776064z`. -/
def route9r94050 : Chain :=
  ⟨⟨27736715026, 52242776064⟩, 15,
    [⟨⟨10261270900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2565317620, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6163714450, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r94050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27736715026 52242776064 :=
  path (face J) hinv route9r94050 (by decide +kernel)

/-- Row (2,9), `t = 94278 + 177147z`: buyer `27803954962 + 52242776064z`. -/
def route9r94278 : Chain :=
  ⟨⟨27803954962, 52242776064⟩, 15,
    [⟨⟨7714609867, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7714609876, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2440952596, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨20572292980, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r94278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27803954962 52242776064 :=
  path (face J) hinv route9r94278 (by decide +kernel)

/-- Row (2,9), `t = 94919 + 177147z`: buyer `27992993554 + 52242776064z`. -/
def route9r94919 : Chain :=
  ⟨⟨27992993554, 52242776064⟩, 15,
    [⟨⟨14745280555, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5178040651, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨20712163627, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r94919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27992993554 52242776064 :=
  path (face J) hinv route9r94919 (by decide +kernel)

/-- Row (2,9), `t = 95097 + 177147z`: buyer `28045487890 + 52242776064z`. -/
def route9r95097 : Chain :=
  ⟨⟨28045487890, 52242776064⟩, 15,
    [⟨⟨24929322571, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨7781626603, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨5836220308, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨20751004468, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r95097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28045487890 52242776064 :=
  path (face J) hinv route9r95097 (by decide +kernel)

/-- Row (2,9), `t = 95373 + 177147z`: buyer `28126883602 + 52242776064z`. -/
def route9r95373 : Chain :=
  ⟨⟨28126883602, 52242776064⟩, 15,
    [⟨⟨20811229588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3292401556, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6250418578, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r95373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28126883602 52242776064 :=
  path (face J) hinv route9r95373 (by decide +kernel)

/-- Row (2,9), `t = 95638 + 177147z`: buyer `28205035282 + 52242776064z`. -/
def route9r95638 : Chain :=
  ⟨⟨28205035282, 52242776064⟩, 15,
    [⟨⟨2608631803, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨652157947, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨652157938, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨23477686228, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r95638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28205035282 52242776064 :=
  path (face J) hinv route9r95638 (by decide +kernel)

/-- Row (2,9), `t = 95799 + 177147z`: buyer `28252516114 + 52242776064z`. -/
def route9r95799 : Chain :=
  ⟨⟨28252516114, 52242776064⟩, 15,
    [⟨⟨25113347659, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5226046228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2613023218, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14881983796, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r95799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28252516114 52242776064 :=
  path (face J) hinv route9r95799 (by decide +kernel)

/-- Row (2,9), `t = 95891 + 177147z`: buyer `28279648018 + 52242776064z`. -/
def route9r95891 : Chain :=
  ⟨⟨28279648018, 52242776064⟩, 15,
    [⟨⟨14896275499, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4413711259, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5231065195, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r95891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28279648018 52242776064 :=
  path (face J) hinv route9r95891 (by decide +kernel)

/-- Row (2,9), `t = 95934 + 177147z`: buyer `28292329234 + 52242776064z`. -/
def route9r95934 : Chain :=
  ⟨⟨28292329234, 52242776064⟩, 15,
    [⟨⟨25148737099, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3925058068, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2207845234, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1471896820, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2616705460, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r95934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28292329234 52242776064 :=
  path (face J) hinv route9r95934 (by decide +kernel)

/-- Row (2,9), `t = 96192 + 177147z`: buyer `28368416530 + 52242776064z`. -/
def route9r96192 : Chain :=
  ⟨⟨28368416530, 52242776064⟩, 15,
    [⟨⟨20989941076, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨983903572, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1182017458, 2176782336⟩, true, 12, 12⟩,
     ⟨⟨1660337074, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨6304092562, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r96192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28368416530 52242776064 :=
  path (face J) hinv route9r96192 (by decide +kernel)

/-- Row (2,9), `t = 96735 + 177147z`: buyer `28528553746 + 52242776064z`. -/
def route9r96735 : Chain :=
  ⟨⟨28528553746, 52242776064⟩, 15,
    [⟨⟨25358714443, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3339419131, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1319276692, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨21108427444, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r96735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28528553746 52242776064 :=
  path (face J) hinv route9r96735 (by decide +kernel)

/-- Row (2,9), `t = 96834 + 177147z`: buyer `28557750034 + 52242776064z`. -/
def route9r96834 : Chain :=
  ⟨⟨28557750034, 52242776064⟩, 15,
    [⟨⟨25384666699, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10565014996, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨88141204, 161243136⟩, false, 13, 13⟩,
     ⟨⟨26742694132, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r96834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28557750034 52242776064 :=
  path (face J) hinv route9r96834 (by decide +kernel)

/-- Row (2,9), `t = 96894 + 177147z`: buyer `28575444754 + 52242776064z`. -/
def route9r96894 : Chain :=
  ⟨⟨28575444754, 52242776064⟩, 15,
    [⟨⟨5285780587, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7928670898, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5946502996, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6350098834, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r96894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28575444754 52242776064 :=
  path (face J) hinv route9r96894 (by decide +kernel)

/-- Row (2,9), `t = 97421 + 177147z`: buyer `28730863378 + 52242776064z`. -/
def route9r97421 : Chain :=
  ⟨⟨28730863378, 52242776064⟩, 15,
    [⟨⟨17936536564, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨10629058699, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6726201211, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r97421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28730863378 52242776064 :=
  path (face J) hinv route9r97421 (by decide +kernel)

/-- Row (2,9), `t = 97986 + 177147z`: buyer `28897488658 + 52242776064z`. -/
def route9r97986 : Chain :=
  ⟨⟨28897488658, 52242776064⟩, 15,
    [⟨⟨25686656587, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨12027039508, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨21381404338, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15221722420, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r97986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28897488658 52242776064 :=
  path (face J) hinv route9r97986 (by decide +kernel)

/-- Row (2,9), `t = 98109 + 177147z`: buyer `28933762834 + 52242776064z`. -/
def route9r98109 : Chain :=
  ⟨⟨28933762834, 52242776064⟩, 15,
    [⟨⟨21408243787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨105839092, 191102976⟩, false, 18, 18⟩,
     ⟨⟨6429725074, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r98109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28933762834 52242776064 :=
  path (face J) hinv route9r98109 (by decide +kernel)

/-- Row (2,9), `t = 98472 + 177147z`: buyer `29040815890 + 52242776064z`. -/
def route9r98472 : Chain :=
  ⟨⟨29040815890, 52242776064⟩, 15,
    [⟨⟨25814058571, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨59754763, 107495424⟩, true, 14, 14⟩,
     ⟨⟨6043346443, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5371863220, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨15297219892, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r98472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29040815890 52242776064 :=
  path (face J) hinv route9r98472 (by decide +kernel)

/-- Row (2,9), `t = 98517 + 177147z`: buyer `29054086930 + 52242776064z`. -/
def route9r98517 : Chain :=
  ⟨⟨29054086930, 52242776064⟩, 15,
    [⟨⟨21497272219, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r98517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29054086930 52242776064 :=
  path (face J) hinv route9r98517 (by decide +kernel)

/-- Row (2,9), `t = 99201 + 177147z`: buyer `29255806738 + 52242776064z`. -/
def route9r99201 : Chain :=
  ⟨⟨29255806738, 52242776064⟩, 15,
    [⟨⟨26005161547, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3424547890, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨42278356, 75497472⟩, true, 23, 23⟩,
     ⟨⟨21646525780, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15410466100, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r99201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29255806738 52242776064 :=
  path (face J) hinv route9r99201 (by decide +kernel)

/-- Row (2,9), `t = 99262 + 177147z`: buyer `29273796370 + 52242776064z`. -/
def route9r99262 : Chain :=
  ⟨⟨29273796370, 52242776064⟩, 15,
    [⟨⟨5414959099, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7709971060, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r99262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29273796370 52242776064 :=
  path (face J) hinv route9r99262 (by decide +kernel)

/-- Row (2,9), `t = 99432 + 177147z`: buyer `29323931410 + 52242776064z`. -/
def route9r99432 : Chain :=
  ⟨⟨29323931410, 52242776064⟩, 15,
    [⟨⟨27460179028, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5424232843, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6516429202, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r99432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29323931410 52242776064 :=
  path (face J) hinv route9r99432 (by decide +kernel)

/-- Row (2,9), `t = 100701 + 177147z`: buyer `29698174738 + 52242776064z`. -/
def route9r100701 : Chain :=
  ⟨⟨29698174738, 52242776064⟩, 15,
    [⟨⟨21973836187, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6599594386, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r100701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29698174738 52242776064 :=
  path (face J) hinv route9r100701 (by decide +kernel)

/-- Row (2,9), `t = 101145 + 177147z`: buyer `29829115666 + 52242776064z`. -/
def route9r101145 : Chain :=
  ⟨⟨29829115666, 52242776064⟩, 15,
    [⟨⟨26514769483, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨8276519764, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2758840084, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨387961876, 679477248⟩, false, 23, 23⟩,
     ⟨⟨15712455988, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r101145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29829115666 52242776064 :=
  path (face J) hinv route9r101145 (by decide +kernel)

/-- Row (2,9), `t = 101196 + 177147z`: buyer `29844156178 + 52242776064z`. -/
def route9r101196 : Chain :=
  ⟨⟨29844156178, 52242776064⟩, 15,
    [⟨⟨27947339668, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2620063090, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨5520462130, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6632034706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r101196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29844156178 52242776064 :=
  path (face J) hinv route9r101196 (by decide +kernel)

/-- Row (2,9), `t = 101376 + 177147z`: buyer `29897240338 + 52242776064z`. -/
def route9r101376 : Chain :=
  ⟨⟨29897240338, 52242776064⟩, 15,
    [⟨⟨22121125876, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1968542578, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2765140651, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6643831186, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r101376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29897240338 52242776064 :=
  path (face J) hinv route9r101376 (by decide +kernel)

/-- Row (2,9), `t = 101431 + 177147z`: buyer `29913460498 + 52242776064z`. -/
def route9r101431 : Chain :=
  ⟨⟨29913460498, 52242776064⟩, 15,
    [⟨⟨22133127259, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2074980619, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨7003059796, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r101431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29913460498 52242776064 :=
  path (face J) hinv route9r101431 (by decide +kernel)

/-- Row (2,9), `t = 101609 + 177147z`: buyer `29965954834 + 52242776064z`. -/
def route9r101609 : Chain :=
  ⟨⟨29965954834, 52242776064⟩, 15,
    [⟨⟨17757602866, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨22171968091, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r101609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29965954834 52242776064 :=
  path (face J) hinv route9r101609 (by decide +kernel)

/-- Row (2,9), `t = 101624 + 177147z`: buyer `29970378514 + 52242776064z`. -/
def route9r101624 : Chain :=
  ⟨⟨29970378514, 52242776064⟩, 15,
    [⟨⟨21049154731, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨346488139, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1385952571, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5543810290, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5543810299, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r101624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29970378514 52242776064 :=
  path (face J) hinv route9r101624 (by decide +kernel)

/-- Row (2,9), `t = 101783 + 177147z`: buyer `30017269522 + 52242776064z`. -/
def route9r101783 : Chain :=
  ⟨⟨30017269522, 52242776064⟩, 15,
    [⟨⟨11104968052, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨109802539, 191102976⟩, false, 18, 18⟩,
     ⟨⟨10541043892, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r101783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30017269522 52242776064 :=
  path (face J) hinv route9r101783 (by decide +kernel)

/-- Row (2,9), `t = 102887 + 177147z`: buyer `30342852370 + 52242776064z`. -/
def route9r102887 : Chain :=
  ⟨⟨30342852370, 52242776064⟩, 15,
    [⟨⟨23974599403, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨5327688754, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨394643611, 679477248⟩, true, 23, 23⟩,
     ⟨⟨11225418283, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r102887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30342852370 52242776064 :=
  path (face J) hinv route9r102887 (by decide +kernel)

/-- Row (2,9), `t = 103014 + 177147z`: buyer `30380306194 + 52242776064z`. -/
def route9r103014 : Chain :=
  ⟨⟨30380306194, 52242776064⟩, 15,
    [⟨⟨22478548852, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1404909307, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨18966275506, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨6751179154, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r103014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30380306194 52242776064 :=
  path (face J) hinv route9r103014 (by decide +kernel)

/-- Row (2,9), `t = 103167 + 177147z`: buyer `30425427730 + 52242776064z`. -/
def route9r103167 : Chain :=
  ⟨⟨30425427730, 52242776064⟩, 15,
    [⟨⟨22511934514, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4748611186, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6761206162, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r103167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30425427730 52242776064 :=
  path (face J) hinv route9r103167 (by decide +kernel)

/-- Row (2,9), `t = 103621 + 177147z`: buyer `30559317778 + 52242776064z`. -/
def route9r103621 : Chain :=
  ⟨⟨30559317778, 52242776064⟩, 15,
    [⟨⟨22611000466, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12718687762, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r103621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30559317778 52242776064 :=
  path (face J) hinv route9r103621 (by decide +kernel)

/-- Row (2,9), `t = 103667 + 177147z`: buyer `30572883730 + 52242776064z`. -/
def route9r103667 : Chain :=
  ⟨⟨30572883730, 52242776064⟩, 15,
    [⟨⟨16104235051, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1413814843, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5655259531, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨198817723, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2827629748, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r103667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30572883730 52242776064 :=
  path (face J) hinv route9r103667 (by decide +kernel)

/-- Row (2,9), `t = 103833 + 177147z`: buyer `30621839122 + 52242776064z`. -/
def route9r103833 : Chain :=
  ⟨⟨30621839122, 52242776064⟩, 15,
    [⟨⟨22657260340, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4779266068, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨7168899115, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3186177202, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨6804853138, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r103833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30621839122 52242776064 :=
  path (face J) hinv route9r103833 (by decide +kernel)

/-- Row (2,9), `t = 103922 + 177147z`: buyer `30648086290 + 52242776064z`. -/
def route9r103922 : Chain :=
  ⟨⟨30648086290, 52242776064⟩, 15,
    [⟨⟨6053942971, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨11338340212, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨252247627, 429981696⟩, false, 16, 16⟩,
     ⟨⟨22676680756, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r103922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30648086290 52242776064 :=
  path (face J) hinv route9r103922 (by decide +kernel)

/-- Row (2,9), `t = 103982 + 177147z`: buyer `30665781010 + 52242776064z`. -/
def route9r103982 : Chain :=
  ⟨⟨30665781010, 52242776064⟩, 15,
    [⟨⟨11344886587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3028719115, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3028719124, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8508665035, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1418110795, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨7179186043, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r103982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30665781010 52242776064 :=
  path (face J) hinv route9r103982 (by decide +kernel)

/-- Row (2,9), `t = 104535 + 177147z`: buyer `30828867346 + 52242776064z`. -/
def route9r104535 : Chain :=
  ⟨⟨30828867346, 52242776064⟩, 15,
    [⟨⟨22810441618, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2029884274, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨400964779, 679477248⟩, false, 23, 23⟩,
     ⟨⟨6850859410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r104535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30828867346 52242776064 :=
  path (face J) hinv route9r104535 (by decide +kernel)

/-- Row (2,9), `t = 104670 + 177147z`: buyer `30868680466 + 52242776064z`. -/
def route9r104670 : Chain :=
  ⟨⟨30868680466, 52242776064⟩, 15,
    [⟨⟨2854987444, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨112916980, 191102976⟩, false, 18, 18⟩,
     ⟨⟨6859706770, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r104670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30868680466 52242776064 :=
  path (face J) hinv route9r104670 (by decide +kernel)

/-- Row (2,9), `t = 105713 + 177147z`: buyer `31176273682 + 52242776064z`. -/
def route9r105713 : Chain :=
  ⟨⟨31176273682, 52242776064⟩, 15,
    [⟨⟨18474828850, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨12975462667, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4618707220, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨23067489394, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r105713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31176273682 52242776064 :=
  path (face J) hinv route9r105713 (by decide +kernel)

/-- Row (2,9), `t = 105716 + 177147z`: buyer `31177158418 + 52242776064z`. -/
def route9r105716 : Chain :=
  ⟨⟨31177158418, 52242776064⟩, 15,
    [⟨⟨23068144018, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1216484155, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨769806379, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨21896714827, 36691771392⟩, false, 24, 24⟩], 15⟩

theorem row9r105716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31177158418 52242776064 :=
  path (face J) hinv route9r105716 (by decide +kernel)

/-- Row (2,9), `t = 105762 + 177147z`: buyer `31190724370 + 52242776064z`. -/
def route9r105762 : Chain :=
  ⟨⟨31190724370, 52242776064⟩, 15,
    [⟨⟨27725088331, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3651040306, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨90149140, 150994944⟩, true, 24, 24⟩,
     ⟨⟨2884772692, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16429681972, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r105762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31190724370 52242776064 :=
  path (face J) hinv route9r105762 (by decide +kernel)

/-- Row (2,9), `t = 105805 + 177147z`: buyer `31203405586 + 52242776064z`. -/
def route9r105805 : Chain :=
  ⟨⟨31203405586, 52242776064⟩, 15,
    [⟨⟨23087564434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7305049684, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r105805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31203405586 52242776064 :=
  path (face J) hinv route9r105805 (by decide +kernel)

/-- Row (2,9), `t = 106140 + 177147z`: buyer `31302201106 + 52242776064z`. -/
def route9r106140 : Chain :=
  ⟨⟨31302201106, 52242776064⟩, 15,
    [⟨⟨26055746731, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3256968340, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨5790165940, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r106140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31302201106 52242776064 :=
  path (face J) hinv route9r106140 (by decide +kernel)

/-- Row (2,9), `t = 106250 + 177147z`: buyer `31334641426 + 52242776064z`. -/
def route9r106250 : Chain :=
  ⟨⟨31334641426, 52242776064⟩, 15,
    [⟨⟨8252745067, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8694249778, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨23184666523, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r106250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31334641426 52242776064 :=
  path (face J) hinv route9r106250 (by decide +kernel)

/-- Row (2,9), `t = 106569 + 177147z`: buyer `31428718354 + 52242776064z`. -/
def route9r106569 : Chain :=
  ⟨⟨31428718354, 52242776064⟩, 15,
    [⟨⟨23254274539, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r106569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31428718354 52242776064 :=
  path (face J) hinv route9r106569 (by decide +kernel)

/-- Row (2,9), `t = 106775 + 177147z`: buyer `31489470226 + 52242776064z`. -/
def route9r106775 : Chain :=
  ⟨⟨31489470226, 52242776064⟩, 15,
    [⟨⟨24880569067, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1843005115, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨409556692, 679477248⟩, true, 23, 23⟩,
     ⟨⟨5824806292, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r106775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31489470226 52242776064 :=
  path (face J) hinv route9r106775 (by decide +kernel)

/-- Row (2,9), `t = 107198 + 177147z`: buyer `31614218002 + 52242776064z`. -/
def route9r107198 : Chain :=
  ⟨⟨31614218002, 52242776064⟩, 15,
    [⟨⟨18734351410, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨4934150164, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨23391526708, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r107198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31614218002 52242776064 :=
  path (face J) hinv route9r107198 (by decide +kernel)

/-- Row (2,9), `t = 107253 + 177147z`: buyer `31630438162 + 52242776064z`. -/
def route9r107253 : Chain :=
  ⟨⟨31630438162, 52242776064⟩, 15,
    [⟨⟨23403528091, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7028986258, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r107253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31630438162 52242776064 :=
  path (face J) hinv route9r107253 (by decide +kernel)

/-- Row (2,9), `t = 107798 + 177147z`: buyer `31791165202 + 52242776064z`. -/
def route9r107798 : Chain :=
  ⟨⟨31791165202, 52242776064⟩, 15,
    [⟨⟨16745963563, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨11761225003, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11761225435, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r107798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31791165202 52242776064 :=
  path (face J) hinv route9r107798 (by decide +kernel)

/-- Row (2,9), `t = 108072 + 177147z`: buyer `31871971090 + 52242776064z`. -/
def route9r108072 : Chain :=
  ⟨⟨31871971090, 52242776064⟩, 15,
    [⟨⟨23582239579, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7082660242, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r108072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31871971090 52242776064 :=
  path (face J) hinv route9r108072 (by decide +kernel)

/-- Row (2,9), `t = 108192 + 177147z`: buyer `31907360530 + 52242776064z`. -/
def route9r108192 : Chain :=
  ⟨⟨31907360530, 52242776064⟩, 15,
    [⟨⟨28362098251, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨5902106059, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11804212171, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16807169332, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r108192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31907360530 52242776064 :=
  path (face J) hinv route9r108192 (by decide +kernel)

/-- Row (2,9), `t = 108434 + 177147z`: buyer `31978729234 + 52242776064z`. -/
def route9r108434 : Chain :=
  ⟨⟨31978729234, 52242776064⟩, 15,
    [⟨⟨23661230491, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r108434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31978729234 52242776064 :=
  path (face J) hinv route9r108434 (by decide +kernel)

/-- Row (2,9), `t = 108678 + 177147z`: buyer `32050687762 + 52242776064z`. -/
def route9r108678 : Chain :=
  ⟨⟨32050687762, 52242776064⟩, 15,
    [⟨⟨28489500235, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨65947915, 107495424⟩, true, 14, 14⟩,
     ⟨⟨11857236436, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨234481483, 382205952⟩, false, 19, 19⟩,
     ⟨⟨16882666804, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r108678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32050687762 52242776064 :=
  path (face J) hinv route9r108678 (by decide +kernel)

/-- Row (2,9), `t = 108831 + 177147z`: buyer `32095809298 + 52242776064z`. -/
def route9r108831 : Chain :=
  ⟨⟨32095809298, 52242776064⟩, 15,
    [⟨⟨2968482331, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨26716340980, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r108831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32095809298 52242776064 :=
  path (face J) hinv route9r108831 (by decide +kernel)

/-- Row (2,9), `t = 109207 + 177147z`: buyer `32206696210 + 52242776064z`. -/
def route9r109207 : Chain :=
  ⟨⟨32206696210, 52242776064⟩, 15,
    [⟨⟨30159722836, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8936214292, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1256655124, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨23829904459, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r109207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32206696210 52242776064 :=
  path (face J) hinv route9r109207 (by decide +kernel)

/-- Row (2,9), `t = 109499 + 177147z`: buyer `32292810514 + 52242776064z`. -/
def route9r109499 : Chain :=
  ⟨⟨32292810514, 52242776064⟩, 15,
    [⟨⟨17010204715, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨373337812, 603979776⟩, true, 26, 26⟩,
     ⟨⟨560006740, 905969664⟩, false, 25, 25⟩,
     ⟨⟨13440161746, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r109499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32292810514 52242776064 :=
  path (face J) hinv route9r109499 (by decide +kernel)

/-- Row (2,9), `t = 109566 + 177147z`: buyer `32312569618 + 52242776064z`. -/
def route9r109566 : Chain :=
  ⟨⟨32312569618, 52242776064⟩, 15,
    [⟨⟨23908240756, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15129433522, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨17931180466, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7180571026, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r109566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32312569618 52242776064 :=
  path (face J) hinv route9r109566 (by decide +kernel)

/-- Row (2,9), `t = 110005 + 177147z`: buyer `32442035986 + 52242776064z`. -/
def route9r110005 : Chain :=
  ⟨⟨32442035986, 52242776064⟩, 15,
    [⟨⟨22785078772, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5696269714, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6001008427, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9387163, 15116544⟩, false, 8, 8⟩,
     ⟨⟨8544404539, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r110005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32442035986 52242776064 :=
  path (face J) hinv route9r110005 (by decide +kernel)

/-- Row (2,9), `t = 110072 + 177147z`: buyer `32461795090 + 52242776064z`. -/
def route9r110072 : Chain :=
  ⟨⟨32461795090, 52242776064⟩, 15,
    [⟨⟨24018653467, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r110072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32461795090 52242776064 :=
  path (face J) hinv route9r110072 (by decide +kernel)

/-- Row (2,9), `t = 110109 + 177147z`: buyer `32472706834 + 52242776064z`. -/
def route9r110109 : Chain :=
  ⟨⟨32472706834, 52242776064⟩, 15,
    [⟨⟨28864628299, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨17104964914, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨4276241227, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨950275828, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨24026727124, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r110109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32472706834 52242776064 :=
  path (face J) hinv route9r110109 (by decide +kernel)

/-- Row (2,9), `t = 110842 + 177147z`: buyer `32688877330 + 52242776064z`. -/
def route9r110842 : Chain :=
  ⟨⟨32688877330, 52242776064⟩, 15,
    [⟨⟨24186672820, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18140004658, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4535001172, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7264194994, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨5739610834, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r110842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32688877330 52242776064 :=
  path (face J) hinv route9r110842 (by decide +kernel)

/-- Row (2,9), `t = 110988 + 177147z`: buyer `32731934482 + 52242776064z`. -/
def route9r110988 : Chain :=
  ⟨⟨32731934482, 52242776064⟩, 15,
    [⟨⟨12109265515, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10217192779, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨7273763218, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r110988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32731934482 52242776064 :=
  path (face J) hinv route9r110988 (by decide +kernel)

/-- Row (2,9), `t = 111243 + 177147z`: buyer `32807137042 + 52242776064z`. -/
def route9r111243 : Chain :=
  ⟨⟨32807137042, 52242776064⟩, 15,
    [⟨⟨29161899595, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨32038219, 51018336⟩, false, 5, 5⟩,
     ⟨⟨1280083348, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨12137086900, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r111243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32807137042 52242776064 :=
  path (face J) hinv route9r111243 (by decide +kernel)

/-- Row (2,9), `t = 111265 + 177147z`: buyer `32813625106 + 52242776064z`. -/
def route9r111265 : Chain :=
  ⟨⟨32813625106, 52242776064⟩, 15,
    [⟨⟨24278974354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6481703764, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1707115339, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨11523028843, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r111265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32813625106 52242776064 :=
  path (face J) hinv route9r111265 (by decide +kernel)

/-- Row (2,9), `t = 111747 + 177147z`: buyer `32955772690 + 52242776064z`. -/
def route9r111747 : Chain :=
  ⟨⟨32955772690, 52242776064⟩, 15,
    [⟨⟨29294020171, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6096037492, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12192075028, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨24384150100, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r111747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32955772690 52242776064 :=
  path (face J) hinv route9r111747 (by decide +kernel)

/-- Row (2,9), `t = 112320 + 177147z`: buyer `33124757266 + 52242776064z`. -/
def route9r112320 : Chain :=
  ⟨⟨33124757266, 52242776064⟩, 15,
    [⟨⟨27572830516, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1148867956, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨382955995, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1531823860, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7361057170, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r112320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33124757266 52242776064 :=
  path (face J) hinv route9r112320 (by decide +kernel)

/-- Row (2,9), `t = 113187 + 177147z`: buyer `33380445970 + 52242776064z`. -/
def route9r113187 : Chain :=
  ⟨⟨33380445970, 52242776064⟩, 15,
    [⟨⟨29671507531, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨8791557787, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨23444154100, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨12349184050, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r113187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33380445970 52242776064 :=
  path (face J) hinv route9r113187 (by decide +kernel)

/-- Row (2,9), `t = 113650 + 177147z`: buyer `33516990226 + 52242776064z`. -/
def route9r113650 : Chain :=
  ⟨⟨33516990226, 52242776064⟩, 15,
    [⟨⟨23540053492, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨24799398004, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9698203, 15116544⟩, false, 8, 8⟩,
     ⟨⟨8827520059, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r113650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33516990226 52242776064 :=
  path (face J) hinv route9r113650 (by decide +kernel)

/-- Row (2,9), `t = 113940 + 177147z`: buyer `33602514706 + 52242776064z`. -/
def route9r113940 : Chain :=
  ⟨⟨33602514706, 52242776064⟩, 15,
    [⟨⟨24862677931, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1165438027, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨874078516, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨7467225490, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r113940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33602514706 52242776064 :=
  path (face J) hinv route9r113940 (by decide +kernel)

/-- Row (2,9), `t = 114267 + 177147z`: buyer `33698950930 + 52242776064z`. -/
def route9r114267 : Chain :=
  ⟨⟨33698950930, 52242776064⟩, 15,
    [⟨⟨29954623051, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨31557132820, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨2629761076, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨12467015794, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17750887732, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r114267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33698950930 52242776064 :=
  path (face J) hinv route9r114267 (by decide +kernel)

/-- Row (2,9), `t = 114344 + 177147z`: buyer `33721659154 + 52242776064z`. -/
def route9r114344 : Chain :=
  ⟨⟨33721659154, 52242776064⟩, 15,
    [⟨⟨15789199348, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3118854187, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12475416763, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5920949755, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r114344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33721659154 52242776064 :=
  path (face J) hinv route9r114344 (by decide +kernel)

/-- Row (2,9), `t = 114759 + 177147z`: buyer `33844047634 + 52242776064z`. -/
def route9r114759 : Chain :=
  ⟨⟨33844047634, 52242776064⟩, 15,
    [⟨⟨25041389419, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨940112434, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨7042890772, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨278551828, 429981696⟩, false, 16, 16⟩,
     ⟨⟨7520899474, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r114759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33844047634 52242776064 :=
  path (face J) hinv route9r114759 (by decide +kernel)

/-- Row (2,9), `t = 114825 + 177147z`: buyer `33863511826 + 52242776064z`. -/
def route9r114825 : Chain :=
  ⟨⟨33863511826, 52242776064⟩, 15,
    [⟨⟨30100899403, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3131973748, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨13064626, 20155392⟩, true, 10, 10⟩,
     ⟨⟨2972928340, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨7143084532, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨13378177522, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨12527895538, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r114825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33863511826 52242776064 :=
  path (face J) hinv route9r114825 (by decide +kernel)

/-- Row (2,9), `t = 114876 + 177147z`: buyer `33878552338 + 52242776064z`. -/
def route9r114876 : Chain :=
  ⟨⟨33878552338, 52242776064⟩, 15,
    [⟨⟨6266729908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3133364914, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨440629435, 679477248⟩, false, 23, 23⟩,
     ⟨⟨7528567186, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r114876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33878552338 52242776064 :=
  path (face J) hinv route9r114876 (by decide +kernel)

/-- Row (2,9), `t = 115043 + 177147z`: buyer `33927802642 + 52242776064z`. -/
def route9r115043 : Chain :=
  ⟨⟨33927802642, 52242776064⟩, 15,
    [⟨⟨11914290091, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨784479979, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6275840059, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18827520139, 28991029248⟩, true, 30, 30⟩], 15⟩

theorem row9r115043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33927802642 52242776064 :=
  path (face J) hinv route9r115043 (by decide +kernel)

/-- Row (2,9), `t = 115644 + 177147z`: buyer `34105044754 + 52242776064z`. -/
def route9r115644 : Chain :=
  ⟨⟨34105044754, 52242776064⟩, 15,
    [⟨⟨30315595339, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨14194407691, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11976531499, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨12617251282, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r115644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34105044754 52242776064 :=
  path (face J) hinv route9r115644 (by decide +kernel)

/-- Row (2,9), `t = 115768 + 177147z`: buyer `34141613842 + 52242776064z`. -/
def route9r115768 : Chain :=
  ⟨⟨34141613842, 52242776064⟩, 15,
    [⟨⟨14209627627, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨98677963, 150994944⟩, true, 24, 24⟩,
     ⟨⟨41629771, 63700992⟩, false, 18, 18⟩,
     ⟨⟨3157695028, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r115768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34141613842 52242776064 :=
  path (face J) hinv route9r115768 (by decide +kernel)

/-- Row (2,9), `t = 115884 + 177147z`: buyer `34175823634 + 52242776064z`. -/
def route9r115884 : Chain :=
  ⟨⟨34175823634, 52242776064⟩, 15,
    [⟨⟨12643436116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨83342962, 127401984⟩, false, 19, 19⟩,
     ⟨⟨7594627474, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r115884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34175823634 52242776064 :=
  path (face J) hinv route9r115884 (by decide +kernel)

/-- Row (2,9), `t = 116204 + 177147z`: buyer `34270195474 + 52242776064z`. -/
def route9r116204 : Chain :=
  ⟨⟨34270195474, 52242776064⟩, 15,
    [⟨⟨24069053611, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨792396820, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨25356698452, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r116204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34270195474 52242776064 :=
  path (face J) hinv route9r116204 (by decide +kernel)

/-- Row (2,9), `t = 116213 + 177147z`: buyer `34272849682 + 52242776064z`. -/
def route9r116213 : Chain :=
  ⟨⟨34272849682, 52242776064⟩, 15,
    [⟨⟨9026594155, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨25358662315, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r116213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34272849682 52242776064 :=
  path (face J) hinv route9r116213 (by decide +kernel)

/-- Row (2,9), `t = 116477 + 177147z`: buyer `34350706450 + 52242776064z`. -/
def route9r116477 : Chain :=
  ⟨⟨34350706450, 52242776064⟩, 15,
    [⟨⟨6785324731, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4765550347, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨25416268948, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r116477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34350706450 52242776064 :=
  path (face J) hinv route9r116477 (by decide +kernel)

/-- Row (2,9), `t = 116486 + 177147z`: buyer `34353360658 + 52242776064z`. -/
def route9r116486 : Chain :=
  ⟨⟨34353360658, 52242776064⟩, 15,
    [⟨⟨25418232811, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r116486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34353360658 52242776064 :=
  path (face J) hinv route9r116486 (by decide +kernel)

/-- Row (2,9), `t = 116703 + 177147z`: buyer `34417356562 + 52242776064z`. -/
def route9r116703 : Chain :=
  ⟨⟨34417356562, 52242776064⟩, 15,
    [⟨⟨12732791860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2549433844, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨9064653652, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨283270420, 429981696⟩, false, 16, 16⟩,
     ⟨⟨7648301458, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r116703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34417356562 52242776064 :=
  path (face J) hinv route9r116703 (by decide +kernel)

/-- Row (2,9), `t = 116805 + 177147z`: buyer `34447437586 + 52242776064z`. -/
def route9r116805 : Chain :=
  ⟨⟨34447437586, 52242776064⟩, 15,
    [⟨⟨30619944523, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨448028434, 679477248⟩, false, 23, 23⟩,
     ⟨⟨28673816788, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3024192052, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨25487840827, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r116805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34447437586 52242776064 :=
  path (face J) hinv route9r116805 (by decide +kernel)

/-- Row (2,9), `t = 117090 + 177147z`: buyer `34531487506 + 52242776064z`. -/
def route9r117090 : Chain :=
  ⟨⟨34531487506, 52242776064⟩, 15,
    [⟨⟨25550029810, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14371891732, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨126315451, 191102976⟩, false, 18, 18⟩,
     ⟨⟨7673663890, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r117090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34531487506 52242776064 :=
  path (face J) hinv route9r117090 (by decide +kernel)

/-- Row (2,9), `t = 117104 + 177147z`: buyer `34535616274 + 52242776064z`. -/
def route9r117104 : Chain :=
  ⟨⟨34535616274, 52242776064⟩, 15,
    [⟨⟨21560415220, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3410925067, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨9582406804, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1597067794, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨8085155707, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r117104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34535616274 52242776064 :=
  path (face J) hinv route9r117104 (by decide +kernel)

/-- Row (2,9), `t = 117761 + 177147z`: buyer `34729373458 + 52242776064z`. -/
def route9r117761 : Chain :=
  ⟨⟨34729373458, 52242776064⟩, 15,
    [⟨⟨18293661739, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4818083698, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2710172107, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨6424111666, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r117761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34729373458 52242776064 :=
  path (face J) hinv route9r117761 (by decide +kernel)

/-- Row (2,9), `t = 117989 + 177147z`: buyer `34796613394 + 52242776064z`. -/
def route9r117989 : Chain :=
  ⟨⟨34796613394, 52242776064⟩, 15,
    [⟨⟨25746197851, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6109693435, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r117989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34796613394 52242776064 :=
  path (face J) hinv route9r117989 (by decide +kernel)

/-- Row (2,9), `t = 118157 + 177147z`: buyer `34846158610 + 52242776064z`. -/
def route9r118157 : Chain :=
  ⟨⟨34846158610, 52242776064⟩, 15,
    [⟨⟨9177589099, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨34029451, 51018336⟩, false, 5, 5⟩,
     ⟨⟨2719285588, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨12891428308, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r118157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34846158610 52242776064 :=
  path (face J) hinv route9r118157 (by decide +kernel)

/-- Row (2,9), `t = 118241 + 177147z`: buyer `34870931218 + 52242776064z`. -/
def route9r118241 : Chain :=
  ⟨⟨34870931218, 52242776064⟩, 15,
    [⟨⟨29026334251, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨510228532, 764411904⟩, true, 20, 20⟩,
     ⟨⟨6450296500, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r118241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34870931218 52242776064 :=
  path (face J) hinv route9r118241 (by decide +kernel)

/-- Row (2,9), `t = 118404 + 177147z`: buyer `34919001874 + 52242776064z`. -/
def route9r118404 : Chain :=
  ⟨⟨34919001874, 52242776064⟩, 15,
    [⟨⟨19377565300, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3229594219, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12918376882, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨287399188, 429981696⟩, false, 16, 16⟩,
     ⟨⟨7759778194, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r118404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34919001874 52242776064 :=
  path (face J) hinv route9r118404 (by decide +kernel)

/-- Row (2,9), `t = 118430 + 177147z`: buyer `34926669586 + 52242776064z`. -/
def route9r118430 : Chain :=
  ⟨⟨34926669586, 52242776064⟩, 15,
    [⟨⟨20697285682, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10902273940, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12921213556, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r118430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34926669586 52242776064 :=
  path (face J) hinv route9r118430 (by decide +kernel)

/-- Row (2,9), `t = 118575 + 177147z`: buyer `34969431826 + 52242776064z`. -/
def route9r118575 : Chain :=
  ⟨⟨34969431826, 52242776064⟩, 15,
    [⟨⟨25874067124, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4851387595, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1212846859, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7770984850, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r118575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34969431826 52242776064 :=
  path (face J) hinv route9r118575 (by decide +kernel)

/-- Row (2,9), `t = 118670 + 177147z`: buyer `34997448466 + 52242776064z`. -/
def route9r118670 : Chain :=
  ⟨⟨34997448466, 52242776064⟩, 15,
    [⟨⟨25894796779, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r118670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34997448466 52242776064 :=
  path (face J) hinv route9r118670 (by decide +kernel)

/-- Row (2,9), `t = 118845 + 177147z`: buyer `35049058066 + 52242776064z`. -/
def route9r118845 : Chain :=
  ⟨⟨35049058066, 52242776064⟩, 15,
    [⟨⟨25932982996, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12966491602, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8205357844, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨7788679570, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r118845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35049058066 52242776064 :=
  path (face J) hinv route9r118845 (by decide +kernel)

/-- Row (2,9), `t = 118934 + 177147z`: buyer `35075305234 + 52242776064z`. -/
def route9r118934 : Chain :=
  ⟨⟨35075305234, 52242776064⟩, 15,
    [⟨⟨32846010571, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2737167499, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨25952403412, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r118934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35075305234 52242776064 :=
  path (face J) hinv route9r118934 (by decide +kernel)

/-- Row (2,9), `t = 119170 + 177147z`: buyer `35144904466 + 52242776064z`. -/
def route9r119170 : Chain :=
  ⟨⟨35144904466, 52242776064⟩, 15,
    [⟨⟨26003900251, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r119170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35144904466 52242776064 :=
  path (face J) hinv route9r119170 (by decide +kernel)

/-- Row (2,9), `t = 119394 + 177147z`: buyer `35210964754 + 52242776064z`. -/
def route9r119394 : Chain :=
  ⟨⟨35210964754, 52242776064⟩, 15,
    [⟨⟨26052778612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9769791988, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨21982031794, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨7824658834, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r119394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35210964754 52242776064 :=
  path (face J) hinv route9r119394 (by decide +kernel)

/-- Row (2,9), `t = 119673 + 177147z`: buyer `35293245202 + 52242776064z`. -/
def route9r119673 : Chain :=
  ⟨⟨35293245202, 52242776064⟩, 15,
    [⟨⟨26113658347, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7842943378, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r119673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35293245202 52242776064 :=
  path (face J) hinv route9r119673 (by decide +kernel)

/-- Row (2,9), `t = 119753 + 177147z`: buyer `35316838162 + 52242776064z`. -/
def route9r119753 : Chain :=
  ⟨⟨35316838162, 52242776064⟩, 15,
    [⟨⟨20928496690, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨19598336020, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨9799168114, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨26131114900, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r119753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35316838162 52242776064 :=
  path (face J) hinv route9r119753 (by decide +kernel)

/-- Row (2,9), `t = 119989 + 177147z`: buyer `35386437394 + 52242776064z`. -/
def route9r119989 : Chain :=
  ⟨⟨35386437394, 52242776064⟩, 15,
    [⟨⟨18639769492, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6213256498, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨26182611739, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r119989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35386437394 52242776064 :=
  path (face J) hinv route9r119989 (by decide +kernel)

/-- Row (2,9), `t = 119991 + 177147z`: buyer `35387027218 + 52242776064z`. -/
def route9r119991 : Chain :=
  ⟨⟨35387027218, 52242776064⟩, 15,
    [⟨⟨31455135307, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨13091524075, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r119991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35387027218 52242776064 :=
  path (face J) hinv route9r119991 (by decide +kernel)

/-- Row (2,9), `t = 120213 + 177147z`: buyer `35452497682 + 52242776064z`. -/
def route9r120213 : Chain :=
  ⟨⟨35452497682, 52242776064⟩, 15,
    [⟨⟨26231490100, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1037475604, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨13115744434, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6557872276, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7878332818, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r120213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35452497682 52242776064 :=
  path (face J) hinv route9r120213 (by decide +kernel)

/-- Row (2,9), `t = 120469 + 177147z`: buyer `35527995154 + 52242776064z`. -/
def route9r120469 : Chain :=
  ⟨⟨35527995154, 52242776064⟩, 15,
    [⟨⟨1642959442, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9857756683, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨19715513266, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨22179952468, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r120469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35527995154 52242776064 :=
  path (face J) hinv route9r120469 (by decide +kernel)

/-- Row (2,9), `t = 120535 + 177147z`: buyer `35547459346 + 52242776064z`. -/
def route9r120535 : Chain :=
  ⟨⟨35547459346, 52242776064⟩, 15,
    [⟨⟨33288155803, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨18724587634, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨26301752731, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r120535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35547459346 52242776064 :=
  path (face J) hinv route9r120535 (by decide +kernel)

/-- Row (2,9), `t = 120578 + 177147z`: buyer `35560140562 + 52242776064z`. -/
def route9r120578 : Chain :=
  ⟨⟨35560140562, 52242776064⟩, 15,
    [⟨⟨24975023275, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨65039122, 95551488⟩, true, 17, 17⟩,
     ⟨⟨329260564, 483729408⟩, false, 13, 13⟩,
     ⟨⟨8325007867, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨26311135627, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r120578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35560140562 52242776064 :=
  path (face J) hinv route9r120578 (by decide +kernel)

/-- Row (2,9), `t = 120920 + 177147z`: buyer `35661000466 + 52242776064z`. -/
def route9r120920 : Chain :=
  ⟨⟨35661000466, 52242776064⟩, 15,
    [⟨⟨18784395307, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1320777748, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨6596440372, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3298220299, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13192881202, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r120920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35661000466 52242776064 :=
  path (face J) hinv route9r120920 (by decide +kernel)

/-- Row (2,9), `t = 121923 + 177147z`: buyer `35956797202 + 52242776064z`. -/
def route9r121923 : Chain :=
  ⟨⟨35956797202, 52242776064⟩, 15,
    [⟨⟨13302311986, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3325577995, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨19953467947, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2494183483, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨26604623764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7990399378, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r121923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35956797202 52242776064 :=
  path (face J) hinv route9r121923 (by decide +kernel)

/-- Row (2,9), `t = 122086 + 177147z`: buyer `36004867858 + 52242776064z`. -/
def route9r122086 : Chain :=
  ⟨⟨36004867858, 52242776064⟩, 15,
    [⟨⟨11238830875, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨13320095851, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r122086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36004867858 52242776064 :=
  path (face J) hinv route9r122086 (by decide +kernel)

/-- Row (2,9), `t = 122274 + 177147z`: buyer `36060311314 + 52242776064z`. -/
def route9r122274 : Chain :=
  ⟨⟨36060311314, 52242776064⟩, 15,
    [⟨⟨26681214610, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3335151826, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨8013402514, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r122274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36060311314 52242776064 :=
  path (face J) hinv route9r122274 (by decide +kernel)

/-- Row (2,9), `t = 122607 + 177147z`: buyer `36158517010 + 52242776064z`. -/
def route9r122607 : Chain :=
  ⟨⟨36158517010, 52242776064⟩, 15,
    [⟨⟨33860376244, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15049056178, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1672117300, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨35311051, 51018336⟩, true, 5, 5⟩,
     ⟨⟨8035226002, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r122607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36158517010 52242776064 :=
  path (face J) hinv route9r122607 (by decide +kernel)

/-- Row (2,9), `t = 122742 + 177147z`: buyer `36198330130 + 52242776064z`. -/
def route9r122742 : Chain :=
  ⟨⟨36198330130, 52242776064⟩, 15,
    [⟨⟨13391667730, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8474414770, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨99309547, 143327232⟩, false, 16, 16⟩,
     ⟨⟨8044073362, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r122742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36198330130 52242776064 :=
  path (face J) hinv route9r122742 (by decide +kernel)

/-- Row (2,9), `t = 122946 + 177147z`: buyer `36258492178 + 52242776064z`. -/
def route9r122946 : Chain :=
  ⟨⟨36258492178, 52242776064⟩, 15,
    [⟨⟨26827849675, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22635998164, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r122946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36258492178 52242776064 :=
  path (face J) hinv route9r122946 (by decide +kernel)

/-- Row (2,9), `t = 123066 + 177147z`: buyer `36293881618 + 52242776064z`. -/
def route9r123066 : Chain :=
  ⟨⟨36293881618, 52242776064⟩, 15,
    [⟨⟨33987137428, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3186294130, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨708065362, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨3356754283, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8065307026, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r123066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36293881618 52242776064 :=
  path (face J) hinv route9r123066 (by decide +kernel)

/-- Row (2,9), `t = 123344 + 177147z`: buyer `36375867154 + 52242776064z`. -/
def route9r123344 : Chain :=
  ⟨⟨36375867154, 52242776064⟩, 15,
    [⟨⟨21556069426, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2523252754, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨13457348020, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r123344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36375867154 52242776064 :=
  path (face J) hinv route9r123344 (by decide +kernel)

/-- Row (2,9), `t = 123492 + 177147z`: buyer `36419514130 + 52242776064z`. -/
def route9r123492 : Chain :=
  ⟨⟨36419514130, 52242776064⟩, 15,
    [⟨⟨32372901451, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6736747483, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11368261396, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11368261684, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨3789420562, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨26946990667, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r123492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36419514130 52242776064 :=
  path (face J) hinv route9r123492 (by decide +kernel)

/-- Row (2,9), `t = 123561 + 177147z`: buyer `36439863058 + 52242776064z`. -/
def route9r123561 : Chain :=
  ⟨⟨36439863058, 52242776064⟩, 15,
    [⟨⟨13481023474, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨199944379, 286654464⟩, true, 17, 17⟩,
     ⟨⟨10110767572, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3370255858, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6398220052, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨210640987, 301989888⟩, true, 25, 25⟩,
     ⟨⟨8097747346, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r123561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36439863058 52242776064 :=
  path (face J) hinv route9r123561 (by decide +kernel)

/-- Row (2,9), `t = 123848 + 177147z`: buyer `36524502802 + 52242776064z`. -/
def route9r123848 : Chain :=
  ⟨⟨36524502802, 52242776064⟩, 15,
    [⟨⟨7214716603, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨8550775252, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨27024672340, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r123848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36524502802 52242776064 :=
  path (face J) hinv route9r123848 (by decide +kernel)

/-- Row (2,9), `t = 123903 + 177147z`: buyer `36540722962 + 52242776064z`. -/
def route9r123903 : Chain :=
  ⟨⟨36540722962, 52242776064⟩, 15,
    [⟨⟨27036673723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17109145108, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6415929172, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨27036672724, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8120160658, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r123903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36540722962 52242776064 :=
  path (face J) hinv route9r123903 (by decide +kernel)

/-- Row (2,9), `t = 124380 + 177147z`: buyer `36681395986 + 52242776064z`. -/
def route9r124380 : Chain :=
  ⟨⟨36681395986, 52242776064⟩, 15,
    [⟨⟨13570379218, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6113566027, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨14491415764, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3816669106, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨8151421330, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r124380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36681395986 52242776064 :=
  path (face J) hinv route9r124380 (by decide +kernel)

/-- Row (2,9), `t = 124716 + 177147z`: buyer `36780486418 + 52242776064z`. -/
def route9r124716 : Chain :=
  ⟨⟨36780486418, 52242776064⟩, 15,
    [⟨⟨32693765707, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨6803518834, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6803518987, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨19374083380, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r124716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36780486418 52242776064 :=
  path (face J) hinv route9r124716 (by decide +kernel)

/-- Row (2,9), `t = 124736 + 177147z`: buyer `36786384658 + 52242776064z`. -/
def route9r124736 : Chain :=
  ⟨⟨36786384658, 52242776064⟩, 15,
    [⟨⟨17224169131, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13609220050, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r124736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36786384658 52242776064 :=
  path (face J) hinv route9r124736 (by decide +kernel)

/-- Row (2,9), `t = 125093 + 177147z`: buyer `36891668242 + 52242776064z`. -/
def route9r125093 : Chain :=
  ⟨⟨36891668242, 52242776064⟩, 15,
    [⟨⟨25910197723, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4318366267, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨4858162066, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨27296339986, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r125093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36891668242 52242776064 :=
  path (face J) hinv route9r125093 (by decide +kernel)

/-- Row (2,9), `t = 125405 + 177147z`: buyer `36983680786 + 52242776064z`. -/
def route9r125405 : Chain :=
  ⟨⟨36983680786, 52242776064⟩, 15,
    [⟨⟨8658273691, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23088729844, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨6841105138, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r125405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36983680786 52242776064 :=
  path (face J) hinv route9r125405 (by decide +kernel)

/-- Row (2,9), `t = 125541 + 177147z`: buyer `37023788818 + 52242776064z`. -/
def route9r125541 : Chain :=
  ⟨⟨37023788818, 52242776064⟩, 15,
    [⟨⟨27394096699, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1028438578, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨14626682002, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨8227508626, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r125541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37023788818 52242776064 :=
  path (face J) hinv route9r125541 (by decide +kernel)

/-- Row (2,9), `t = 126176 + 177147z`: buyer `37211057938 + 52242776064z`. -/
def route9r126176 : Chain :=
  ⟨⟨37211057938, 52242776064⟩, 15,
    [⟨⟨9800443243, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨27532658107, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r126176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37211057938 52242776064 :=
  path (face J) hinv route9r126176 (by decide +kernel)

/-- Row (2,9), `t = 126454 + 177147z`: buyer `37293043474 + 52242776064z`. -/
def route9r126454 : Chain :=
  ⟨⟨37293043474, 52242776064⟩, 15,
    [⟨⟨19644072283, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨17461397467, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨97117300, 136048896⟩, true, 8, 8⟩,
     ⟨⟨5173747435, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨13796659819, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r126454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37293043474 52242776064 :=
  path (face J) hinv route9r126454 (by decide +kernel)

/-- Row (2,9), `t = 126722 + 177147z`: buyer `37372079890 + 52242776064z`. -/
def route9r126722 : Chain :=
  ⟨⟨37372079890, 52242776064⟩, 15,
    [⟨⟨14764278475, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4374601003, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3456474868, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨27651799099, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r126722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37372079890 52242776064 :=
  path (face J) hinv route9r126722 (by decide +kernel)

/-- Row (2,9), `t = 126819 + 177147z`: buyer `37400686354 + 52242776064z`. -/
def route9r126819 : Chain :=
  ⟨⟨37400686354, 52242776064⟩, 15,
    [⟨⟨13836482587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8311263634, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r126819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37400686354 52242776064 :=
  path (face J) hinv route9r126819 (by decide +kernel)

/-- Row (2,9), `t = 127035 + 177147z`: buyer `37464387346 + 52242776064z`. -/
def route9r127035 : Chain :=
  ⟨⟨37464387346, 52242776064⟩, 15,
    [⟨⟨27720097876, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22840651, 31850496⟩, false, 17, 17⟩,
     ⟨⟨231261643, 322486272⟩, true, 14, 14⟩,
     ⟨⟨8325419410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r127035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37464387346 52242776064 :=
  path (face J) hinv route9r127035 (by decide +kernel)

/-- Row (2,9), `t = 127166 + 177147z`: buyer `37503020818 + 52242776064z`. -/
def route9r127166 : Chain :=
  ⟨⟨37503020818, 52242776064⟩, 15,
    [⟨⟨13874341492, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20811512242, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5202878059, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r127166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37503020818 52242776064 :=
  path (face J) hinv route9r127166 (by decide +kernel)

/-- Row (2,9), `t = 127638 + 177147z`: buyer `37642219282 + 52242776064z`. -/
def route9r127638 : Chain :=
  ⟨⟨37642219282, 52242776064⟩, 15,
    [⟨⟨13925838331, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13925838322, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨27851676724, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8364937618, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r127638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37642219282 52242776064 :=
  path (face J) hinv route9r127638 (by decide +kernel)

/-- Row (2,9), `t = 127724 + 177147z`: buyer `37667581714 + 52242776064z`. -/
def route9r127724 : Chain :=
  ⟨⟨37667581714, 52242776064⟩, 15,
    [⟨⟨19841359915, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨10451415700, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4409191090, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨13935221227, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r127724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37667581714 52242776064 :=
  path (face J) hinv route9r127724 (by decide +kernel)

/-- Row (2,9), `t = 127842 + 177147z`: buyer `37702381330 + 52242776064z`. -/
def route9r127842 : Chain :=
  ⟨⟨37702381330, 52242776064⟩, 15,
    [⟨⟨22342151899, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨27896190868, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15691607371, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨17653058290, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r127842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37702381330 52242776064 :=
  path (face J) hinv route9r127842 (by decide +kernel)

/-- Row (2,9), `t = 128314 + 177147z`: buyer `37841579794 + 52242776064z`. -/
def route9r128314 : Chain :=
  ⟨⟨37841579794, 52242776064⟩, 15,
    [⟨⟨13288675483, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨27999184555, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r128314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37841579794 52242776064 :=
  path (face J) hinv route9r128314 (by decide +kernel)

/-- Row (2,9), `t = 128581 + 177147z`: buyer `37920321298 + 52242776064z`. -/
def route9r128581 : Chain :=
  ⟨⟨37920321298, 52242776064⟩, 15,
    [⟨⟨28057445812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11836734994, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1777515067, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨25280214283, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨15782313268, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r128581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37920321298 52242776064 :=
  path (face J) hinv route9r128581 (by decide +kernel)

/-- Row (2,9), `t = 128645 + 177147z`: buyer `37939195666 + 52242776064z`. -/
def route9r128645 : Chain :=
  ⟨⟨37939195666, 52242776064⟩, 15,
    [⟨⟨29976648427, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2220492475, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨117096283, 161243136⟩, true, 13, 13⟩,
     ⟨⟨1480328308, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨7017852763, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r128645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37939195666 52242776064 :=
  path (face J) hinv route9r128645 (by decide +kernel)

/-- Row (2,9), `t = 128727 + 177147z`: buyer `37963378450 + 52242776064z`. -/
def route9r128727 : Chain :=
  ⟨⟨37963378450, 52242776064⟩, 15,
    [⟨⟨14044652011, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8436306322, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r128727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37963378450 52242776064 :=
  path (face J) hinv route9r128727 (by decide +kernel)

/-- Row (2,9), `t = 128988 + 177147z`: buyer `38040350482 + 52242776064z`. -/
def route9r128988 : Chain :=
  ⟨⟨38040350482, 52242776064⟩, 15,
    [⟨⟨14073128020, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨219892555, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3339619147, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨8453411218, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r128988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38040350482 52242776064 :=
  path (face J) hinv route9r128988 (by decide +kernel)

/-- Row (2,9), `t = 129092 + 177147z`: buyer `38071021330 + 52242776064z`. -/
def route9r129092 : Chain :=
  ⟨⟨38071021330, 52242776064⟩, 15,
    [⟨⟨10026935659, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨14084474779, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r129092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38071021330 52242776064 :=
  path (face J) hinv route9r129092 (by decide +kernel)

/-- Row (2,9), `t = 129182 + 177147z`: buyer `38097563410 + 52242776064z`. -/
def route9r129182 : Chain :=
  ⟨⟨38097563410, 52242776064⟩, 15,
    [⟨⟨20067852331, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3523573522, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15856080850, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r129182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38097563410 52242776064 :=
  path (face J) hinv route9r129182 (by decide +kernel)

/-- Row (2,9), `t = 129216 + 177147z`: buyer `38107590418 + 52242776064z`. -/
def route9r129216 : Chain :=
  ⟨⟨38107590418, 52242776064⟩, 15,
    [⟨⟨33873413707, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10573502635, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨21147004756, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨247816459, 339738624⟩, true, 22, 22⟩,
     ⟨⟨28196007220, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r129216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38107590418 52242776064 :=
  path (face J) hinv route9r129216 (by decide +kernel)

/-- Row (2,9), `t = 129360 + 177147z`: buyer `38150057746 + 52242776064z`. -/
def route9r129360 : Chain :=
  ⟨⟨38150057746, 52242776064⟩, 15,
    [⟨⟨33911162443, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨28227429019, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r129360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38150057746 52242776064 :=
  path (face J) hinv route9r129360 (by decide +kernel)

/-- Row (2,9), `t = 129365 + 177147z`: buyer `38151532306 + 52242776064z`. -/
def route9r129365 : Chain :=
  ⟨⟨38151532306, 52242776064⟩, 15,
    [⟨⟨22608315442, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨7939271188, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨5652078868, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨14114260027, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r129365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38151532306 52242776064 :=
  path (face J) hinv route9r129365 (by decide +kernel)

/-- Row (2,9), `t = 129807 + 177147z`: buyer `38281883410 + 52242776064z`. -/
def route9r129807 : Chain :=
  ⟨⟨38281883410, 52242776064⟩, 15,
    [⟨⟨14162483764, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10621862740, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨11949595570, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8507085202, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r129807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38281883410 52242776064 :=
  path (face J) hinv route9r129807 (by decide +kernel)

/-- Row (2,9), `t = 129860 + 177147z`: buyer `38297513746 + 52242776064z`. -/
def route9r129860 : Chain :=
  ⟨⟨38297513746, 52242776064⟩, 15,
    [⟨⟨30259763947, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨6724391986, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨10626199723, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1418426443, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨28336532491, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r129860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38297513746 52242776064 :=
  path (face J) hinv route9r129860 (by decide +kernel)

/-- Row (2,9), `t = 130035 + 177147z`: buyer `38349123346 + 52242776064z`. -/
def route9r130035 : Chain :=
  ⟨⟨38349123346, 52242776064⟩, 15,
    [⟨⟨34088109643, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1597880116, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨7093679572, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28374718708, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r130035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38349123346 52242776064 :=
  path (face J) hinv route9r130035 (by decide +kernel)

/-- Row (2,9), `t = 130342 + 177147z`: buyer `38439661330 + 52242776064z`. -/
def route9r130342 : Chain :=
  ⟨⟨38439661330, 52242776064⟩, 15,
    [⟨⟨31996921771, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4499567092, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1898254891, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨7110427060, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r130342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38439661330 52242776064 :=
  path (face J) hinv route9r130342 (by decide +kernel)

/-- Row (2,9), `t = 130464 + 177147z`: buyer `38475640594 + 52242776064z`. -/
def route9r130464 : Chain :=
  ⟨⟨38475640594, 52242776064⟩, 15,
    [⟨⟨28468329490, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18015114772, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨14234164363, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8550142354, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r130464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38475640594 52242776064 :=
  path (face J) hinv route9r130464 (by decide +kernel)

/-- Row (2,9), `t = 130590 + 177147z`: buyer `38512799506 + 52242776064z`. -/
def route9r130590 : Chain :=
  ⟨⟨38512799506, 52242776064⟩, 15,
    [⟨⟨28495823563, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20286577522, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨8558399890, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r130590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38512799506 52242776064 :=
  path (face J) hinv route9r130590 (by decide +kernel)

/-- Row (2,9), `t = 130791 + 177147z`: buyer `38572076818 + 52242776064z`. -/
def route9r130791 : Chain :=
  ⟨⟨38572076818, 52242776064⟩, 15,
    [⟨⟨34286290507, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨3567460402, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨32107143700, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20317801780, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r130791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38572076818 52242776064 :=
  path (face J) hinv route9r130791 (by decide +kernel)

/-- Row (2,9), `t = 130854 + 177147z`: buyer `38590656274 + 52242776064z`. -/
def route9r130854 : Chain :=
  ⟨⟨38590656274, 52242776064⟩, 15,
    [⟨⟨34302805579, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10163794267, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨12045978388, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨28553430196, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r130854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38590656274 52242776064 :=
  path (face J) hinv route9r130854 (by decide +kernel)

/-- Row (2,9), `t = 131007 + 177147z`: buyer `38635777810 + 52242776064z`. -/
def route9r131007 : Chain :=
  ⟨⟨38635777810, 52242776064⟩, 15,
    [⟨⟨18090094411, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1507507867, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨28586815858, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r131007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38635777810 52242776064 :=
  path (face J) hinv route9r131007 (by decide +kernel)

/-- Row (2,9), `t = 131355 + 177147z`: buyer `38738407186 + 52242776064z`. -/
def route9r131355 : Chain :=
  ⟨⟨38738407186, 52242776064⟩, 15,
    [⟨⟨36276295348, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨24184196884, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7165687924, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8608534930, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r131355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38738407186 52242776064 :=
  path (face J) hinv route9r131355 (by decide +kernel)

/-- Row (2,9), `t = 131369 + 177147z`: buyer `38742535954 + 52242776064z`. -/
def route9r131369 : Chain :=
  ⟨⟨38742535954, 52242776064⟩, 15,
    [⟨⟨20407590955, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7166451691, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r131369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38742535954 52242776064 :=
  path (face J) hinv route9r131369 (by decide +kernel)

/-- Row (2,9), `t = 131817 + 177147z`: buyer `38874656530 + 52242776064z`. -/
def route9r131817 : Chain :=
  ⟨⟨38874656530, 52242776064⟩, 15,
    [⟨⟨34555250251, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨32359008916, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨28763563483, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r131817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38874656530 52242776064 :=
  path (face J) hinv route9r131817 (by decide +kernel)

/-- Row (2,9), `t = 132003 + 177147z`: buyer `38929510162 + 52242776064z`. -/
def route9r132003 : Chain :=
  ⟨⟨38929510162, 52242776064⟩, 15,
    [⟨⟨32404668724, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3600518770, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨900129691, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨900129682, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨8651002258, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r132003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38929510162 52242776064 :=
  path (face J) hinv route9r132003 (by decide +kernel)

/-- Row (2,9), `t = 132228 + 177147z`: buyer `38995865362 + 52242776064z`. -/
def route9r132228 : Chain :=
  ⟨⟨38995865362, 52242776064⟩, 15,
    [⟨⟨28853246539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3423505330, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1014371947, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨10819967410, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8665747858, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r132228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38995865362 52242776064 :=
  path (face J) hinv route9r132228 (by decide +kernel)

/-- Row (2,9), `t = 132242 + 177147z`: buyer `38999994130 + 52242776064z`. -/
def route9r132242 : Chain :=
  ⟨⟨38999994130, 52242776064⟩, 15,
    [⟨⟨27390942379, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨56359963, 75497472⟩, true, 23, 23⟩,
     ⟨⟨1803518866, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3423867796, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨21642226075, 28991029248⟩, true, 30, 30⟩], 15⟩

theorem row9r132242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38999994130 52242776064 :=
  path (face J) hinv route9r132242 (by decide +kernel)

/-- Row (2,9), `t = 133371 + 177147z`: buyer `39332949778 + 52242776064z`. -/
def route9r133371 : Chain :=
  ⟨⟨39332949778, 52242776064⟩, 15,
    [⟨⟨14551328539, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8740655506, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r133371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39332949778 52242776064 :=
  path (face J) hinv route9r133371 (by decide +kernel)

/-- Row (2,9), `t = 133409 + 177147z`: buyer `39344156434 + 52242776064z`. -/
def route9r133409 : Chain :=
  ⟨⟨39344156434, 52242776064⟩, 15,
    [⟨⟨36843544756, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8187454612, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨29110948939, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r133409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39344156434 52242776064 :=
  path (face J) hinv route9r133409 (by decide +kernel)

/-- Row (2,9), `t = 133455 + 177147z`: buyer `39357722386 + 52242776064z`. -/
def route9r133455 : Chain :=
  ⟨⟨39357722386, 52242776064⟩, 15,
    [⟨⟨29120986459, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r133455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39357722386 52242776064 :=
  path (face J) hinv route9r133455 (by decide +kernel)

/-- Row (2,9), `t = 133768 + 177147z`: buyer `39450029842 + 52242776064z`. -/
def route9r133768 : Chain :=
  ⟨⟨39450029842, 52242776064⟩, 15,
    [⟨⟨29189285236, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3896299252, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨15585196978, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨10390131316, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r133768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39450029842 52242776064 :=
  path (face J) hinv route9r133768 (by decide +kernel)

/-- Row (2,9), `t = 133950 + 177147z`: buyer `39503703826 + 52242776064z`. -/
def route9r133950 : Chain :=
  ⟨⟨39503703826, 52242776064⟩, 15,
    [⟨⟨35114403403, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨81283339, 107495424⟩, true, 14, 14⟩,
     ⟨⟨7307249707, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20808535348, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r133950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39503703826 52242776064 :=
  path (face J) hinv route9r133950 (by decide +kernel)

/-- Row (2,9), `t = 134130 + 177147z`: buyer `39556787986 + 52242776064z`. -/
def route9r134130 : Chain :=
  ⟨⟨39556787986, 52242776064⟩, 15,
    [⟨⟨3086888500, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨29268276148, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r134130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39556787986 52242776064 :=
  path (face J) hinv route9r134130 (by decide +kernel)

/-- Row (2,9), `t = 134274 + 177147z`: buyer `39599255314 + 52242776064z`. -/
def route9r134274 : Chain :=
  ⟨⟨39599255314, 52242776064⟩, 15,
    [⟨⟨29299697947, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r134274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39599255314 52242776064 :=
  path (face J) hinv route9r134274 (by decide +kernel)

/-- Row (2,9), `t = 134375 + 177147z`: buyer `39629041426 + 52242776064z`. -/
def route9r134375 : Chain :=
  ⟨⟨39629041426, 52242776064⟩, 15,
    [⟨⟨16493476978, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨29321736850, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨366935563, 483729408⟩, false, 13, 13⟩,
     ⟨⟨1546263442, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨3665217106, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r134375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39629041426 52242776064 :=
  path (face J) hinv route9r134375 (by decide +kernel)

/-- Row (2,9), `t = 134733 + 177147z`: buyer `39734619922 + 52242776064z`. -/
def route9r134733 : Chain :=
  ⟨⟨39734619922, 52242776064⟩, 15,
    [⟨⟨9302297851, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨14699927467, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r134733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39734619922 52242776064 :=
  path (face J) hinv route9r134733 (by decide +kernel)

/-- Row (2,9), `t = 135165 + 177147z`: buyer `39862021906 + 52242776064z`. -/
def route9r135165 : Chain :=
  ⟨⟨39862021906, 52242776064⟩, 15,
    [⟨⟨35432908363, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨82020619, 107495424⟩, true, 14, 14⟩,
     ⟨⟨33180885298, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨14747060116, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20997279028, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r135165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39862021906 52242776064 :=
  path (face J) hinv route9r135165 (by decide +kernel)

/-- Row (2,9), `t = 135445 + 177147z`: buyer `39944597266 + 52242776064z`. -/
def route9r135445 : Chain :=
  ⟨⟨39944597266, 52242776064⟩, 15,
    [⟨⟨21040775515, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8312405140, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14777609140, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r135445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39944597266 52242776064 :=
  path (face J) hinv route9r135445 (by decide +kernel)

/-- Row (2,9), `t = 135639 + 177147z`: buyer `40001810194 + 52242776064z`. -/
def route9r135639 : Chain :=
  ⟨⟨40001810194, 52242776064⟩, 15,
    [⟨⟨29597550427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8889291154, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r135639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40001810194 52242776064 :=
  path (face J) hinv route9r135639 (by decide +kernel)

/-- Row (2,9), `t = 135902 + 177147z`: buyer `40079372050 + 52242776064z`. -/
def route9r135902 : Chain :=
  ⟨⟨40079372050, 52242776064⟩, 15,
    [⟨⟨14827469428, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22241204020, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14074511995, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r135902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40079372050 52242776064 :=
  path (face J) hinv route9r135902 (by decide +kernel)

/-- Row (2,9), `t = 135935 + 177147z`: buyer `40089104146 + 52242776064z`. -/
def route9r135935 : Chain :=
  ⟨⟨40089104146, 52242776064⟩, 15,
    [⟨⟨8342476786, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14831069851, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨123731803, 161243136⟩, false, 13, 13⟩,
     ⟨⟨1853883730, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r135935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40089104146 52242776064 :=
  path (face J) hinv route9r135935 (by decide +kernel)

/-- Row (2,9), `t = 136044 + 177147z`: buyer `40121249554 + 52242776064z`. -/
def route9r136044 : Chain :=
  ⟨⟨40121249554, 52242776064⟩, 15,
    [⟨⟨29685924244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨347881915, 452984832⟩, false, 24, 24⟩,
     ⟨⟨8915833234, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r136044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40121249554 52242776064 :=
  path (face J) hinv route9r136044 (by decide +kernel)

/-- Row (2,9), `t = 136418 + 177147z`: buyer `40231546642 + 52242776064z`. -/
def route9r136418 : Chain :=
  ⟨⟨40231546642, 52242776064⟩, 15,
    [⟨⟨37674534763, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨25116356395, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1986743035, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨7441883380, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22325650228, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r136418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40231546642 52242776064 :=
  path (face J) hinv route9r136418 (by decide +kernel)

/-- Row (2,9), `t = 136458 + 177147z`: buyer `40243343122 + 52242776064z`. -/
def route9r136458 : Chain :=
  ⟨⟨40243343122, 52242776064⟩, 15,
    [⟨⟨29776261915, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8942965138, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r136458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40243343122 52242776064 :=
  path (face J) hinv route9r136458 (by decide +kernel)

/-- Row (2,9), `t = 136556 + 177147z`: buyer `40272244498 + 52242776064z`. -/
def route9r136556 : Chain :=
  ⟨⟨40272244498, 52242776064⟩, 15,
    [⟨⟨9428161492, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨29797646194, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r136556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40272244498 52242776064 :=
  path (face J) hinv route9r136556 (by decide +kernel)

/-- Row (2,9), `t = 136746 + 177147z`: buyer `40328277778 + 52242776064z`. -/
def route9r136746 : Chain :=
  ⟨⟨40328277778, 52242776064⟩, 15,
    [⟨⟨7459776379, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7459776370, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1864944082, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨349677010, 452984832⟩, false, 24, 24⟩,
     ⟨⟨8961839506, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r136746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40328277778 52242776064 :=
  path (face J) hinv route9r136746 (by decide +kernel)

/-- Row (2,9), `t = 136863 + 177147z`: buyer `40362782482 + 52242776064z`. -/
def route9r136863 : Chain :=
  ⟨⟨40362782482, 52242776064⟩, 15,
    [⟨⟨29864635732, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14932318420, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7466158891, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8969507218, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r136863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40362782482 52242776064 :=
  path (face J) hinv route9r136863 (by decide +kernel)

/-- Row (2,9), `t = 137133 + 177147z`: buyer `40442408722 + 52242776064z`. -/
def route9r137133 : Chain :=
  ⟨⟨40442408722, 52242776064⟩, 15,
    [⟨⟨29923551604, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨701333236, 905969664⟩, false, 25, 25⟩,
     ⟨⟨8987201938, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r137133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40442408722 52242776064 :=
  path (face J) hinv route9r137133 (by decide +kernel)

/-- Row (2,9), `t = 137222 + 177147z`: buyer `40468655890 + 52242776064z`. -/
def route9r137222 : Chain :=
  ⟨⟨40468655890, 52242776064⟩, 15,
    [⟨⟨23981425714, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1579023892, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨29942972020, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r137222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40468655890 52242776064 :=
  path (face J) hinv route9r137222 (by decide +kernel)

/-- Row (2,9), `t = 137375 + 177147z`: buyer `40513777426 + 52242776064z`. -/
def route9r137375 : Chain :=
  ⟨⟨40513777426, 52242776064⟩, 15,
    [⟨⟨8002721467, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨7494089419, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29976357682, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r137375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40513777426 52242776064 :=
  path (face J) hinv route9r137375 (by decide +kernel)

/-- Row (2,9), `t = 137707 + 177147z`: buyer `40611688210 + 52242776064z`. -/
def route9r137707 : Chain :=
  ⟨⟨40611688210, 52242776064⟩, 15,
    [⟨⟨28522886644, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7130721691, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨30048802516, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7512200596, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10696082491, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r137707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40611688210 52242776064 :=
  path (face J) hinv route9r137707 (by decide +kernel)

/-- Row (2,9), `t = 137838 + 177147z`: buyer `40650321682 + 52242776064z`. -/
def route9r137838 : Chain :=
  ⟨⟨40650321682, 52242776064⟩, 15,
    [⟨⟨36133619275, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16918529995, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2819754802, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1879836715, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨21412515124, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r137838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40650321682 52242776064 :=
  path (face J) hinv route9r137838 (by decide +kernel)

/-- Row (2,9), `t = 138081 + 177147z`: buyer `40721985298 + 52242776064z`. -/
def route9r138081 : Chain :=
  ⟨⟨40721985298, 52242776064⟩, 15,
    [⟨⟨36197320267, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨83790091, 107495424⟩, true, 14, 14⟩,
     ⟨⟨7532602930, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21450263860, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r138081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40721985298 52242776064 :=
  path (face J) hinv route9r138081 (by decide +kernel)

/-- Row (2,9), `t = 138096 + 177147z`: buyer `40726408978 + 52242776064z`. -/
def route9r138096 : Chain :=
  ⟨⟨40726408978, 52242776064⟩, 15,
    [⟨⟨30133684891, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9050313106, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r138096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40726408978 52242776064 :=
  path (face J) hinv route9r138096 (by decide +kernel)

/-- Row (2,9), `t = 138114 + 177147z`: buyer `40731717394 + 52242776064z`. -/
def route9r138114 : Chain :=
  ⟨⟨40731717394, 52242776064⟩, 15,
    [⟨⟨33904814194, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6357152683, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨36205971220, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨15068806219, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9051492754, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r138114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40731717394 52242776064 :=
  path (face J) hinv route9r138114 (by decide +kernel)

/-- Row (2,9), `t = 138371 + 177147z`: buyer `40807509778 + 52242776064z`. -/
def route9r138371 : Chain :=
  ⟨⟨40807509778, 52242776064⟩, 15,
    [⟨⟨14330209195, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨38213890930, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨2122993963, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨15096845899, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r138371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40807509778 52242776064 :=
  path (face J) hinv route9r138371 (by decide +kernel)

/-- Row (2,9), `t = 138555 + 177147z`: buyer `40861773586 + 52242776064z`. -/
def route9r138555 : Chain :=
  ⟨⟨40861773586, 52242776064⟩, 15,
    [⟨⟨12754902043, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15116920939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9080394130, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r138555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40861773586 52242776064 :=
  path (face J) hinv route9r138555 (by decide +kernel)

/-- Row (2,9), `t = 138567 + 177147z`: buyer `40865312530 + 52242776064z`. -/
def route9r138567 : Chain :=
  ⟨⟨40865312530, 52242776064⟩, 15,
    [⟨⟨36324722251, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1195875604, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨3779557588, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1889778772, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨21525761332, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r138567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40865312530 52242776064 :=
  path (face J) hinv route9r138567 (by decide +kernel)

/-- Row (2,9), `t = 138621 + 177147z`: buyer `40881237778 + 52242776064z`. -/
def route9r138621 : Chain :=
  ⟨⟨40881237778, 52242776064⟩, 15,
    [⟨⟨36338878027, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4253659156, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2835772948, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨5383537876, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨7562060884, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r138621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40881237778 52242776064 :=
  path (face J) hinv route9r138621 (by decide +kernel)

/-- Row (2,9), `t = 138771 + 177147z`: buyer `40925474578 + 52242776064z`. -/
def route9r138771 : Chain :=
  ⟨⟨40925474578, 52242776064⟩, 15,
    [⟨⟨30280974580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3785121739, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨9094549906, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r138771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40925474578 52242776064 :=
  path (face J) hinv route9r138771 (by decide +kernel)

/-- Row (2,9), `t = 139136 + 177147z`: buyer `41033117458 + 52242776064z`. -/
def route9r139136 : Chain :=
  ⟨⟨41033117458, 52242776064⟩, 15,
    [⟨⟨30360620116, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8538924916, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨34155697627, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r139136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41033117458 52242776064 :=
  path (face J) hinv route9r139136 (by decide +kernel)

/-- Row (2,9), `t = 139196 + 177147z`: buyer `41050812178 + 52242776064z`. -/
def route9r139196 : Chain :=
  ⟨⟨41050812178, 52242776064⟩, 15,
    [⟨⟨16217604811, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4271303323, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨11390142196, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15186856267, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17085213298, 21743271936⟩, false, 28, 28⟩], 15⟩

theorem row9r139196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41050812178 52242776064 :=
  path (face J) hinv route9r139196 (by decide +kernel)

/-- Row (2,9), `t = 139277 + 177147z`: buyer `41074700050 + 52242776064z`. -/
def route9r139277 : Chain :=
  ⟨⟨41074700050, 52242776064⟩, 15,
    [⟨⟨16227041995, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1202003083, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2404006219, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨9616024882, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨30391387291, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r139277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41074700050 52242776064 :=
  path (face J) hinv route9r139277 (by decide +kernel)

/-- Row (2,9), `t = 139590 + 177147z`: buyer `41167007506 + 52242776064z`. -/
def route9r139590 : Chain :=
  ⟨⟨41167007506, 52242776064⟩, 15,
    [⟨⟨30459686068, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6425089867, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨19275269554, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9148223890, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r139590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41167007506 52242776064 :=
  path (face J) hinv route9r139590 (by decide +kernel)

/-- Row (2,9), `t = 139743 + 177147z`: buyer `41212129042 + 52242776064z`. -/
def route9r139743 : Chain :=
  ⟨⟨41212129042, 52242776064⟩, 15,
    [⟨⟨30493071730, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7623267931, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9158250898, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r139743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41212129042 52242776064 :=
  path (face J) hinv route9r139743 (by decide +kernel)

/-- Row (2,9), `t = 139917 + 177147z`: buyer `41263443730 + 52242776064z`. -/
def route9r139917 : Chain :=
  ⟨⟨41263443730, 52242776064⟩, 15,
    [⟨⟨36678616651, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨15265519867, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r139917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41263443730 52242776064 :=
  path (face J) hinv route9r139917 (by decide +kernel)

/-- Row (2,9), `t = 140025 + 177147z`: buyer `41295294226 + 52242776064z`. -/
def route9r140025 : Chain :=
  ⟨⟨41295294226, 52242776064⟩, 15,
    [⟨⟨36706928203, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨30554605387, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨226585972, 286654464⟩, true, 17, 17⟩,
     ⟨⟨11457977266, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨21752253748, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r140025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41295294226 52242776064 :=
  path (face J) hinv route9r140025 (by decide +kernel)

/-- Row (2,9), `t = 140101 + 177147z`: buyer `41317707538 + 52242776064z`. -/
def route9r140101 : Chain :=
  ⟨⟨41317707538, 52242776064⟩, 15,
    [⟨⟨15285594907, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r140101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41317707538 52242776064 :=
  path (face J) hinv route9r140101 (by decide +kernel)

/-- Row (2,9), `t = 140111 + 177147z`: buyer `41320656658 + 52242776064z`. -/
def route9r140111 : Chain :=
  ⟨⟨41320656658, 52242776064⟩, 15,
    [⟨⟨24486315058, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨716563378, 905969664⟩, true, 25, 25⟩,
     ⟨⟨604600372, 764411904⟩, false, 20, 20⟩,
     ⟨⟨7643342971, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r140111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41320656658 52242776064 :=
  path (face J) hinv route9r140111 (by decide +kernel)

/-- Row (2,9), `t = 140259 + 177147z`: buyer `41364303634 + 52242776064z`. -/
def route9r140259 : Chain :=
  ⟨⟨41364303634, 52242776064⟩, 15,
    [⟨⟨36768269899, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨605238994, 764411904⟩, false, 20, 20⟩,
     ⟨⟨15958450, 20155392⟩, true, 10, 10⟩,
     ⟨⟨7651416628, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r140259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41364303634 52242776064 :=
  path (face J) hinv route9r140259 (by decide +kernel)

/-- Row (2,9), `t = 140651 + 177147z`: buyer `41479909138 + 52242776064z`. -/
def route9r140651 : Chain :=
  ⟨⟨41479909138, 52242776064⟩, 15,
    [⟨⟨24580686898, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6145171723, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨1078987627, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨12947851540, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨30691203634, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r140651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41479909138 52242776064 :=
  path (face J) hinv route9r140651 (by decide +kernel)

/-- Row (2,9), `t = 140828 + 177147z`: buyer `41532108562 + 52242776064z`. -/
def route9r140828 : Chain :=
  ⟨⟨41532108562, 52242776064⟩, 15,
    [⟨⟨34571054548, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨405129547, 509607936⟩, true, 21, 21⟩,
     ⟨⟨7682456404, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨15364913131, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r140828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41532108562 52242776064 :=
  path (face J) hinv route9r140828 (by decide +kernel)

/-- Row (2,9), `t = 141372 + 177147z`: buyer `41692540690 + 52242776064z`. -/
def route9r141372 : Chain :=
  ⟨⟨41692540690, 52242776064⟩, 15,
    [⟨⟨30848530843, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9265009042, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r141372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41692540690 52242776064 :=
  path (face J) hinv route9r141372 (by decide +kernel)

/-- Row (2,9), `t = 141461 + 177147z`: buyer `41718787858 + 52242776064z`. -/
def route9r141461 : Chain :=
  ⟨⟨41718787858, 52242776064⟩, 15,
    [⟨⟨24722244658, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨15433975540, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11575481707, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨30867951259, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r141461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41718787858 52242776064 :=
  path (face J) hinv route9r141461 (by decide +kernel)

/-- Row (2,9), `t = 141696 + 177147z`: buyer `41788092178 + 52242776064z`. -/
def route9r141696 : Chain :=
  ⟨⟨41788092178, 52242776064⟩, 15,
    [⟨⟨23189422420, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨15459615154, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30919230676, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14674556404, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨9286242706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r141696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41788092178 52242776064 :=
  path (face J) hinv route9r141696 (by decide +kernel)

/-- Row (2,9), `t = 141780 + 177147z`: buyer `41812864786 + 52242776064z`. -/
def route9r141780 : Chain :=
  ⟨⟨41812864786, 52242776064⟩, 15,
    [⟨⟨30937559275, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r141780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41812864786 52242776064 :=
  path (face J) hinv route9r141780 (by decide +kernel)

/-- Row (2,9), `t = 142016 + 177147z`: buyer `41882464018 + 52242776064z`. -/
def route9r142016 : Chain :=
  ⟨⟨41882464018, 52242776064⟩, 15,
    [⟨⟨14707696555, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨544729483, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2757693106, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨30989056114, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r142016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41882464018 52242776064 :=
  path (face J) hinv route9r142016 (by decide +kernel)

/-- Row (2,9), `t = 142111 + 177147z`: buyer `41910480658 + 52242776064z`. -/
def route9r142111 : Chain :=
  ⟨⟨41910480658, 52242776064⟩, 15,
    [⟨⟨17443004500, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨15504892939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9313440148, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7752446443, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r142111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41910480658 52242776064 :=
  path (face J) hinv route9r142111 (by decide +kernel)

/-- Row (2,9), `t = 142136 + 177147z`: buyer `41917853458 + 52242776064z`. -/
def route9r142136 : Chain :=
  ⟨⟨41917853458, 52242776064⟩, 15,
    [⟨⟨5520046546, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6210052372, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨31015240948, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r142136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41917853458 52242776064 :=
  path (face J) hinv route9r142136 (by decide +kernel)

/-- Row (2,9), `t = 142142 + 177147z`: buyer `41919622930 + 52242776064z`. -/
def route9r142142 : Chain :=
  ⟨⟨41919622930, 52242776064⟩, 15,
    [⟨⟨29441491003, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6542553556, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨17446809547, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨31016550187, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r142142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41919622930 52242776064 :=
  path (face J) hinv route9r142142 (by decide +kernel)

/-- Row (2,9), `t = 142191 + 177147z`: buyer `41934073618 + 52242776064z`. -/
def route9r142191 : Chain :=
  ⟨⟨41934073618, 52242776064⟩, 15,
    [⟨⟨31027242331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9318683026, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r142191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41934073618 52242776064 :=
  path (face J) hinv route9r142191 (by decide +kernel)

/-- Row (2,9), `t = 142193 + 177147z`: buyer `41934663442 + 52242776064z`. -/
def route9r142193 : Chain :=
  ⟨⟨41934663442, 52242776064⟩, 15,
    [⟨⟨16566780619, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨15513839092, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15513839371, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13089801970, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r142193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41934663442 52242776064 :=
  path (face J) hinv route9r142193 (by decide +kernel)

/-- Row (2,9), `t = 142374 + 177147z`: buyer `41988042514 + 52242776064z`. -/
def route9r142374 : Chain :=
  ⟨⟨41988042514, 52242776064⟩, 15,
    [⟨⟨37322704459, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨15533587099, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r142374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41988042514 52242776064 :=
  path (face J) hinv route9r142374 (by decide +kernel)

/-- Row (2,9), `t = 142739 + 177147z`: buyer `42095685394 + 52242776064z`. -/
def route9r142739 : Chain :=
  ⟨⟨42095685394, 52242776064⟩, 15,
    [⟨⟨33260788459, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨11680057396, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15573409867, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r142739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42095685394 52242776064 :=
  path (face J) hinv route9r142739 (by decide +kernel)

/-- Row (2,9), `t = 142749 + 177147z`: buyer `42098634514 + 52242776064z`. -/
def route9r142749 : Chain :=
  ⟨⟨42098634514, 52242776064⟩, 15,
    [⟨⟨39422955412, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3695902066, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨821311570, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1946812555, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9355252114, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r142749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42098634514 52242776064 :=
  path (face J) hinv route9r142749 (by decide +kernel)

/-- Row (2,9), `t = 143010 + 177147z`: buyer `42175606546 + 52242776064z`. -/
def route9r143010 : Chain :=
  ⟨⟨42175606546, 52242776064⟩, 15,
    [⟨⟨31205953819, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9372357010, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r143010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42175606546 52242776064 :=
  path (face J) hinv route9r143010 (by decide +kernel)

/-- Row (2,9), `t = 143372 + 177147z`: buyer `42282364690 + 52242776064z`. -/
def route9r143372 : Chain :=
  ⟨⟨42282364690, 52242776064⟩, 15,
    [⟨⟨31284944731, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r143372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42282364690 52242776064 :=
  path (face J) hinv route9r143372 (by decide +kernel)

/-- Row (2,9), `t = 143555 + 177147z`: buyer `42336333586 + 52242776064z`. -/
def route9r143555 : Chain :=
  ⟨⟨42336333586, 52242776064⟩, 15,
    [⟨⟨9911386738, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨8810121547, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6607591156, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨15662438299, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r143555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42336333586 52242776064 :=
  path (face J) hinv route9r143555 (by decide +kernel)

/-- Row (2,9), `t = 143724 + 177147z`: buyer `42386173714 + 52242776064z`. -/
def route9r143724 : Chain :=
  ⟨⟨42386173714, 52242776064⟩, 15,
    [⟨⟨37676598859, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨41392747, 51018336⟩, false, 5, 5⟩,
     ⟨⟨5880328660, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3633931, 4478976⟩, true, 11, 11⟩,
     ⟨⟨15680876788, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r143724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42386173714 52242776064 :=
  path (face J) hinv route9r143724 (by decide +kernel)

/-- Row (2,9), `t = 144042 + 177147z`: buyer `42479955730 + 52242776064z`. -/
def route9r144042 : Chain :=
  ⟨⟨42479955730, 52242776064⟩, 15,
    [⟨⟨3928892923, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨23573357515, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨35360036308, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r144042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42479955730 52242776064 :=
  path (face J) hinv route9r144042 (by decide +kernel)

/-- Row (2,9), `t = 144047 + 177147z`: buyer `42481430290 + 52242776064z`. -/
def route9r144047 : Chain :=
  ⟨⟨42481430290, 52242776064⟩, 15,
    [⟨⟨29836066267, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5893543954, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨31432234420, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r144047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42481430290 52242776064 :=
  path (face J) hinv route9r144047 (by decide +kernel)

/-- Row (2,9), `t = 144053 + 177147z`: buyer `42483199762 + 52242776064z`. -/
def route9r144053 : Chain :=
  ⟨⟨42483199762, 52242776064⟩, 15,
    [⟨⟨25175229490, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨41487499, 51018336⟩, false, 5, 5⟩,
     ⟨⟨9945769492, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2097935794, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨31433543659, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r144053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42483199762 52242776064 :=
  path (face J) hinv route9r144053 (by decide +kernel)

/-- Row (2,9), `t = 144464 + 177147z`: buyer `42604408594 + 52242776064z`. -/
def route9r144464 : Chain :=
  ⟨⟨42604408594, 52242776064⟩, 15,
    [⟨⟨31523226715, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨26597722546, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨6649430635, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r144464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42604408594 52242776064 :=
  path (face J) hinv route9r144464 (by decide +kernel)

/-- Row (2,9), `t = 144477 + 177147z`: buyer `42608242450 + 52242776064z`. -/
def route9r144477 : Chain :=
  ⟨⟨42608242450, 52242776064⟩, 15,
    [⟨⟨39900174004, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨31526063380, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨831253618, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨17733410452, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨9468498322, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r144477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42608242450 52242776064 :=
  path (face J) hinv route9r144477 (by decide +kernel)

/-- Row (2,9), `t = 144515 + 177147z`: buyer `42619449106 + 52242776064z`. -/
def route9r144515 : Chain :=
  ⟨⟨42619449106, 52242776064⟩, 15,
    [⟨⟨7883588818, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨23650766452, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r144515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42619449106 52242776064 :=
  path (face J) hinv route9r144515 (by decide +kernel)

/-- Row (2,9), `t = 144932 + 177147z`: buyer `42742427410 + 52242776064z`. -/
def route9r144932 : Chain :=
  ⟨⟨42742427410, 52242776064⟩, 15,
    [⟨⟨15009686443, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨741219067, 905969664⟩, false, 25, 25⟩,
     ⟨⟨5003228827, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15812673778, 19327352832⟩, true, 31, 31⟩], 15⟩

theorem row9r144932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42742427410 52242776064 :=
  path (face J) hinv route9r144932 (by decide +kernel)

/-- Row (2,9), `t = 145196 + 177147z`: buyer `42820284178 + 52242776064z`. -/
def route9r145196 : Chain :=
  ⟨⟨42820284178, 52242776064⟩, 15,
    [⟨⟨35643323476, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4455415252, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨5012342164, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15841477099, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r145196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42820284178 52242776064 :=
  path (face J) hinv route9r145196 (by decide +kernel)

/-- Row (2,9), `t = 145362 + 177147z`: buyer `42869239570 + 52242776064z`. -/
def route9r145362 : Chain :=
  ⟨⟨42869239570, 52242776064⟩, 15,
    [⟨⟨38105990731, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1881777268, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨8467997707, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨16539058, 20155392⟩, true, 10, 10⟩,
     ⟨⟨15859588276, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r145362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42869239570 52242776064 :=
  path (face J) hinv route9r145362 (by decide +kernel)

/-- Row (2,9), `t = 145990 + 177147z`: buyer `43054444306 + 52242776064z`. -/
def route9r145990 : Chain :=
  ⟨⟨43054444306, 52242776064⟩, 15,
    [⟨⟨22678884244, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15928105330, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23892157810, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨35838236827, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r145990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43054444306 52242776064 :=
  path (face J) hinv route9r145990 (by decide +kernel)

/-- Row (2,9), `t = 146142 + 177147z`: buyer `43099270930 + 52242776064z`. -/
def route9r146142 : Chain :=
  ⟨⟨43099270930, 52242776064⟩, 15,
    [⟨⟨31889377972, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨140138866, 169869312⟩, false, 21, 21⟩,
     ⟨⟨20179996786, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9577615762, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r146142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43099270930 52242776064 :=
  path (face J) hinv route9r146142 (by decide +kernel)

/-- Row (2,9), `t = 146288 + 177147z`: buyer `43142328082 + 52242776064z`. -/
def route9r146288 : Chain :=
  ⟨⟨43142328082, 52242776064⟩, 15,
    [⟨⟨13466771515, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15960618091, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r146288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43142328082 52242776064 :=
  path (face J) hinv route9r146288 (by decide +kernel)

/-- Row (2,9), `t = 146380 + 177147z`: buyer `43169459986 + 52242776064z`. -/
def route9r146380 : Chain :=
  ⟨⟨43169459986, 52242776064⟩, 15,
    [⟨⟨22739468635, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨11977991668, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15970655611, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r146380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43169459986 52242776064 :=
  path (face J) hinv route9r146380 (by decide +kernel)

/-- Row (2,9), `t = 146964 + 177147z`: buyer `43341688594 + 52242776064z`. -/
def route9r146964 : Chain :=
  ⟨⟨43341688594, 52242776064⟩, 15,
    [⟨⟨38525945419, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨32068744075, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r146964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43341688594 52242776064 :=
  path (face J) hinv route9r146964 (by decide +kernel)

/-- Row (2,9), `t = 147072 + 177147z`: buyer `43373539090 + 52242776064z`. -/
def route9r147072 : Chain :=
  ⟨⟨43373539090, 52242776064⟩, 15,
    [⟨⟨38554256971, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4011538708, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨32092310548, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7228923211, 8707129344⟩, true, 14, 14⟩,
     ⟨⟨22846967092, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r147072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43373539090 52242776064 :=
  path (face J) hinv route9r147072 (by decide +kernel)

/-- Row (2,9), `t = 147245 + 177147z`: buyer `43424558866 + 52242776064z`. -/
def route9r147245 : Chain :=
  ⟨⟨43424558866, 52242776064⟩, 15,
    [⟨⟨30498455611, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨11436920875, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8032515067, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7624613908, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨24097545172, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r147245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43424558866 52242776064 :=
  path (face J) hinv route9r147245 (by decide +kernel)

/-- Row (2,9), `t = 147357 + 177147z`: buyer `43457589010 + 52242776064z`. -/
def route9r147357 : Chain :=
  ⟨⟨43457589010, 52242776064⟩, 15,
    [⟨⟨8038624852, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨238450420, 286654464⟩, false, 17, 17⟩,
     ⟨⟨22891240306, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨9657242002, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r147357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43457589010 52242776064 :=
  path (face J) hinv route9r147357 (by decide +kernel)

/-- Row (2,9), `t = 147407 + 177147z`: buyer `43472334610 + 52242776064z`. -/
def route9r147407 : Chain :=
  ⟨⟨43472334610, 52242776064⟩, 15,
    [⟨⟨22899007531, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨16082704459, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8834491, 10616832⟩, true, 17, 17⟩,
     ⟨⟨32165410132, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4020676219, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r147407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43472334610 52242776064 :=
  path (face J) hinv route9r147407 (by decide +kernel)

/-- Row (2,9), `t = 148148 + 177147z`: buyer `43690864402 + 52242776064z`. -/
def route9r148148 : Chain :=
  ⟨⟨43690864402, 52242776064⟩, 15,
    [⟨⟨8630294203, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨32327101099, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r148148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43690864402 52242776064 :=
  path (face J) hinv route9r148148 (by decide +kernel)

/-- Row (2,9), `t = 148167 + 177147z`: buyer `43696467730 + 52242776064z`. -/
def route9r148167 : Chain :=
  ⟨⟨43696467730, 52242776064⟩, 15,
    [⟨⟨24248435275, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3409936210, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1213790770, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨1010351467, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨959044555, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨9710326162, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r148167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43696467730 52242776064 :=
  path (face J) hinv route9r148167 (by decide +kernel)

/-- Row (2,9), `t = 148410 + 177147z`: buyer `43768131346 + 52242776064z`. -/
def route9r148410 : Chain :=
  ⟨⟨43768131346, 52242776064⟩, 15,
    [⟨⟨4048033915, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16192135666, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨40986343540, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6072050836, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨9726251410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r148410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43768131346 52242776064 :=
  path (face J) hinv route9r148410 (by decide +kernel)

/-- Row (2,9), `t = 148653 + 177147z`: buyer `43839794962 + 52242776064z`. -/
def route9r148653 : Chain :=
  ⟨⟨43839794962, 52242776064⟩, 15,
    [⟨⟨16218647803, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9742176658, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r148653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43839794962 52242776064 :=
  path (face J) hinv route9r148653 (by decide +kernel)

/-- Row (2,9), `t = 148865 + 177147z`: buyer `43902316306 + 52242776064z`. -/
def route9r148865 : Chain :=
  ⟨⟨43902316306, 52242776064⟩, 15,
    [⟨⟨23125499947, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8120888722, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨32483555506, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18271999954, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r148865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43902316306 52242776064 :=
  path (face J) hinv route9r148865 (by decide +kernel)

/-- Row (2,9), `t = 148995 + 177147z`: buyer `43940654866 + 52242776064z`. -/
def route9r148995 : Chain :=
  ⟨⟨43940654866, 52242776064⟩, 15,
    [⟨⟨8127980596, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12191969044, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨13715965243, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨32511921940, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9764589970, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r148995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43940654866 52242776064 :=
  path (face J) hinv route9r148995 (by decide +kernel)

/-- Row (2,9), `t = 149016 + 177147z`: buyer `43946848018 + 52242776064z`. -/
def route9r149016 : Chain :=
  ⟨⟨43946848018, 52242776064⟩, 15,
    [⟨⟨39063864907, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨32516503858, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨857368756, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨4064563090, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨23148956980, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r149016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43946848018 52242776064 :=
  path (face J) hinv route9r149016 (by decide +kernel)

/-- Row (2,9), `t = 149786 + 177147z`: buyer `44173930258 + 52242776064z`. -/
def route9r149786 : Chain :=
  ⟨⟨44173930258, 52242776064⟩, 15,
    [⟨⟨13788783595, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18385044427, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1454285746, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨32684524075, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r149786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44173930258 52242776064 :=
  path (face J) hinv route9r149786 (by decide +kernel)

/-- Row (2,9), `t = 149789 + 177147z`: buyer `44174814994 + 52242776064z`. -/
def route9r149789 : Chain :=
  ⟨⟨44174814994, 52242776064⟩, 15,
    [⟨⟨32685178699, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨36770826034, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r149789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44174814994 52242776064 :=
  path (face J) hinv route9r149789 (by decide +kernel)

/-- Row (2,9), `t = 150092 + 177147z`: buyer `44264173330 + 52242776064z`. -/
def route9r150092 : Chain :=
  ⟨⟨44264173330, 52242776064⟩, 15,
    [⟨⟨8743540411, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6140867860, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨16375647700, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r150092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44264173330 52242776064 :=
  path (face J) hinv route9r150092 (by decide +kernel)

/-- Row (2,9), `t = 150237 + 177147z`: buyer `44306935570 + 52242776064z`. -/
def route9r150237 : Chain :=
  ⟨⟨44306935570, 52242776064⟩, 15,
    [⟨⟨32782935412, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨364666132, 429981696⟩, false, 16, 16⟩,
     ⟨⟨9845985682, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r150237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44306935570 52242776064 :=
  path (face J) hinv route9r150237 (by decide +kernel)

/-- Row (2,9), `t = 150516 + 177147z`: buyer `44389216018 + 52242776064z`. -/
def route9r150516 : Chain :=
  ⟨⟨44389216018, 52242776064⟩, 15,
    [⟨⟨32843815147, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9864270226, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r150516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44389216018 52242776064 :=
  path (face J) hinv route9r150516 (by decide +kernel)

/-- Row (2,9), `t = 150881 + 177147z`: buyer `44496858898 + 52242776064z`. -/
def route9r150881 : Chain :=
  ⟨⟨44496858898, 52242776064⟩, 15,
    [⟨⟨32923460683, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24692595508, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨41668754923, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r150881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44496858898 52242776064 :=
  path (face J) hinv route9r150881 (by decide +kernel)

/-- Row (2,9), `t = 150933 + 177147z`: buyer `44512194322 + 52242776064z`. -/
def route9r150933 : Chain :=
  ⟨⟨44512194322, 52242776064⟩, 15,
    [⟨⟨39566394955, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨61059250, 71663616⟩, true, 15, 15⟩,
     ⟨⟨5861688148, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨32934807442, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r150933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44512194322 52242776064 :=
  path (face J) hinv route9r150933 (by decide +kernel)

/-- Row (2,9), `t = 151021 + 177147z`: buyer `44538146578 + 52242776064z`. -/
def route9r151021 : Chain :=
  ⟨⟨44538146578, 52242776064⟩, 15,
    [⟨⟨16477004827, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17595317170, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨11730211444, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r151021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44538146578 52242776064 :=
  path (face J) hinv route9r151021 (by decide +kernel)

/-- Row (2,9), `t = 151089 + 177147z`: buyer `44558200594 + 52242776064z`. -/
def route9r151089 : Chain :=
  ⟨⟨44558200594, 52242776064⟩, 15,
    [⟨⟨26404859611, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨16484423860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20863098955, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨24726635794, 28991029248⟩, false, 30, 30⟩], 15⟩

theorem row9r151089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44558200594 52242776064 :=
  path (face J) hinv route9r151089 (by decide +kernel)

/-- Row (2,9), `t = 151110 + 177147z`: buyer `44564393746 + 52242776064z`. -/
def route9r151110 : Chain :=
  ⟨⟨44564393746, 52242776064⟩, 15,
    [⟨⟨16486715035, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9903198610, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r151110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44564393746 52242776064 :=
  path (face J) hinv route9r151110 (by decide +kernel)

/-- Row (2,9), `t = 151203 + 177147z`: buyer `44591820562 + 52242776064z`. -/
def route9r151203 : Chain :=
  ⟨⟨44591820562, 52242776064⟩, 15,
    [⟨⟨39637173835, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨8248430827, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨23488695604, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r151203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44591820562 52242776064 :=
  path (face J) hinv route9r151203 (by decide +kernel)

/-- Row (2,9), `t = 151424 + 177147z`: buyer `44656996114 + 52242776064z`. -/
def route9r151424 : Chain :=
  ⟨⟨44656996114, 52242776064⟩, 15,
    [⟨⟨33041947051, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r151424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44656996114 52242776064 :=
  path (face J) hinv route9r151424 (by decide +kernel)

/-- Row (2,9), `t = 151493 + 177147z`: buyer `44677345042 + 52242776064z`. -/
def route9r151493 : Chain :=
  ⟨⟨44677345042, 52242776064⟩, 15,
    [⟨⟨15689163691, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨41837769586, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨33057004978, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2066062708, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r151493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44677345042 52242776064 :=
  path (face J) hinv route9r151493 (by decide +kernel)

/-- Row (2,9), `t = 151509 + 177147z`: buyer `44682063634 + 52242776064z`. -/
def route9r151509 : Chain :=
  ⟨⟨44682063634, 52242776064⟩, 15,
    [⟨⟨39717389899, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨16530247243, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨41842188532, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r151509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44682063634 52242776064 :=
  path (face J) hinv route9r151509 (by decide +kernel)

/-- Row (2,9), `t = 151730 + 177147z`: buyer `44747239186 + 52242776064z`. -/
def route9r151730 : Chain :=
  ⟨⟨44747239186, 52242776064⟩, 15,
    [⟨⟨35355843307, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨16554359179, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨163684459, 191102976⟩, false, 18, 18⟩,
     ⟨⟨5237902612, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨16554359188, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r151730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44747239186 52242776064 :=
  path (face J) hinv route9r151730 (by decide +kernel)

/-- Row (2,9), `t = 151780 + 177147z`: buyer `44761984786 + 52242776064z`. -/
def route9r151780 : Chain :=
  ⟨⟨44761984786, 52242776064⟩, 15,
    [⟨⟨15718886290, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6209930386, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨33119628724, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r151780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44761984786 52242776064 :=
  path (face J) hinv route9r151780 (by decide +kernel)

/-- Row (2,9), `t = 151920 + 177147z`: buyer `44803272466 + 52242776064z`. -/
def route9r151920 : Chain :=
  ⟨⟨44803272466, 52242776064⟩, 15,
    [⟨⟨41955693652, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨12431316628, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨16575088843, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9956282770, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r151920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44803272466 52242776064 :=
  path (face J) hinv route9r151920 (by decide +kernel)

/-- Row (2,9), `t = 152175 + 177147z`: buyer `44878475026 + 52242776064z`. -/
def route9r152175 : Chain :=
  ⟨⟨44878475026, 52242776064⟩, 15,
    [⟨⟨39891977803, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨8301455092, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨23639690548, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r152175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44878475026 52242776064 :=
  path (face J) hinv route9r152175 (by decide +kernel)

/-- Row (2,9), `t = 152325 + 177147z`: buyer `44922711826 + 52242776064z`. -/
def route9r152325 : Chain :=
  ⟨⟨44922711826, 52242776064⟩, 15,
    [⟨⟨37393370452, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨33238566100, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7702795, 8957952⟩, false, 12, 12⟩,
     ⟨⟨4154818834, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9982824850, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r152325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44922711826 52242776064 :=
  path (face J) hinv route9r152325 (by decide +kernel)

/-- Row (2,9), `t = 152460 + 177147z`: buyer `44962524946 + 52242776064z`. -/
def route9r152460 : Chain :=
  ⟨⟨44962524946, 52242776064⟩, 15,
    [⟨⟨16634004724, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4158501076, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨9991672210, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r152460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44962524946 52242776064 :=
  path (face J) hinv route9r152460 (by decide +kernel)

/-- Row (2,9), `t = 152669 + 177147z`: buyer `45024161554 + 52242776064z`. -/
def route9r152669 : Chain :=
  ⟨⟨45024161554, 52242776064⟩, 15,
    [⟨⟨14054181202, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨33313614706, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4164201748, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨15810953851, 18345885696⟩, false, 23, 23⟩], 15⟩

theorem row9r152669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45024161554 52242776064 :=
  path (face J) hinv route9r152669 (by decide +kernel)

/-- Row (2,9), `t = 152789 + 177147z`: buyer `45059550994 + 52242776064z`. -/
def route9r152789 : Chain :=
  ⟨⟨45059550994, 52242776064⟩, 15,
    [⟨⟨33339799531, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r152789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45059550994 52242776064 :=
  path (face J) hinv route9r152789 (by decide +kernel)

/-- Row (2,9), `t = 153368 + 177147z`: buyer `45230305042 + 52242776064z`. -/
def route9r153368 : Chain :=
  ⟨⟨45230305042, 52242776064⟩, 15,
    [⟨⟨26803143730, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨4706175988, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨9412349716, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨36767035, 42467328⟩, true, 19, 19⟩,
     ⟨⟨16733070676, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r153368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45230305042 52242776064 :=
  path (face J) hinv route9r153368 (by decide +kernel)

/-- Row (2,9), `t = 153694 + 177147z`: buyer `45326446354 + 52242776064z`. -/
def route9r153694 : Chain :=
  ⟨⟨45326446354, 52242776064⟩, 15,
    [⟨⟨33537276820, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3144119707, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨17906744242, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨11937829492, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r153694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45326446354 52242776064 :=
  path (face J) hinv route9r153694 (by decide +kernel)

/-- Row (2,9), `t = 153783 + 177147z`: buyer `45352693522 + 52242776064z`. -/
def route9r153783 : Chain :=
  ⟨⟨45352693522, 52242776064⟩, 15,
    [⟨⟨33556697236, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨524323387, 603979776⟩, false, 26, 26⟩,
     ⟨⟨17917113394, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨10078376338, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r153783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45352693522 52242776064 :=
  path (face J) hinv route9r153783 (by decide +kernel)

/-- Row (2,9), `t = 154544 + 177147z`: buyer `45577121554 + 52242776064z`. -/
def route9r154544 : Chain :=
  ⟨⟨45577121554, 52242776064⟩, 15,
    [⟨⟨37938096811, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4215344050, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨333440308, 382205952⟩, false, 19, 19⟩,
     ⟨⟨1500481387, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨8430688180, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r154544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45577121554 52242776064 :=
  path (face J) hinv route9r154544 (by decide +kernel)

/-- Row (2,9), `t = 154666 + 177147z`: buyer `45613100818 + 52242776064z`. -/
def route9r154666 : Chain :=
  ⟨⟨45613100818, 52242776064⟩, 15,
    [⟨⟨33749373970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12013326964, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r154666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45613100818 52242776064 :=
  path (face J) hinv route9r154666 (by decide +kernel)

/-- Row (2,9), `t = 154691 + 177147z`: buyer `45620473618 + 52242776064z`. -/
def route9r154691 : Chain :=
  ⟨⟨45620473618, 52242776064⟩, 15,
    [⟨⟨27034354738, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨3164515156, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨33754829140, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r154691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45620473618 52242776064 :=
  path (face J) hinv route9r154691 (by decide +kernel)

/-- Row (2,9), `t = 154848 + 177147z`: buyer `45666774802 + 52242776064z`. -/
def route9r154848 : Chain :=
  ⟨⟨45666774802, 52242776064⟩, 15,
    [⟨⟨40592688715, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨1583863444, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨33789087604, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20296344340, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨24054926644, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r154848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45666774802 52242776064 :=
  path (face J) hinv route9r154848 (by decide +kernel)

/-- Row (2,9), `t = 154973 + 177147z`: buyer `45703638802 + 52242776064z`. -/
def route9r154973 : Chain :=
  ⟨⟨45703638802, 52242776064⟩, 15,
    [⟨⟨33816363499, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r154973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45703638802 52242776064 :=
  path (face J) hinv route9r154973 (by decide +kernel)

/-- Row (2,9), `t = 155700 + 177147z`: buyer `45918039826 + 52242776064z`. -/
def route9r155700 : Chain :=
  ⟨⟨45918039826, 52242776064⟩, 15,
    [⟨⟨33974999947, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10204008850, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r155700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45918039826 52242776064 :=
  path (face J) hinv route9r155700 (by decide +kernel)

/-- Row (2,9), `t = 155746 + 177147z`: buyer `45931605778 + 52242776064z`. -/
def route9r155746 : Chain :=
  ⟨⟨45931605778, 52242776064⟩, 15,
    [⟨⟨33985037467, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r155746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45931605778 52242776064 :=
  path (face J) hinv route9r155746 (by decide +kernel)

/-- Row (2,9), `t = 156240 + 177147z`: buyer `46077292306 + 52242776064z`. -/
def route9r156240 : Chain :=
  ⟨⟨46077292306, 52242776064⟩, 15,
    [⟨⟨34092831700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6392405908, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨10239398290, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r156240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46077292306 52242776064 :=
  path (face J) hinv route9r156240 (by decide +kernel)

/-- Row (2,9), `t = 156297 + 177147z`: buyer `46094102290 + 52242776064z`. -/
def route9r156297 : Chain :=
  ⟨⟨46094102290, 52242776064⟩, 15,
    [⟨⟨40972535371, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨45013771, 51018336⟩, false, 5, 5⟩,
     ⟨⟨14388160276, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17052634747, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r156297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46094102290 52242776064 :=
  path (face J) hinv route9r156297 (by decide +kernel)

/-- Row (2,9), `t = 156421 + 177147z`: buyer `46130671378 + 52242776064z`. -/
def route9r156421 : Chain :=
  ⟨⟨46130671378, 52242776064⟩, 15,
    [⟨⟨34132327156, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨899973451, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨12799622683, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r156421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46130671378 52242776064 :=
  path (face J) hinv route9r156421 (by decide +kernel)

/-- Row (2,9), `t = 156470 + 177147z`: buyer `46145122066 + 52242776064z`. -/
def route9r156470 : Chain :=
  ⟨⟨46145122066, 52242776064⟩, 15,
    [⟨⟨28808172532, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4557542923, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨34143019444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32409193906, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10803064699, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r156470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46145122066 52242776064 :=
  path (face J) hinv route9r156470 (by decide +kernel)

/-- Row (2,9), `t = 156838 + 177147z`: buyer `46253649682 + 52242776064z`. -/
def route9r156838 : Chain :=
  ⟨⟨46253649682, 52242776064⟩, 15,
    [⟨⟨34223319451, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r156838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46253649682 52242776064 :=
  path (face J) hinv route9r156838 (by decide +kernel)

/-- Row (2,9), `t = 156942 + 177147z`: buyer `46284320530 + 52242776064z`. -/
def route9r156942 : Chain :=
  ⟨⟨46284320530, 52242776064⟩, 15,
    [⟨⟨34246012978, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5417826292, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨8561503243, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10285404562, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r156942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46284320530 52242776064 :=
  path (face J) hinv route9r156942 (by decide +kernel)

/-- Row (2,9), `t = 157035 + 177147z`: buyer `46311747346 + 52242776064z`. -/
def route9r157035 : Chain :=
  ⟨⟨46311747346, 52242776064⟩, 15,
    [⟨⟨41165997643, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨19274796820, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨34266306196, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨24394665268, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r157035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46311747346 52242776064 :=
  path (face J) hinv route9r157035 (by decide +kernel)

/-- Row (2,9), `t = 157421 + 177147z`: buyer `46425583378 + 52242776064z`. -/
def route9r157421 : Chain :=
  ⟨⟨46425583378, 52242776064⟩, 15,
    [⟨⟨18340971211, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨7245815572, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10868723659, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨12881450260, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨34350534100, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r157421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46425583378 52242776064 :=
  path (face J) hinv route9r157421 (by decide +kernel)

/-- Row (2,9), `t = 157463 + 177147z`: buyer `46437969682 + 52242776064z`. -/
def route9r157463 : Chain :=
  ⟨⟨46437969682, 52242776064⟩, 15,
    [⟨⟨9172932283, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2147481163, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7247749042, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨17179849396, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r157463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46437969682 52242776064 :=
  path (face J) hinv route9r157463 (by decide +kernel)

/-- Row (2,9), `t = 157680 + 177147z`: buyer `46501965586 + 52242776064z`. -/
def route9r157680 : Chain :=
  ⟨⟨46501965586, 52242776064⟩, 15,
    [⟨⟨17203524850, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8164954171, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7257737035, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1209622834, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨10333770130, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r157680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46501965586 52242776064 :=
  path (face J) hinv route9r157680 (by decide +kernel)

/-- Row (2,9), `t = 157761 + 177147z`: buyer `46525853458 + 52242776064z`. -/
def route9r157761 : Chain :=
  ⟨⟨46525853458, 52242776064⟩, 15,
    [⟨⟨34424724466, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8606181115, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10339078546, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r157761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46525853458 52242776064 :=
  path (face J) hinv route9r157761 (by decide +kernel)

/-- Row (2,9), `t = 157886 + 177147z`: buyer `46562717458 + 52242776064z`. -/
def route9r157886 : Chain :=
  ⟨⟨46562717458, 52242776064⟩, 15,
    [⟨⟨36790295275, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨25839000244, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8613000082, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r157886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46562717458 52242776064 :=
  path (face J) hinv route9r157886 (by decide +kernel)

/-- Row (2,9), `t = 158031 + 177147z`: buyer `46605479698 + 52242776064z`. -/
def route9r158031 : Chain :=
  ⟨⟨46605479698, 52242776064⟩, 15,
    [⟨⟨34483640338, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4603010347, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨18412041394, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨10356773266, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r158031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46605479698 52242776064 :=
  path (face J) hinv route9r158031 (by decide +kernel)

/-- Row (2,9), `t = 158111 + 177147z`: buyer `46629072658 + 52242776064z`. -/
def route9r158111 : Chain :=
  ⟨⟨46629072658, 52242776064⟩, 15,
    [⟨⟨9210681019, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨34501096891, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r158111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46629072658 52242776064 :=
  path (face J) hinv route9r158111 (by decide +kernel)

/-- Row (2,9), `t = 158238 + 177147z`: buyer `46666526482 + 52242776064z`. -/
def route9r158238 : Chain :=
  ⟨⟨46666526482, 52242776064⟩, 15,
    [⟨⟨14566841371, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4316101147, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨38844910324, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10370339218, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r158238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46666526482 52242776064 :=
  path (face J) hinv route9r158238 (by decide +kernel)

/-- Row (2,9), `t = 158389 + 177147z`: buyer `46711058194 + 52242776064z`. -/
def route9r158389 : Chain :=
  ⟨⟨46711058194, 52242776064⟩, 15,
    [⟨⟨38881978228, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨25921318834, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨17280879211, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r158389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46711058194 52242776064 :=
  path (face J) hinv route9r158389 (by decide +kernel)

/-- Row (2,9), `t = 158481 + 177147z`: buyer `46738190098 + 52242776064z`. -/
def route9r158481 : Chain :=
  ⟨⟨46738190098, 52242776064⟩, 15,
    [⟨⟨43767632980, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨17290916722, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3077411698, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨34581832651, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10386264466, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r158481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46738190098 52242776064 :=
  path (face J) hinv route9r158481 (by decide +kernel)

/-- Row (2,9), `t = 158499 + 177147z`: buyer `46743498514 + 52242776064z`. -/
def route9r158499 : Chain :=
  ⟨⟨46743498514, 52242776064⟩, 15,
    [⟨⟨17292880594, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨512960203, 573308928⟩, false, 18, 18⟩,
     ⟨⟨19454490667, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨10387444114, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r158499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46743498514 52242776064 :=
  path (face J) hinv route9r158499 (by decide +kernel)

/-- Row (2,9), `t = 158605 + 177147z`: buyer `46774759186 + 52242776064z`. -/
def route9r158605 : Chain :=
  ⟨⟨46774759186, 52242776064⟩, 15,
    [⟨⟨34608891124, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2737617364, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨12319278139, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r158605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46774759186 52242776064 :=
  path (face J) hinv route9r158605 (by decide +kernel)

/-- Row (2,9), `t = 158736 + 177147z`: buyer `46813392658 + 52242776064z`. -/
def route9r158736 : Chain :=
  ⟨⟨46813392658, 52242776064⟩, 15,
    [⟨⟨41611904587, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨96323851, 107495424⟩, true, 14, 14⟩,
     ⟨⟨541210555, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4329684523, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨24658906420, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r158736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46813392658 52242776064 :=
  path (face J) hinv route9r158736 (by decide +kernel)

/-- Row (2,9), `t = 159605 + 177147z`: buyer `47069671186 + 52242776064z`. -/
def route9r159605 : Chain :=
  ⟨⟨47069671186, 52242776064⟩, 15,
    [⟨⟨27893138482, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6973284619, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨1549618804, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨34827098068, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r159605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47069671186 52242776064 :=
  path (face J) hinv route9r159605 (by decide +kernel)

/-- Row (2,9), `t = 159611 + 177147z`: buyer `47071440658 + 52242776064z`. -/
def route9r159611 : Chain :=
  ⟨⟨47071440658, 52242776064⟩, 15,
    [⟨⟨44079703003, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1377490699, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨4353550930, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨34828407307, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r159611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47071440658 52242776064 :=
  path (face J) hinv route9r159611 (by decide +kernel)

/-- Row (2,9), `t = 159660 + 177147z`: buyer `47085891346 + 52242776064z`. -/
def route9r159660 : Chain :=
  ⟨⟨47085891346, 52242776064⟩, 15,
    [⟨⟨34839099451, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11023308811, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨10463531410, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r159660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47085891346 52242776064 :=
  path (face J) hinv route9r159660 (by decide +kernel)

/-- Row (2,9), `t = 159669 + 177147z`: buyer `47088545554 + 52242776064z`. -/
def route9r159669 : Chain :=
  ⟨⟨47088545554, 52242776064⟩, 15,
    [⟨⟨34841063314, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2755982548, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨8710265620, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10464121234, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r159669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47088545554 52242776064 :=
  path (face J) hinv route9r159669 (by decide +kernel)

/-- Row (2,9), `t = 159935 + 177147z`: buyer `47166992146 + 52242776064z`. -/
def route9r159935 : Chain :=
  ⟨⟨47166992146, 52242776064⟩, 15,
    [⟨⟨17449553179, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r159935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47166992146 52242776064 :=
  path (face J) hinv route9r159935 (by decide +kernel)

/-- Row (2,9), `t = 159951 + 177147z`: buyer `47171710738 + 52242776064z`. -/
def route9r159951 : Chain :=
  ⟨⟨47171710738, 52242776064⟩, 15,
    [⟨⟨41930409547, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨2454088843, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4362824692, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨24847650100, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r159951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47171710738 52242776064 :=
  path (face J) hinv route9r159951 (by decide +kernel)

/-- Row (2,9), `t = 159953 + 177147z`: buyer `47172300562 + 52242776064z`. -/
def route9r159953 : Chain :=
  ⟨⟨47172300562, 52242776064⟩, 15,
    [⟨⟨12423980395, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1380442258, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨16565307211, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨17451517042, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r159953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47172300562 52242776064 :=
  path (face J) hinv route9r159953 (by decide +kernel)

/-- Row (2,9), `t = 160194 + 177147z`: buyer `47243374354 + 52242776064z`. -/
def route9r160194 : Chain :=
  ⟨⟨47243374354, 52242776064⟩, 15,
    [⟨⟨41994110539, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨97208587, 107495424⟩, true, 14, 14⟩,
     ⟨⟨546181588, 603979776⟩, true, 26, 26⟩,
     ⟨⟨614454292, 679477248⟩, false, 23, 23⟩,
     ⟨⟨24885398836, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r160194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47243374354 52242776064 :=
  path (face J) hinv route9r160194 (by decide +kernel)

/-- Row (2,9), `t = 160226 + 177147z`: buyer `47252811538 + 52242776064z`. -/
def route9r160226 : Chain :=
  ⟨⟨47252811538, 52242776064⟩, 15,
    [⟨⟨28001666098, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9333888715, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨4916616274, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨17481302290, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r160226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47252811538 52242776064 :=
  path (face J) hinv route9r160226 (by decide +kernel)

/-- Row (2,9), `t = 160245 + 177147z`: buyer `47258414866 + 52242776064z`. -/
def route9r160245 : Chain :=
  ⟨⟨47258414866, 52242776064⟩, 15,
    [⟨⟨44254793620, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9834398578, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨34966750411, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10501869970, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r160245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47258414866 52242776064 :=
  path (face J) hinv route9r160245 (by decide +kernel)

/-- Row (2,9), `t = 160344 + 177147z`: buyer `47287611154 + 52242776064z`. -/
def route9r160344 : Chain :=
  ⟨⟨47287611154, 52242776064⟩, 15,
    [⟨⟨34988353003, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10508358034, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r160344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47287611154 52242776064 :=
  path (face J) hinv route9r160344 (by decide +kernel)

/-- Row (2,9), `t = 160650 + 177147z`: buyer `47377854226 + 52242776064z`. -/
def route9r160650 : Chain :=
  ⟨⟨47377854226, 52242776064⟩, 15,
    [⟨⟨17527562164, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2772915058, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨10528412050, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r160650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47377854226 52242776064 :=
  path (face J) hinv route9r160650 (by decide +kernel)

/-- Row (2,9), `t = 160844 + 177147z`: buyer `47435067154 + 52242776064z`. -/
def route9r160844 : Chain :=
  ⟨⟨47435067154, 52242776064⟩, 15,
    [⟨⟨35097456475, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44420218354, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9871159627, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨33315163570, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨11105054587, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r160844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47435067154 52242776064 :=
  path (face J) hinv route9r160844 (by decide +kernel)

/-- Row (2,9), `t = 161027 + 177147z`: buyer `47489036050 + 52242776064z`. -/
def route9r161027 : Chain :=
  ⟨⟨47489036050, 52242776064⟩, 15,
    [⟨⟨9380550331, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨17568694171, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r161027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47489036050 52242776064 :=
  path (face J) hinv route9r161027 (by decide +kernel)

/-- Row (2,9), `t = 161166 + 177147z`: buyer `47530028818 + 52242776064z`. -/
def route9r161166 : Chain :=
  ⟨⟨47530028818, 52242776064⟩, 15,
    [⟨⟨42248914507, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨25036393330, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨17583859243, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨347727691, 382205952⟩, false, 19, 19⟩,
     ⟨⟨25036393780, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r161166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47530028818 52242776064 :=
  path (face J) hinv route9r161166 (by decide +kernel)

/-- Row (2,9), `t = 161387 + 177147z`: buyer `47595204370 + 52242776064z`. -/
def route9r161387 : Chain :=
  ⟨⟨47595204370, 52242776064⟩, 15,
    [⟨⟨35215942843, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r161387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47595204370 52242776064 :=
  path (face J) hinv route9r161387 (by decide +kernel)

/-- Row (2,9), `t = 161614 + 177147z`: buyer `47662149394 + 52242776064z`. -/
def route9r161614 : Chain :=
  ⟨⟨47662149394, 52242776064⟩, 15,
    [⟨⟨35265475819, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r161614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47662149394 52242776064 :=
  path (face J) hinv route9r161614 (by decide +kernel)

/-- Row (2,9), `t = 161708 + 177147z`: buyer `47689871122 + 52242776064z`. -/
def route9r161708 : Chain :=
  ⟨⟨47689871122, 52242776064⟩, 15,
    [⟨⟨29772551764, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨98127307, 107495424⟩, false, 14, 14⟩,
     ⟨⟨8821496818, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r161708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47689871122 52242776064 :=
  path (face J) hinv route9r161708 (by decide +kernel)

/-- Row (2,9), `t = 162129 + 177147z`: buyer `47814029074 + 52242776064z`. -/
def route9r162129 : Chain :=
  ⟨⟨47814029074, 52242776064⟩, 15,
    [⟨⟨42501359179, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨14925031444, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8844463099, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r162129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47814029074 52242776064 :=
  path (face J) hinv route9r162129 (by decide +kernel)

/-- Row (2,9), `t = 162522 + 177147z`: buyer `47929929490 + 52242776064z`. -/
def route9r162522 : Chain :=
  ⟨⟨47929929490, 52242776064⟩, 15,
    [⟨⟨19948279348, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4987069876, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨25247041300, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨17731803691, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10651095442, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r162522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47929929490 52242776064 :=
  path (face J) hinv route9r162522 (by decide +kernel)

/-- Row (2,9), `t = 162665 + 177147z`: buyer `47972101906 + 52242776064z`. -/
def route9r162665 : Chain :=
  ⟨⟨47972101906, 52242776064⟩, 15,
    [⟨⟨37903882987, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8423085106, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13310554258, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨5615389972, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨17747405659, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r162665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47972101906 52242776064 :=
  path (face J) hinv route9r162665 (by decide +kernel)

/-- Row (2,9), `t = 162982 + 177147z`: buyer `48065589010 + 52242776064z`. -/
def route9r162982 : Chain :=
  ⟨⟨48065589010, 52242776064⟩, 15,
    [⟨⟨35563982923, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26672987188, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨45010665883, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r162982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48065589010 52242776064 :=
  path (face J) hinv route9r162982 (by decide +kernel)

/-- Row (2,9), `t = 163031 + 177147z`: buyer `48080039698 + 52242776064z`. -/
def route9r163031 : Chain :=
  ⟨⟨48080039698, 52242776064⟩, 15,
    [⟨⟨30016132084, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4748645899, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8893668754, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨33768148402, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨11256049531, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r163031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48080039698 52242776064 :=
  path (face J) hinv route9r163031 (by decide +kernel)

/-- Row (2,9), `t = 163034 + 177147z`: buyer `48080924434 + 52242776064z`. -/
def route9r163034 : Chain :=
  ⟨⟨48080924434, 52242776064⟩, 15,
    [⟨⟨6331644370, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨35575329682, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r163034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48080924434 52242776064 :=
  path (face J) hinv route9r163034 (by decide +kernel)

/-- Row (2,9), `t = 163157 + 177147z`: buyer `48117198610 + 52242776064z`. -/
def route9r163157 : Chain :=
  ⟨⟨48117198610, 52242776064⟩, 15,
    [⟨⟨16897123243, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8448561586, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨556283890, 603979776⟩, true, 26, 26⟩,
     ⟨⟨35602169131, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r163157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48117198610 52242776064 :=
  path (face J) hinv route9r163157 (by decide +kernel)

/-- Row (2,9), `t = 163395 + 177147z`: buyer `48187387666 + 52242776064z`. -/
def route9r163395 : Chain :=
  ⟨⟨48187387666, 52242776064⟩, 15,
    [⟨⟨17827051195, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨25382656882, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨10708308370, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r163395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48187387666 52242776064 :=
  path (face J) hinv route9r163395 (by decide +kernel)

/-- Row (2,9), `t = 163479 + 177147z`: buyer `48212160274 + 52242776064z`. -/
def route9r163479 : Chain :=
  ⟨⟨48212160274, 52242776064⟩, 15,
    [⟨⟨42855253579, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨35672431771, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r163479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48212160274 52242776064 :=
  path (face J) hinv route9r163479 (by decide +kernel)

/-- Row (2,9), `t = 163522 + 177147z`: buyer `48224841490 + 52242776064z`. -/
def route9r163522 : Chain :=
  ⟨⟨48224841490, 52242776064⟩, 15,
    [⟨⟨20071020754, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨35681814667, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r163522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48224841490 52242776064 :=
  path (face J) hinv route9r163522 (by decide +kernel)

/-- Row (2,9), `t = 163596 + 177147z`: buyer `48246664978 + 52242776064z`. -/
def route9r163596 : Chain :=
  ⟨⟨48246664978, 52242776064⟩, 15,
    [⟨⟨42885924427, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨35697961972, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25413881140, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r163596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48246664978 52242776064 :=
  path (face J) hinv route9r163596 (by decide +kernel)

/-- Row (2,9), `t = 164298 + 177147z`: buyer `48453693202 + 52242776064z`. -/
def route9r164298 : Chain :=
  ⟨⟨48453693202, 52242776064⟩, 15,
    [⟨⟨43069949515, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨35851143259, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r164298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48453693202 52242776064 :=
  path (face J) hinv route9r164298 (by decide +kernel)

/-- Row (2,9), `t = 164303 + 177147z`: buyer `48455167762 + 52242776064z`. -/
def route9r164303 : Chain :=
  ⟨⟨48455167762, 52242776064⟩, 15,
    [⟨⟨17926117147, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r164303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48455167762 52242776064 :=
  path (face J) hinv route9r164303 (by decide +kernel)

/-- Row (2,9), `t = 164426 + 177147z`: buyer `48491441938 + 52242776064z`. -/
def route9r164426 : Chain :=
  ⟨⟨48491441938, 52242776064⟩, 15,
    [⟨⟨45409452715, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨630686836, 679477248⟩, true, 23, 23⟩,
     ⟨⟨8969768434, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨40363957963, 43486543872⟩, true, 29, 29⟩], 15⟩

theorem row9r164426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48491441938 52242776064 :=
  path (face J) hinv route9r164426 (by decide +kernel)

/-- Row (2,9), `t = 165033 + 177147z`: buyer `48670453522 + 52242776064z`. -/
def route9r165033 : Chain :=
  ⟨⟨48670453522, 52242776064⟩, 15,
    [⟨⟨18005762683, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4272851890, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨562680082, 603979776⟩, false, 26, 26⟩,
     ⟨⟨10815656338, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r165033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48670453522 52242776064 :=
  path (face J) hinv route9r165033 (by decide +kernel)

/-- Row (2,9), `t = 165673 + 177147z`: buyer `48859197202 + 52242776064z`. -/
def route9r165673 : Chain :=
  ⟨⟨48859197202, 52242776064⟩, 15,
    [⟨⟨25736531860, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15251278132, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨40670075188, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1129724299, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨40670075035, 43486543872⟩, false, 29, 29⟩], 15⟩

theorem row9r165673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48859197202 52242776064 :=
  path (face J) hinv route9r165673 (by decide +kernel)

/-- Row (2,9), `t = 165792 + 177147z`: buyer `48894291730 + 52242776064z`. -/
def route9r165792 : Chain :=
  ⟨⟨48894291730, 52242776064⟩, 15,
    [⟨⟨43461592651, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨40699287307, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6438754459, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨20349643762, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨36177144436, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r165792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48894291730 52242776064 :=
  path (face J) hinv route9r165792 (by decide +kernel)

/-- Row (2,9), `t = 165945 + 177147z`: buyer `48939413266 + 52242776064z`. -/
def route9r165945 : Chain :=
  ⟨⟨48939413266, 52242776064⟩, 15,
    [⟨⟨43501700683, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨47792395, 51018336⟩, false, 5, 5⟩,
     ⟨⟨7638158548, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨36210530098, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r165945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48939413266 52242776064 :=
  path (face J) hinv route9r165945 (by decide +kernel)

/-- Row (2,9), `t = 166310 + 177147z`: buyer `49047056146 + 52242776064z`. -/
def route9r166310 : Chain :=
  ⟨⟨49047056146, 52242776064⟩, 15,
    [⟨⟨38753229547, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8611828786, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4536271954, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r166310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49047056146 52242776064 :=
  path (face J) hinv route9r166310 (by decide +kernel)

/-- Row (2,9), `t = 166611 + 177147z`: buyer `49135824658 + 52242776064z`. -/
def route9r166611 : Chain :=
  ⟨⟨49135824658, 52242776064⟩, 15,
    [⟨⟨43676288587, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨13633445908, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5112542260, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨36355855924, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r166611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49135824658 52242776064 :=
  path (face J) hinv route9r166611 (by decide +kernel)

/-- Row (2,9), `t = 166755 + 177147z`: buyer `49178291986 + 52242776064z`. -/
def route9r166755 : Chain :=
  ⟨⟨49178291986, 52242776064⟩, 15,
    [⟨⟨43714037323, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨36387277723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25904614708, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r166755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49178291986 52242776064 :=
  path (face J) hinv route9r166755 (by decide +kernel)

/-- Row (2,9), `t = 166890 + 177147z`: buyer `49218105106 + 52242776064z`. -/
def route9r166890 : Chain :=
  ⟨⟨49218105106, 52242776064⟩, 15,
    [⟨⟨43749426763, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨36416735659, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r166890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49218105106 52242776064 :=
  path (face J) hinv route9r166890 (by decide +kernel)

/-- Row (2,9), `t = 167208 + 177147z`: buyer `49311887122 + 52242776064z`. -/
def route9r167208 : Chain :=
  ⟨⟨49311887122, 52242776064⟩, 15,
    [⟨⟨29221859035, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨5772219067, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨18243062731, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20523445579, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨23088876274, 24461180928⟩, false, 25, 25⟩], 15⟩

theorem row9r167208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49311887122 52242776064 :=
  path (face J) hinv route9r167208 (by decide +kernel)

/-- Row (2,9), `t = 167241 + 177147z`: buyer `49321619218 + 52242776064z`. -/
def route9r167241 : Chain :=
  ⟨⟨49321619218, 52242776064⟩, 15,
    [⟨⟨43841439307, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨721669780, 764411904⟩, true, 20, 20⟩,
     ⟨⟨36493326388, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25980112180, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r167241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49321619218 52242776064 :=
  path (face J) hinv route9r167241 (by decide +kernel)

/-- Row (2,9), `t = 167576 + 177147z`: buyer `49420414738 + 52242776064z`. -/
def route9r167576 : Chain :=
  ⟨⟨49420414738, 52242776064⟩, 15,
    [⟨⟨26032152619, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨214256395, 226492416⟩, false, 23, 23⟩,
     ⟨⟨18283212820, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2285401618, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨18283212811, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r167576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49420414738 52242776064 :=
  path (face J) hinv route9r167576 (by decide +kernel)

/-- Row (2,9), `t = 167727 + 177147z`: buyer `49464946450 + 52242776064z`. -/
def route9r167727 : Chain :=
  ⟨⟨49464946450, 52242776064⟩, 15,
    [⟨⟨43968841291, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨27449530507, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9149843467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨361883467, 382205952⟩, false, 19, 19⟩,
     ⟨⟨26055609652, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r167727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49464946450 52242776064 :=
  path (face J) hinv route9r167727 (by decide +kernel)

/-- Row (2,9), `t = 168497 + 177147z`: buyer `49692028690 + 52242776064z`. -/
def route9r168497 : Chain :=
  ⟨⟨49692028690, 52242776064⟩, 15,
    [⟨⟨39262837483, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8725074994, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨153370459, 161243136⟩, true, 13, 13⟩,
     ⟨⟨9191848555, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r168497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49692028690 52242776064 :=
  path (face J) hinv route9r168497 (by decide +kernel)

/-- Row (2,9), `t = 168548 + 177147z`: buyer `49707069202 + 52242776064z`. -/
def route9r168548 : Chain :=
  ⟨⟨49707069202, 52242776064⟩, 15,
    [⟨⟨26183147563, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨71833051, 75497472⟩, true, 23, 23⟩,
     ⟨⟨53874802, 56623104⟩, false, 21, 21⟩,
     ⟨⟨861996628, 905969664⟩, false, 25, 25⟩,
     ⟨⟨20687919058, 21743271936⟩, true, 28, 28⟩], 15⟩

theorem row9r168548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49707069202 52242776064 :=
  path (face J) hinv route9r168548 (by decide +kernel)

/-- Row (2,9), `t = 168873 + 177147z`: buyer `49802915602 + 52242776064z`. -/
def route9r168873 : Chain :=
  ⟨⟨49802915602, 52242776064⟩, 15,
    [⟨⟨2303090002, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨24901457842, 26121388032⟩, true, 14, 14⟩,
     ⟨⟨307425403, 322486272⟩, false, 14, 14⟩,
     ⟨⟨18424719892, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨31091715028, 32614907904⟩, false, 27, 27⟩], 15⟩

theorem row9r168873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49802915602 52242776064 :=
  path (face J) hinv route9r168873 (by decide +kernel)

/-- Row (2,9), `t = 169054 + 177147z`: buyer `49856294674 + 52242776064z`. -/
def route9r169054 : Chain :=
  ⟨⟨49856294674, 52242776064⟩, 15,
    [⟨⟨35015669236, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨18444467755, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨615509812, 644972544⟩, true, 15, 15⟩,
     ⟨⟨14426011, 15116544⟩, false, 8, 8⟩,
     ⟨⟨13130875963, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r169054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49856294674 52242776064 :=
  path (face J) hinv route9r169054 (by decide +kernel)

/-- Row (2,9), `t = 169659 + 177147z`: buyer `50034716434 + 52242776064z`. -/
def route9r169659 : Chain :=
  ⟨⟨50034716434, 52242776064⟩, 15,
    [⟨⟨18510475348, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10412142706, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨35140981618, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15618213298, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨11118825874, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r169659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50034716434 52242776064 :=
  path (face J) hinv route9r169659 (by decide +kernel)

/-- Row (2,9), `t = 169694 + 177147z`: buyer `50045038354 + 52242776064z`. -/
def route9r169694 : Chain :=
  ⟨⟨50045038354, 52242776064⟩, 15,
    [⟨⟨9885439675, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9257146939, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨102973330, 107495424⟩, false, 14, 14⟩,
     ⟨⟨37028587915, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨46864306603, 48922361856⟩, true, 26, 26⟩], 15⟩

theorem row9r169694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50045038354 52242776064 :=
  path (face J) hinv route9r169694 (by decide +kernel)

/-- Row (2,9), `t = 170447 + 177147z`: buyer `50267107090 + 52242776064z`. -/
def route9r170447 : Chain :=
  ⟨⟨50267107090, 52242776064⟩, 15,
    [⟨⟨17652097963, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7845376852, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨37192897675, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2615125618, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨13947336658, 14495514624⟩, true, 29, 29⟩], 15⟩

theorem row9r170447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50267107090 52242776064 :=
  path (face J) hinv route9r170447 (by decide +kernel)

/-- Row (2,9), `t = 170512 + 177147z`: buyer `50286276370 + 52242776064z`. -/
def route9r170512 : Chain :=
  ⟨⟨50286276370, 52242776064⟩, 15,
    [⟨⟨35317659124, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8829414802, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4650885163, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨14550427, 15116544⟩, false, 8, 8⟩,
     ⟨⟨13244122171, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r170512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50286276370 52242776064 :=
  path (face J) hinv route9r170512 (by decide +kernel)

/-- Row (2,9), `t = 170577 + 177147z`: buyer `50305445650 + 52242776064z`. -/
def route9r170577 : Chain :=
  ⟨⟨50305445650, 52242776064⟩, 15,
    [⟨⟨37221264667, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11178987922, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r170577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50305445650 52242776064 :=
  path (face J) hinv route9r170577 (by decide +kernel)

/-- Row (2,9), `t = 170721 + 177147z`: buyer `50347912978 + 52242776064z`. -/
def route9r170721 : Chain :=
  ⟨⟨50347912978, 52242776064⟩, 15,
    [⟨⟨47147931316, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨18626343220, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2328292891, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨11188425106, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r170721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50347912978 52242776064 :=
  path (face J) hinv route9r170721 (by decide +kernel)

/-- Row (2,9), `t = 170735 + 177147z`: buyer `50352041746 + 52242776064z`. -/
def route9r170735 : Chain :=
  ⟨⟨50352041746, 52242776064⟩, 15,
    [⟨⟨26522886187, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1746362827, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨20956354507, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2328483835, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r170735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50352041746 52242776064 :=
  path (face J) hinv route9r170735 (by decide +kernel)

/-- Row (2,9), `t = 170865 + 177147z`: buyer `50390380306 + 52242776064z`. -/
def route9r170865 : Chain :=
  ⟨⟨50390380306, 52242776064⟩, 15,
    [⟨⟨9321027067, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨31458466324, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨15729233140, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨11197862290, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r170865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50390380306 52242776064 :=
  path (face J) hinv route9r170865 (by decide +kernel)

/-- Row (2,9), `t = 171221 + 177147z`: buyer `50495368978 + 52242776064z`. -/
def route9r171221 : Chain :=
  ⟨⟨50495368978, 52242776064⟩, 15,
    [⟨⟨26598383659, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨9340447483, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r171221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50495368978 52242776064 :=
  path (face J) hinv route9r171221 (by decide +kernel)

/-- Row (2,9), `t = 171369 + 177147z`: buyer `50539015954 + 52242776064z`. -/
def route9r171369 : Chain :=
  ⟨⟨50539015954, 52242776064⟩, 15,
    [⟨⟨42068345140, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨37394084692, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1168565140, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨3505695355, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨11230892434, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r171369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50539015954 52242776064 :=
  path (face J) hinv route9r171369 (by decide +kernel)

/-- Row (2,9), `t = 171442 + 177147z`: buyer `50560544530 + 52242776064z`. -/
def route9r171442 : Chain :=
  ⟨⟨50560544530, 52242776064⟩, 15,
    [⟨⟨37410013675, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39949072219, 41278242816⟩, true, 21, 21⟩], 15⟩

theorem row9r171442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50560544530 52242776064 :=
  path (face J) hinv route9r171442 (by decide +kernel)

/-- Row (2,9), `t = 171585 + 177147z`: buyer `50602716946 + 52242776064z`. -/
def route9r171585 : Chain :=
  ⟨⟨50602716946, 52242776064⟩, 15,
    [⟨⟨18720608635, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3948878395, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨138827755, 143327232⟩, false, 16, 16⟩,
     ⟨⟨11245048210, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r171585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50602716946 52242776064 :=
  path (face J) hinv route9r171585 (by decide +kernel)

/-- Row (2,9), `t = 171858 + 177147z`: buyer `50683227922 + 52242776064z`. -/
def route9r171858 : Chain :=
  ⟨⟨50683227922, 52242776064⟩, 15,
    [⟨⟨45051758155, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨18750393883, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨35596450891, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨26697338164, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r171858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50683227922 52242776064 :=
  path (face J) hinv route9r171858 (by decide +kernel)

/-- Row (2,9), `t = 172008 + 177147z`: buyer `50727464722 + 52242776064z`. -/
def route9r172008 : Chain :=
  ⟨⟨50727464722, 52242776064⟩, 15,
    [⟨⟨42225208660, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨293230612, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1319537755, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨11272769938, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r172008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50727464722 52242776064 :=
  path (face J) hinv route9r172008 (by decide +kernel)

/-- Row (2,9), `t = 172054 + 177147z`: buyer `50741030674 + 52242776064z`. -/
def route9r172054 : Chain :=
  ⟨⟨50741030674, 52242776064⟩, 15,
    [⟨⟨17818523803, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4692944539, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨18771778162, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r172054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50741030674 52242776064 :=
  path (face J) hinv route9r172054 (by decide +kernel)

/-- Row (2,9), `t = 172071 + 177147z`: buyer `50746044178 + 52242776064z`. -/
def route9r172071 : Chain :=
  ⟨⟨50746044178, 52242776064⟩, 15,
    [⟨⟨37547265844, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1485023698, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨11276898706, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r172071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50746044178 52242776064 :=
  path (face J) hinv route9r172071 (by decide +kernel)

/-- Row (2,9), `t = 172490 + 177147z`: buyer `50869612306 + 52242776064z`. -/
def route9r172490 : Chain :=
  ⟨⟨50869612306, 52242776064⟩, 15,
    [⟨⟨17863677298, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨18819347275, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r172490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50869612306 52242776064 :=
  path (face J) hinv route9r172490 (by decide +kernel)

/-- Row (2,9), `t = 172699 + 177147z`: buyer `50931248914 + 52242776064z`. -/
def route9r172699 : Chain :=
  ⟨⟨50931248914, 52242776064⟩, 15,
    [⟨⟨35770643956, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9421074955, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨628780852, 644972544⟩, true, 15, 15⟩,
     ⟨⟨14737051, 15116544⟩, false, 8, 8⟩,
     ⟨⟨13413991483, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r172699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50931248914 52242776064 :=
  path (face J) hinv route9r172699 (by decide +kernel)

/-- Row (2,9), `t = 172890 + 177147z`: buyer `50987577106 + 52242776064z`. -/
def route9r172890 : Chain :=
  ⟨⟨50987577106, 52242776064⟩, 15,
    [⟨⟨37725977332, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨746045938, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1416321586, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨47746940059, 48922361856⟩, false, 26, 26⟩], 15⟩

theorem row9r172890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50987577106 52242776064 :=
  path (face J) hinv route9r172890 (by decide +kernel)

/-- Row (2,9), `t = 173034 + 177147z`: buyer `51030044434 + 52242776064z`. -/
def route9r173034 : Chain :=
  ⟨⟨51030044434, 52242776064⟩, 15,
    [⟨⟨37757399131, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11340009874, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r173034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51030044434 52242776064 :=
  path (face J) hinv route9r173034 (by decide +kernel)

/-- Row (2,9), `t = 173316 + 177147z`: buyer `51113209618 + 52242776064z`. -/
def route9r173316 : Chain :=
  ⟨⟨51113209618, 52242776064⟩, 15,
    [⟨⟨45433964107, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨4727366578, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2363683339, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨26923830580, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r173316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51113209618 52242776064 :=
  path (face J) hinv route9r173316 (by decide +kernel)

/-- Row (2,9), `t = 173386 + 177147z`: buyer `51133853458 + 52242776064z`. -/
def route9r173386 : Chain :=
  ⟨⟨51133853458, 52242776064⟩, 15,
    [⟨⟨18917103988, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨665054443, 679477248⟩, false, 23, 23⟩,
     ⟨⟨249395419, 254803968⟩, true, 20, 20⟩,
     ⟨⟨18917103979, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨40402057051, 41278242816⟩, true, 21, 21⟩], 15⟩

theorem row9r173386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51133853458 52242776064 :=
  path (face J) hinv route9r173386 (by decide +kernel)

/-- Row (2,9), `t = 173497 + 177147z`: buyer `51166588690 + 52242776064z`. -/
def route9r173497 : Chain :=
  ⟨⟨51166588690, 52242776064⟩, 15,
    [⟨⟨35935930603, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨25583294386, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨1263372562, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨18929214523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨37858428946, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r173497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51166588690 52242776064 :=
  path (face J) hinv route9r173497 (by decide +kernel)

/-- Row (2,9), `t = 173802 + 177147z`: buyer `51256536850 + 52242776064z`. -/
def route9r173802 : Chain :=
  ⟨⟨51256536850, 52242776064⟩, 15,
    [⟨⟨45561366091, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨105466123, 107495424⟩, true, 14, 14⟩,
     ⟨⟨4740622642, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨10666401202, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨26999328052, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r173802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51256536850 52242776064 :=
  path (face J) hinv route9r173802 (by decide +kernel)

/-- Row (2,9), `t = 173942 + 177147z`: buyer `51297824530 + 52242776064z`. -/
def route9r173942 : Chain :=
  ⟨⟨51297824530, 52242776064⟩, 15,
    [⟨⟨30398710834, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨37955531035, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r173942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51297824530 52242776064 :=
  path (face J) hinv route9r173942 (by decide +kernel)

/-- Row (2,9), `t = 174092 + 177147z`: buyer `51342061330 + 52242776064z`. -/
def route9r174092 : Chain :=
  ⟨⟨51342061330, 52242776064⟩, 15,
    [⟨⟨18029585323, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9014792626, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨9497065492, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28491196555, 28991029248⟩, true, 30, 30⟩], 15⟩

theorem row9r174092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51342061330 52242776064 :=
  path (face J) hinv route9r174092 (by decide +kernel)

/-- Row (2,9), `t = 174528 + 177147z`: buyer `51470642962 + 52242776064z`. -/
def route9r174528 : Chain :=
  ⟨⟨51470642962, 52242776064⟩, 15,
    [⟨⟨38083400308, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2380212523, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1785159316, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1190106226, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨11437920658, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r174528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51470642962 52242776064 :=
  path (face J) hinv route9r174528 (by decide +kernel)

/-- Row (2,9), `t = 174592 + 177147z`: buyer `51489517330 + 52242776064z`. -/
def route9r174592 : Chain :=
  ⟨⟨51489517330, 52242776064⟩, 15,
    [⟨⟨38097365554, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13561025140, 13759414272⟩, false, 21, 21⟩], 15⟩

theorem row9r174592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51489517330 52242776064 :=
  path (face J) hinv route9r174592 (by decide +kernel)

/-- Row (2,9), `t = 174617 + 177147z`: buyer `51496890130 + 52242776064z`. -/
def route9r174617 : Chain :=
  ⟨⟨51496890130, 52242776064⟩, 15,
    [⟨⟨30516675634, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨50289931, 51018336⟩, false, 5, 5⟩,
     ⟨⟨595356562, 603979776⟩, true, 26, 26⟩,
     ⟨⟨38102820724, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r174617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51496890130 52242776064 :=
  path (face J) hinv route9r174617 (by decide +kernel)

/-- Row (2,9), `t = 174681 + 177147z`: buyer `51515764498 + 52242776064z`. -/
def route9r174681 : Chain :=
  ⟨⟨51515764498, 52242776064⟩, 15,
    [⟨⟨38116785970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4764598228, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11447947666, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r174681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51515764498 52242776064 :=
  path (face J) hinv route9r174681 (by decide +kernel)

/-- Row (2,9), `t = 174947 + 177147z`: buyer `51594211090 + 52242776064z`. -/
def route9r174947 : Chain :=
  ⟨⟨51594211090, 52242776064⟩, 15,
    [⟨⟨36236263483, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19087414507, 19327352832⟩, false, 31, 31⟩], 15⟩

theorem row9r174947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51594211090 52242776064 :=
  path (face J) hinv route9r174947 (by decide +kernel)

/-- Row (2,9), `t = 175126 + 177147z`: buyer `51647000338 + 52242776064z`. -/
def route9r175126 : Chain :=
  ⟨⟨51647000338, 52242776064⟩, 15,
    [⟨⟨12091113019, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨38213888059, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r175126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51647000338 52242776064 :=
  path (face J) hinv route9r175126 (by decide +kernel)

/-- Row (2,9), `t = 175626 + 177147z`: buyer `51794456338 + 52242776064z`. -/
def route9r175626 : Chain :=
  ⟨⟨51794456338, 52242776064⟩, 15,
    [⟨⟨38322991531, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11509879186, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r175626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51794456338 52242776064 :=
  path (face J) hinv route9r175626 (by decide +kernel)

/-- Row (2,9), `t = 176135 + 177147z`: buyer `51944566546 + 52242776064z`. -/
def route9r176135 : Chain :=
  ⟨⟨51944566546, 52242776064⟩, 15,
    [⟨⟨18241164658, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨32428737172, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9608514715, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r176135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51944566546 52242776064 :=
  path (face J) hinv route9r176135 (by decide +kernel)

/-- Row (2,9), `t = 176153 + 177147z`: buyer `51949874962 + 52242776064z`. -/
def route9r176153 : Chain :=
  ⟨⟨51949874962, 52242776064⟩, 15,
    [⟨⟨32432051188, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5130851851, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨14414245012, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4804748299, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12162019195, 12230590464⟩, false, 24, 24⟩], 15⟩

theorem row9r176153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51949874962 52242776064 :=
  path (face J) hinv route9r176153 (by decide +kernel)

/-- Row (2,9), `t = 176273 + 177147z`: buyer `51985264402 + 52242776064z`. -/
def route9r176273 : Chain :=
  ⟨⟨51985264402, 52242776064⟩, 15,
    [⟨⟨21636096427, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2704512043, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4808021428, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r176273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51985264402 52242776064 :=
  path (face J) hinv route9r176273 (by decide +kernel)

/-- Row (2,9), `t = 176310 + 177147z`: buyer `51996176146 + 52242776064z`. -/
def route9r176310 : Chain :=
  ⟨⟨51996176146, 52242776064⟩, 15,
    [⟨⟨38472245083, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11554705810, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r176310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51996176146 52242776064 :=
  path (face J) hinv route9r176310 (by decide +kernel)

/-- Row (2,9), `t = 176399 + 177147z`: buyer `52022423314 + 52242776064z`. -/
def route9r176399 : Chain :=
  ⟨⟨52022423314, 52242776064⟩, 15,
    [⟨⟨6850689490, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8119335691, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨38491665499, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r176399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52022423314 52242776064 :=
  path (face J) hinv route9r176399 (by decide +kernel)

/-- Row (2,9), `t = 176528 + 177147z`: buyer `52060466962 + 52242776064z`. -/
def route9r176528 : Chain :=
  ⟨⟨52060466962, 52242776064⟩, 15,
    [⟨⟨13711398706, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨36563729995, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4062636667, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨38519814196, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r176528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52060466962 52242776064 :=
  path (face J) hinv route9r176528 (by decide +kernel)

/-- Row (2,9), `t = 176718 + 177147z`: buyer `52116500242 + 52242776064z`. -/
def route9r176718 : Chain :=
  ⟨⟨52116500242, 52242776064⟩, 15,
    [⟨⟨46325777995, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨21690715924, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨35745202, 35831808⟩, true, 14, 14⟩,
     ⟨⟨4820159188, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨27452312884, 27518828544⟩, false, 22, 22⟩], 15⟩

theorem row9r176718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52116500242 52242776064 :=
  path (face J) hinv route9r176718 (by decide +kernel)

/-- Row (2,9), `t = 176853 + 177147z`: buyer `52156313362 + 52242776064z`. -/
def route9r176853 : Chain :=
  ⟨⟨52156313362, 52242776064⟩, 15,
    [⟨⟨46361167435, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨38590731451, 38654705664⟩, true, 32, 32⟩], 15⟩

theorem row9r176853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52156313362 52242776064 :=
  path (face J) hinv route9r176853 (by decide +kernel)

/-- Row (2,9), `t = 177074 + 177147z`: buyer `52221488914 + 52242776064z`. -/
def route9r177074 : Chain :=
  ⟨⟨52221488914, 52242776064⟩, 15,
    [⟨⟨30946067506, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨214903243, 214990848⟩, true, 15, 15⟩,
     ⟨⟨38638955188, 38654705664⟩, false, 32, 32⟩], 15⟩

theorem row9r177074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52221488914 52242776064 :=
  path (face J) hinv route9r177074 (by decide +kernel)

/-- Row (2,9), `t = 177129 + 177147z`: buyer `52237709074 + 52242776064z`. -/
def route9r177129 : Chain :=
  ⟨⟨52237709074, 52242776064⟩, 15,
    [⟨⟨38650956571, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1451047474, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨41274239410, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨46433519380, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨905881771, 905969664⟩, true, 25, 25⟩,
     ⟨⟨11608379794, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r177129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52237709074 52242776064 :=
  path (face J) hinv route9r177129 (by decide +kernel)

/-- Row (2,9), `t = 177138 + 177147z`: buyer `52240363282 + 52242776064z`. -/
def route9r177138 : Chain :=
  ⟨⟨52240363282, 52242776064⟩, 15,
    [⟨⟨38652920434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1451121202, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨20638168210, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨11608969618, 11609505792⟩, false, 16, 16⟩], 15⟩

theorem row9r177138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52240363282 52242776064 :=
  path (face J) hinv route9r177138 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row9
