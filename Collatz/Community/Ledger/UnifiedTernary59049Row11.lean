import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,11): 614 new classes

Formalizes the 614 new exact face-price Bottom-helper paths of
n-39a4e156f2 on row (2,11) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 614 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 3557 mod-19683 classes,
whose 10671 lifts are excluded; parents t=1673, 1824, 3122, 7586, 7991, 13723, 14541, 15164, 15767, 16647, 18080 mod 19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 23 + 59049z`: buyer `27225874 + 69657034752z`. -/
def route11r23 : Chain :=
  ⟨⟨27225874, 69657034752⟩, 17,
    [⟨⟨2268820, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨15108427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨16996978, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r23_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27225874 69657034752 :=
  path (face J) hinv route11r23 (by decide +kernel)

/-- Row (2,11), `t = 124 + 59049z`: buyer `146370322 + 69657034752z`. -/
def route11r124 : Chain :=
  ⟨⟨146370322, 69657034752⟩, 17,
    [⟨⟨12850066, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨45689131, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨25700212, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨40612564, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146370322 69657034752 :=
  path (face J) hinv route11r124 (by decide +kernel)

/-- Row (2,11), `t = 204 + 59049z`: buyer `240742162 + 69657034752z`. -/
def route11r204 : Chain :=
  ⟨⟨240742162, 69657034752⟩, 17,
    [⟨⟨126810667, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨133594930, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16699348, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨190216027, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240742162 69657034752 :=
  path (face J) hinv route11r204 (by decide +kernel)

/-- Row (2,11), `t = 295 + 59049z`: buyer `348090130 + 69657034752z`. -/
def route11r295 : Chain :=
  ⟨⟨348090130, 69657034752⟩, 17,
    [⟨⟨193165291, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348090130 69657034752 :=
  path (face J) hinv route11r295 (by decide +kernel)

/-- Row (2,11), `t = 487 + 59049z`: buyer `574582546 + 69657034752z`. -/
def route11r487 : Chain :=
  ⟨⟨574582546, 69657034752⟩, 17,
    [⟨⟨159426235, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨151330420, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21280843, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨59784715, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨538063579, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 574582546 69657034752 :=
  path (face J) hinv route11r487 (by decide +kernel)

/-- Row (2,11), `t = 493 + 59049z`: buyer `581660434 + 69657034752z`. -/
def route11r493 : Chain :=
  ⟨⟨581660434, 69657034752⟩, 17,
    [⟨⟨544691611, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨161390107, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 581660434 69657034752 :=
  path (face J) hinv route11r493 (by decide +kernel)

/-- Row (2,11), `t = 841 + 59049z`: buyer `992177938 + 69657034752z`. -/
def route11r841 : Chain :=
  ⟨⟨992177938, 69657034752⟩, 17,
    [⟨⟨837150130, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨154852948, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨309705940, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨550588267, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 992177938 69657034752 :=
  path (face J) hinv route11r841 (by decide +kernel)

/-- Row (2,11), `t = 852 + 59049z`: buyer `1005154066 + 69657034752z`. -/
def route11r852 : Chain :=
  ⟨⟨1005154066, 69657034752⟩, 17,
    [⟨⟨848098738, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨313756363, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨209170747, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨278894548, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1005154066 69657034752 :=
  path (face J) hinv route11r852 (by decide +kernel)

/-- Row (2,11), `t = 880 + 59049z`: buyer `1038184210 + 69657034752z`. -/
def route11r880 : Chain :=
  ⟨⟨1038184210, 69657034752⟩, 17,
    [⟨⟨91143739, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨121525003, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨34178923, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨144029620, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1038184210 69657034752 :=
  path (face J) hinv route11r880 (by decide +kernel)

/-- Row (2,11), `t = 942 + 59049z`: buyer `1111322386 + 69657034752z`. -/
def route11r942 : Chain :=
  ⟨⟨1111322386, 69657034752⟩, 17,
    [⟨⟨308352475, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨231264370, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨520344820, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1111322386 69657034752 :=
  path (face J) hinv route11r942 (by decide +kernel)

/-- Row (2,11), `t = 943 + 59049z`: buyer `1112502034 + 69657034752z`. -/
def route11r943 : Chain :=
  ⟨⟨1112502034, 69657034752⟩, 17,
    [⟨⟨439506955, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨260448562, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨617359627, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨308679796, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1112502034 69657034752 :=
  path (face J) hinv route11r943 (by decide +kernel)

/-- Row (2,11), `t = 1021 + 59049z`: buyer `1204514578 + 69657034752z`. -/
def route11r1021 : Chain :=
  ⟨⟨1204514578, 69657034752⟩, 17,
    [⟨⟨422984530, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨83552500, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨375986260, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r1021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1204514578 69657034752 :=
  path (face J) hinv route11r1021 (by decide +kernel)

/-- Row (2,11), `t = 1023 + 59049z`: buyer `1206873874 + 69657034752z`. -/
def route11r1023 : Chain :=
  ⟨⟨1206873874, 69657034752⟩, 17,
    [⟨⟨669729259, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r1023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1206873874 69657034752 :=
  path (face J) hinv route11r1023 (by decide +kernel)

/-- Row (2,11), `t = 1025 + 59049z`: buyer `1209233170 + 69657034752z`. -/
def route11r1025 : Chain :=
  ⟨⟨1209233170, 69657034752⟩, 17,
    [⟨⟨100769428, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨671038507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨503279092, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨23591179, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨268718482, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r1025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1209233170 69657034752 :=
  path (face J) hinv route11r1025 (by decide +kernel)

/-- Row (2,11), `t = 1044 + 59049z`: buyer `1231646482 + 69657034752z`. -/
def route11r1044 : Chain :=
  ⟨⟨1231646482, 69657034752⟩, 17,
    [⟨⟨1039201714, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨42717268, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨15643, 884736⟩, false, 15, 15⟩,
     ⟨⟨950347, 53747712⟩, false, 13, 13⟩,
     ⟨⟨30411028, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨768910834, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r1044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1231646482 69657034752 :=
  path (face J) hinv route11r1044 (by decide +kernel)

/-- Row (2,11), `t = 1216 + 59049z`: buyer `1434545938 + 69657034752z`. -/
def route11r1216 : Chain :=
  ⟨⟨1434545938, 69657034752⟩, 17,
    [⟨⟨1343369899, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨67244338, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨167921236, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨94455730, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨398035540, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1434545938 69657034752 :=
  path (face J) hinv route11r1216 (by decide +kernel)

/-- Row (2,11), `t = 1518 + 59049z`: buyer `1790799634 + 69657034752z`. -/
def route11r1518 : Chain :=
  ⟨⟨1790799634, 69657034752⟩, 17,
    [⟨⟨993766546, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨372662452, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨124220818, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨471650932, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r1518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1790799634 69657034752 :=
  path (face J) hinv route11r1518 (by decide +kernel)

/-- Row (2,11), `t = 1671 + 59049z`: buyer `1971285778 + 69657034752z`. -/
def route11r1671 : Chain :=
  ⟨⟨1971285778, 69657034752⟩, 17,
    [⟨⟨1663272370, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨1845995995, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨546961771, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1230663988, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14421844, 509607936⟩, true, 21, 21⟩,
     ⟨⟨546961780, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1971285778 69657034752 :=
  path (face J) hinv route11r1671 (by decide +kernel)

/-- Row (2,11), `t = 1673 + 59049z`: buyer `1973645074 + 69657034752z`. -/
def route11r1673 : Chain :=
  ⟨⟨1973645074, 69657034752⟩, 17,
    [⟨⟨164470420, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨547616404, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨924102676, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨438587794, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r1673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1973645074 69657034752 :=
  path (face J) hinv route11r1673 (by decide +kernel)

/-- Row (2,11), `t = 1771 + 59049z`: buyer `2089250578 + 69657034752z`. -/
def route11r1771 : Chain :=
  ⟨⟨2089250578, 69657034752⟩, 17,
    [⟨⟨1762805170, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨579692818, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r1771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2089250578 69657034752 :=
  path (face J) hinv route11r1771 (by decide +kernel)

/-- Row (2,11), `t = 1824 + 59049z`: buyer `2151771922 + 69657034752z`. -/
def route11r1824 : Chain :=
  ⟨⟨2151771922, 69657034752⟩, 17,
    [⟨⟨1007505460, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨298520155, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨335835154, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r1824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2151771922 69657034752 :=
  path (face J) hinv route11r1824 (by decide +kernel)

/-- Row (2,11), `t = 1839 + 59049z`: buyer `2169466642 + 69657034752z`. -/
def route11r1839 : Chain :=
  ⟨⟨2169466642, 69657034752⟩, 17,
    [⟨⟨1015790482, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨507895282, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1203899860, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r1839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2169466642 69657034752 :=
  path (face J) hinv route11r1839 (by decide +kernel)

/-- Row (2,11), `t = 2053 + 59049z`: buyer `2421911314 + 69657034752z`. -/
def route11r2053 : Chain :=
  ⟨⟨2421911314, 69657034752⟩, 17,
    [⟨⟨335997172, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1007991595, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨159467410, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨717603346, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1275739291, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r2053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2421911314 69657034752 :=
  path (face J) hinv route11r2053 (by decide +kernel)

/-- Row (2,11), `t = 2112 + 59049z`: buyer `2491510546 + 69657034752z`. -/
def route11r2112 : Chain :=
  ⟨⟨2491510546, 69657034752⟩, 17,
    [⟨⟨1182494260, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨656200306, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8101234, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1382611348, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2491510546 69657034752 :=
  path (face J) hinv route11r2112 (by decide +kernel)

/-- Row (2,11), `t = 2176 + 59049z`: buyer `2567008018 + 69657034752z`. -/
def route11r2176 : Chain :=
  ⟨⟨2567008018, 69657034752⟩, 17,
    [⟨⟨676084402, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2136760651, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨356126770, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r2176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2567008018 69657034752 :=
  path (face J) hinv route11r2176 (by decide +kernel)

/-- Row (2,11), `t = 2203 + 59049z`: buyer `2598858514 + 69657034752z`. -/
def route11r2203 : Chain :=
  ⟨⟨2598858514, 69657034752⟩, 17,
    [⟨⟨2053419067, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1442181835, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨360545419, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1442181844, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2598858514 69657034752 :=
  path (face J) hinv route11r2203 (by decide +kernel)

/-- Row (2,11), `t = 2350 + 59049z`: buyer `2772266770 + 69657034752z`. -/
def route11r2350 : Chain :=
  ⟨⟨2772266770, 69657034752⟩, 17,
    [⟨⟨48075346, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2307616660, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r2350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2772266770 69657034752 :=
  path (face J) hinv route11r2350 (by decide +kernel)

/-- Row (2,11), `t = 2385 + 59049z`: buyer `2813554450 + 69657034752z`. -/
def route11r2385 : Chain :=
  ⟨⟨2813554450, 69657034752⟩, 17,
    [⟨⟨833645746, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨780661396, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨195165451, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨36593524, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1561322836, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2813554450 69657034752 :=
  path (face J) hinv route11r2385 (by decide +kernel)

/-- Row (2,11), `t = 2410 + 59049z`: buyer `2843045650 + 69657034752z`. -/
def route11r2410 : Chain :=
  ⟨⟨2843045650, 69657034752⟩, 17,
    [⟨⟨2398819762, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨748785682, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨665586964, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨788844178, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r2410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2843045650 69657034752 :=
  path (face J) hinv route11r2410 (by decide +kernel)

/-- Row (2,11), `t = 2567 + 59049z`: buyer `3028250386 + 69657034752z`. -/
def route11r2567 : Chain :=
  ⟨⟨3028250386, 69657034752⟩, 17,
    [⟨⟨1345889044, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1260347860, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1680463828, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3028250386 69657034752 :=
  path (face J) hinv route11r2567 (by decide +kernel)

/-- Row (2,11), `t = 2581 + 59049z`: buyer `3044765458 + 69657034752z`. -/
def route11r2581 : Chain :=
  ⟨⟨3044765458, 69657034752⟩, 17,
    [⟨⟨1900832050, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨158402674, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨844814260, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r2581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3044765458 69657034752 :=
  path (face J) hinv route11r2581 (by decide +kernel)

/-- Row (2,11), `t = 2683 + 59049z`: buyer `3165089554 + 69657034752z`. -/
def route11r2683 : Chain :=
  ⟨⟨3165089554, 69657034752⟩, 17,
    [⟨⟨625202875, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨878199796, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨87919156, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨878199931, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨878199922, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r2683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3165089554 69657034752 :=
  path (face J) hinv route11r2683 (by decide +kernel)

/-- Row (2,11), `t = 2800 + 59049z`: buyer `3303108370 + 69657034752z`. -/
def route11r2800 : Chain :=
  ⟨⟨3303108370, 69657034752⟩, 17,
    [⟨⟨1957397554, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1832990482, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3303108370 69657034752 :=
  path (face J) hinv route11r2800 (by decide +kernel)

/-- Row (2,11), `t = 2982 + 59049z`: buyer `3517804306 + 69657034752z`. -/
def route11r2982 : Chain :=
  ⟨⟨3517804306, 69657034752⟩, 17,
    [⟨⟨1235333179, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1098073963, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨244016434, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1952131474, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r2982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3517804306 69657034752 :=
  path (face J) hinv route11r2982 (by decide +kernel)

/-- Row (2,11), `t = 3122 + 59049z`: buyer `3682955026 + 69657034752z`. -/
def route11r3122 : Chain :=
  ⟨⟨3682955026, 69657034752⟩, 17,
    [⟨⟨306912916, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨383208436, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1021889170, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1035831115, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2043778420, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨510944626, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1532833714, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨818434450, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r3122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3682955026 69657034752 :=
  path (face J) hinv route11r3122 (by decide +kernel)

/-- Row (2,11), `t = 3138 + 59049z`: buyer `3701829394 + 69657034752z`. -/
def route11r3138 : Chain :=
  ⟨⟨3701829394, 69657034752⟩, 17,
    [⟨⟨3081378484, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1027126162, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3701829394 69657034752 :=
  path (face J) hinv route11r3138 (by decide +kernel)

/-- Row (2,11), `t = 3229 + 59049z`: buyer `3809177362 + 69657034752z`. -/
def route11r3229 : Chain :=
  ⟨⟨3809177362, 69657034752⟩, 17,
    [⟨⟨2675306971, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1585367092, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3918907, 71663616⟩, false, 15, 15⟩,
     ⟨⟨1189025515, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1056911410, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3809177362 69657034752 :=
  path (face J) hinv route11r3229 (by decide +kernel)

/-- Row (2,11), `t = 3502 + 59049z`: buyer `4131221266 + 69657034752z`. -/
def route11r3502 : Chain :=
  ⟨⟨4131221266, 69657034752⟩, 17,
    [⟨⟨2448131122, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨45335755, 764411904⟩, true, 20, 20⟩,
     ⟨⟨612032788, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1146267154, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4131221266 69657034752 :=
  path (face J) hinv route11r3502 (by decide +kernel)

/-- Row (2,11), `t = 3661 + 59049z`: buyer `4318785298 + 69657034752z`. -/
def route11r3661 : Chain :=
  ⟨⟨4318785298, 69657034752⟩, 17,
    [⟨⟨1797464242, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3412373716, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2396619019, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r3661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4318785298 69657034752 :=
  path (face J) hinv route11r3661 (by decide +kernel)

/-- Row (2,11), `t = 3710 + 59049z`: buyer `4376588050 + 69657034752z`. -/
def route11r3710 : Chain :=
  ⟨⟨4376588050, 69657034752⟩, 17,
    [⟨⟨3643043122, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨648383419, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2428695442, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r3710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4376588050 69657034752 :=
  path (face J) hinv route11r3710 (by decide +kernel)

/-- Row (2,11), `t = 3775 + 59049z`: buyer `4453265170 + 69657034752z`. -/
def route11r3775 : Chain :=
  ⟨⟨4453265170, 69657034752⟩, 17,
    [⟨⟨1853434324, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1235622898, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4453265170 69657034752 :=
  path (face J) hinv route11r3775 (by decide +kernel)

/-- Row (2,11), `t = 3851 + 59049z`: buyer `4542918418 + 69657034752z`. -/
def route11r3851 : Chain :=
  ⟨⟨4542918418, 69657034752⟩, 17,
    [⟨⟨378576532, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨1260498475, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1277695819, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨4254182452, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨945373618, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1009537426, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r3851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4542918418 69657034752 :=
  path (face J) hinv route11r3851 (by decide +kernel)

/-- Row (2,11), `t = 3892 + 59049z`: buyer `4591283986 + 69657034752z`. -/
def route11r3892 : Chain :=
  ⟨⟨4591283986, 69657034752⟩, 17,
    [⟨⟨955438651, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2547836434, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r3892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4591283986 69657034752 :=
  path (face J) hinv route11r3892 (by decide +kernel)

/-- Row (2,11), `t = 4048 + 59049z`: buyer `4775309074 + 69657034752z`. -/
def route11r4048 : Chain :=
  ⟨⟨4775309074, 69657034752⟩, 17,
    [⟨⟨1117950715, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨223842610, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨745300468, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1886541940, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2235901483, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨1324978642, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4775309074 69657034752 :=
  path (face J) hinv route11r4048 (by decide +kernel)

/-- Row (2,11), `t = 4071 + 59049z`: buyer `4802440978 + 69657034752z`. -/
def route11r4071 : Chain :=
  ⟨⟨4802440978, 69657034752⟩, 17,
    [⟨⟨749535058, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨666253387, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨374767444, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4497210388, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r4071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4802440978 69657034752 :=
  path (face J) hinv route11r4071 (by decide +kernel)

/-- Row (2,11), `t = 4497 + 59049z`: buyer `5304971026 + 69657034752z`. -/
def route11r4497 : Chain :=
  ⟨⟨5304971026, 69657034752⟩, 17,
    [⟨⟨4415823019, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨551977876, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1862925076, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1471941019, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5304971026 69657034752 :=
  path (face J) hinv route11r4497 (by decide +kernel)

/-- Row (2,11), `t = 4588 + 59049z`: buyer `5412318994 + 69657034752z`. -/
def route11r4588 : Chain :=
  ⟨⟨5412318994, 69657034752⟩, 17,
    [⟨⟨2138200075, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨253702450, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨633540754, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨356366683, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1501726267, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5412318994 69657034752 :=
  path (face J) hinv route11r4588 (by decide +kernel)

/-- Row (2,11), `t = 4677 + 59049z`: buyer `5517307666 + 69657034752z`. -/
def route11r4677 : Chain :=
  ⟨⟨5517307666, 69657034752⟩, 17,
    [⟨⟨4655228338, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨1530856891, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2179677106, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1453118068, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r4677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5517307666 69657034752 :=
  path (face J) hinv route11r4677 (by decide +kernel)

/-- Row (2,11), `t = 4716 + 59049z`: buyer `5563313938 + 69657034752z`. -/
def route11r4716 : Chain :=
  ⟨⟨5563313938, 69657034752⟩, 17,
    [⟨⟨771810994, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨217071892, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4630866004, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r4716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5563313938 69657034752 :=
  path (face J) hinv route11r4716 (by decide +kernel)

/-- Row (2,11), `t = 4753 + 59049z`: buyer `5606960914 + 69657034752z`. -/
def route11r4753 : Chain :=
  ⟨⟨5606960914, 69657034752⟩, 17,
    [⟨⟨2333598706, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17305435, 214990848⟩, true, 15, 15⟩,
     ⟨⟨3111464971, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r4753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5606960914 69657034752 :=
  path (face J) hinv route11r4753 (by decide +kernel)

/-- Row (2,11), `t = 4821 + 59049z`: buyer `5687176978 + 69657034752z`. -/
def route11r4821 : Chain :=
  ⟨⟨5687176978, 69657034752⟩, 17,
    [⟨⟨4798555570, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨998571538, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨197248699, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1775238292, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4493571931, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r4821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5687176978 69657034752 :=
  path (face J) hinv route11r4821 (by decide +kernel)

/-- Row (2,11), `t = 5134 + 59049z`: buyer `6056406802 + 69657034752z`. -/
def route11r5134 : Chain :=
  ⟨⟨6056406802, 69657034752⟩, 17,
    [⟨⟨420109435, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨37385227, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1680437755, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6056406802 69657034752 :=
  path (face J) hinv route11r5134 (by decide +kernel)

/-- Row (2,11), `t = 5226 + 59049z`: buyer `6164934418 + 69657034752z`. -/
def route11r5226 : Chain :=
  ⟨⟨6164934418, 69657034752⟩, 17,
    [⟨⟨3848738203, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2164915243, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1710550315, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨481092274, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4871059291, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r5226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6164934418 69657034752 :=
  path (face J) hinv route11r5226 (by decide +kernel)

/-- Row (2,11), `t = 5316 + 59049z`: buyer `6271102738 + 69657034752z`. -/
def route11r5316 : Chain :=
  ⟨⟨6271102738, 69657034752⟩, 17,
    [⟨⟨435002059, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2936263924, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r5316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6271102738 69657034752 :=
  path (face J) hinv route11r5316 (by decide +kernel)

/-- Row (2,11), `t = 5497 + 59049z`: buyer `6484619026 + 69657034752z`. -/
def route11r5497 : Chain :=
  ⟨⟨6484619026, 69657034752⟩, 17,
    [⟨⟨5397754267, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2024157844, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨168679819, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨4048315732, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1799251435, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r5497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6484619026 69657034752 :=
  path (face J) hinv route11r5497 (by decide +kernel)

/-- Row (2,11), `t = 5572 + 59049z`: buyer `6573092626 + 69657034752z`. -/
def route11r5572 : Chain :=
  ⟨⟨6573092626, 69657034752⟩, 17,
    [⟨⟨5546046898, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2735699572, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3647599435, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r5572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6573092626 69657034752 :=
  path (face J) hinv route11r5572 (by decide +kernel)

/-- Row (2,11), `t = 5983 + 59049z`: buyer `7057927954 + 69657034752z`. -/
def route11r5983 : Chain :=
  ⟨⟨7057927954, 69657034752⟩, 17,
    [⟨⟨5955126706, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨489581074, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨413083954, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3916648594, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r5983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7057927954 69657034752 :=
  path (face J) hinv route11r5983 (by decide +kernel)

/-- Row (2,11), `t = 6047 + 59049z`: buyer `7133425426 + 69657034752z`. -/
def route11r6047 : Chain :=
  ⟨⟨7133425426, 69657034752⟩, 17,
    [⟨⟨742227058, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨564265108, 5509980288⟩, false, 7, 7⟩,
     ⟨⟨3958544404, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11597275, 113246208⟩, false, 22, 22⟩,
     ⟨⟨46389106, 452984832⟩, true, 24, 24⟩,
     ⟨⟨494817940, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1585205650, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r6047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7133425426 69657034752 :=
  path (face J) hinv route11r6047 (by decide +kernel)

/-- Row (2,11), `t = 6118 + 59049z`: buyer `7217180434 + 69657034752z`. -/
def route11r6118 : Chain :=
  ⟨⟨7217180434, 69657034752⟩, 17,
    [⟨⟨6089495986, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨3003766804, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3003766930, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨375470866, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4005022420, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4005022411, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r6118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7217180434 69657034752 :=
  path (face J) hinv route11r6118 (by decide +kernel)

/-- Row (2,11), `t = 6163 + 59049z`: buyer `7270264594 + 69657034752z`. -/
def route11r6163 : Chain :=
  ⟨⟨7270264594, 69657034752⟩, 17,
    [⟨⟨6134285746, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨1702046395, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨378232498, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4034480347, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r6163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7270264594 69657034752 :=
  path (face J) hinv route11r6163 (by decide +kernel)

/-- Row (2,11), `t = 6343 + 59049z`: buyer `7482601234 + 69657034752z`. -/
def route11r6343 : Chain :=
  ⟨⟨7482601234, 69657034752⟩, 17,
    [⟨⟨6313444786, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨4152312091, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3503513332, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1167837778, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r6343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7482601234 69657034752 :=
  path (face J) hinv route11r6343 (by decide +kernel)

/-- Row (2,11), `t = 6522 + 59049z`: buyer `7693758226 + 69657034752z`. -/
def route11r6522 : Chain :=
  ⟨⟨7693758226, 69657034752⟩, 17,
    [⟨⟨4052679211, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨126646228, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2134744651, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5403572308, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨6079018843, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r6522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7693758226 69657034752 :=
  path (face J) hinv route11r6522 (by decide +kernel)

/-- Row (2,11), `t = 6664 + 59049z`: buyer `7861268242 + 69657034752z`. -/
def route11r6664 : Chain :=
  ⟨⟨7861268242, 69657034752⟩, 17,
    [⟨⟨1552843099, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7361626546, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1840406644, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4362445387, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r6664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7861268242 69657034752 :=
  path (face J) hinv route11r6664 (by decide +kernel)

/-- Row (2,11), `t = 6712 + 59049z`: buyer `7917891346 + 69657034752z`. -/
def route11r6712 : Chain :=
  ⟨⟨7917891346, 69657034752⟩, 17,
    [⟨⟨6680720818, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨1098466795, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r6712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7917891346 69657034752 :=
  path (face J) hinv route11r6712 (by decide +kernel)

/-- Row (2,11), `t = 6765 + 59049z`: buyer `7980412690 + 69657034752z`. -/
def route11r6765 : Chain :=
  ⟨⟨7980412690, 69657034752⟩, 17,
    [⟨⟨2214281035, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3321421588, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2214281044, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6305511259, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r6765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7980412690 69657034752 :=
  path (face J) hinv route11r6765 (by decide +kernel)

/-- Row (2,11), `t = 7586 + 59049z`: buyer `8948903698 + 69657034752z`. -/
def route11r7586 : Chain :=
  ⟨⟨8948903698, 69657034752⟩, 17,
    [⟨⟨745741972, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2483002900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4966005835, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4474451890, 34828517376⟩, true, 16, 16⟩,
     ⟨⟨1988645266, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r7586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8948903698 69657034752 :=
  path (face J) hinv route11r7586 (by decide +kernel)

/-- Row (2,11), `t = 7885 + 59049z`: buyer `9301618450 + 69657034752z`. -/
def route11r7885 : Chain :=
  ⟨⟨9301618450, 69657034752⟩, 17,
    [⟨⟨5161737394, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨612452242, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2756035090, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4899617947, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r7885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9301618450 69657034752 :=
  path (face J) hinv route11r7885 (by decide +kernel)

/-- Row (2,11), `t = 7935 + 59049z`: buyer `9360600850 + 69657034752z`. -/
def route11r7935 : Chain :=
  ⟨⟨9360600850, 69657034752⟩, 17,
    [⟨⟨4382832754, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3895851412, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨324654283, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5194468468, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r7935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9360600850 69657034752 :=
  path (face J) hinv route11r7935 (by decide +kernel)

/-- Row (2,11), `t = 7980 + 59049z`: buyer `9413685010 + 69657034752z`. -/
def route11r7980 : Chain :=
  ⟨⟨9413685010, 69657034752⟩, 17,
    [⟨⟨4958648875, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2611963243, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6611531860, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨7437973339, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r7980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9413685010 69657034752 :=
  path (face J) hinv route11r7980 (by decide +kernel)

/-- Row (2,11), `t = 7991 + 59049z`: buyer `9426661138 + 69657034752z`. -/
def route11r7991 : Chain :=
  ⟨⟨9426661138, 69657034752⟩, 17,
    [⟨⟨785555092, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2615563666, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨551720404, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2482741819, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2094813586, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r7991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9426661138 69657034752 :=
  path (face J) hinv route11r7991 (by decide +kernel)

/-- Row (2,11), `t = 8165 + 59049z`: buyer `9631919890 + 69657034752z`. -/
def route11r8165 : Chain :=
  ⟨⟨9631919890, 69657034752⟩, 17,
    [⟨⟨8561706571, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5345031259, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r8165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9631919890 69657034752 :=
  path (face J) hinv route11r8165 (by decide +kernel)

/-- Row (2,11), `t = 8350 + 59049z`: buyer `9850154770 + 69657034752z`. -/
def route11r8350 : Chain :=
  ⟨⟨9850154770, 69657034752⟩, 17,
    [⟨⟨8311068082, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2306026171, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2733067954, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5188558996, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨5466136114, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9850154770 69657034752 :=
  path (face J) hinv route11r8350 (by decide +kernel)

/-- Row (2,11), `t = 8565 + 59049z`: buyer `10103779090 + 69657034752z`. -/
def route11r8565 : Chain :=
  ⟨⟨10103779090, 69657034752⟩, 17,
    [⟨⟨5606879572, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1182701332, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨5606879563, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2661077620, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r8565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10103779090 69657034752 :=
  path (face J) hinv route11r8565 (by decide +kernel)

/-- Row (2,11), `t = 8572 + 59049z`: buyer `10112036626 + 69657034752z`. -/
def route11r8572 : Chain :=
  ⟨⟨10112036626, 69657034752⟩, 17,
    [⟨⟨8532030898, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2996158996, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨394555915, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5611461940, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10112036626 69657034752 :=
  path (face J) hinv route11r8572 (by decide +kernel)

/-- Row (2,11), `t = 8623 + 59049z`: buyer `10172198674 + 69657034752z`. -/
def route11r8623 : Chain :=
  ⟨⟨10172198674, 69657034752⟩, 17,
    [⟨⟨8582792626, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨1411211899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5644847602, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10172198674 69657034752 :=
  path (face J) hinv route11r8623 (by decide +kernel)

/-- Row (2,11), `t = 8663 + 59049z`: buyer `10219384594 + 69657034752z`. -/
def route11r8663 : Chain :=
  ⟨⟨10219384594, 69657034752⟩, 17,
    [⟨⟨851615380, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨5671032436, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10219384594 69657034752 :=
  path (face J) hinv route11r8663 (by decide +kernel)

/-- Row (2,11), `t = 8802 + 59049z`: buyer `10383355666 + 69657034752z`. -/
def route11r8802 : Chain :=
  ⟨⟨10383355666, 69657034752⟩, 17,
    [⟨⟨5469421915, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5762024731, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r8802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10383355666 69657034752 :=
  path (face J) hinv route11r8802 (by decide +kernel)

/-- Row (2,11), `t = 8805 + 59049z`: buyer `10386894610 + 69657034752z`. -/
def route11r8805 : Chain :=
  ⟨⟨10386894610, 69657034752⟩, 17,
    [⟨⟨1215841339, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5763988594, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10386894610 69657034752 :=
  path (face J) hinv route11r8805 (by decide +kernel)

/-- Row (2,11), `t = 8845 + 59049z`: buyer `10434080530 + 69657034752z`. -/
def route11r8845 : Chain :=
  ⟨⟨10434080530, 69657034752⟩, 17,
    [⟨⟨8244211771, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5790173419, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨916023538, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2171315035, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r8845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10434080530 69657034752 :=
  path (face J) hinv route11r8845 (by decide +kernel)

/-- Row (2,11), `t = 8846 + 59049z`: buyer `10435260178 + 69657034752z`. -/
def route11r8846 : Chain :=
  ⟨⟨10435260178, 69657034752⟩, 17,
    [⟨⟨869605012, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨5790828052, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨64415179, 429981696⟩, true, 16, 16⟩,
     ⟨⟨2318946706, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r8846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10435260178 69657034752 :=
  path (face J) hinv route11r8846 (by decide +kernel)

/-- Row (2,11), `t = 9027 + 59049z`: buyer `10648776466 + 69657034752z`. -/
def route11r9027 : Chain :=
  ⟨⟨10648776466, 69657034752⟩, 17,
    [⟨⟨8984905138, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2492992018, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2215992907, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5909314420, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10648776466 69657034752 :=
  path (face J) hinv route11r9027 (by decide +kernel)

/-- Row (2,11), `t = 9046 + 59049z`: buyer `10671189778 + 69657034752z`. -/
def route11r9046 : Chain :=
  ⟨⟨10671189778, 69657034752⟩, 17,
    [⟨⟨2220657067, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1480438036, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2960876107, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10671189778 69657034752 :=
  path (face J) hinv route11r9046 (by decide +kernel)

/-- Row (2,11), `t = 9071 + 59049z`: buyer `10700680978 + 69657034752z`. -/
def route11r9071 : Chain :=
  ⟨⟨10700680978, 69657034752⟩, 17,
    [⟨⟨891723412, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2969058907, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9511716628, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2226793915, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2377929106, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r9071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10700680978 69657034752 :=
  path (face J) hinv route11r9071 (by decide +kernel)

/-- Row (2,11), `t = 9073 + 59049z`: buyer `10703040274 + 69657034752z`. -/
def route11r9073 : Chain :=
  ⟨⟨10703040274, 69657034752⟩, 17,
    [⟨⟨9030690226, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨5939426971, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨835231924, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨104403979, 679477248⟩, false, 23, 23⟩,
     ⟨⟨10452187, 68024448⟩, true, 7, 7⟩,
     ⟨⟨3340927675, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r9073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10703040274 69657034752 :=
  path (face J) hinv route11r9073 (by decide +kernel)

/-- Row (2,11), `t = 9078 + 59049z`: buyer `10708938514 + 69657034752z`. -/
def route11r9078 : Chain :=
  ⟨⟨10708938514, 69657034752⟩, 17,
    [⟨⟨5640922315, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨470076859, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨5942700082, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10708938514 69657034752 :=
  path (face J) hinv route11r9078 (by decide +kernel)

/-- Row (2,11), `t = 9118 + 59049z`: buyer `10756124434 + 69657034752z`. -/
def route11r9118 : Chain :=
  ⟨⟨10756124434, 69657034752⟩, 17,
    [⟨⟨6373999666, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1492221268, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5968884916, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10756124434 69657034752 :=
  path (face J) hinv route11r9118 (by decide +kernel)

/-- Row (2,11), `t = 9169 + 59049z`: buyer `10816286482 + 69657034752z`. -/
def route11r9169 : Chain :=
  ⟨⟨10816286482, 69657034752⟩, 17,
    [⟨⟨3798311851, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1500567643, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r9169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10816286482 69657034752 :=
  path (face J) hinv route11r9169 (by decide +kernel)

/-- Row (2,11), `t = 9343 + 59049z`: buyer `11021545234 + 69657034752z`. -/
def route11r9343 : Chain :=
  ⟨⟨11021545234, 69657034752⟩, 17,
    [⟨⟨1529043643, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨725698450, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨3265643026, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨5805587611, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r9343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11021545234 69657034752 :=
  path (face J) hinv route11r9343 (by decide +kernel)

/-- Row (2,11), `t = 9348 + 59049z`: buyer `11027443474 + 69657034752z`. -/
def route11r9348 : Chain :=
  ⟨⟨11027443474, 69657034752⟩, 17,
    [⟨⟨6119447707, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11027443474 69657034752 :=
  path (face J) hinv route11r9348 (by decide +kernel)

/-- Row (2,11), `t = 9351 + 59049z`: buyer `11030982418 + 69657034752z`. -/
def route11r9351 : Chain :=
  ⟨⟨11030982418, 69657034752⟩, 17,
    [⟨⟨3268439218, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1530352882, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6121411570, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11030982418 69657034752 :=
  path (face J) hinv route11r9351 (by decide +kernel)

/-- Row (2,11), `t = 9519 + 59049z`: buyer `11229163282 + 69657034752z`. -/
def route11r9519 : Chain :=
  ⟨⟨11229163282, 69657034752⟩, 17,
    [⟨⟨876288916, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1478737684, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨6231387988, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2336770450, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8872425307, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r9519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11229163282 69657034752 :=
  path (face J) hinv route11r9519 (by decide +kernel)

/-- Row (2,11), `t = 9533 + 59049z`: buyer `11245678354 + 69657034752z`. -/
def route11r9533 : Chain :=
  ⟨⟨11245678354, 69657034752⟩, 17,
    [⟨⟨4998079252, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6240552562, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11245678354 69657034752 :=
  path (face J) hinv route11r9533 (by decide +kernel)

/-- Row (2,11), `t = 9570 + 59049z`: buyer `11289325330 + 69657034752z`. -/
def route11r9570 : Chain :=
  ⟨⟨11289325330, 69657034752⟩, 17,
    [⟨⟨2642951323, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨6264773524, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨41296114, 254803968⟩, false, 20, 20⟩,
     ⟨⟨9397160299, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r9570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11289325330 69657034752 :=
  path (face J) hinv route11r9570 (by decide +kernel)

/-- Row (2,11), `t = 9573 + 59049z`: buyer `11292864274 + 69657034752z`. -/
def route11r9573 : Chain :=
  ⟨⟨11292864274, 69657034752⟩, 17,
    [⟨⟨9528354226, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6266737387, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7931338516, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2350026523, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r9573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11292864274 69657034752 :=
  path (face J) hinv route11r9573 (by decide +kernel)

/-- Row (2,11), `t = 9683 + 59049z`: buyer `11422625554 + 69657034752z`. -/
def route11r9683 : Chain :=
  ⟨⟨11422625554, 69657034752⟩, 17,
    [⟨⟨951885460, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨3169372843, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2538361234, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r9683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11422625554 69657034752 :=
  path (face J) hinv route11r9683 (by decide +kernel)

/-- Row (2,11), `t = 9712 + 59049z`: buyer `11456835346 + 69657034752z`. -/
def route11r9712 : Chain :=
  ⟨⟨11456835346, 69657034752⟩, 17,
    [⟨⟨6357729691, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11456835346 69657034752 :=
  path (face J) hinv route11r9712 (by decide +kernel)

/-- Row (2,11), `t = 9715 + 59049z`: buyer `11460374290 + 69657034752z`. -/
def route11r9715 : Chain :=
  ⟨⟨11460374290, 69657034752⟩, 17,
    [⟨⟨9539540299, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4769770132, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1192442644, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3179846836, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6359693554, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11460374290 69657034752 :=
  path (face J) hinv route11r9715 (by decide +kernel)

/-- Row (2,11), `t = 9865 + 59049z`: buyer `11637321490 + 69657034752z`. -/
def route11r9865 : Chain :=
  ⟨⟨11637321490, 69657034752⟩, 17,
    [⟨⟨9818990002, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7265122507, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3228943339, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11637321490 69657034752 :=
  path (face J) hinv route11r9865 (by decide +kernel)

/-- Row (2,11), `t = 9885 + 59049z`: buyer `11660914450 + 69657034752z`. -/
def route11r9885 : Chain :=
  ⟨⟨11660914450, 69657034752⟩, 17,
    [⟨⟨6142374667, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨6470979058, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2303390548, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨2729944306, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r9885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11660914450 69657034752 :=
  path (face J) hinv route11r9885 (by decide +kernel)

/-- Row (2,11), `t = 9894 + 59049z`: buyer `11671531282 + 69657034752z`. -/
def route11r9894 : Chain :=
  ⟨⟨11671531282, 69657034752⟩, 17,
    [⟨⟨6476870683, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11671531282 69657034752 :=
  path (face J) hinv route11r9894 (by decide +kernel)

/-- Row (2,11), `t = 9985 + 59049z`: buyer `11778879250 + 69657034752z`. -/
def route11r9985 : Chain :=
  ⟨⟨11778879250, 69657034752⟩, 17,
    [⟨⟨9804661723, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3268220626, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨612791371, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨6536441044, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6536441179, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11778879250 69657034752 :=
  path (face J) hinv route11r9985 (by decide +kernel)

/-- Row (2,11), `t = 10210 + 59049z`: buyer `12044300050 + 69657034752z`. -/
def route11r10210 : Chain :=
  ⟨⟨12044300050, 69657034752⟩, 17,
    [⟨⟨10162378162, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6683730859, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1253199538, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6683730868, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r10210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12044300050 69657034752 :=
  path (face J) hinv route11r10210 (by decide +kernel)

/-- Row (2,11), `t = 10258 + 59049z`: buyer `12100923154 + 69657034752z`. -/
def route11r10258 : Chain :=
  ⟨⟨12100923154, 69657034752⟩, 17,
    [⟨⟨6715152667, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r10258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12100923154 69657034752 :=
  path (face J) hinv route11r10258 (by decide +kernel)

/-- Row (2,11), `t = 10261 + 59049z`: buyer `12104462098 + 69657034752z`. -/
def route11r10261 : Chain :=
  ⟨⟨12104462098, 69657034752⟩, 17,
    [⟨⟨10213139890, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨5667567067, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1679279131, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r10261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12104462098 69657034752 :=
  path (face J) hinv route11r10261 (by decide +kernel)

/-- Row (2,11), `t = 10392 + 59049z`: buyer `12258995986 + 69657034752z`. -/
def route11r10392 : Chain :=
  ⟨⟨12258995986, 69657034752⟩, 17,
    [⟨⟨3228706747, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨574640434, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨3228706738, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨113509234, 644972544⟩, false, 15, 15⟩,
     ⟨⟨6802871860, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r10392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12258995986 69657034752 :=
  path (face J) hinv route11r10392 (by decide +kernel)

/-- Row (2,11), `t = 10752 + 59049z`: buyer `12683669266 + 69657034752z`. -/
def route11r10752 : Chain :=
  ⟨⟨12683669266, 69657034752⟩, 17,
    [⟨⟨7038535339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2818593163, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨3959176123, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3340554868, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r10752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12683669266 69657034752 :=
  path (face J) hinv route11r10752 (by decide +kernel)

/-- Row (2,11), `t = 11044 + 59049z`: buyer `13028126482 + 69657034752z`. -/
def route11r11044 : Chain :=
  ⟨⟨13028126482, 69657034752⟩, 17,
    [⟨⟨2711131732, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3614842324, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨857819026, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨3860185618, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6862552219, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r11044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13028126482 69657034752 :=
  path (face J) hinv route11r11044 (by decide +kernel)

/-- Row (2,11), `t = 11161 + 59049z`: buyer `13166145298 + 69657034752z`. -/
def route11r11161 : Chain :=
  ⟨⟨13166145298, 69657034752⟩, 17,
    [⟨⟨4109779828, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3653137675, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1826568820, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13166145298 69657034752 :=
  path (face J) hinv route11r11161 (by decide +kernel)

/-- Row (2,11), `t = 11220 + 59049z`: buyer `13235744530 + 69657034752z`. -/
def route11r11220 : Chain :=
  ⟨⟨13235744530, 69657034752⟩, 17,
    [⟨⟨3672448939, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11017346932, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨3485957428, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨688584178, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨10457872219, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r11220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13235744530 69657034752 :=
  path (face J) hinv route11r11220 (by decide +kernel)

/-- Row (2,11), `t = 11395 + 59049z`: buyer `13442182930 + 69657034752z`. -/
def route11r11395 : Chain :=
  ⟨⟨13442182930, 69657034752⟩, 17,
    [⟨⟨3146958226, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨41488219, 214990848⟩, true, 15, 15⟩,
     ⟨⟨7459456555, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r11395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13442182930 69657034752 :=
  path (face J) hinv route11r11395 (by decide +kernel)

/-- Row (2,11), `t = 11481 + 59049z`: buyer `13543632658 + 69657034752z`. -/
def route11r11481 : Chain :=
  ⟨⟨13543632658, 69657034752⟩, 17,
    [⟨⟨11427440050, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7515753940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5636815444, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨6341417362, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3567047284, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r11481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13543632658 69657034752 :=
  path (face J) hinv route11r11481 (by decide +kernel)

/-- Row (2,11), `t = 11519 + 59049z`: buyer `13588459282 + 69657034752z`. -/
def route11r11519 : Chain :=
  ⟨⟨13588459282, 69657034752⟩, 17,
    [⟨⟨1132371604, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨3770314804, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨447356692, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨706933963, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨3019657618, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r11519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13588459282 69657034752 :=
  path (face J) hinv route11r11519 (by decide +kernel)

/-- Row (2,11), `t = 11707 + 59049z`: buyer `13810233106 + 69657034752z`. -/
def route11r11707 : Chain :=
  ⟨⟨13810233106, 69657034752⟩, 17,
    [⟨⟨7663698235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3831849172, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1915924564, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13810233106 69657034752 :=
  path (face J) hinv route11r11707 (by decide +kernel)

/-- Row (2,11), `t = 11759 + 59049z`: buyer `13871574802 + 69657034752z`. -/
def route11r11759 : Chain :=
  ⟨⟨13871574802, 69657034752⟩, 17,
    [⟨⟨1155964564, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨8659955899, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6935787442, 34828517376⟩, true, 16, 16⟩,
     ⟨⟨7697738539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4871225170, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r11759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13871574802 69657034752 :=
  path (face J) hinv route11r11759 (by decide +kernel)

/-- Row (2,11), `t = 11879 + 59049z`: buyer `14013132562 + 69657034752z`. -/
def route11r11879 : Chain :=
  ⟨⟨14013132562, 69657034752⟩, 17,
    [⟨⟨1167761044, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2335522123, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7776293131, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2460467755, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1458054955, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨76889611, 382205952⟩, false, 19, 19⟩,
     ⟨⟨3114029458, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r11879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14013132562 69657034752 :=
  path (face J) hinv route11r11879 (by decide +kernel)

/-- Row (2,11), `t = 12030 + 59049z`: buyer `14191259410 + 69657034752z`. -/
def route11r12030 : Chain :=
  ⟨⟨14191259410, 69657034752⟩, 17,
    [⟨⟨11973875122, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7875140779, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨934403860, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7875140788, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11212846939, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r12030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14191259410 69657034752 :=
  path (face J) hinv route11r12030 (by decide +kernel)

/-- Row (2,11), `t = 12043 + 59049z`: buyer `14206594834 + 69657034752z`. -/
def route11r12043 : Chain :=
  ⟨⟨14206594834, 69657034752⟩, 17,
    [⟨⟨1662957595, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1662957586, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨7883650738, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3941825428, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14206594834 69657034752 :=
  path (face J) hinv route11r12043 (by decide +kernel)

/-- Row (2,11), `t = 12052 + 59049z`: buyer `14217211666 + 69657034752z`. -/
def route11r12052 : Chain :=
  ⟨⟨14217211666, 69657034752⟩, 17,
    [⟨⟨11995772338, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨3944771218, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2218933810, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨9985202155, 48922361856⟩, true, 26, 26⟩], 17⟩

theorem row11r12052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14217211666 69657034752 :=
  path (face J) hinv route11r12052 (by decide +kernel)

/-- Row (2,11), `t = 12058 + 59049z`: buyer `14224289554 + 69657034752z`. -/
def route11r12058 : Chain :=
  ⟨⟨14224289554, 69657034752⟩, 17,
    [⟨⟨5920102603, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5920102612, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨936578836, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨986683771, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r12058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14224289554 69657034752 :=
  path (face J) hinv route11r12058 (by decide +kernel)

/-- Row (2,11), `t = 12214 + 59049z`: buyer `14408314642 + 69657034752z`. -/
def route11r12214 : Chain :=
  ⟨⟨14408314642, 69657034752⟩, 17,
    [⟨⟨7589564884, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨843284980, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨7995591019, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r12214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14408314642 69657034752 :=
  path (face J) hinv route11r12214 (by decide +kernel)

/-- Row (2,11), `t = 12253 + 59049z`: buyer `14454320914 + 69657034752z`. -/
def route11r12253 : Chain :=
  ⟨⟨14454320914, 69657034752⟩, 17,
    [⟨⟨2855174491, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2005280299, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨375990130, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2005280308, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r12253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14454320914 69657034752 :=
  path (face J) hinv route11r12253 (by decide +kernel)

/-- Row (2,11), `t = 12396 + 59049z`: buyer `14623010578 + 69657034752z`. -/
def route11r12396 : Chain :=
  ⟨⟨14623010578, 69657034752⟩, 17,
    [⟨⟨10270207666, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8114732146, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8114732011, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r12396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14623010578 69657034752 :=
  path (face J) hinv route11r12396 (by decide +kernel)

/-- Row (2,11), `t = 12589 + 59049z`: buyer `14850682642 + 69657034752z`. -/
def route11r12589 : Chain :=
  ⟨⟨14850682642, 69657034752⟩, 17,
    [⟨⟨12530263474, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨4635604027, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2317802059, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4120536916, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14850682642 69657034752 :=
  path (face J) hinv route11r12589 (by decide +kernel)

/-- Row (2,11), `t = 12594 + 59049z`: buyer `14856580882 + 69657034752z`. -/
def route11r12594 : Chain :=
  ⟨⟨14856580882, 69657034752⟩, 17,
    [⟨⟨4122173467, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r12594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14856580882 69657034752 :=
  path (face J) hinv route11r12594 (by decide +kernel)

/-- Row (2,11), `t = 12669 + 59049z`: buyer `14945054482 + 69657034752z`. -/
def route11r12669 : Chain :=
  ⟨⟨14945054482, 69657034752⟩, 17,
    [⟨⟨5248194715, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨8293443499, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r12669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14945054482 69657034752 :=
  path (face J) hinv route11r12669 (by decide +kernel)

/-- Row (2,11), `t = 12678 + 59049z`: buyer `14955671314 + 69657034752z`. -/
def route11r12678 : Chain :=
  ⟨⟨14955671314, 69657034752⟩, 17,
    [⟨⟨4149667531, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨276956875, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨3323482507, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨4668375979, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11816826715, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r12678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14955671314 69657034752 :=
  path (face J) hinv route11r12678 (by decide +kernel)

/-- Row (2,11), `t = 12862 + 59049z`: buyer `15172726546 + 69657034752z`. -/
def route11r12862 : Chain :=
  ⟨⟨15172726546, 69657034752⟩, 17,
    [⟨⟨9472258459, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3552096916, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨140488210, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4209892660, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15172726546 69657034752 :=
  path (face J) hinv route11r12862 (by decide +kernel)

/-- Row (2,11), `t = 12958 + 59049z`: buyer `15285972754 + 69657034752z`. -/
def route11r12958 : Chain :=
  ⟨⟨15285972754, 69657034752⟩, 17,
    [⟨⟨12897539506, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2012967604, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨223663051, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨4241314459, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r12958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15285972754 69657034752 :=
  path (face J) hinv route11r12958 (by decide +kernel)

/-- Row (2,11), `t = 13220 + 59049z`: buyer `15595040530 + 69657034752z`. -/
def route11r13220 : Chain :=
  ⟨⟨15595040530, 69657034752⟩, 17,
    [⟨⟨4327069780, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨513416980, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨456370642, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨3465564562, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r13220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15595040530 69657034752 :=
  path (face J) hinv route11r13220 (by decide +kernel)

/-- Row (2,11), `t = 13231 + 59049z`: buyer `15608016658 + 69657034752z`. -/
def route11r13231 : Chain :=
  ⟨⟨15608016658, 69657034752⟩, 17,
    [⟨⟨1082667547, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1027688338, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4624597522, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨8221506715, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r13231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15608016658 69657034752 :=
  path (face J) hinv route11r13231 (by decide +kernel)

/-- Row (2,11), `t = 13306 + 59049z`: buyer `15696490258 + 69657034752z`. -/
def route11r13306 : Chain :=
  ⟨⟨15696490258, 69657034752⟩, 17,
    [⟨⟨7349431195, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8710436971, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r13306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15696490258 69657034752 :=
  path (face J) hinv route11r13306 (by decide +kernel)

/-- Row (2,11), `t = 13317 + 59049z`: buyer `15709466386 + 69657034752z`. -/
def route11r13317 : Chain :=
  ⟨⟨15709466386, 69657034752⟩, 17,
    [⟨⟨5516630155, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3677753458, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1089704818, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4358818900, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15709466386 69657034752 :=
  path (face J) hinv route11r13317 (by decide +kernel)

/-- Row (2,11), `t = 13322 + 59049z`: buyer `15715364626 + 69657034752z`. -/
def route11r13322 : Chain :=
  ⟨⟨15715364626, 69657034752⟩, 17,
    [⟨⟨13969213003, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨4360455451, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r13322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15715364626 69657034752 :=
  path (face J) hinv route11r13322 (by decide +kernel)

/-- Row (2,11), `t = 13408 + 59049z`: buyer `15816814354 + 69657034752z`. -/
def route11r13408 : Chain :=
  ⟨⟨15816814354, 69657034752⟩, 17,
    [⟨⟨13345437106, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨14811538987, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6672718612, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨14811539122, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨4388604148, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15816814354 69657034752 :=
  path (face J) hinv route11r13408 (by decide +kernel)

/-- Row (2,11), `t = 13590 + 59049z`: buyer `16031510290 + 69657034752z`. -/
def route11r13590 : Chain :=
  ⟨⟨16031510290, 69657034752⟩, 17,
    [⟨⟨13526586802, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨4222290772, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨139005460, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4448174644, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16031510290 69657034752 :=
  path (face J) hinv route11r13590 (by decide +kernel)

/-- Row (2,11), `t = 13668 + 59049z`: buyer `16123522834 + 69657034752z`. -/
def route11r13668 : Chain :=
  ⟨⟨16123522834, 69657034752⟩, 17,
    [⟨⟨8947409716, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨943672123, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨6369786802, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4246524532, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r13668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16123522834 69657034752 :=
  path (face J) hinv route11r13668 (by decide +kernel)

/-- Row (2,11), `t = 13723 + 59049z`: buyer `16188403474 + 69657034752z`. -/
def route11r13723 : Chain :=
  ⟨⟨16188403474, 69657034752⟩, 17,
    [⟨⟨4263612427, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2245853458, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4552988491, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨6395418676, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13475120788, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r13723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16188403474 69657034752 :=
  path (face J) hinv route11r13723 (by decide +kernel)

/-- Row (2,11), `t = 13758 + 59049z`: buyer `16229691154 + 69657034752z`. -/
def route11r13758 : Chain :=
  ⟨⟨16229691154, 69657034752⟩, 17,
    [⟨⟨801466228, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3205865035, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨9006325588, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r13758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16229691154 69657034752 :=
  path (face J) hinv route11r13758 (by decide +kernel)

/-- Row (2,11), `t = 13772 + 59049z`: buyer `16246206226 + 69657034752z`. -/
def route11r13772 : Chain :=
  ⟨⟨16246206226, 69657034752⟩, 17,
    [⟨⟨14441072203, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨158475403, 679477248⟩, false, 23, 23⟩,
     ⟨⟨4507745140, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16246206226 69657034752 :=
  path (face J) hinv route11r13772 (by decide +kernel)

/-- Row (2,11), `t = 13954 + 59049z`: buyer `16460902162 + 69657034752z`. -/
def route11r13954 : Chain :=
  ⟨⟨16460902162, 69657034752⟩, 17,
    [⟨⟨10276460146, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨771604786, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨321139378, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨26761618, 113246208⟩, true, 22, 22⟩,
     ⟨⟨4567315636, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16460902162 69657034752 :=
  path (face J) hinv route11r13954 (by decide +kernel)

/-- Row (2,11), `t = 14056 + 59049z`: buyer `16581226258 + 69657034752z`. -/
def route11r14056 : Chain :=
  ⟨⟨16581226258, 69657034752⟩, 17,
    [⟨⟨6901051924, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨68235499, 286654464⟩, false, 17, 17⟩,
     ⟨⟨5822762644, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4600701298, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r14056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16581226258 69657034752 :=
  path (face J) hinv route11r14056 (by decide +kernel)

/-- Row (2,11), `t = 14118 + 59049z`: buyer `16654364434 + 69657034752z`. -/
def route11r14118 : Chain :=
  ⟨⟨16654364434, 69657034752⟩, 17,
    [⟨⟨9241989067, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1155248596, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨15595856587, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r14118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16654364434 69657034752 :=
  path (face J) hinv route11r14118 (by decide +kernel)

/-- Row (2,11), `t = 14143 + 59049z`: buyer `16683855634 + 69657034752z`. -/
def route11r14143 : Chain :=
  ⟨⟨16683855634, 69657034752⟩, 17,
    [⟨⟨5858802514, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4629177298, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨68657842, 286654464⟩, true, 17, 17⟩,
     ⟨⟨5207824468, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r14143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16683855634 69657034752 :=
  path (face J) hinv route11r14143 (by decide +kernel)

/-- Row (2,11), `t = 14166 + 59049z`: buyer `16710987538 + 69657034752z`. -/
def route11r14166 : Chain :=
  ⟨⟨16710987538, 69657034752⟩, 17,
    [⟨⟨9273410866, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11736660628, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨2608146802, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨10432587250, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r14166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16710987538 69657034752 :=
  path (face J) hinv route11r14166 (by decide +kernel)

/-- Row (2,11), `t = 14213 + 59049z`: buyer `16766430994 + 69657034752z`. -/
def route11r14213 : Chain :=
  ⟨⟨16766430994, 69657034752⟩, 17,
    [⟨⟨7451747092, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨654200020, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨9304178068, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r14213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16766430994 69657034752 :=
  path (face J) hinv route11r14213 (by decide +kernel)

/-- Row (2,11), `t = 14259 + 59049z`: buyer `16820694802 + 69657034752z`. -/
def route11r14259 : Chain :=
  ⟨⟨16820694802, 69657034752⟩, 17,
    [⟨⟨14192461234, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨9334290619, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13290425524, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3937903858, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r14259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16820694802 69657034752 :=
  path (face J) hinv route11r14259 (by decide +kernel)

/-- Row (2,11), `t = 14486 + 59049z`: buyer `17088474898 + 69657034752z`. -/
def route11r14486 : Chain :=
  ⟨⟨17088474898, 69657034752⟩, 17,
    [⟨⟨1424039572, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨1778041810, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4000594132, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9482889556, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r14486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17088474898 69657034752 :=
  path (face J) hinv route11r14486 (by decide +kernel)

/-- Row (2,11), `t = 14541 + 59049z`: buyer `17153355538 + 69657034752z`. -/
def route11r14541 : Chain :=
  ⟨⟨17153355538, 69657034752⟩, 17,
    [⟨⟨9035512363, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨282359764, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨4759446898, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12047349844, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨13553268571, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r14541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17153355538 69657034752 :=
  path (face J) hinv route11r14541 (by decide +kernel)

/-- Row (2,11), `t = 14552 + 59049z`: buyer `17166331666 + 69657034752z`. -/
def route11r14552 : Chain :=
  ⟨⟨17166331666, 69657034752⟩, 17,
    [⟨⟨1430527636, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨595380907, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7144570900, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3814740370, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r14552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17166331666 69657034752 :=
  path (face J) hinv route11r14552 (by decide +kernel)

/-- Row (2,11), `t = 14596 + 59049z`: buyer `17218236178 + 69657034752z`. -/
def route11r14596 : Chain :=
  ⟨⟨17218236178, 69657034752⟩, 17,
    [⟨⟨9069688171, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨14332346740, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4777448923, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r14596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17218236178 69657034752 :=
  path (face J) hinv route11r14596 (by decide +kernel)

/-- Row (2,11), `t = 14641 + 59049z`: buyer `17271320338 + 69657034752z`. -/
def route11r14641 : Chain :=
  ⟨⟨17271320338, 69657034752⟩, 17,
    [⟨⟨5391200116, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨112316635, 452984832⟩, false, 24, 24⟩,
     ⟨⟨2695599892, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨599022235, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2396088946, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r14641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17271320338 69657034752 :=
  path (face J) hinv route11r14641 (by decide +kernel)

/-- Row (2,11), `t = 14668 + 59049z`: buyer `17303170834 + 69657034752z`. -/
def route11r14668 : Chain :=
  ⟨⟨17303170834, 69657034752⟩, 17,
    [⟨⟨12152569915, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1200253771, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨202771540, 816293376⟩, false, 9, 9⟩,
     ⟨⟨13671641611, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9602030548, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r14668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17303170834 69657034752 :=
  path (face J) hinv route11r14668 (by decide +kernel)

/-- Row (2,11), `t = 14850 + 59049z`: buyer `17517866770 + 69657034752z`. -/
def route11r14850 : Chain :=
  ⟨⟨17517866770, 69657034752⟩, 17,
    [⟨⟨7290878635, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨911359828, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1367039764, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨15206482, 60466176⟩, false, 10, 10⟩,
     ⟨⟨9721171540, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r14850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17517866770 69657034752 :=
  path (face J) hinv route11r14850 (by decide +kernel)

/-- Row (2,11), `t = 14901 + 59049z`: buyer `17578028818 + 69657034752z`. -/
def route11r14901 : Chain :=
  ⟨⟨17578028818, 69657034752⟩, 17,
    [⟨⟨3657958939, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨868050802, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨9754557202, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r14901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17578028818 69657034752 :=
  path (face J) hinv route11r14901 (by decide +kernel)

/-- Row (2,11), `t = 14905 + 59049z`: buyer `17582747410 + 69657034752z`. -/
def route11r14905 : Chain :=
  ⟨⟨17582747410, 69657034752⟩, 17,
    [⟨⟨304911739, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7317881803, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1829470411, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨16465233970, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r14905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17582747410 69657034752 :=
  path (face J) hinv route11r14905 (by decide +kernel)

/-- Row (2,11), `t = 15148 + 59049z`: buyer `17869401874 + 69657034752z`. -/
def route11r15148 : Chain :=
  ⟨⟨17869401874, 69657034752⟩, 17,
    [⟨⟨7437186388, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨174309076, 679477248⟩, false, 23, 23⟩,
     ⟨⟨4958124148, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8934700978, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨12550252123, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4958124274, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r15148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17869401874 69657034752 :=
  path (face J) hinv route11r15148 (by decide +kernel)

/-- Row (2,11), `t = 15164 + 59049z`: buyer `17888276242 + 69657034752z`. -/
def route11r15164 : Chain :=
  ⟨⟨17888276242, 69657034752⟩, 17,
    [⟨⟨9926722459, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8375672107, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1240840315, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11167562674, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨3975172498, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r15164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17888276242 69657034752 :=
  path (face J) hinv route11r15164 (by decide +kernel)

/-- Row (2,11), `t = 15262 + 59049z`: buyer `18003881746 + 69657034752z`. -/
def route11r15262 : Chain :=
  ⟨⟨18003881746, 69657034752⟩, 17,
    [⟨⟨14986312939, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6322350772, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1053725131, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨312214834, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨9990875323, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r15262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18003881746 69657034752 :=
  path (face J) hinv route11r15262 (by decide +kernel)

/-- Row (2,11), `t = 15629 + 59049z`: buyer `18436812562 + 69657034752z`. -/
def route11r15629 : Chain :=
  ⟨⟨18436812562, 69657034752⟩, 17,
    [⟨⟨6474381364, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨8632508491, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨10231121170, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r15629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18436812562 69657034752 :=
  path (face J) hinv route11r15629 (by decide +kernel)

/-- Row (2,11), `t = 15634 + 59049z`: buyer `18442710802 + 69657034752z`. -/
def route11r15634 : Chain :=
  ⟨⟨18442710802, 69657034752⟩, 17,
    [⟨⟨319824820, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨179901460, 679477248⟩, false, 23, 23⟩,
     ⟨⟨5756846779, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r15634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18442710802 69657034752 :=
  path (face J) hinv route11r15634 (by decide +kernel)

/-- Row (2,11), `t = 15767 + 59049z`: buyer `18599603986 + 69657034752z`. -/
def route11r15767 : Chain :=
  ⟨⟨18599603986, 69657034752⟩, 17,
    [⟨⟨1549966996, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨1290182356, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2580364756, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17417462068, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨4133245330, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r15767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18599603986 69657034752 :=
  path (face J) hinv route11r15767 (by decide +kernel)

/-- Row (2,11), `t = 15808 + 59049z`: buyer `18647969554 + 69657034752z`. -/
def route11r15808 : Chain :=
  ⟨⟨18647969554, 69657034752⟩, 17,
    [⟨⟨5525324299, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨460443691, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨10348298299, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r15808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18647969554 69657034752 :=
  path (face J) hinv route11r15808 (by decide +kernel)

/-- Row (2,11), `t = 15855 + 59049z`: buyer `18703413010 + 69657034752z`. -/
def route11r15855 : Chain :=
  ⟨⟨18703413010, 69657034752⟩, 17,
    [⟨⟨5189532724, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1847250676, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨7389002674, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4926001780, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r15855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18703413010 69657034752 :=
  path (face J) hinv route11r15855 (by decide +kernel)

/-- Row (2,11), `t = 15915 + 59049z`: buyer `18774191890 + 69657034752z`. -/
def route11r15915 : Chain :=
  ⟨⟨18774191890, 69657034752⟩, 17,
    [⟨⟨6592857490, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2930158891, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1465079563, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2604585682, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18774191890 69657034752 :=
  path (face J) hinv route11r15915 (by decide +kernel)

/-- Row (2,11), `t = 15990 + 59049z`: buyer `18862665490 + 69657034752z`. -/
def route11r15990 : Chain :=
  ⟨⟨18862665490, 69657034752⟩, 17,
    [⟨⟨15701158891, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨884187442, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨17663803723, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨87327154, 322486272⟩, false, 14, 14⟩,
     ⟨⟨10467439291, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r15990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18862665490 69657034752 :=
  path (face J) hinv route11r15990 (by decide +kernel)

/-- Row (2,11), `t = 15993 + 59049z`: buyer `18866204434 + 69657034752z`. -/
def route11r15993 : Chain :=
  ⟨⟨18866204434, 69657034752⟩, 17,
    [⟨⟨5589986482, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3926026171, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨10469403154, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r15993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18866204434 69657034752 :=
  path (face J) hinv route11r15993 (by decide +kernel)

/-- Row (2,11), `t = 16126 + 59049z`: buyer `19023097618 + 69657034752z`. -/
def route11r16126 : Chain :=
  ⟨⟨19023097618, 69657034752⟩, 17,
    [⟨⟨7917350770, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨10556467723, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r16126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19023097618 69657034752 :=
  path (face J) hinv route11r16126 (by decide +kernel)

/-- Row (2,11), `t = 16279 + 59049z`: buyer `19203583762 + 69657034752z`. -/
def route11r16279 : Chain :=
  ⟨⟨19203583762, 69657034752⟩, 17,
    [⟨⟨7992468532, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨39513547, 143327232⟩, false, 16, 16⟩,
     ⟨⟨2664156178, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19203583762 69657034752 :=
  path (face J) hinv route11r16279 (by decide +kernel)

/-- Row (2,11), `t = 16446 + 59049z`: buyer `19400584978 + 69657034752z`. -/
def route11r16446 : Chain :=
  ⟨⟨19400584978, 69657034752⟩, 17,
    [⟨⟨16369243570, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨10765946386, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39918898, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3832214356, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4541883634, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r16446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19400584978 69657034752 :=
  path (face J) hinv route11r16446 (by decide +kernel)

/-- Row (2,11), `t = 16507 + 59049z`: buyer `19472543506 + 69657034752z`. -/
def route11r16507 : Chain :=
  ⟨⟨19472543506, 69657034752⟩, 17,
    [⟨⟨16429958578, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2564285563, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5402939131, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r16507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19472543506 69657034752 :=
  path (face J) hinv route11r16507 (by decide +kernel)

/-- Row (2,11), `t = 16647 + 59049z`: buyer `19637694226 + 69657034752z`. -/
def route11r16647 : Chain :=
  ⟨⟨19637694226, 69657034752⟩, 17,
    [⟨⟨6129857899, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨363661003, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨681095323, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2298696715, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨15516202843, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r16647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19637694226 69657034752 :=
  path (face J) hinv route11r16647 (by decide +kernel)

/-- Row (2,11), `t = 16689 + 59049z`: buyer `19687239442 + 69657034752z`. -/
def route11r16689 : Chain :=
  ⟨⟨19687239442, 69657034752⟩, 17,
    [⟨⟨16387528843, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨5462509627, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r16689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19687239442 69657034752 :=
  path (face J) hinv route11r16689 (by decide +kernel)

/-- Row (2,11), `t = 16854 + 59049z`: buyer `19881881362 + 69657034752z`. -/
def route11r16854 : Chain :=
  ⟨⟨19881881362, 69657034752⟩, 17,
    [⟨⟨10472760523, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2068693435, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11033031691, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r16854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19881881362 69657034752 :=
  path (face J) hinv route11r16854 (by decide +kernel)

/-- Row (2,11), `t = 16936 + 59049z`: buyer `19978612498 + 69657034752z`. -/
def route11r16936 : Chain :=
  ⟨⟨19978612498, 69657034752⟩, 17,
    [⟨⟨11086710580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨259844779, 905969664⟩, false, 25, 25⟩,
     ⟨⟨12472549426, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r16936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19978612498 69657034752 :=
  path (face J) hinv route11r16936 (by decide +kernel)

/-- Row (2,11), `t = 16945 + 59049z`: buyer `19989229330 + 69657034752z`. -/
def route11r16945 : Chain :=
  ⟨⟨19989229330, 69657034752⟩, 17,
    [⟨⟨15793958971, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3119794363, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11092602034, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1316163250, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨11092602187, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r16945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19989229330 69657034752 :=
  path (face J) hinv route11r16945 (by decide +kernel)

/-- Row (2,11), `t = 17235 + 59049z`: buyer `20331327250 + 69657034752z`. -/
def route11r17235 : Chain :=
  ⟨⟨20331327250, 69657034752⟩, 17,
    [⟨⟨6024096946, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨12692747467, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5641221115, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r17235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20331327250 69657034752 :=
  path (face J) hinv route11r17235 (by decide +kernel)

/-- Row (2,11), `t = 17313 + 59049z`: buyer `20423339794 + 69657034752z`. -/
def route11r17313 : Chain :=
  ⟨⟨20423339794, 69657034752⟩, 17,
    [⟨⟨5666751316, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2390660884, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨4250063179, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨597665179, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨5378986612, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r17313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20423339794 69657034752 :=
  path (face J) hinv route11r17313 (by decide +kernel)

/-- Row (2,11), `t = 17599 + 59049z`: buyer `20760719122 + 69657034752z`. -/
def route11r17599 : Chain :=
  ⟨⟨20760719122, 69657034752⟩, 17,
    [⟨⟨4860305515, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5760362098, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4860305524, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5760362107, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r17599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20760719122 69657034752 :=
  path (face J) hinv route11r17599 (by decide +kernel)

/-- Row (2,11), `t = 17605 + 59049z`: buyer `20767797010 + 69657034752z`. -/
def route11r17605 : Chain :=
  ⟨⟨20767797010, 69657034752⟩, 17,
    [⟨⟨5762325970, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8204561812, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨607745332, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨17286977908, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨10939415707, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r17605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20767797010 69657034752 :=
  path (face J) hinv route11r17605 (by decide +kernel)

/-- Row (2,11), `t = 17673 + 59049z`: buyer `20848013074 + 69657034752z`. -/
def route11r17673 : Chain :=
  ⟨⟨20848013074, 69657034752⟩, 17,
    [⟨⟨17590511026, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨8676874612, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨11569166155, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r17673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20848013074 69657034752 :=
  path (face J) hinv route11r17673 (by decide +kernel)

/-- Row (2,11), `t = 18037 + 59049z`: buyer `21277404946 + 69657034752z`. -/
def route11r18037 : Chain :=
  ⟨⟨21277404946, 69657034752⟩, 17,
    [⟨⟨16811776747, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨8855586100, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨11807448139, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r18037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21277404946 69657034752 :=
  path (face J) hinv route11r18037 (by decide +kernel)

/-- Row (2,11), `t = 18080 + 59049z`: buyer `21328129810 + 69657034752z`. -/
def route11r18080 : Chain :=
  ⟨⟨21328129810, 69657034752⟩, 17,
    [⟨⟨1777344148, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨5917798459, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4993142482, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4739584402, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r18080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21328129810 69657034752 :=
  path (face J) hinv route11r18080 (by decide +kernel)

/-- Row (2,11), `t = 18091 + 59049z`: buyer `21341105938 + 69657034752z`. -/
def route11r18091 : Chain :=
  ⟨⟨21341105938, 69657034752⟩, 17,
    [⟨⟨2960699410, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1405175698, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨6323290642, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨11241405595, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r18091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21341105938 69657034752 :=
  path (face J) hinv route11r18091 (by decide +kernel)

/-- Row (2,11), `t = 18333 + 59049z`: buyer `21626580754 + 69657034752z`. -/
def route11r18333 : Chain :=
  ⟨⟨21626580754, 69657034752⟩, 17,
    [⟨⟨6000607954, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18001823860, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r18333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21626580754 69657034752 :=
  path (face J) hinv route11r18333 (by decide +kernel)

/-- Row (2,11), `t = 18781 + 59049z`: buyer `22155063058 + 69657034752z`. -/
def route11r18781 : Chain :=
  ⟨⟨22155063058, 69657034752⟩, 17,
    [⟨⟨17505234964, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1296684082, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨22793275, 71663616⟩, true, 15, 15⟩,
     ⟨⟨6147243019, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r18781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22155063058 69657034752 :=
  path (face J) hinv route11r18781 (by decide +kernel)

/-- Row (2,11), `t = 18849 + 59049z`: buyer `22235279122 + 69657034752z`. -/
def route11r18849 : Chain :=
  ⟨⟨22235279122, 69657034752⟩, 17,
    [⟨⟨12339000235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6940687636, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2313562420, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨10411031467, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r18849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22235279122 69657034752 :=
  path (face J) hinv route11r18849 (by decide +kernel)

/-- Row (2,11), `t = 18926 + 59049z`: buyer `22326112018 + 69657034752z`. -/
def route11r18926 : Chain :=
  ⟨⟨22326112018, 69657034752⟩, 17,
    [⟨⟨1860509332, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨12389406139, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19845433108, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨12389405554, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4961358226, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r18926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22326112018 69657034752 :=
  path (face J) hinv route11r18926 (by decide +kernel)

/-- Row (2,11), `t = 19126 + 59049z`: buyer `22562041618 + 69657034752z`. -/
def route11r19126 : Chain :=
  ⟨⟨22562041618, 69657034752⟩, 17,
    [⟨⟨4456699579, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3130082443, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨626723380, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨1980755371, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨12520330228, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r19126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22562041618 69657034752 :=
  path (face J) hinv route11r19126 (by decide +kernel)

/-- Row (2,11), `t = 19169 + 59049z`: buyer `22612766482 + 69657034752z`. -/
def route11r19169 : Chain :=
  ⟨⟨22612766482, 69657034752⟩, 17,
    [⟨⟨1884397204, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6274239499, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18822718603, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨5025059218, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r19169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22612766482 69657034752 :=
  path (face J) hinv route11r19169 (by decide +kernel)

/-- Row (2,11), `t = 19177 + 59049z`: buyer `22622203666 + 69657034752z`. -/
def route11r19177 : Chain :=
  ⟨⟨22622203666, 69657034752⟩, 17,
    [⟨⟨19087484338, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨5958111250, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3530732491, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨12553715890, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r19177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22622203666 69657034752 :=
  path (face J) hinv route11r19177 (by decide +kernel)

/-- Row (2,11), `t = 19306 + 59049z`: buyer `22774378258 + 69657034752z`. -/
def route11r19306 : Chain :=
  ⟨⟨22774378258, 69657034752⟩, 17,
    [⟨⟨7997586859, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨187443442, 573308928⟩, true, 18, 18⟩,
     ⟨⟨12638161972, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11996380315, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r19306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22774378258 69657034752 :=
  path (face J) hinv route11r19306 (by decide +kernel)

/-- Row (2,11), `t = 19500 + 59049z`: buyer `23003229970 + 69657034752z`. -/
def route11r19500 : Chain :=
  ⟨⟨23003229970, 69657034752⟩, 17,
    [⟨⟨6382579195, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6058463860, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r19500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23003229970 69657034752 :=
  path (face J) hinv route11r19500 (by decide +kernel)

/-- Row (2,11), `t = 19778 + 59049z`: buyer `23331172114 + 69657034752z`. -/
def route11r19778 : Chain :=
  ⟨⟨23331172114, 69657034752⟩, 17,
    [⟨⟨1944264340, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6473571499, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12947143060, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6473571508, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8193113938, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r19778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23331172114 69657034752 :=
  path (face J) hinv route11r19778 (by decide +kernel)

/-- Row (2,11), `t = 19834 + 59049z`: buyer `23397232402 + 69657034752z`. -/
def route11r19834 : Chain :=
  ⟨⟨23397232402, 69657034752⟩, 17,
    [⟨⟨2054078011, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3245950450, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨770279275, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨811487611, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r19834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23397232402 69657034752 :=
  path (face J) hinv route11r19834 (by decide +kernel)

/-- Row (2,11), `t = 19905 + 59049z`: buyer `23480987410 + 69657034752z`. -/
def route11r19905 : Chain :=
  ⟨⟨23480987410, 69657034752⟩, 17,
    [⟨⟨19545419755, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1832383099, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨13030279858, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r19905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23480987410 69657034752 :=
  path (face J) hinv route11r19905 (by decide +kernel)

/-- Row (2,11), `t = 19945 + 59049z`: buyer `23528173330 + 69657034752z`. -/
def route11r19945 : Chain :=
  ⟨⟨23528173330, 69657034752⟩, 17,
    [⟨⟨19851896242, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13056464683, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13056464692, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r19945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23528173330 69657034752 :=
  path (face J) hinv route11r19945 (by decide +kernel)

/-- Row (2,11), `t = 19966 + 59049z`: buyer `23552945938 + 69657034752z`. -/
def route11r19966 : Chain :=
  ⟨⟨23552945938, 69657034752⟩, 17,
    [⟨⟨6978650635, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1550811250, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4901329396, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6535105867, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7351994098, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r19966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23552945938 69657034752 :=
  path (face J) hinv route11r19966 (by decide +kernel)

/-- Row (2,11), `t = 19993 + 59049z`: buyer `23584796434 + 69657034752z`. -/
def route11r19993 : Chain :=
  ⟨⟨23584796434, 69657034752⟩, 17,
    [⟨⟨19899671986, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6988087828, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨13087886482, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6211633627, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨13087886491, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r19993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23584796434 69657034752 :=
  path (face J) hinv route11r19993 (by decide +kernel)

/-- Row (2,11), `t = 19996 + 59049z`: buyer `23588335378 + 69657034752z`. -/
def route11r19996 : Chain :=
  ⟨⟨23588335378, 69657034752⟩, 17,
    [⟨⟨19902657970, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨3272462587, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r19996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23588335378 69657034752 :=
  path (face J) hinv route11r19996 (by decide +kernel)

/-- Row (2,11), `t = 20170 + 59049z`: buyer `23793594130 + 69657034752z`. -/
def route11r20170 : Chain :=
  ⟨⟨23793594130, 69657034752⟩, 17,
    [⟨⟨3300938587, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6601877227, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4699969300, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3713555890, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨22281335515, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r20170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23793594130 69657034752 :=
  path (face J) hinv route11r20170 (by decide +kernel)

/-- Row (2,11), `t = 20224 + 59049z`: buyer `23857295122 + 69657034752z`. -/
def route11r20224 : Chain :=
  ⟨⟨23857295122, 69657034752⟩, 17,
    [⟨⟨7446995947, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6619551508, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9929331028, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2792624347, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1654887988, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r20224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23857295122 69657034752 :=
  path (face J) hinv route11r20224 (by decide +kernel)

/-- Row (2,11), `t = 20229 + 59049z`: buyer `23863193362 + 69657034752z`. -/
def route11r20229 : Chain :=
  ⟨⟨23863193362, 69657034752⟩, 17,
    [⟨⟨6621188491, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨110477746, 322486272⟩, false, 14, 14⟩,
     ⟨⟨9427434418, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6284956276, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r20229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23863193362 69657034752 :=
  path (face J) hinv route11r20229 (by decide +kernel)

/-- Row (2,11), `t = 20253 + 59049z`: buyer `23891504914 + 69657034752z`. -/
def route11r20253 : Chain :=
  ⟨⟨23891504914, 69657034752⟩, 17,
    [⟨⟨3314521972, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7078964500, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨8389883755, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r20253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23891504914 69657034752 :=
  path (face J) hinv route11r20253 (by decide +kernel)

/-- Row (2,11), `t = 20309 + 59049z`: buyer `23957565202 + 69657034752z`. -/
def route11r20309 : Chain :=
  ⟨⟨23957565202, 69657034752⟩, 17,
    [⟨⟨8413081867, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3992927563, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7478295058, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨13294746676, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23957565202 69657034752 :=
  path (face J) hinv route11r20309 (by decide +kernel)

/-- Row (2,11), `t = 20400 + 59049z`: buyer `24064913170 + 69657034752z`. -/
def route11r20400 : Chain :=
  ⟨⟨24064913170, 69657034752⟩, 17,
    [⟨⟨1188390772, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1669289563, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨10015737364, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨396130258, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨13354317172, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24064913170 69657034752 :=
  path (face J) hinv route11r20400 (by decide +kernel)

/-- Row (2,11), `t = 20419 + 59049z`: buyer `24087326482 + 69657034752z`. -/
def route11r20419 : Chain :=
  ⟨⟨24087326482, 69657034752⟩, 17,
    [⟨⟨20323681714, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7518799666, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5012533234, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨6683377483, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r20419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24087326482 69657034752 :=
  path (face J) hinv route11r20419 (by decide +kernel)

/-- Row (2,11), `t = 20429 + 59049z`: buyer `24099122962 + 69657034752z`. -/
def route11r20429 : Chain :=
  ⟨⟨24099122962, 69657034752⟩, 17,
    [⟨⟨7522481899, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4016520523, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨13373301268, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1880619796, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨148760011, 429981696⟩, true, 16, 16⟩,
     ⟨⟨5355360658, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r20429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24099122962 69657034752 :=
  path (face J) hinv route11r20429 (by decide +kernel)

/-- Row (2,11), `t = 20451 + 59049z`: buyer `24125075218 + 69657034752z`. -/
def route11r20451 : Chain :=
  ⟨⟨24125075218, 69657034752⟩, 17,
    [⟨⟨20081554219, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13387702834, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24125075218 69657034752 :=
  path (face J) hinv route11r20451 (by decide +kernel)

/-- Row (2,11), `t = 20491 + 59049z`: buyer `24172261138 + 69657034752z`. -/
def route11r20491 : Chain :=
  ⟨⟨24172261138, 69657034752⟩, 17,
    [⟨⟨20395345330, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨3183178420, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13413887668, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24172261138 69657034752 :=
  path (face J) hinv route11r20491 (by decide +kernel)

/-- Row (2,11), `t = 20535 + 59049z`: buyer `24224165650 + 69657034752z`. -/
def route11r20535 : Chain :=
  ⟨⟨24224165650, 69657034752⟩, 17,
    [⟨⟨1680336370, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5671135252, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨13442690971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19140081499, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r20535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24224165650 69657034752 :=
  path (face J) hinv route11r20535 (by decide +kernel)

/-- Row (2,11), `t = 20539 + 59049z`: buyer `24228884242 + 69657034752z`. -/
def route11r20539 : Chain :=
  ⟨⟨24228884242, 69657034752⟩, 17,
    [⟨⟨14357857330, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨13445309467, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r20539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24228884242 69657034752 :=
  path (face J) hinv route11r20539 (by decide +kernel)

/-- Row (2,11), `t = 20625 + 59049z`: buyer `24330333970 + 69657034752z`. -/
def route11r20625 : Chain :=
  ⟨⟨24330333970, 69657034752⟩, 17,
    [⟨⟨3375401707, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11391980788, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r20625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24330333970 69657034752 :=
  path (face J) hinv route11r20625 (by decide +kernel)

/-- Row (2,11), `t = 20699 + 59049z`: buyer `24417627922 + 69657034752z`. -/
def route11r20699 : Chain :=
  ⟨⟨24417627922, 69657034752⟩, 17,
    [⟨⟨2034802324, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6775024402, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5426139538, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r20699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24417627922 69657034752 :=
  path (face J) hinv route11r20699 (by decide +kernel)

/-- Row (2,11), `t = 20724 + 59049z`: buyer `24447119122 + 69657034752z`. -/
def route11r20724 : Chain :=
  ⟨⟨24447119122, 69657034752⟩, 17,
    [⟨⟨8584996564, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13566414322, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24447119122 69657034752 :=
  path (face J) hinv route11r20724 (by decide +kernel)

/-- Row (2,11), `t = 20815 + 59049z`: buyer `24554467090 + 69657034752z`. -/
def route11r20815 : Chain :=
  ⟨⟨24554467090, 69657034752⟩, 17,
    [⟨⟨20438977195, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3832308235, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨13625984818, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24554467090 69657034752 :=
  path (face J) hinv route11r20815 (by decide +kernel)

/-- Row (2,11), `t = 20855 + 59049z`: buyer `24601653010 + 69657034752z`. -/
def route11r20855 : Chain :=
  ⟨⟨24601653010, 69657034752⟩, 17,
    [⟨⟨10934067988, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1706521204, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13652169652, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24601653010 69657034752 :=
  path (face J) hinv route11r20855 (by decide +kernel)

/-- Row (2,11), `t = 20965 + 59049z`: buyer `24731414290 + 69657034752z`. -/
def route11r20965 : Chain :=
  ⟨⟨24731414290, 69657034752⟩, 17,
    [⟨⟨20867130802, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7327826452, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6862088971, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5789887570, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r20965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24731414290 69657034752 :=
  path (face J) hinv route11r20965 (by decide +kernel)

/-- Row (2,11), `t = 20994 + 59049z`: buyer `24765624082 + 69657034752z`. -/
def route11r20994 : Chain :=
  ⟨⟨24765624082, 69657034752⟩, 17,
    [⟨⟨13743161947, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24765624082 69657034752 :=
  path (face J) hinv route11r20994 (by decide +kernel)

/-- Row (2,11), `t = 21021 + 59049z`: buyer `24797474578 + 69657034752z`. -/
def route11r21021 : Chain :=
  ⟨⟨24797474578, 69657034752⟩, 17,
    [⟨⟨17416058923, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1162381618, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨13760836651, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2902676491, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨19593066331, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r21021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24797474578 69657034752 :=
  path (face J) hinv route11r21021 (by decide +kernel)

/-- Row (2,11), `t = 21037 + 59049z`: buyer `24816348946 + 69657034752z`. -/
def route11r21037 : Chain :=
  ⟨⟨24816348946, 69657034752⟩, 17,
    [⟨⟨20938794418, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13771310635, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨544666123, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨13771310644, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24816348946 69657034752 :=
  path (face J) hinv route11r21037 (by decide +kernel)

/-- Row (2,11), `t = 21085 + 59049z`: buyer `24872972050 + 69657034752z`. -/
def route11r21085 : Chain :=
  ⟨⟨24872972050, 69657034752⟩, 17,
    [⟨⟨13101812434, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8734541716, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨20704099060, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13802732443, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24872972050 69657034752 :=
  path (face J) hinv route11r21085 (by decide +kernel)

/-- Row (2,11), `t = 21113 + 59049z`: buyer `24906002194 + 69657034752z`. -/
def route11r21113 : Chain :=
  ⟨⟨24906002194, 69657034752⟩, 17,
    [⟨⟨2075500180, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨13821061906, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22138668820, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨323931124, 905969664⟩, false, 25, 25⟩,
     ⟨⟨5534667154, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r21113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24906002194 69657034752 :=
  path (face J) hinv route11r21113 (by decide +kernel)

/-- Row (2,11), `t = 21147 + 59049z`: buyer `24946110226 + 69657034752z`. -/
def route11r21147 : Chain :=
  ⟨⟨24946110226, 69657034752⟩, 17,
    [⟨⟨21048280498, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨5262070123, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨23360600692, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨182504692, 509607936⟩, true, 21, 21⟩,
     ⟨⟨6921659467, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r21147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24946110226 69657034752 :=
  path (face J) hinv route11r21147 (by decide +kernel)

/-- Row (2,11), `t = 21179 + 59049z`: buyer `24983858962 + 69657034752z`. -/
def route11r21179 : Chain :=
  ⟨⟨24983858962, 69657034752⟩, 17,
    [⟨⟨8773481323, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3466066699, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13864266802, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24983858962 69657034752 :=
  path (face J) hinv route11r21179 (by decide +kernel)

/-- Row (2,11), `t = 21238 + 59049z`: buyer `25053458194 + 69657034752z`. -/
def route11r21238 : Chain :=
  ⟨⟨25053458194, 69657034752⟩, 17,
    [⟨⟨21138855346, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨15640750603, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6951444715, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r21238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25053458194 69657034752 :=
  path (face J) hinv route11r21238 (by decide +kernel)

/-- Row (2,11), `t = 21356 + 59049z`: buyer `25192656658 + 69657034752z`. -/
def route11r21356 : Chain :=
  ⟨⟨25192656658, 69657034752⟩, 17,
    [⟨⟨2099388052, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6990067378, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨873758386, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5598368146, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r21356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25192656658 69657034752 :=
  path (face J) hinv route11r21356 (by decide +kernel)

/-- Row (2,11), `t = 21358 + 59049z`: buyer `25195015954 + 69657034752z`. -/
def route11r21358 : Chain :=
  ⟨⟨25195015954, 69657034752⟩, 17,
    [⟨⟨13981443931, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25195015954 69657034752 :=
  path (face J) hinv route11r21358 (by decide +kernel)

/-- Row (2,11), `t = 21507 + 59049z`: buyer `25370783506 + 69657034752z`. -/
def route11r21507 : Chain :=
  ⟨⟨25370783506, 69657034752⟩, 17,
    [⟨⟨11879141428, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14078982475, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15838855282, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨3959713810, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r21507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25370783506 69657034752 :=
  path (face J) hinv route11r21507 (by decide +kernel)

/-- Row (2,11), `t = 21631 + 59049z`: buyer `25517059858 + 69657034752z`. -/
def route11r21631 : Chain :=
  ⟨⟨25517059858, 69657034752⟩, 17,
    [⟨⟨14160155419, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25517059858 69657034752 :=
  path (face J) hinv route11r21631 (by decide +kernel)

/-- Row (2,11), `t = 21634 + 59049z`: buyer `25520598802 + 69657034752z`. -/
def route11r21634 : Chain :=
  ⟨⟨25520598802, 69657034752⟩, 17,
    [⟨⟨13442949163, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3540529819, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r21634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25520598802 69657034752 :=
  path (face J) hinv route11r21634 (by decide +kernel)

/-- Row (2,11), `t = 21715 + 59049z`: buyer `25616150290 + 69657034752z`. -/
def route11r21715 : Chain :=
  ⟨⟨25616150290, 69657034752⟩, 17,
    [⟨⟨14215143538, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7996018258, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r21715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25616150290 69657034752 :=
  path (face J) hinv route11r21715 (by decide +kernel)

/-- Row (2,11), `t = 21813 + 59049z`: buyer `25731755794 + 69657034752z`. -/
def route11r21813 : Chain :=
  ⟨⟨25731755794, 69657034752⟩, 17,
    [⟨⟨6777087931, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨5354736139, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨635351995, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨14279296411, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25731755794 69657034752 :=
  path (face J) hinv route11r21813 (by decide +kernel)

/-- Row (2,11), `t = 21816 + 59049z`: buyer `25735294738 + 69657034752z`. -/
def route11r21816 : Chain :=
  ⟨⟨25735294738, 69657034752⟩, 17,
    [⟨⟨9037360018, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨14281260274, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25735294738 69657034752 :=
  path (face J) hinv route11r21816 (by decide +kernel)

/-- Row (2,11), `t = 21966 + 59049z`: buyer `25912241938 + 69657034752z`. -/
def route11r21966 : Chain :=
  ⟨⟨25912241938, 69657034752⟩, 17,
    [⟨⟨21863454130, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨16176885067, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7189726699, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r21966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25912241938 69657034752 :=
  path (face J) hinv route11r21966 (by decide +kernel)

/-- Row (2,11), `t = 22170 + 59049z`: buyer `26152890130 + 69657034752z`. -/
def route11r22170 : Chain :=
  ⟨⟨26152890130, 69657034752⟩, 17,
    [⟨⟨14512996027, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21769494130, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15498009010, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨13076445106, 34828517376⟩, true, 16, 16⟩,
     ⟨⟨16327120555, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r22170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26152890130 69657034752 :=
  path (face J) hinv route11r22170 (by decide +kernel)

/-- Row (2,11), `t = 22311 + 59049z`: buyer `26319220498 + 69657034752z`. -/
def route11r22311 : Chain :=
  ⟨⟨26319220498, 69657034752⟩, 17,
    [⟨⟨7798287538, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨9242414866, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1825662196, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13863622420, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨14605297588, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r22311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26319220498 69657034752 :=
  path (face J) hinv route11r22311 (by decide +kernel)

/-- Row (2,11), `t = 22313 + 59049z`: buyer `26321579794 + 69657034752z`. -/
def route11r22313 : Chain :=
  ⟨⟨26321579794, 69657034752⟩, 17,
    [⟨⟨23396959819, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨14606606827, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r22313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26321579794 69657034752 :=
  path (face J) hinv route11r22313 (by decide +kernel)

/-- Row (2,11), `t = 22330 + 59049z`: buyer `26341633810 + 69657034752z`. -/
def route11r22330 : Chain :=
  ⟨⟨26341633810, 69657034752⟩, 17,
    [⟨⟨6166857115, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7308867691, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r22330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26341633810 69657034752 :=
  path (face J) hinv route11r22330 (by decide +kernel)

/-- Row (2,11), `t = 22362 + 59049z`: buyer `26379382546 + 69657034752z`. -/
def route11r22362 : Chain :=
  ⟨⟨26379382546, 69657034752⟩, 17,
    [⟨⟨3087847243, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3659670811, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r22362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26379382546 69657034752 :=
  path (face J) hinv route11r22362 (by decide +kernel)

/-- Row (2,11), `t = 22440 + 59049z`: buyer `26471395090 + 69657034752z`. -/
def route11r22440 : Chain :=
  ⟨⟨26471395090, 69657034752⟩, 17,
    [⟨⟨14689743643, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12394471186, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2614458763, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨9295853419, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r22440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26471395090 69657034752 :=
  path (face J) hinv route11r22440 (by decide +kernel)

/-- Row (2,11), `t = 22694 + 59049z`: buyer `26771025682 + 69657034752z`. -/
def route11r22694 : Chain :=
  ⟨⟨26771025682, 69657034752⟩, 17,
    [⟨⟨2230918804, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨220337659, 573308928⟩, false, 18, 18⟩,
     ⟨⟨8356509739, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1566845515, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7428008683, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9401073490, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r22694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26771025682 69657034752 :=
  path (face J) hinv route11r22694 (by decide +kernel)

/-- Row (2,11), `t = 22704 + 59049z`: buyer `26782822162 + 69657034752z`. -/
def route11r22704 : Chain :=
  ⟨⟨26782822162, 69657034752⟩, 17,
    [⟨⟨6270143995, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1255444786, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨14862563506, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3715640875, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22293845362, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r22704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26782822162 69657034752 :=
  path (face J) hinv route11r22704 (by decide +kernel)

/-- Row (2,11), `t = 22805 + 59049z`: buyer `26901966610 + 69657034752z`. -/
def route11r22805 : Chain :=
  ⟨⟨26901966610, 69657034752⟩, 17,
    [⟨⟨2241830548, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨7464340180, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨787254715, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨3732170491, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨262418194, 679477248⟩, true, 23, 23⟩,
     ⟨⟨5978214802, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r22805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26901966610 69657034752 :=
  path (face J) hinv route11r22805 (by decide +kernel)

/-- Row (2,11), `t = 22902 + 59049z`: buyer `27016392466 + 69657034752z`. -/
def route11r22902 : Chain :=
  ⟨⟨27016392466, 69657034752⟩, 17,
    [⟨⟨3748044619, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25299301204, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨7115428468, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r22902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27016392466 69657034752 :=
  path (face J) hinv route11r22902 (by decide +kernel)

/-- Row (2,11), `t = 23034 + 59049z`: buyer `27172106002 + 69657034752z`. -/
def route11r23034 : Chain :=
  ⟨⟨27172106002, 69657034752⟩, 17,
    [⟨⟨15078588427, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3769646932, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22617882676, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r23034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27172106002 69657034752 :=
  path (face J) hinv route11r23034 (by decide +kernel)

/-- Row (2,11), `t = 23262 + 59049z`: buyer `27441065746 + 69657034752z`. -/
def route11r23262 : Chain :=
  ⟨⟨27441065746, 69657034752⟩, 17,
    [⟨⟨15227841979, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨200757682, 509607936⟩, true, 21, 21⟩,
     ⟨⟨3806960500, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r23262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27441065746 69657034752 :=
  path (face J) hinv route11r23262 (by decide +kernel)

/-- Row (2,11), `t = 23302 + 59049z`: buyer `27488251666 + 69657034752z`. -/
def route11r23302 : Chain :=
  ⟨⟨27488251666, 69657034752⟩, 17,
    [⟨⟨25741170226, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨15254026795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2145097522, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨17160780187, 43486543872⟩, true, 29, 29⟩], 17⟩

theorem row11r23302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27488251666 69657034752 :=
  path (face J) hinv route11r23302 (by decide +kernel)

/-- Row (2,11), `t = 23416 + 59049z`: buyer `27622731538 + 69657034752z`. -/
def route11r23416 : Chain :=
  ⟨⟨27622731538, 69657034752⟩, 17,
    [⟨⟨23306679730, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨4311183826, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9700163659, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7664326804, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r23416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27622731538 69657034752 :=
  path (face J) hinv route11r23416 (by decide +kernel)

/-- Row (2,11), `t = 23423 + 59049z`: buyer `27630989074 + 69657034752z`. -/
def route11r23423 : Chain :=
  ⟨⟨27630989074, 69657034752⟩, 17,
    [⟨⟨23313647026, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6468708916, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7666617979, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9703063378, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r23423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27630989074 69657034752 :=
  path (face J) hinv route11r23423 (by decide +kernel)

/-- Row (2,11), `t = 23451 + 59049z`: buyer `27664019218 + 69657034752z`. -/
def route11r23451 : Chain :=
  ⟨⟨27664019218, 69657034752⟩, 17,
    [⟨⟨15351565339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21857990491, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r23451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27664019218 69657034752 :=
  path (face J) hinv route11r23451 (by decide +kernel)

/-- Row (2,11), `t = 23496 + 59049z`: buyer `27717103378 + 69657034752z`. -/
def route11r23496 : Chain :=
  ⟨⟨27717103378, 69657034752⟩, 17,
    [⟨⟨19466607547, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨19466607538, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15381023275, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r23496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27717103378 69657034752 :=
  path (face J) hinv route11r23496 (by decide +kernel)

/-- Row (2,11), `t = 23626 + 59049z`: buyer `27870457618 + 69657034752z`. -/
def route11r23626 : Chain :=
  ⟨⟨27870457618, 69657034752⟩, 17,
    [⟨⟨22021102315, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨4893578290, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨86019931, 214990848⟩, true, 15, 15⟩,
     ⟨⟨17399389618, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨3866530996, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r23626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27870457618 69657034752 :=
  path (face J) hinv route11r23626 (by decide +kernel)

/-- Row (2,11), `t = 23694 + 59049z`: buyer `27950673682 + 69657034752z`. -/
def route11r23694 : Chain :=
  ⟨⟨27950673682, 69657034752⟩, 17,
    [⟨⟨7755319090, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23265957268, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6211260811, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨13087100971, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨22084482907, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r23694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27950673682 69657034752 :=
  path (face J) hinv route11r23694 (by decide +kernel)

/-- Row (2,11), `t = 23767 + 59049z`: buyer `28036787986 + 69657034752z`. -/
def route11r23767 : Chain :=
  ⟨⟨28036787986, 69657034752⟩, 17,
    [⟨⟨23656039858, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨15558425515, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26254843147, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨26254843156, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8751614356, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r23767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28036787986 69657034752 :=
  path (face J) hinv route11r23767 (by decide +kernel)

/-- Row (2,11), `t = 23899 + 59049z`: buyer `28192501522 + 69657034752z`. -/
def route11r23899 : Chain :=
  ⟨⟨28192501522, 69657034752⟩, 17,
    [⟨⟨15644835442, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2200054987, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨26400659860, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r23899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28192501522 69657034752 :=
  path (face J) hinv route11r23899 (by decide +kernel)

/-- Row (2,11), `t = 24042 + 59049z`: buyer `28361191186 + 69657034752z`. -/
def route11r24042 : Chain :=
  ⟨⟨28361191186, 69657034752⟩, 17,
    [⟨⟨23929755058, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨19918971028, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15738446386, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15738446251, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r24042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28361191186 69657034752 :=
  path (face J) hinv route11r24042 (by decide +kernel)

/-- Row (2,11), `t = 24144 + 59049z`: buyer `28481515282 + 69657034752z`. -/
def route11r24144 : Chain :=
  ⟨⟨28481515282, 69657034752⟩, 17,
    [⟨⟨24031278514, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2500434811, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨416739115, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨740869588, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7902608788, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r24144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28481515282 69657034752 :=
  path (face J) hinv route11r24144 (by decide +kernel)

/-- Row (2,11), `t = 24169 + 59049z`: buyer `28511006482 + 69657034752z`. -/
def route11r24169 : Chain :=
  ⟨⟨28511006482, 69657034752⟩, 17,
    [⟨⟨15821583067, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11866187323, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r24169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28511006482 69657034752 :=
  path (face J) hinv route11r24169 (by decide +kernel)

/-- Row (2,11), `t = 24315 + 59049z`: buyer `28683235090 + 69657034752z`. -/
def route11r24315 : Chain :=
  ⟨⟨28683235090, 69657034752⟩, 17,
    [⟨⟨15108864571, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15917157739, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r24315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28683235090 69657034752 :=
  path (face J) hinv route11r24315 (by decide +kernel)

/-- Row (2,11), `t = 24406 + 59049z`: buyer `28790583058 + 69657034752z`. -/
def route11r24406 : Chain :=
  ⟨⟨28790583058, 69657034752⟩, 17,
    [⟨⟨7582705003, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨15976728235, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r24406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28790583058 69657034752 :=
  path (face J) hinv route11r24406 (by decide +kernel)

/-- Row (2,11), `t = 24490 + 59049z`: buyer `28889673490 + 69657034752z`. -/
def route11r24490 : Chain :=
  ⟨⟨28889673490, 69657034752⟩, 17,
    [⟨⟨16031716363, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨951100363, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨24047574580, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r24490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28889673490 69657034752 :=
  path (face J) hinv route11r24490 (by decide +kernel)

/-- Row (2,11), `t = 24495 + 59049z`: buyer `28895571730 + 69657034752z`. -/
def route11r24495 : Chain :=
  ⟨⟨28895571730, 69657034752⟩, 17,
    [⟨⟨24380638642, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨16034989483, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13529521684, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨8017494292, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9019681588, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r24495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28895571730 69657034752 :=
  path (face J) hinv route11r24495 (by decide +kernel)

/-- Row (2,11), `t = 24690 + 59049z`: buyer `29125603090 + 69657034752z`. -/
def route11r24690 : Chain :=
  ⟨⟨29125603090, 69657034752⟩, 17,
    [⟨⟨24574727602, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨9091485307, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨852326731, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4040660107, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8081320276, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r24690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29125603090 69657034752 :=
  path (face J) hinv route11r24690 (by decide +kernel)

/-- Row (2,11), `t = 24883 + 59049z`: buyer `29353275154 + 69657034752z`. -/
def route11r24883 : Chain :=
  ⟨⟨29353275154, 69657034752⟩, 17,
    [⟨⟨18325105138, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9162552628, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8144491186, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r24883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29353275154 69657034752 :=
  path (face J) hinv route11r24883 (by decide +kernel)

/-- Row (2,11), `t = 25054 + 59049z`: buyer `29554994962 + 69657034752z`. -/
def route11r25054 : Chain :=
  ⟨⟨29554994962, 69657034752⟩, 17,
    [⟨⟨24937026994, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨9225518923, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8200461259, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2919011860, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8200461268, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r25054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29554994962 69657034752 :=
  path (face J) hinv route11r25054 (by decide +kernel)

/-- Row (2,11), `t = 25418 + 59049z`: buyer `29984386834 + 69657034752z`. -/
def route11r25418 : Chain :=
  ⟨⟨29984386834, 69657034752⟩, 17,
    [⟨⟨13326394132, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨8319602251, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨146243026, 339738624⟩, false, 22, 22⟩,
     ⟨⟨8319602260, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r25418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29984386834 69657034752 :=
  path (face J) hinv route11r25418 (by decide +kernel)

/-- Row (2,11), `t = 25691 + 59049z`: buyer `30306430738 + 69657034752z`. -/
def route11r25691 : Chain :=
  ⟨⟨30306430738, 69657034752⟩, 17,
    [⟨⟨2525535892, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨8408957995, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16817915314, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨14190116914, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨8408958004, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r25691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30306430738 69657034752 :=
  path (face J) hinv route11r25691 (by decide +kernel)

/-- Row (2,11), `t = 25730 + 59049z`: buyer `30352437010 + 69657034752z`. -/
def route11r25730 : Chain :=
  ⟨⟨30352437010, 69657034752⟩, 17,
    [⟨⟨3158146162, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨17073245908, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨8421723154, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5329371691, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4210861627, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨166542859, 382205952⟩, false, 19, 19⟩,
     ⟨⟨6744986002, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r25730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30352437010 69657034752 :=
  path (face J) hinv route11r25730 (by decide +kernel)

/-- Row (2,11), `t = 25975 + 59049z`: buyer `30641450770 + 69657034752z`. -/
def route11r25975 : Chain :=
  ⟨⟨30641450770, 69657034752⟩, 17,
    [⟨⟨21520470187, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2690058772, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨94572379, 214990848⟩, false, 15, 15⟩,
     ⟨⟨4035088171, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨8501914162, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r25975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30641450770 69657034752 :=
  path (face J) hinv route11r25975 (by decide +kernel)

/-- Row (2,11), `t = 26041 + 59049z`: buyer `30719307538 + 69657034752z`. -/
def route11r26041 : Chain :=
  ⟨⟨30719307538, 69657034752⟩, 17,
    [⟨⟨9102017035, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨8523516628, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17047033300, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r26041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30719307538 69657034752 :=
  path (face J) hinv route11r26041 (by decide +kernel)

/-- Row (2,11), `t = 26055 + 59049z`: buyer `30735822610 + 69657034752z`. -/
def route11r26055 : Chain :=
  ⟨⟨30735822610, 69657034752⟩, 17,
    [⟨⟨16190062939, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1066012363, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨224861995, 509607936⟩, true, 21, 21⟩,
     ⟨⟨8528098996, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r26055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30735822610 69657034752 :=
  path (face J) hinv route11r26055 (by decide +kernel)

/-- Row (2,11), `t = 26085 + 59049z`: buyer `30771212050 + 69657034752z`. -/
def route11r26085 : Chain :=
  ⟨⟨30771212050, 69657034752⟩, 17,
    [⟨⟨17075836594, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2134479538, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨17075836315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10805802859, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r26085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30771212050 69657034752 :=
  path (face J) hinv route11r26085 (by decide +kernel)

/-- Row (2,11), `t = 26092 + 59049z`: buyer `30779469586 + 69657034752z`. -/
def route11r26092 : Chain :=
  ⟨⟨30779469586, 69657034752⟩, 17,
    [⟨⟨6079895227, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨9607735666, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨17080418962, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r26092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30779469586 69657034752 :=
  path (face J) hinv route11r26092 (by decide +kernel)

/-- Row (2,11), `t = 26205 + 59049z`: buyer `30912769810 + 69657034752z`. -/
def route11r26205 : Chain :=
  ⟨⟨30912769810, 69657034752⟩, 17,
    [⟨⟨16283269675, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨268037362, 603979776⟩, true, 26, 26⟩,
     ⟨⟨12865793428, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨21711026260, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨24424904539, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r26205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30912769810 69657034752 :=
  path (face J) hinv route11r26205 (by decide +kernel)

/-- Row (2,11), `t = 26223 + 59049z`: buyer `30934003474 + 69657034752z`. -/
def route11r26223 : Chain :=
  ⟨⟨30934003474, 69657034752⟩, 17,
    [⟨⟨28967919067, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8583087124, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17166174292, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r26223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30934003474 69657034752 :=
  path (face J) hinv route11r26223 (by decide +kernel)

/-- Row (2,11), `t = 26353 + 59049z`: buyer `31087357714 + 69657034752z`. -/
def route11r26353 : Chain :=
  ⟨⟨31087357714, 69657034752⟩, 17,
    [⟨⟨12938456251, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17251274674, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17251275124, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12938456242, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16375233691, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r26353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31087357714 69657034752 :=
  path (face J) hinv route11r26353 (by decide +kernel)

/-- Row (2,11), `t = 26521 + 59049z`: buyer `31285538578 + 69657034752z`. -/
def route11r26521 : Chain :=
  ⟨⟨31285538578, 69657034752⟩, 17,
    [⟨⟨13020938452, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6510469339, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8680625650, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r26521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31285538578 69657034752 :=
  path (face J) hinv route11r26521 (by decide +kernel)

/-- Row (2,11), `t = 26587 + 59049z`: buyer `31363395346 + 69657034752z`. -/
def route11r26587 : Chain :=
  ⟨⟨31363395346, 69657034752⟩, 17,
    [⟨⟨18585715762, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4351114036, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17404456276, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r26587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31363395346 69657034752 :=
  path (face J) hinv route11r26587 (by decide +kernel)

/-- Row (2,11), `t = 26631 + 59049z`: buyer `31415299858 + 69657034752z`. -/
def route11r26631 : Chain :=
  ⟨⟨31415299858, 69657034752⟩, 17,
    [⟨⟨17433259570, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4358314891, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨19612417042, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r26631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31415299858 69657034752 :=
  path (face J) hinv route11r26631 (by decide +kernel)

/-- Row (2,11), `t = 26976 + 59049z`: buyer `31822278418 + 69657034752z`. -/
def route11r26976 : Chain :=
  ⟨⟨31822278418, 69657034752⟩, 17,
    [⟨⟨22349803186, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8829551890, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r26976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31822278418 69657034752 :=
  path (face J) hinv route11r26976 (by decide +kernel)

/-- Row (2,11), `t = 27061 + 59049z`: buyer `31922548498 + 69657034752z`. -/
def route11r27061 : Chain :=
  ⟨⟨31922548498, 69657034752⟩, 17,
    [⟨⟨22420226107, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8857373275, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31922548498 69657034752 :=
  path (face J) hinv route11r27061 (by decide +kernel)

/-- Row (2,11), `t = 27177 + 59049z`: buyer `32059387666 + 69657034752z`. -/
def route11r27177 : Chain :=
  ⟨⟨32059387666, 69657034752⟩, 17,
    [⟨⟨16887249451, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨593692363, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨7124308363, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨17790682555, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25330874203, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r27177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32059387666 69657034752 :=
  path (face J) hinv route11r27177 (by decide +kernel)

/-- Row (2,11), `t = 27181 + 59049z`: buyer `32064106258 + 69657034752z`. -/
def route11r27181 : Chain :=
  ⟨⟨32064106258, 69657034752⟩, 17,
    [⟨⟨4222433746, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨17793301051, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32064106258 69657034752 :=
  path (face J) hinv route11r27181 (by decide +kernel)

/-- Row (2,11), `t = 27184 + 59049z`: buyer `32067645202 + 69657034752z`. -/
def route11r27184 : Chain :=
  ⟨⟨32067645202, 69657034752⟩, 17,
    [⟨⟨11261066059, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6673224340, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨17795264914, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32067645202 69657034752 :=
  path (face J) hinv route11r27184 (by decide +kernel)

/-- Row (2,11), `t = 27249 + 59049z`: buyer `32144322322 + 69657034752z`. -/
def route11r27249 : Chain :=
  ⟨⟨32144322322, 69657034752⟩, 17,
    [⟨⟨11287992475, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨8918907211, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5643996274, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨7525328347, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨8918907634, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32144322322 69657034752 :=
  path (face J) hinv route11r27249 (by decide +kernel)

/-- Row (2,11), `t = 27269 + 59049z`: buyer `32167915282 + 69657034752z`. -/
def route11r27269 : Chain :=
  ⟨⟨32167915282, 69657034752⟩, 17,
    [⟨⟨2680659604, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨8925453883, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2231363467, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨28593702676, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨8925453460, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7148425618, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r27269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32167915282 69657034752 :=
  path (face J) hinv route11r27269 (by decide +kernel)

/-- Row (2,11), `t = 27340 + 59049z`: buyer `32251670290 + 69657034752z`. -/
def route11r27340 : Chain :=
  ⟨⟨32251670290, 69657034752⟩, 17,
    [⟨⟨3775229803, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1415711179, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨8948692882, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32251670290 69657034752 :=
  path (face J) hinv route11r27340 (by decide +kernel)

/-- Row (2,11), `t = 27366 + 59049z`: buyer `32282341138 + 69657034752z`. -/
def route11r27366 : Chain :=
  ⟨⟨32282341138, 69657034752⟩, 17,
    [⟨⟨1594189684, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨839737810, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨472352500, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨177132187, 382205952⟩, true, 19, 19⟩,
     ⟨⟨17914405906, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32282341138 69657034752 :=
  path (face J) hinv route11r27366 (by decide +kernel)

/-- Row (2,11), `t = 27367 + 59049z`: buyer `32283520786 + 69657034752z`. -/
def route11r27367 : Chain :=
  ⟨⟨32283520786, 69657034752⟩, 17,
    [⟨⟨25507966996, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17915060530, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2239382539, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4478765131, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r27367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32283520786 69657034752 :=
  path (face J) hinv route11r27367 (by decide +kernel)

/-- Row (2,11), `t = 27421 + 59049z`: buyer `32347221778 + 69657034752z`. -/
def route11r27421 : Chain :=
  ⟨⟨32347221778, 69657034752⟩, 17,
    [⟨⟨8975205010, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5048552827, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r27421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32347221778 69657034752 :=
  path (face J) hinv route11r27421 (by decide +kernel)

/-- Row (2,11), `t = 27600 + 59049z`: buyer `32558378770 + 69657034752z`. -/
def route11r27600 : Chain :=
  ⟨⟨32558378770, 69657034752⟩, 17,
    [⟨⟨9033793579, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3215642347, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨15244526683, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r27600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32558378770 69657034752 :=
  path (face J) hinv route11r27600 (by decide +kernel)

/-- Row (2,11), `t = 27674 + 59049z`: buyer `32645672722 + 69657034752z`. -/
def route11r27674 : Chain :=
  ⟨⟨32645672722, 69657034752⟩, 17,
    [⟨⟨2720472724, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨18116029099, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1698377716, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨8598037195, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7254593938, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r27674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32645672722 69657034752 :=
  path (face J) hinv route11r27674 (by decide +kernel)

/-- Row (2,11), `t = 27704 + 59049z`: buyer `32681062162 + 69657034752z`. -/
def route11r27704 : Chain :=
  ⟨⟨32681062162, 69657034752⟩, 17,
    [⟨⟨14524916500, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2869119307, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6893661556, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨12911036914, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨9067833874, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32681062162 69657034752 :=
  path (face J) hinv route11r27704 (by decide +kernel)

/-- Row (2,11), `t = 27727 + 59049z`: buyer `32708194066 + 69657034752z`. -/
def route11r27727 : Chain :=
  ⟨⟨32708194066, 69657034752⟩, 17,
    [⟨⟨22972010059, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7657336756, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18150724171, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18150724027, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32708194066 69657034752 :=
  path (face J) hinv route11r27727 (by decide +kernel)

/-- Row (2,11), `t = 27762 + 59049z`: buyer `32749481746 + 69657034752z`. -/
def route11r27762 : Chain :=
  ⟨⟨32749481746, 69657034752⟩, 17,
    [⟨⟨18173635732, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20445342130, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨2875125979, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨8625377908, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r27762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32749481746 69657034752 :=
  path (face J) hinv route11r27762 (by decide +kernel)

/-- Row (2,11), `t = 27772 + 59049z`: buyer `32761278226 + 69657034752z`. -/
def route11r27772 : Chain :=
  ⟨⟨32761278226, 69657034752⟩, 17,
    [⟨⟨27642328498, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13635136468, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨33705019, 71663616⟩, true, 15, 15⟩,
     ⟨⟨18180181963, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32761278226 69657034752 :=
  path (face J) hinv route11r27772 (by decide +kernel)

/-- Row (2,11), `t = 27789 + 59049z`: buyer `32781332242 + 69657034752z`. -/
def route11r27789 : Chain :=
  ⟨⟨32781332242, 69657034752⟩, 17,
    [⟨⟨27659249074, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2877922171, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨9095655259, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32781332242 69657034752 :=
  path (face J) hinv route11r27789 (by decide +kernel)

/-- Row (2,11), `t = 27811 + 59049z`: buyer `32807284498 + 69657034752z`. -/
def route11r27811 : Chain :=
  ⟨⟨32807284498, 69657034752⟩, 17,
    [⟨⟨18205712146, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15361069627, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2160150418, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨9720676882, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨17281203355, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r27811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32807284498 69657034752 :=
  path (face J) hinv route11r27811 (by decide +kernel)

/-- Row (2,11), `t = 27909 + 59049z`: buyer `32922890002 + 69657034752z`. -/
def route11r27909 : Chain :=
  ⟨⟨32922890002, 69657034752⟩, 17,
    [⟨⟨27404797483, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨18269865019, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32922890002 69657034752 :=
  path (face J) hinv route11r27909 (by decide +kernel)

/-- Row (2,11), `t = 28091 + 59049z`: buyer `33137585938 + 69657034752z`. -/
def route11r28091 : Chain :=
  ⟨⟨33137585938, 69657034752⟩, 17,
    [⟨⟨2761465492, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨18389006011, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r28091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33137585938 69657034752 :=
  path (face J) hinv route11r28091 (by decide +kernel)

/-- Row (2,11), `t = 28149 + 59049z`: buyer `33206005522 + 69657034752z`. -/
def route11r28149 : Chain :=
  ⟨⟨33206005522, 69657034752⟩, 17,
    [⟨⟨3886939828, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1151685874, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨7379112331, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨9213487003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26236843867, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r28149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33206005522 69657034752 :=
  path (face J) hinv route11r28149 (by decide +kernel)

/-- Row (2,11), `t = 28335 + 59049z`: buyer `33425420050 + 69657034752z`. -/
def route11r28335 : Chain :=
  ⟨⟨33425420050, 69657034752⟩, 17,
    [⟨⟨7825246930, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9274366738, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨31300987762, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨9274366747, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r28335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33425420050 69657034752 :=
  path (face J) hinv route11r28335 (by decide +kernel)

/-- Row (2,11), `t = 28529 + 59049z`: buyer `33654271762 + 69657034752z`. -/
def route11r28529 : Chain :=
  ⟨⟨33654271762, 69657034752⟩, 17,
    [⟨⟨2804522644, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨18675730036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4668932530, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54714034, 113246208⟩, false, 22, 22⟩,
     ⟨⟨207742411, 429981696⟩, true, 16, 16⟩,
     ⟨⟨7478727058, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r28529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33654271762 69657034752 :=
  path (face J) hinv route11r28529 (by decide +kernel)

/-- Row (2,11), `t = 28608 + 59049z`: buyer `33747463954 + 69657034752z`. -/
def route11r28608 : Chain :=
  ⟨⟨33747463954, 69657034752⟩, 17,
    [⟨⟨28091167444, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨109731115, 226492416⟩, true, 23, 23⟩,
     ⟨⟨9363722491, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r28608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33747463954 69657034752 :=
  path (face J) hinv route11r28608 (by decide +kernel)

/-- Row (2,11), `t = 28699 + 59049z`: buyer `33854811922 + 69657034752z`. -/
def route11r28699 : Chain :=
  ⟨⟨33854811922, 69657034752⟩, 17,
    [⟨⟨28180523188, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨7045130548, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9393507739, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r28699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33854811922 69657034752 :=
  path (face J) hinv route11r28699 (by decide +kernel)

/-- Row (2,11), `t = 28819 + 59049z`: buyer `33996369682 + 69657034752z`. -/
def route11r28819 : Chain :=
  ⟨⟨33996369682, 69657034752⟩, 17,
    [⟨⟨28684436914, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨18865569970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4716392491, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨23876737003, 48922361856⟩, true, 26, 26⟩], 17⟩

theorem row11r28819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33996369682 69657034752 :=
  path (face J) hinv route11r28819 (by decide +kernel)

/-- Row (2,11), `t = 29004 + 59049z`: buyer `34214604562 + 69657034752z`. -/
def route11r29004 : Chain :=
  ⟨⟨34214604562, 69657034752⟩, 17,
    [⟨⟨28868572594, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7120003060, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2373334354, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r29004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34214604562 69657034752 :=
  path (face J) hinv route11r29004 (by decide +kernel)

/-- Row (2,11), `t = 29040 + 59049z`: buyer `34257071890 + 69657034752z`. -/
def route11r29040 : Chain :=
  ⟨⟨34257071890, 69657034752⟩, 17,
    [⟨⟨2673315163, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨19010241172, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27067316059, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r29040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34257071890 69657034752 :=
  path (face J) hinv route11r29040 (by decide +kernel)

/-- Row (2,11), `t = 29255 + 59049z`: buyer `34510696210 + 69657034752z`. -/
def route11r29255 : Chain :=
  ⟨⟨34510696210, 69657034752⟩, 17,
    [⟨⟨14363238475, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7181619220, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨21544857748, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2393873083, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12118982482, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r29255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34510696210 69657034752 :=
  path (face J) hinv route11r29255 (by decide +kernel)

/-- Row (2,11), `t = 29366 + 59049z`: buyer `34641637138 + 69657034752z`. -/
def route11r29366 : Chain :=
  ⟨⟨34641637138, 69657034752⟩, 17,
    [⟨⟨2886803092, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨4330204660, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨9611823826, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨901108468, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨7698141586, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r29366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34641637138 69657034752 :=
  path (face J) hinv route11r29366 (by decide +kernel)

/-- Row (2,11), `t = 29700 + 59049z`: buyer `35035639570 + 69657034752z`. -/
def route11r29700 : Chain :=
  ⟨⟨35035639570, 69657034752⟩, 17,
    [⟨⟨8202216475, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2430286363, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9721145467, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r29700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35035639570 69657034752 :=
  path (face J) hinv route11r29700 (by decide +kernel)

/-- Row (2,11), `t = 29733 + 59049z`: buyer `35074567954 + 69657034752z`. -/
def route11r29733 : Chain :=
  ⟨⟨35074567954, 69657034752⟩, 17,
    [⟨⟨18475492555, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4105665010, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4865973355, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r29733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35074567954 69657034752 :=
  path (face J) hinv route11r29733 (by decide +kernel)

/-- Row (2,11), `t = 29787 + 59049z`: buyer `35138268946 + 69657034752z`. -/
def route11r29787 : Chain :=
  ⟨⟨35138268946, 69657034752⟩, 17,
    [⟨⟨9749621458, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨162677170, 322486272⟩, false, 14, 14⟩,
     ⟨⟨16452486235, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r29787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35138268946 69657034752 :=
  path (face J) hinv route11r29787 (by decide +kernel)

/-- Row (2,11), `t = 29998 + 59049z`: buyer `35387174674 + 69657034752z`. -/
def route11r29998 : Chain :=
  ⟨⟨35387174674, 69657034752⟩, 17,
    [⟨⟨19637367922, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2330019730, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨10485088786, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨18640157851, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r29998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35387174674 69657034752 :=
  path (face J) hinv route11r29998 (by decide +kernel)

/-- Row (2,11), `t = 30047 + 59049z`: buyer `35444977426 + 69657034752z`. -/
def route11r30047 : Chain :=
  ⟨⟨35444977426, 69657034752⟩, 17,
    [⟨⟨2953748116, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨14752083250, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3688020811, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨19669444363, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16596093682, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r30047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35444977426 69657034752 :=
  path (face J) hinv route11r30047 (by decide +kernel)

/-- Row (2,11), `t = 30727 + 59049z`: buyer `36247138066 + 69657034752z`. -/
def route11r30727 : Chain :=
  ⟨⟨36247138066, 69657034752⟩, 17,
    [⟨⟨30583522738, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨20114586523, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2386642834, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨10739892754, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨19093142683, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r30727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36247138066 69657034752 :=
  path (face J) hinv route11r30727 (by decide +kernel)

/-- Row (2,11), `t = 30916 + 59049z`: buyer `36470091538 + 69657034752z`. -/
def route11r30916 : Chain :=
  ⟨⟨36470091538, 69657034752⟩, 17,
    [⟨⟨28815874795, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨6403527730, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨112562011, 214990848⟩, true, 15, 15⟩,
     ⟨⟨5059577467, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r30916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36470091538 69657034752 :=
  path (face J) hinv route11r30916 (by decide +kernel)

/-- Row (2,11), `t = 31002 + 59049z`: buyer `36571541266 + 69657034752z`. -/
def route11r31002 : Chain :=
  ⟨⟨36571541266, 69657034752⟩, 17,
    [⟨⟨4280893714, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3612004075, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨20294607259, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r31002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36571541266 69657034752 :=
  path (face J) hinv route11r31002 (by decide +kernel)

/-- Row (2,11), `t = 31065 + 59049z`: buyer `36645859090 + 69657034752z`. -/
def route11r31065 : Chain :=
  ⟨⟨36645859090, 69657034752⟩, 17,
    [⟨⟨30919943602, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6434389522, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10167924187, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11438914708, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨28954752859, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r31065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36645859090 69657034752 :=
  path (face J) hinv route11r31065 (by decide +kernel)

/-- Row (2,11), `t = 31162 + 59049z`: buyer `36760284946 + 69657034752z`. -/
def route11r31162 : Chain :=
  ⟨⟨36760284946, 69657034752⟩, 17,
    [⟨⟨9681721138, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨10199673307, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30599019892, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r31162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36760284946 69657034752 :=
  path (face J) hinv route11r31162 (by decide +kernel)

/-- Row (2,11), `t = 31227 + 59049z`: buyer `36836962066 + 69657034752z`. -/
def route11r31227 : Chain :=
  ⟨⟨36836962066, 69657034752⟩, 17,
    [⟨⟨25871775787, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨682165963, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨20441896948, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r31227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36836962066 69657034752 :=
  path (face J) hinv route11r31227 (by decide +kernel)

/-- Row (2,11), `t = 31366 + 59049z`: buyer `37000933138 + 69657034752z`. -/
def route11r31366 : Chain :=
  ⟨⟨37000933138, 69657034752⟩, 17,
    [⟨⟨21926478898, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7699833163, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1827206578, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨20532889243, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r31366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37000933138 69657034752 :=
  path (face J) hinv route11r31366 (by decide +kernel)

/-- Row (2,11), `t = 31591 + 59049z`: buyer `37266353938 + 69657034752z`. -/
def route11r31591 : Chain :=
  ⟨⟨37266353938, 69657034752⟩, 17,
    [⟨⟨31443486130, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨8724450484, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨20680178932, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r31591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37266353938 69657034752 :=
  path (face J) hinv route11r31591 (by decide +kernel)

/-- Row (2,11), `t = 31597 + 59049z`: buyer `37273431826 + 69657034752z`. -/
def route11r31597 : Chain :=
  ⟨⟨37273431826, 69657034752⟩, 17,
    [⟨⟨19633741867, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨161594578, 301989888⟩, false, 25, 25⟩,
     ⟨⟨5171026834, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1227108907, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2585513332, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r31597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37273431826 69657034752 :=
  path (face J) hinv route11r31597 (by decide +kernel)

/-- Row (2,11), `t = 31634 + 59049z`: buyer `37317078802 + 69657034752z`. -/
def route11r31634 : Chain :=
  ⟨⟨37317078802, 69657034752⟩, 17,
    [⟨⟨3109756564, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6219513163, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨10354163860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11648434420, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨8292684178, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r31634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37317078802 69657034752 :=
  path (face J) hinv route11r31634 (by decide +kernel)

/-- Row (2,11), `t = 31639 + 59049z`: buyer `37322977042 + 69657034752z`. -/
def route11r31639 : Chain :=
  ⟨⟨37322977042, 69657034752⟩, 17,
    [⟨⟨2912568850, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨153592498, 286654464⟩, true, 17, 17⟩,
     ⟨⟨23300550676, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20711600731, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r31639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37322977042 69657034752 :=
  path (face J) hinv route11r31639 (by decide +kernel)

/-- Row (2,11), `t = 31875 + 59049z`: buyer `37601373970 + 69657034752z`. -/
def route11r31875 : Chain :=
  ⟨⟨37601373970, 69657034752⟩, 17,
    [⟨⟨8802882235, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨10433045620, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15649568434, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨29709727579, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r31875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37601373970 69657034752 :=
  path (face J) hinv route11r31875 (by decide +kernel)

/-- Row (2,11), `t = 31915 + 59049z`: buyer `37648559890 + 69657034752z`. -/
def route11r31915 : Chain :=
  ⟨⟨37648559890, 69657034752⟩, 17,
    [⟨⟨31338414091, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3917301778, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3917301787, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨15669207154, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨20892276082, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r31915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37648559890 69657034752 :=
  path (face J) hinv route11r31915 (by decide +kernel)

/-- Row (2,11), `t = 31971 + 59049z`: buyer `37714620178 + 69657034752z`. -/
def route11r31971 : Chain :=
  ⟨⟨37714620178, 69657034752⟩, 17,
    [⟨⟨10464467410, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11772525844, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5232233611, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17658788779, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r31971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37714620178 69657034752 :=
  path (face J) hinv route11r31971 (by decide +kernel)

/-- Row (2,11), `t = 32046 + 59049z`: buyer `37803093778 + 69657034752z`. -/
def route11r32046 : Chain :=
  ⟨⟨37803093778, 69657034752⟩, 17,
    [⟨⟨737508916, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨20978031412, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r32046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37803093778 69657034752 :=
  path (face J) hinv route11r32046 (by decide +kernel)

/-- Row (2,11), `t = 32065 + 59049z`: buyer `37825507090 + 69657034752z`. -/
def route11r32065 : Chain :=
  ⟨⟨37825507090, 69657034752⟩, 17,
    [⟨⟨9962273458, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨103773682, 191102976⟩, true, 18, 18⟩,
     ⟨⟨10495234603, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r32065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37825507090 69657034752 :=
  path (face J) hinv route11r32065 (by decide +kernel)

/-- Row (2,11), `t = 32276 + 59049z`: buyer `38074412818 + 69657034752z`. -/
def route11r32276 : Chain :=
  ⟨⟨38074412818, 69657034752⟩, 17,
    [⟨⟨33843922507, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨21128594203, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r32276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38074412818 69657034752 :=
  path (face J) hinv route11r32276 (by decide +kernel)

/-- Row (2,11), `t = 32410 + 59049z`: buyer `38232485650 + 69657034752z`. -/
def route11r32410 : Chain :=
  ⟨⟨38232485650, 69657034752⟩, 17,
    [⟨⟨7552095922, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨354004498, 644972544⟩, true, 15, 15⟩,
     ⟨⟨21216313396, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r32410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38232485650 69657034752 :=
  path (face J) hinv route11r32410 (by decide +kernel)

/-- Row (2,11), `t = 32428 + 59049z`: buyer `38253719314 + 69657034752z`. -/
def route11r32428 : Chain :=
  ⟨⟨38253719314, 69657034752⟩, 17,
    [⟨⟨13433404843, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10614048274, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2518763410, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨11334435346, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨20150107291, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r32428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38253719314 69657034752 :=
  path (face J) hinv route11r32428 (by decide +kernel)

/-- Row (2,11), `t = 32501 + 59049z`: buyer `38339833618 + 69657034752z`. -/
def route11r32501 : Chain :=
  ⟨⟨38339833618, 69657034752⟩, 17,
    [⟨⟨17039926036, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨118332820, 214990848⟩, true, 15, 15⟩,
     ⟨⟨21275883892, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r32501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38339833618 69657034752 :=
  path (face J) hinv route11r32501 (by decide +kernel)

/-- Row (2,11), `t = 32731 + 59049z`: buyer `38611152658 + 69657034752z`. -/
def route11r32731 : Chain :=
  ⟨⟨38611152658, 69657034752⟩, 17,
    [⟨⟨32139669979, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨32139670132, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10713223387, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2008729387, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨21426446683, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r32731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38611152658 69657034752 :=
  path (face J) hinv route11r32731 (by decide +kernel)

/-- Row (2,11), `t = 32903 + 59049z`: buyer `38814052114 + 69657034752z`. -/
def route11r32903 : Chain :=
  ⟨⟨38814052114, 69657034752⟩, 17,
    [⟨⟨21539041435, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1819408690, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨13630174642, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨239592907, 429981696⟩, true, 16, 16⟩,
     ⟨⟨8625344914, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r32903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38814052114 69657034752 :=
  path (face J) hinv route11r32903 (by decide +kernel)

/-- Row (2,11), `t = 33004 + 59049z`: buyer `38933196562 + 69657034752z`. -/
def route11r33004 : Chain :=
  ⟨⟨38933196562, 69657034752⟩, 17,
    [⟨⟨32849884594, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨21605158162, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21605158171, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38933196562 69657034752 :=
  path (face J) hinv route11r33004 (by decide +kernel)

/-- Row (2,11), `t = 33046 + 59049z`: buyer `38982741778 + 69657034752z`. -/
def route11r33046 : Chain :=
  ⟨⟨38982741778, 69657034752⟩, 17,
    [⟨⟨32891688370, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨24336733771, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨80211403, 143327232⟩, true, 16, 16⟩,
     ⟨⟨21632652244, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27378825499, 48922361856⟩, true, 26, 26⟩], 17⟩

theorem row11r33046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38982741778 69657034752 :=
  path (face J) hinv route11r33046 (by decide +kernel)

/-- Row (2,11), `t = 33157 + 59049z`: buyer `39113682706 + 69657034752z`. -/
def route11r33157 : Chain :=
  ⟨⟨39113682706, 69657034752⟩, 17,
    [⟨⟨13735394731, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10852657588, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5426328619, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10852657579, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r33157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39113682706 69657034752 :=
  path (face J) hinv route11r33157 (by decide +kernel)

/-- Row (2,11), `t = 33361 + 59049z`: buyer `39354330898 + 69657034752z`. -/
def route11r33361 : Chain :=
  ⟨⟨39354330898, 69657034752⟩, 17,
    [⟨⟨21838857778, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12284357554, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨40487995, 71663616⟩, true, 15, 15⟩,
     ⟨⟨5459714452, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r33361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39354330898 69657034752 :=
  path (face J) hinv route11r33361 (by decide +kernel)

/-- Row (2,11), `t = 33406 + 59049z`: buyer `39407415058 + 69657034752z`. -/
def route11r33406 : Chain :=
  ⟨⟨39407415058, 69657034752⟩, 17,
    [⟨⟨21868315723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12300927787, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨32802473620, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r33406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39407415058 69657034752 :=
  path (face J) hinv route11r33406 (by decide +kernel)

/-- Row (2,11), `t = 33459 + 59049z`: buyer `39469936402 + 69657034752z`. -/
def route11r33459 : Chain :=
  ⟨⟨39469936402, 69657034752⟩, 17,
    [⟨⟨6160221739, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5475752596, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨21903010651, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39469936402 69657034752 :=
  path (face J) hinv route11r33459 (by decide +kernel)

/-- Row (2,11), `t = 33550 + 59049z`: buyer `39577284370 + 69657034752z`. -/
def route11r33550 : Chain :=
  ⟨⟨39577284370, 69657034752⟩, 17,
    [⟨⟨21962581147, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39577284370 69657034752 :=
  path (face J) hinv route11r33550 (by decide +kernel)

/-- Row (2,11), `t = 33551 + 59049z`: buyer `39578464018 + 69657034752z`. -/
def route11r33551 : Chain :=
  ⟨⟨39578464018, 69657034752⟩, 17,
    [⟨⟨12354320107, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨10981617931, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨521786395, 918330048⟩, false, 6, 6⟩,
     ⟨⟨13898610235, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨8795214226, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r33551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39578464018 69657034752 :=
  path (face J) hinv route11r33551 (by decide +kernel)

/-- Row (2,11), `t = 33553 + 59049z`: buyer `39580823314 + 69657034752z`. -/
def route11r33553 : Chain :=
  ⟨⟨39580823314, 69657034752⟩, 17,
    [⟨⟨23455302706, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨38653147, 68024448⟩, false, 7, 7⟩,
     ⟨⟨9266292244, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5863825684, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨21964545010, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39580823314 69657034752 :=
  path (face J) hinv route11r33553 (by decide +kernel)

/-- Row (2,11), `t = 33685 + 59049z`: buyer `39736536850 + 69657034752z`. -/
def route11r33685 : Chain :=
  ⟨⟨39736536850, 69657034752⟩, 17,
    [⟨⟨3488529979, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨16538216212, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3100915540, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨22050954955, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r33685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39736536850 69657034752 :=
  path (face J) hinv route11r33685 (by decide +kernel)

/-- Row (2,11), `t = 33703 + 59049z`: buyer `39757770514 + 69657034752z`. -/
def route11r33703 : Chain :=
  ⟨⟨39757770514, 69657034752⟩, 17,
    [⟨⟨33545618866, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨24820580395, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8273526859, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨33094107316, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨11031369067, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r33703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39757770514 69657034752 :=
  path (face J) hinv route11r33703 (by decide +kernel)

/-- Row (2,11), `t = 33747 + 59049z`: buyer `39809675026 + 69657034752z`. -/
def route11r33747 : Chain :=
  ⟨⟨39809675026, 69657034752⟩, 17,
    [⟨⟨1380721339, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨18639738100, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r33747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39809675026 69657034752 :=
  path (face J) hinv route11r33747 (by decide +kernel)

/-- Row (2,11), `t = 33749 + 59049z`: buyer `39812034322 + 69657034752z`. -/
def route11r33749 : Chain :=
  ⟨⟨39812034322, 69657034752⟩, 17,
    [⟨⟨16569638002, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5523212692, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨517801195, 905969664⟩, false, 25, 25⟩,
     ⟨⟨218447371, 382205952⟩, false, 19, 19⟩,
     ⟨⟨8847118738, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r33749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39812034322 69657034752 :=
  path (face J) hinv route11r33749 (by decide +kernel)

/-- Row (2,11), `t = 33826 + 59049z`: buyer `39902867218 + 69657034752z`. -/
def route11r33826 : Chain :=
  ⟨⟨39902867218, 69657034752⟩, 17,
    [⟨⟨33668044210, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨14012529499, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5535814123, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22143256498, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12455581780, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r33826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39902867218 69657034752 :=
  path (face J) hinv route11r33826 (by decide +kernel)

/-- Row (2,11), `t = 33895 + 59049z`: buyer `39984262930 + 69657034752z`. -/
def route11r33895 : Chain :=
  ⟨⟨39984262930, 69657034752⟩, 17,
    [⟨⟨21061669339, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5547106324, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8320659508, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨33282638002, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r33895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39984262930 69657034752 :=
  path (face J) hinv route11r33895 (by decide +kernel)

/-- Row (2,11), `t = 33914 + 59049z`: buyer `40006676242 + 69657034752z`. -/
def route11r33914 : Chain :=
  ⟨⟨40006676242, 69657034752⟩, 17,
    [⟨⟨22200863131, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40006676242 69657034752 :=
  path (face J) hinv route11r33914 (by decide +kernel)

/-- Row (2,11), `t = 33942 + 59049z`: buyer `40039706386 + 69657034752z`. -/
def route11r33942 : Chain :=
  ⟨⟨40039706386, 69657034752⟩, 17,
    [⟨⟨21090874123, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨12498295762, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨22219192468, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9373721842, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r33942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40039706386 69657034752 :=
  path (face J) hinv route11r33942 (by decide +kernel)

/-- Row (2,11), `t = 34048 + 59049z`: buyer `40164749074 + 69657034752z`. -/
def route11r34048 : Chain :=
  ⟨⟨40164749074, 69657034752⟩, 17,
    [⟨⟨33889007026, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨22288582315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3134331892, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4179109195, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨22288582324, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r34048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40164749074 69657034752 :=
  path (face J) hinv route11r34048 (by decide +kernel)

/-- Row (2,11), `t = 34096 + 59049z`: buyer `40221372178 + 69657034752z`. -/
def route11r34096 : Chain :=
  ⟨⟨40221372178, 69657034752⟩, 17,
    [⟨⟨22320004123, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r34096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40221372178 69657034752 :=
  path (face J) hinv route11r34096 (by decide +kernel)

/-- Row (2,11), `t = 34134 + 59049z`: buyer `40266198802 + 69657034752z`. -/
def route11r34134 : Chain :=
  ⟨⟨40266198802, 69657034752⟩, 17,
    [⟨⟨22344879691, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨331409044, 573308928⟩, true, 18, 18⟩,
     ⟨⟨33517319572, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r34134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40266198802 69657034752 :=
  path (face J) hinv route11r34134 (by decide +kernel)

/-- Row (2,11), `t = 34224 + 59049z`: buyer `40372367122 + 69657034752z`. -/
def route11r34224 : Chain :=
  ⟨⟨40372367122, 69657034752⟩, 17,
    [⟨⟨21266102827, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨664565716, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1400237227, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨28354803796, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨31899154267, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r34224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40372367122 69657034752 :=
  path (face J) hinv route11r34224 (by decide +kernel)

/-- Row (2,11), `t = 34235 + 59049z`: buyer `40385343250 + 69657034752z`. -/
def route11r34235 : Chain :=
  ⟨⟨40385343250, 69657034752⟩, 17,
    [⟨⟨3365445268, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨22410996427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5602749076, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨196971643, 339738624⟩, false, 22, 22⟩,
     ⟨⟨39438811, 68024448⟩, true, 7, 7⟩,
     ⟨⟨8974520722, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r34235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40385343250 69657034752 :=
  path (face J) hinv route11r34235 (by decide +kernel)

/-- Row (2,11), `t = 34372 + 59049z`: buyer `40546955026 + 69657034752z`. -/
def route11r34372 : Chain :=
  ⟨⟨40546955026, 69657034752⟩, 17,
    [⟨⟨22500679474, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5625169867, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2669758354, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨12013912594, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨21358066843, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r34372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40546955026 69657034752 :=
  path (face J) hinv route11r34372 (by decide +kernel)

/-- Row (2,11), `t = 34431 + 59049z`: buyer `40616554258 + 69657034752z`. -/
def route11r34431 : Chain :=
  ⟨⟨40616554258, 69657034752⟩, 17,
    [⟨⟨19276997428, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨10697364082, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9508768075, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11269651051, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r34431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40616554258 69657034752 :=
  path (face J) hinv route11r34431 (by decide +kernel)

/-- Row (2,11), `t = 34453 + 59049z`: buyer `40642506514 + 69657034752z`. -/
def route11r34453 : Chain :=
  ⟨⟨40642506514, 69657034752⟩, 17,
    [⟨⟨22553703730, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1338024907, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨11276849620, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1409604724, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨33037588, 56623104⟩, true, 21, 21⟩,
     ⟨⟨2064907, 3538944⟩, true, 17, 17⟩,
     ⟨⟨1057239892, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5638425940, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r34453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40642506514 69657034752 :=
  path (face J) hinv route11r34453 (by decide +kernel)

/-- Row (2,11), `t = 34791 + 59049z`: buyer `41041227538 + 69657034752z`. -/
def route11r34791 : Chain :=
  ⟨⟨41041227538, 69657034752⟩, 17,
    [⟨⟨25621836274, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1423435348, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2846870740, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11387482795, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨32427636571, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r34791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41041227538 69657034752 :=
  path (face J) hinv route11r34791 (by decide +kernel)

/-- Row (2,11), `t = 34804 + 59049z`: buyer `41056562962 + 69657034752z`. -/
def route11r34804 : Chain :=
  ⟨⟨41056562962, 69657034752⟩, 17,
    [⟨⟨17087606731, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨126717787, 214990848⟩, false, 15, 15⟩,
     ⟨⟨11391737842, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2847934459, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r34804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41056562962 69657034752 :=
  path (face J) hinv route11r34804 (by decide +kernel)

/-- Row (2,11), `t = 34847 + 59049z`: buyer `41107287826 + 69657034752z`. -/
def route11r34847 : Chain :=
  ⟨⟨41107287826, 69657034752⟩, 17,
    [⟨⟨3425607316, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨22811624434, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5413305403, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨11561424724, 19591041024⟩, true, 12, 12⟩,
     ⟨⟨9134952850, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r34847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41107287826 69657034752 :=
  path (face J) hinv route11r34847 (by decide +kernel)

/-- Row (2,11), `t = 34885 + 59049z`: buyer `41152114450 + 69657034752z`. -/
def route11r34885 : Chain :=
  ⟨⟨41152114450, 69657034752⟩, 17,
    [⟨⟨2854562491, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨127012699, 214990848⟩, true, 15, 15⟩,
     ⟨⟨2854562482, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨11418249979, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r34885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41152114450 69657034752 :=
  path (face J) hinv route11r34885 (by decide +kernel)

/-- Row (2,11), `t = 34999 + 59049z`: buyer `41286594322 + 69657034752z`. -/
def route11r34999 : Chain :=
  ⟨⟨41286594322, 69657034752⟩, 17,
    [⟨⟨22911126715, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11455563412, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5727781684, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r34999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41286594322 69657034752 :=
  path (face J) hinv route11r34999 (by decide +kernel)

/-- Row (2,11), `t = 35090 + 59049z`: buyer `41393942290 + 69657034752z`. -/
def route11r35090 : Chain :=
  ⟨⟨41393942290, 69657034752⟩, 17,
    [⟨⟨22970697202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8614011412, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9198653842, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r35090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41393942290 69657034752 :=
  path (face J) hinv route11r35090 (by decide +kernel)

/-- Row (2,11), `t = 35315 + 59049z`: buyer `41659363090 + 69657034752z`. -/
def route11r35315 : Chain :=
  ⟨⟨41659363090, 69657034752⟩, 17,
    [⟨⟨23117986900, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1625483476, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2167311259, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨9257636242, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r35315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41659363090 69657034752 :=
  path (face J) hinv route11r35315 (by decide +kernel)

/-- Row (2,11), `t = 35450 + 59049z`: buyer `41818615570 + 69657034752z`. -/
def route11r35450 : Chain :=
  ⟨⟨41818615570, 69657034752⟩, 17,
    [⟨⟨3484884628, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨39160733707, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨5801590162, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4351192498, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9293025682, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r35450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41818615570 69657034752 :=
  path (face J) hinv route11r35450 (by decide +kernel)

/-- Row (2,11), `t = 35506 + 59049z`: buyer `41884675858 + 69657034752z`. -/
def route11r35506 : Chain :=
  ⟨⟨41884675858, 69657034752⟩, 17,
    [⟨⟨23243019499, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r35506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41884675858 69657034752 :=
  path (face J) hinv route11r35506 (by decide +kernel)

/-- Row (2,11), `t = 35704 + 59049z`: buyer `42118246162 + 69657034752z`. -/
def route11r35704 : Chain :=
  ⟨⟨42118246162, 69657034752⟩, 17,
    [⟨⟨35537270194, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨5546435707, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨11686317211, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r35704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42118246162 69657034752 :=
  path (face J) hinv route11r35704 (by decide +kernel)

/-- Row (2,11), `t = 35727 + 59049z`: buyer `42145378066 + 69657034752z`. -/
def route11r35727 : Chain :=
  ⟨⟨42145378066, 69657034752⟩, 17,
    [⟨⟨26311152043, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8770383892, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11693845396, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5846922676, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r35727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42145378066 69657034752 :=
  path (face J) hinv route11r35727 (by decide +kernel)

/-- Row (2,11), `t = 36087 + 59049z`: buyer `42570051346 + 69657034752z`. -/
def route11r36087 : Chain :=
  ⟨⟨42570051346, 69657034752⟩, 17,
    [⟨⟨26576273458, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11811677140, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5905838548, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨33635596123, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r36087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42570051346 69657034752 :=
  path (face J) hinv route11r36087 (by decide +kernel)

/-- Row (2,11), `t = 36129 + 59049z`: buyer `42619596562 + 69657034752z`. -/
def route11r36129 : Chain :=
  ⟨⟨42619596562, 69657034752⟩, 17,
    [⟨⟨22449828619, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨8869068082, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨23650848244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9977701618, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r36129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42619596562 69657034752 :=
  path (face J) hinv route11r36129 (by decide +kernel)

/-- Row (2,11), `t = 36142 + 59049z`: buyer `42634931986 + 69657034752z`. -/
def route11r36142 : Chain :=
  ⟨⟨42634931986, 69657034752⟩, 17,
    [⟨⟨17744518747, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨207943579, 339738624⟩, true, 22, 22⟩,
     ⟨⟨23659358347, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r36142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42634931986 69657034752 :=
  path (face J) hinv route11r36142 (by decide +kernel)

/-- Row (2,11), `t = 36250 + 59049z`: buyer `42762333970 + 69657034752z`. -/
def route11r36250 : Chain :=
  ⟨⟨42762333970, 69657034752⟩, 17,
    [⟨⟨30033353899, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11865028699, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r36250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42762333970 69657034752 :=
  path (face J) hinv route11r36250 (by decide +kernel)

/-- Row (2,11), `t = 36322 + 59049z`: buyer `42847268626 + 69657034752z`. -/
def route11r36322 : Chain :=
  ⟨⟨42847268626, 69657034752⟩, 17,
    [⟨⟨11284877323, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨23777190235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14693851, 23887872⟩, true, 15, 15⟩,
     ⟨⟨23777190100, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r36322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42847268626 69657034752 :=
  path (face J) hinv route11r36322 (by decide +kernel)

/-- Row (2,11), `t = 36330 + 59049z`: buyer `42856705810 + 69657034752z`. -/
def route11r36330 : Chain :=
  ⟨⟨42856705810, 69657034752⟩, 17,
    [⟨⟨13377615211, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨793642699, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨11891213515, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5016605707, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨33862088539, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r36330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42856705810 69657034752 :=
  path (face J) hinv route11r36330 (by decide +kernel)

/-- Row (2,11), `t = 36422 + 59049z`: buyer `42965233426 + 69657034752z`. -/
def route11r36422 : Chain :=
  ⟨⟨42965233426, 69657034752⟩, 17,
    [⟨⟨11921326075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11921326066, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8940994516, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10058618827, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9547829650, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r36422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42965233426 69657034752 :=
  path (face J) hinv route11r36422 (by decide +kernel)

/-- Row (2,11), `t = 36598 + 59049z`: buyer `43172851474 + 69657034752z`. -/
def route11r36598 : Chain :=
  ⟨⟨43172851474, 69657034752⟩, 17,
    [⟨⟨12791955979, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2023727410, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨13476299275, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨23957865451, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r36598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43172851474 69657034752 :=
  path (face J) hinv route11r36598 (by decide +kernel)

/-- Row (2,11), `t = 36796 + 59049z`: buyer `43406421778 + 69657034752z`. -/
def route11r36796 : Chain :=
  ⟨⟨43406421778, 69657034752⟩, 17,
    [⟨⟨8574107995, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2034676018, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨4516402555, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨40647622987, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨12043740187, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r36796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43406421778 69657034752 :=
  path (face J) hinv route11r36796 (by decide +kernel)

/-- Row (2,11), `t = 37246 + 59049z`: buyer `43937263378 + 69657034752z`. -/
def route11r37246 : Chain :=
  ⟨⟨43937263378, 69657034752⟩, 17,
    [⟨⟨7714636084, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨12191029876, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r37246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43937263378 69657034752 :=
  path (face J) hinv route11r37246 (by decide +kernel)

/-- Row (2,11), `t = 37414 + 59049z`: buyer `44135444242 + 69657034752z`. -/
def route11r37414 : Chain :=
  ⟨⟨44135444242, 69657034752⟩, 17,
    [⟨⟨26154337330, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18369026443, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨24492036052, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r37414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44135444242 69657034752 :=
  path (face J) hinv route11r37414 (by decide +kernel)

/-- Row (2,11), `t = 37428 + 59049z`: buyer `44151959314 + 69657034752z`. -/
def route11r37428 : Chain :=
  ⟨⟨44151959314, 69657034752⟩, 17,
    [⟨⟨27563850802, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2296987570, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨12250600372, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r37428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44151959314 69657034752 :=
  path (face J) hinv route11r37428 (by decide +kernel)

/-- Row (2,11), `t = 37465 + 59049z`: buyer `44195606290 + 69657034752z`. -/
def route11r37465 : Chain :=
  ⟨⟨44195606290, 69657034752⟩, 17,
    [⟨⟨9197033131, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨24525421714, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r37465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44195606290 69657034752 :=
  path (face J) hinv route11r37465 (by decide +kernel)

/-- Row (2,11), `t = 37519 + 59049z`: buyer `44259307282 + 69657034752z`. -/
def route11r37519 : Chain :=
  ⟨⟨44259307282, 69657034752⟩, 17,
    [⟨⟨9210289204, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6140192788, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6907716820, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11992564, 18874368⟩, true, 21, 21⟩,
     ⟨⟨12280385620, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r37519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44259307282 69657034752 :=
  path (face J) hinv route11r37519 (by decide +kernel)

/-- Row (2,11), `t = 37687 + 59049z`: buyer `44457488146 + 69657034752z`. -/
def route11r37687 : Chain :=
  ⟨⟨44457488146, 69657034752⟩, 17,
    [⟨⟨8781726043, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2312882578, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨24670747540, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r37687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44457488146 69657034752 :=
  path (face J) hinv route11r37687 (by decide +kernel)

/-- Row (2,11), `t = 37763 + 59049z`: buyer `44547141394 + 69657034752z`. -/
def route11r37763 : Chain :=
  ⟨⟨44547141394, 69657034752⟩, 17,
    [⟨⟨3712261780, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6180124690, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨37080747892, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9899364754, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r37763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44547141394 69657034752 :=
  path (face J) hinv route11r37763 (by decide +kernel)

/-- Row (2,11), `t = 37774 + 59049z`: buyer `44560117522 + 69657034752z`. -/
def route11r37774 : Chain :=
  ⟨⟨44560117522, 69657034752⟩, 17,
    [⟨⟨24727699531, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24727699675, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24727699540, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13202997778, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨23471996059, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r37774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44560117522 69657034752 :=
  path (face J) hinv route11r37774 (by decide +kernel)

/-- Row (2,11), `t = 37792 + 59049z`: buyer `44581351186 + 69657034752z`. -/
def route11r37792 : Chain :=
  ⟨⟨44581351186, 69657034752⟩, 17,
    [⟨⟨26418578482, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨17199595, 26873856⟩, true, 12, 12⟩,
     ⟨⟨12369741364, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r37792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44581351186 69657034752 :=
  path (face J) hinv route11r37792 (by decide +kernel)

/-- Row (2,11), `t = 37960 + 59049z`: buyer `44779532050 + 69657034752z`. -/
def route11r37960 : Chain :=
  ⟨⟨44779532050, 69657034752⟩, 17,
    [⟨⟨17690679307, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12424729492, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1553091220, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨24849459028, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r37960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44779532050 69657034752 :=
  path (face J) hinv route11r37960 (by decide +kernel)

/-- Row (2,11), `t = 38076 + 59049z`: buyer `44916371218 + 69657034752z`. -/
def route11r38076 : Chain :=
  ⟨⟨44916371218, 69657034752⟩, 17,
    [⟨⟨37898188210, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨2628850258, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨12462697522, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r38076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44916371218 69657034752 :=
  path (face J) hinv route11r38076 (by decide +kernel)

/-- Row (2,11), `t = 38323 + 59049z`: buyer `45207744274 + 69657034752z`. -/
def route11r38323 : Chain :=
  ⟨⟨45207744274, 69657034752⟩, 17,
    [⟨⟨8929924786, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨587978587, 905969664⟩, true, 25, 25⟩,
     ⟨⟨25087086388, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨42334458283, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r38323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45207744274 69657034752 :=
  path (face J) hinv route11r38323 (by decide +kernel)

/-- Row (2,11), `t = 38324 + 59049z`: buyer `45208923922 + 69657034752z`. -/
def route11r38324 : Chain :=
  ⟨⟨45208923922, 69657034752⟩, 17,
    [⟨⟨18815805739, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14111854354, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨7937918164, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨25087741012, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r38324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45208923922 69657034752 :=
  path (face J) hinv route11r38324 (by decide +kernel)

/-- Row (2,11), `t = 38427 + 59049z`: buyer `45330427666 + 69657034752z`. -/
def route11r38427 : Chain :=
  ⟨⟨45330427666, 69657034752⟩, 17,
    [⟨⟨12577583467, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5969439028, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨28299562795, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨18866375218, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r38427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45330427666 69657034752 :=
  path (face J) hinv route11r38427 (by decide +kernel)

/-- Row (2,11), `t = 38517 + 59049z`: buyer `45436595986 + 69657034752z`. -/
def route11r38517 : Chain :=
  ⟨⟨45436595986, 69657034752⟩, 17,
    [⟨⟨31911573547, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨12607041394, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5318595595, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨35900520283, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r38517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45436595986 69657034752 :=
  path (face J) hinv route11r38517 (by decide +kernel)

/-- Row (2,11), `t = 38557 + 59049z`: buyer `45483781906 + 69657034752z`. -/
def route11r38557 : Chain :=
  ⟨⟨45483781906, 69657034752⟩, 17,
    [⟨⟨9465100363, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8984450836, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨25240267666, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r38557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45483781906 69657034752 :=
  path (face J) hinv route11r38557 (by decide +kernel)

/-- Row (2,11), `t = 38739 + 59049z`: buyer `45698477842 + 69657034752z`. -/
def route11r38739 : Chain :=
  ⟨⟨45698477842, 69657034752⟩, 17,
    [⟨⟨16047750772, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10698500530, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6017906548, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨25359408658, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r38739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45698477842 69657034752 :=
  path (face J) hinv route11r38739 (by decide +kernel)

/-- Row (2,11), `t = 38895 + 59049z`: buyer `45882502930 + 69657034752z`. -/
def route11r38895 : Chain :=
  ⟨⟨45882502930, 69657034752⟩, 17,
    [⟨⟨24168561211, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨895131892, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨8056187092, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨12730764754, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r38895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45882502930 69657034752 :=
  path (face J) hinv route11r38895 (by decide +kernel)

/-- Row (2,11), `t = 38986 + 59049z`: buyer `45989850898 + 69657034752z`. -/
def route11r38986 : Chain :=
  ⟨⟨45989850898, 69657034752⟩, 17,
    [⟨⟨19140824980, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12760550011, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12760550002, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r38986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45989850898 69657034752 :=
  path (face J) hinv route11r38986 (by decide +kernel)

/-- Row (2,11), `t = 39103 + 59049z`: buyer `46127869714 + 69657034752z`. -/
def route11r39103 : Chain :=
  ⟨⟨46127869714, 69657034752⟩, 17,
    [⟨⟨38920390066, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨12148903954, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12798844948, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7199350516, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨25597690642, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r39103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46127869714 69657034752 :=
  path (face J) hinv route11r39103 (by decide +kernel)

/-- Row (2,11), `t = 39467 + 59049z`: buyer `46557261586 + 69657034752z`. -/
def route11r39467 : Chain :=
  ⟨⟨46557261586, 69657034752⟩, 17,
    [⟨⟨20692116244, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨25835972626, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r39467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46557261586 69657034752 :=
  path (face J) hinv route11r39467 (by decide +kernel)

/-- Row (2,11), `t = 39623 + 59049z`: buyer `46741286674 + 69657034752z`. -/
def route11r39623 : Chain :=
  ⟨⟨46741286674, 69657034752⟩, 17,
    [⟨⟨12310462324, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4616423371, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨4616423380, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨12969046738, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r39623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46741286674 69657034752 :=
  path (face J) hinv route11r39623 (by decide +kernel)

/-- Row (2,11), `t = 39649 + 59049z`: buyer `46771957522 + 69657034752z`. -/
def route11r39649 : Chain :=
  ⟨⟨46771957522, 69657034752⟩, 17,
    [⟨⟨39463839154, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13858357780, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨25955113618, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14599751410, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r39649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46771957522 69657034752 :=
  path (face J) hinv route11r39649 (by decide +kernel)

/-- Row (2,11), `t = 39780 + 59049z`: buyer `46926491410 + 69657034752z`. -/
def route11r39780 : Chain :=
  ⟨⟨46926491410, 69657034752⟩, 17,
    [⟨⟨39594227122, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨26040868939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26040868948, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r39780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46926491410 69657034752 :=
  path (face J) hinv route11r39780 (by decide +kernel)

/-- Row (2,11), `t = 39912 + 59049z`: buyer `47082204946 + 69657034752z`. -/
def route11r39912 : Chain :=
  ⟨⟨47082204946, 69657034752⟩, 17,
    [⟨⟨26127278866, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12400251508, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r39912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47082204946 69657034752 :=
  path (face J) hinv route11r39912 (by decide +kernel)

/-- Row (2,11), `t = 39961 + 59049z`: buyer `47140007698 + 69657034752z`. -/
def route11r39961 : Chain :=
  ⟨⟨47140007698, 69657034752⟩, 17,
    [⟨⟨3269919412, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6539838868, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4904879122, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r39961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47140007698 69657034752 :=
  path (face J) hinv route11r39961 (by decide +kernel)

/-- Row (2,11), `t = 40010 + 59049z`: buyer `47197810450 + 69657034752z`. -/
def route11r40010 : Chain :=
  ⟨⟨47197810450, 69657034752⟩, 17,
    [⟨⟨8287132699, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨26191431739, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r40010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47197810450 69657034752 :=
  path (face J) hinv route11r40010 (by decide +kernel)

/-- Row (2,11), `t = 40155 + 59049z`: buyer `47368859410 + 69657034752z`. -/
def route11r40155 : Chain :=
  ⟨⟨47368859410, 69657034752⟩, 17,
    [⟨⟨13143175867, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13143175858, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4158583003, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨12475748980, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r40155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47368859410 69657034752 :=
  path (face J) hinv route11r40155 (by decide +kernel)

/-- Row (2,11), `t = 40237 + 59049z`: buyer `47465590546 + 69657034752z`. -/
def route11r40237 : Chain :=
  ⟨⟨47465590546, 69657034752⟩, 17,
    [⟨⟨25002450964, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨26340030667, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r40237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47465590546 69657034752 :=
  path (face J) hinv route11r40237 (by decide +kernel)

/-- Row (2,11), `t = 40301 + 59049z`: buyer `47541088018 + 69657034752z`. -/
def route11r40301 : Chain :=
  ⟨⟨47541088018, 69657034752⟩, 17,
    [⟨⟨19786444786, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3297740788, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14839833547, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19786444363, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨10564686226, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r40301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47541088018 69657034752 :=
  path (face J) hinv route11r40301 (by decide +kernel)

/-- Row (2,11), `t = 40410 + 59049z`: buyer `47669669650 + 69657034752z`. -/
def route11r40410 : Chain :=
  ⟨⟨47669669650, 69657034752⟩, 17,
    [⟨⟨26453280052, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29759940082, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r40410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47669669650 69657034752 :=
  path (face J) hinv route11r40410 (by decide +kernel)

/-- Row (2,11), `t = 40651 + 59049z`: buyer `47953964818 + 69657034752z`. -/
def route11r40651 : Chain :=
  ⟨⟨47953964818, 69657034752⟩, 17,
    [⟨⟨37889552404, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6652760923, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r40651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47953964818 69657034752 :=
  path (face J) hinv route11r40651 (by decide +kernel)

/-- Row (2,11), `t = 40704 + 59049z`: buyer `48016486162 + 69657034752z`. -/
def route11r40704 : Chain :=
  ⟨⟨48016486162, 69657034752⟩, 17,
    [⟨⟨33723512875, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨889194187, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨11241171028, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨13322869300, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨37938952027, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r40704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48016486162 69657034752 :=
  path (face J) hinv route11r40704 (by decide +kernel)

/-- Row (2,11), `t = 40785 + 59049z`: buyer `48112037650 + 69657034752z`. -/
def route11r40785 : Chain :=
  ⟨⟨48112037650, 69657034752⟩, 17,
    [⟨⟨25342966315, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨890963659, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨13349381428, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33790621780, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨38014449499, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r40785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48112037650 69657034752 :=
  path (face J) hinv route11r40785 (by decide +kernel)

/-- Row (2,11), `t = 40884 + 59049z`: buyer `48228822802 + 69657034752z`. -/
def route11r40884 : Chain :=
  ⟨⟨48228822802, 69657034752⟩, 17,
    [⟨⟨13381785163, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30109015828, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨19053362098, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12702241396, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r40884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48228822802 69657034752 :=
  path (face J) hinv route11r40884 (by decide +kernel)

/-- Row (2,11), `t = 40923 + 59049z`: buyer `48274829074 + 69657034752z`. -/
def route11r40923 : Chain :=
  ⟨⟨48274829074, 69657034752⟩, 17,
    [⟨⟨10045912699, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨26789100562, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r40923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48274829074 69657034752 :=
  path (face J) hinv route11r40923 (by decide +kernel)

/-- Row (2,11), `t = 40965 + 59049z`: buyer `48324374290 + 69657034752z`. -/
def route11r40965 : Chain :=
  ⟨⟨48324374290, 69657034752⟩, 17,
    [⟨⟨40773690802, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨20112445972, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨353539090, 509607936⟩, false, 21, 21⟩,
     ⟨⟨12727407250, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨26816594635, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r40965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48324374290 69657034752 :=
  path (face J) hinv route11r40965 (by decide +kernel)

/-- Row (2,11), `t = 40982 + 59049z`: buyer `48344428306 + 69657034752z`. -/
def route11r40982 : Chain :=
  ⟨⟨48344428306, 69657034752⟩, 17,
    [⟨⟨15090594283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨30181188619, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13413861595, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22635891442, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r40982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48344428306 69657034752 :=
  path (face J) hinv route11r40982 (by decide +kernel)

/-- Row (2,11), `t = 41039 + 59049z`: buyer `48411668242 + 69657034752z`. -/
def route11r41039 : Chain :=
  ⟨⟨48411668242, 69657034752⟩, 17,
    [⟨⟨4034305684, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6716259163, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨26865036658, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22667374612, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨10758148498, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r41039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48411668242 69657034752 :=
  path (face J) hinv route11r41039 (by decide +kernel)

/-- Row (2,11), `t = 41056 + 59049z`: buyer `48431722258 + 69657034752z`. -/
def route11r41056 : Chain :=
  ⟨⟨48431722258, 69657034752⟩, 17,
    [⟨⟨38267039764, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨26876165140, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨531486667, 764411904⟩, true, 20, 20⟩,
     ⟨⟨26876165131, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r41056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48431722258 69657034752 :=
  path (face J) hinv route11r41056 (by decide +kernel)

/-- Row (2,11), `t = 41190 + 59049z`: buyer `48589795090 + 69657034752z`. -/
def route11r41190 : Chain :=
  ⟨⟨48589795090, 69657034752⟩, 17,
    [⟨⟨22750777396, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨13481942194, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7583592466, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r41190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48589795090 69657034752 :=
  path (face J) hinv route11r41190 (by decide +kernel)

/-- Row (2,11), `t = 41422 + 59049z`: buyer `48863473426 + 69657034752z`. -/
def route11r41422 : Chain :=
  ⟨⟨48863473426, 69657034752⟩, 17,
    [⟨⟨13557878164, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨134056171, 191102976⟩, true, 18, 18⟩,
     ⟨⟨847367371, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨804337012, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨20336817268, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r41422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48863473426 69657034752 :=
  path (face J) hinv route11r41422 (by decide +kernel)

/-- Row (2,11), `t = 41648 + 59049z`: buyer `49130073874 + 69657034752z`. -/
def route11r41648 : Chain :=
  ⟨⟨49130073874, 69657034752⟩, 17,
    [⟨⟨27263700667, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17252810578, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r41648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49130073874 69657034752 :=
  path (face J) hinv route11r41648 (by decide +kernel)

/-- Row (2,11), `t = 41875 + 59049z`: buyer `49397853970 + 69657034752z`. -/
def route11r41875 : Chain :=
  ⟨⟨49397853970, 69657034752⟩, 17,
    [⟨⟨41679439282, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨6505067188, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨27412299595, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r41875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49397853970 69657034752 :=
  path (face J) hinv route11r41875 (by decide +kernel)

/-- Row (2,11), `t = 42099 + 59049z`: buyer `49662095122 + 69657034752z`. -/
def route11r42099 : Chain :=
  ⟨⟨49662095122, 69657034752⟩, 17,
    [⟨⟨27558934642, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4904898283, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨19619593138, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13079728756, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r42099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49662095122 69657034752 :=
  path (face J) hinv route11r42099 (by decide +kernel)

/-- Row (2,11), `t = 42239 + 59049z`: buyer `49827245842 + 69657034752z`. -/
def route11r42239 : Chain :=
  ⟨⟨49827245842, 69657034752⟩, 17,
    [⟨⟨4152270484, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨1944181522, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨27650581579, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r42239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49827245842 69657034752 :=
  path (face J) hinv route11r42239 (by decide +kernel)

/-- Row (2,11), `t = 42289 + 59049z`: buyer `49886228242 + 69657034752z`. -/
def route11r42289 : Chain :=
  ⟨⟨49886228242, 69657034752⟩, 17,
    [⟨⟨26277519403, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10381242196, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4379586580, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6920828155, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r42289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49886228242 69657034752 :=
  path (face J) hinv route11r42289 (by decide +kernel)

/-- Row (2,11), `t = 42324 + 59049z`: buyer `49927515922 + 69657034752z`. -/
def route11r42324 : Chain :=
  ⟨⟨49927515922, 69657034752⟩, 17,
    [⟨⟨20779668244, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨27706224340, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨39448901467, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r42324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49927515922 69657034752 :=
  path (face J) hinv route11r42324 (by decide +kernel)

/-- Row (2,11), `t = 42488 + 59049z`: buyer `50120978194 + 69657034752z`. -/
def route11r42488 : Chain :=
  ⟨⟨50120978194, 69657034752⟩, 17,
    [⟨⟨4176748180, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨27813582235, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10430093332, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨108646804, 150994944⟩, false, 24, 24⟩,
     ⟨⟨5866927435, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨11137995154, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r42488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50120978194 69657034752 :=
  path (face J) hinv route11r42488 (by decide +kernel)

/-- Row (2,11), `t = 42648 + 59049z`: buyer `50309721874 + 69657034752z`. -/
def route11r42648 : Chain :=
  ⟨⟨50309721874, 69657034752⟩, 17,
    [⟨⟨31408111666, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7852027924, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3312574228, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨27918321499, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r42648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50309721874 69657034752 :=
  path (face J) hinv route11r42648 (by decide +kernel)

/-- Row (2,11), `t = 42739 + 59049z`: buyer `50417069842 + 69657034752z`. -/
def route11r42739 : Chain :=
  ⟨⟨50417069842, 69657034752⟩, 17,
    [⟨⟨19917854731, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨10491709483, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3497236507, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨20983418443, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨27977891995, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r42739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50417069842 69657034752 :=
  path (face J) hinv route11r42739 (by decide +kernel)

/-- Row (2,11), `t = 42784 + 59049z`: buyer `50470154002 + 69657034752z`. -/
def route11r42784 : Chain :=
  ⟨⟨50470154002, 69657034752⟩, 17,
    [⟨⟨39877652539, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨28007349931, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r42784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50470154002 69657034752 :=
  path (face J) hinv route11r42784 (by decide +kernel)

/-- Row (2,11), `t = 42835 + 59049z`: buyer `50530316050 + 69657034752z`. -/
def route11r42835 : Chain :=
  ⟨⟨50530316050, 69657034752⟩, 17,
    [⟨⟨42634954162, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨14971945492, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨7010183899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11829685330, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r42835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50530316050 69657034752 :=
  path (face J) hinv route11r42835 (by decide +kernel)

/-- Row (2,11), `t = 43012 + 59049z`: buyer `50739113746 + 69657034752z`. -/
def route11r43012 : Chain :=
  ⟨⟨50739113746, 69657034752⟩, 17,
    [⟨⟨35635701259, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨28156603483, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r43012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50739113746 69657034752 :=
  path (face J) hinv route11r43012 (by decide +kernel)

/-- Row (2,11), `t = 43017 + 59049z`: buyer `50745011986 + 69657034752z`. -/
def route11r43017 : Chain :=
  ⟨⟨50745011986, 69657034752⟩, 17,
    [⟨⟨31679861140, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7039969147, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r43017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50745011986 69657034752 :=
  path (face J) hinv route11r43017 (by decide +kernel)

/-- Row (2,11), `t = 43054 + 59049z`: buyer `50788658962 + 69657034752z`. -/
def route11r43054 : Chain :=
  ⟨⟨50788658962, 69657034752⟩, 17,
    [⟨⟨21138073147, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨28184097547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23780332315, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r43054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50788658962 69657034752 :=
  path (face J) hinv route11r43054 (by decide +kernel)

/-- Row (2,11), `t = 43081 + 59049z`: buyer `50820509458 + 69657034752z`. -/
def route11r43081 : Chain :=
  ⟨⟨50820509458, 69657034752⟩, 17,
    [⟨⟨6692412763, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1982937115, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨14100886036, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14100886324, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1762610770, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r43081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50820509458 69657034752 :=
  path (face J) hinv route11r43081 (by decide +kernel)

/-- Row (2,11), `t = 43217 + 59049z`: buyer `50980941586 + 69657034752z`. -/
def route11r43217 : Chain :=
  ⟨⟨50980941586, 69657034752⟩, 17,
    [⟨⟨4248411796, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨8496823627, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7072700212, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5967590932, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10609050034, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11329098130, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r43217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50980941586 69657034752 :=
  path (face J) hinv route11r43217 (by decide +kernel)

/-- Row (2,11), `t = 43437 + 59049z`: buyer `51240464146 + 69657034752z`. -/
def route11r43437 : Chain :=
  ⟨⟨51240464146, 69657034752⟩, 17,
    [⟨⟨7997292370, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14217408658, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10663056523, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨14217408820, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨47983754260, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r43437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51240464146 69657034752 :=
  path (face J) hinv route11r43437 (by decide +kernel)

/-- Row (2,11), `t = 43467 + 59049z`: buyer `51275853586 + 69657034752z`. -/
def route11r43467 : Chain :=
  ⟨⟨51275853586, 69657034752⟩, 17,
    [⟨⟨4001407867, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨28454455954, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7113613780, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨28454455963, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r43467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51275853586 69657034752 :=
  path (face J) hinv route11r43467 (by decide +kernel)

/-- Row (2,11), `t = 43510 + 59049z`: buyer `51326578450 + 69657034752z`. -/
def route11r43510 : Chain :=
  ⟨⟨51326578450, 69657034752⟩, 17,
    [⟨⟨43306800562, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨15207875092, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨10680976747, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨42723906004, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨28482604660, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r43510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51326578450 69657034752 :=
  path (face J) hinv route11r43510 (by decide +kernel)

/-- Row (2,11), `t = 43558 + 59049z`: buyer `51383201554 + 69657034752z`. -/
def route11r43558 : Chain :=
  ⟨⟨51383201554, 69657034752⟩, 17,
    [⟨⟨24386949172, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨32078279764, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16039140274, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨28514026459, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r43558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51383201554 69657034752 :=
  path (face J) hinv route11r43558 (by decide +kernel)

/-- Row (2,11), `t = 43561 + 59049z`: buyer `51386740498 + 69657034752z`. -/
def route11r43561 : Chain :=
  ⟨⟨51386740498, 69657034752⟩, 17,
    [⟨⟨43357562290, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨18045275122, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7128997579, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28515990322, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r43561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51386740498 69657034752 :=
  path (face J) hinv route11r43561 (by decide +kernel)

/-- Row (2,11), `t = 43965 + 59049z`: buyer `51863318290 + 69657034752z`. -/
def route11r43965 : Chain :=
  ⟨⟨51863318290, 69657034752⟩, 17,
    [⟨⟨43759674802, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13659474772, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2023625899, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨28780457140, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r43965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51863318290 69657034752 :=
  path (face J) hinv route11r43965 (by decide +kernel)

/-- Row (2,11), `t = 44016 + 59049z`: buyer `51923480338 + 69657034752z`. -/
def route11r44016 : Chain :=
  ⟨⟨51923480338, 69657034752⟩, 17,
    [⟨⟨43220764171, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6077919979, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨28813842802, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51923480338 69657034752 :=
  path (face J) hinv route11r44016 (by decide +kernel)

/-- Row (2,11), `t = 44082 + 59049z`: buyer `52001337106 + 69657034752z`. -/
def route11r44082 : Chain :=
  ⟨⟨52001337106, 69657034752⟩, 17,
    [⟨⟨43876128178, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨3607130971, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4565275147, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨240746932, 322486272⟩, true, 14, 14⟩,
     ⟨⟨43285571668, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r44082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52001337106 69657034752 :=
  path (face J) hinv route11r44082 (by decide +kernel)

/-- Row (2,11), `t = 44147 + 59049z`: buyer `52078014226 + 69657034752z`. -/
def route11r44147 : Chain :=
  ⟨⟨52078014226, 69657034752⟩, 17,
    [⟨⟨23145784084, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6096008980, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨28899598132, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52078014226 69657034752 :=
  path (face J) hinv route11r44147 (by decide +kernel)

/-- Row (2,11), `t = 44187 + 59049z`: buyer `52125200146 + 69657034752z`. -/
def route11r44187 : Chain :=
  ⟨⟨52125200146, 69657034752⟩, 17,
    [⟨⟨27456895531, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3615722866, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16270752916, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨41185343323, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r44187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52125200146 69657034752 :=
  path (face J) hinv route11r44187 (by decide +kernel)

/-- Row (2,11), `t = 44190 + 59049z`: buyer `52128739090 + 69657034752z`. -/
def route11r44190 : Chain :=
  ⟨⟨52128739090, 69657034752⟩, 17,
    [⟨⟨7231936699, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9152919883, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨24407786386, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r44190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52128739090 69657034752 :=
  path (face J) hinv route11r44190 (by decide +kernel)

/-- Row (2,11), `t = 44349 + 59049z`: buyer `52316303122 + 69657034752z`. -/
def route11r44349 : Chain :=
  ⟨⟨52316303122, 69657034752⟩, 17,
    [⟨⟨36743411755, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨968820427, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨14515915771, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨41336338267, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r44349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52316303122 69657034752 :=
  path (face J) hinv route11r44349 (by decide +kernel)

/-- Row (2,11), `t = 44380 + 59049z`: buyer `52352872210 + 69657034752z`. -/
def route11r44380 : Chain :=
  ⟨⟨52352872210, 69657034752⟩, 17,
    [⟨⟨31023924274, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3631515499, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7755981076, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨29052124786, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52352872210 69657034752 :=
  path (face J) hinv route11r44380 (by decide +kernel)

/-- Row (2,11), `t = 44539 + 59049z`: buyer `52540436242 + 69657034752z`. -/
def route11r44539 : Chain :=
  ⟨⟨52540436242, 69657034752⟩, 17,
    [⟨⟨6918905179, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨32800735666, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3075068971, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3644526187, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r44539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52540436242 69657034752 :=
  path (face J) hinv route11r44539 (by decide +kernel)

/-- Row (2,11), `t = 44564 + 59049z`: buyer `52569927442 + 69657034752z`. -/
def route11r44564 : Chain :=
  ⟨⟨52569927442, 69657034752⟩, 17,
    [⟨⟨4380827284, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨5192091595, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨5192091604, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8204786731, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨7293143755, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18460770130, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r44564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52569927442 69657034752 :=
  path (face J) hinv route11r44564 (by decide +kernel)

/-- Row (2,11), `t = 44592 + 59049z`: buyer `52602957586 + 69657034752z`. -/
def route11r44592 : Chain :=
  ⟨⟨52602957586, 69657034752⟩, 17,
    [⟨⟨32839767451, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨18472368916, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨29190904498, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4104970930, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨41562830683, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r44592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52602957586 69657034752 :=
  path (face J) hinv route11r44592 (by decide +kernel)

/-- Row (2,11), `t = 44602 + 59049z`: buyer `52614754066 + 69657034752z`. -/
def route11r44602 : Chain :=
  ⟨⟨52614754066, 69657034752⟩, 17,
    [⟨⟨9238255858, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10949043979, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨6158837170, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨16423565995, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨29197450612, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52614754066 69657034752 :=
  path (face J) hinv route11r44602 (by decide +kernel)

/-- Row (2,11), `t = 44734 + 59049z`: buyer `52770467602 + 69657034752z`. -/
def route11r44734 : Chain :=
  ⟨⟨52770467602, 69657034752⟩, 17,
    [⟨⟨10423796059, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7320965131, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14641930162, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9265596427, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨32944343131, 43486543872⟩, true, 29, 29⟩], 17⟩

theorem row11r44734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52770467602 69657034752 :=
  path (face J) hinv route11r44734 (by decide +kernel)

/-- Row (2,11), `t = 44832 + 59049z`: buyer `52886073106 + 69657034752z`. -/
def route11r44832 : Chain :=
  ⟨⟨52886073106, 69657034752⟩, 17,
    [⟨⟨8254128763, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨49524772843, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨2063532178, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨29348013403, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52886073106 69657034752 :=
  path (face J) hinv route11r44832 (by decide +kernel)

/-- Row (2,11), `t = 44926 + 59049z`: buyer `52996960018 + 69657034752z`. -/
def route11r44926 : Chain :=
  ⟨⟨52996960018, 69657034752⟩, 17,
    [⟨⟨20937070603, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7352386930, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3101788171, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3489511771, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨29409547762, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52996960018 69657034752 :=
  path (face J) hinv route11r44926 (by decide +kernel)

/-- Row (2,11), `t = 45105 + 59049z`: buyer `53208117010 + 69657034752z`. -/
def route11r45105 : Chain :=
  ⟨⟨53208117010, 69657034752⟩, 17,
    [⟨⟨29526724891, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r45105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53208117010 69657034752 :=
  path (face J) hinv route11r45105 (by decide +kernel)

/-- Row (2,11), `t = 45106 + 59049z`: buyer `53209296658 + 69657034752z`. -/
def route11r45106 : Chain :=
  ⟨⟨53209296658, 69657034752⟩, 17,
    [⟨⟨44895344050, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨29527379506, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r45106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53209296658 69657034752 :=
  path (face J) hinv route11r45106 (by decide +kernel)

/-- Row (2,11), `t = 45196 + 59049z`: buyer `53315464978 + 69657034752z`. -/
def route11r45196 : Chain :=
  ⟨⟨53315464978, 69657034752⟩, 17,
    [⟨⟨29586295387, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r45196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53315464978 69657034752 :=
  path (face J) hinv route11r45196 (by decide +kernel)

/-- Row (2,11), `t = 45258 + 59049z`: buyer `53388603154 + 69657034752z`. -/
def route11r45258 : Chain :=
  ⟨⟨53388603154, 69657034752⟩, 17,
    [⟨⟨1851680116, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨16665121108, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨29626881940, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4687065307, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14061195892, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r45258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53388603154 69657034752 :=
  path (face J) hinv route11r45258 (by decide +kernel)

/-- Row (2,11), `t = 45349 + 59049z`: buyer `53495951122 + 69657034752z`. -/
def route11r45349 : Chain :=
  ⟨⟨53495951122, 69657034752⟩, 17,
    [⟨⟨4696489531, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨44529678667, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨22264839316, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14843226034, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14843226187, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r45349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53495951122 69657034752 :=
  path (face J) hinv route11r45349 (by decide +kernel)

/-- Row (2,11), `t = 45356 + 59049z`: buyer `53504208658 + 69657034752z`. -/
def route11r45356 : Chain :=
  ⟨⟨53504208658, 69657034752⟩, 17,
    [⟨⟨4458684052, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨14845517362, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨25051810546, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r45356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53504208658 69657034752 :=
  path (face J) hinv route11r45356 (by decide +kernel)

/-- Row (2,11), `t = 45560 + 59049z`: buyer `53744856850 + 69657034752z`. -/
def route11r45560 : Chain :=
  ⟨⟨53744856850, 69657034752⟩, 17,
    [⟨⟨29824577371, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r45560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53744856850 69657034752 :=
  path (face J) hinv route11r45560 (by decide +kernel)

/-- Row (2,11), `t = 45804 + 59049z`: buyer `54032690962 + 69657034752z`. -/
def route11r45804 : Chain :=
  ⟨⟨54032690962, 69657034752⟩, 17,
    [⟨⟨18974442898, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨14992152427, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r45804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54032690962 69657034752 :=
  path (face J) hinv route11r45804 (by decide +kernel)

/-- Row (2,11), `t = 45826 + 59049z`: buyer `54058643218 + 69657034752z`. -/
def route11r45826 : Chain :=
  ⟨⟨54058643218, 69657034752⟩, 17,
    [⟨⟨29998706482, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨444927115, 573308928⟩, false, 18, 18⟩,
     ⟨⟨7499676628, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r45826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54058643218 69657034752 :=
  path (face J) hinv route11r45826 (by decide +kernel)

/-- Row (2,11), `t = 46096 + 59049z`: buyer `54377148178 + 69657034752z`. -/
def route11r46096 : Chain :=
  ⟨⟨54377148178, 69657034752⟩, 17,
    [⟨⟨30175454107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22631590603, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r46096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54377148178 69657034752 :=
  path (face J) hinv route11r46096 (by decide +kernel)

/-- Row (2,11), `t = 46105 + 59049z`: buyer `54387765010 + 69657034752z`. -/
def route11r46105 : Chain :=
  ⟨⟨54387765010, 69657034752⟩, 17,
    [⟨⟨42973048891, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨30181345723, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r46105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54387765010 69657034752 :=
  path (face J) hinv route11r46105 (by decide +kernel)

/-- Row (2,11), `t = 46168 + 59049z`: buyer `54462082834 + 69657034752z`. -/
def route11r46168 : Chain :=
  ⟨⟨54462082834, 69657034752⟩, 17,
    [⟨⟨34000410196, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨112061899, 143327232⟩, false, 16, 16⟩,
     ⟨⟨34000409458, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨15111293419, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r46168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54462082834 69657034752 :=
  path (face J) hinv route11r46168 (by decide +kernel)

/-- Row (2,11), `t = 46230 + 59049z`: buyer `54535221010 + 69657034752z`. -/
def route11r46230 : Chain :=
  ⟨⟨54535221010, 69657034752⟩, 17,
    [⟨⟨30263173300, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨45394759090, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨21544778674, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨14363185780, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r46230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54535221010 69657034752 :=
  path (face J) hinv route11r46230 (by decide +kernel)

/-- Row (2,11), `t = 46522 + 59049z`: buyer `54879678226 + 69657034752z`. -/
def route11r46522 : Chain :=
  ⟨⟨54879678226, 69657034752⟩, 17,
    [⟨⟨15227161291, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3613476754, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨16260645394, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨28907814043, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r46522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54879678226 69657034752 :=
  path (face J) hinv route11r46522 (by decide +kernel)

/-- Row (2,11), `t = 46532 + 59049z`: buyer `54891474706 + 69657034752z`. -/
def route11r46532 : Chain :=
  ⟨⟨54891474706, 69657034752⟩, 17,
    [⟨⟨12850679035, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15230434411, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r46532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54891474706 69657034752 :=
  path (face J) hinv route11r46532 (by decide +kernel)

/-- Row (2,11), `t = 46879 + 59049z`: buyer `55300812562 + 69657034752z`. -/
def route11r46879 : Chain :=
  ⟨⟨55300812562, 69657034752⟩, 17,
    [⟨⟨46660060594, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨14564823058, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3236627314, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨30688022251, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r46879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55300812562 69657034752 :=
  path (face J) hinv route11r46879 (by decide +kernel)

/-- Row (2,11), `t = 46905 + 59049z`: buyer `55331483410 + 69657034752z`. -/
def route11r46905 : Chain :=
  ⟨⟨55331483410, 69657034752⟩, 17,
    [⟨⟨23028781780, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨46057563604, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨17271586324, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3838130299, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r46905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55331483410 69657034752 :=
  path (face J) hinv route11r46905 (by decide +kernel)

/-- Row (2,11), `t = 46952 + 59049z`: buyer `55386926866 + 69657034752z`. -/
def route11r46952 : Chain :=
  ⟨⟨55386926866, 69657034752⟩, 17,
    [⟨⟨4615577236, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨6923365876, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨30735809650, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨49232824084, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6483334699, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨12308205970, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r46952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55386926866 69657034752 :=
  path (face J) hinv route11r46952 (by decide +kernel)

/-- Row (2,11), `t = 46969 + 59049z`: buyer `55406980882 + 69657034752z`. -/
def route11r46969 : Chain :=
  ⟨⟨55406980882, 69657034752⟩, 17,
    [⟨⟨38914093531, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15373469044, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨513027604, 644972544⟩, false, 15, 15⟩,
     ⟨⟨15373469179, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30746938123, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r46969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55406980882 69657034752 :=
  path (face J) hinv route11r46969 (by decide +kernel)

/-- Row (2,11), `t = 46986 + 59049z`: buyer `55427034898 + 69657034752z`. -/
def route11r46986 : Chain :=
  ⟨⟨55427034898, 69657034752⟩, 17,
    [⟨⟨29196133579, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15379033330, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15379033339, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r46986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55427034898 69657034752 :=
  path (face J) hinv route11r46986 (by decide +kernel)

/-- Row (2,11), `t = 47064 + 59049z`: buyer `55519047442 + 69657034752z`. -/
def route11r47064 : Chain :=
  ⟨⟨55519047442, 69657034752⟩, 17,
    [⟨⟨29244601099, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨15404563531, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1624700107, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨10966725460, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨12997600498, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r47064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55519047442 69657034752 :=
  path (face J) hinv route11r47064 (by decide +kernel)

/-- Row (2,11), `t = 47077 + 59049z`: buyer `55534382866 + 69657034752z`. -/
def route11r47077 : Chain :=
  ⟨⟨55534382866, 69657034752⟩, 17,
    [⟨⟨43879018555, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨15408818587, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r47077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55534382866 69657034752 :=
  path (face J) hinv route11r47077 (by decide +kernel)

/-- Row (2,11), `t = 47100 + 59049z`: buyer `55561514770 + 69657034752z`. -/
def route11r47100 : Chain :=
  ⟨⟨55561514770, 69657034752⟩, 17,
    [⟨⟨39022627627, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨30832693426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30832693588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7708173364, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r47100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55561514770 69657034752 :=
  path (face J) hinv route11r47100 (by decide +kernel)

/-- Row (2,11), `t = 47152 + 59049z`: buyer `55622856466 + 69657034752z`. -/
def route11r47152 : Chain :=
  ⟨⟨55622856466, 69657034752⟩, 17,
    [⟨⟨10987230907, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨30866733739, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r47152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55622856466 69657034752 :=
  path (face J) hinv route11r47152 (by decide +kernel)

/-- Row (2,11), `t = 47346 + 59049z`: buyer `55851708178 + 69657034752z`. -/
def route11r47346 : Chain :=
  ⟨⟨55851708178, 69657034752⟩, 17,
    [⟨⟨29419829803, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3874216267, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨39226439764, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨44129744731, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r47346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55851708178 69657034752 :=
  path (face J) hinv route11r47346 (by decide +kernel)

/-- Row (2,11), `t = 47357 + 59049z`: buyer `55864684306 + 69657034752z`. -/
def route11r47357 : Chain :=
  ⟨⟨55864684306, 69657034752⟩, 17,
    [⟨⟨4655390356, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨31000931083, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨49657497364, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨7750232596, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12414374290, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r47357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55864684306 69657034752 :=
  path (face J) hinv route11r47357 (by decide +kernel)

/-- Row (2,11), `t = 47464 + 59049z`: buyer `55990906642 + 69657034752z`. -/
def route11r47464 : Chain :=
  ⟨⟨55990906642, 69657034752⟩, 17,
    [⟨⟨17477423668, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7767743860, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r47464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55990906642 69657034752 :=
  path (face J) hinv route11r47464 (by decide +kernel)

/-- Row (2,11), `t = 47527 + 59049z`: buyer `56065224466 + 69657034752z`. -/
def route11r47527 : Chain :=
  ⟨⟨56065224466, 69657034752⟩, 17,
    [⟨⟨29532299284, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15556108276, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r47527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56065224466 69657034752 :=
  path (face J) hinv route11r47527 (by decide +kernel)

/-- Row (2,11), `t = 47607 + 59049z`: buyer `56159596306 + 69657034752z`. -/
def route11r47607 : Chain :=
  ⟨⟨56159596306, 69657034752⟩, 17,
    [⟨⟨13147559803, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12479910283, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨13147559794, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨31164586354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨31164586219, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r47607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56159596306 69657034752 :=
  path (face J) hinv route11r47607 (by decide +kernel)

/-- Row (2,11), `t = 47698 + 59049z`: buyer `56266944274 + 69657034752z`. -/
def route11r47698 : Chain :=
  ⟨⟨56266944274, 69657034752⟩, 17,
    [⟨⟨44457832468, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1646586388, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨31224156715, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r47698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56266944274 69657034752 :=
  path (face J) hinv route11r47698 (by decide +kernel)

/-- Row (2,11), `t = 47710 + 59049z`: buyer `56281100050 + 69657034752z`. -/
def route11r47710 : Chain :=
  ⟨⟨56281100050, 69657034752⟩, 17,
    [⟨⟨15616006066, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30500011, 37748736⟩, false, 22, 22⟩,
     ⟨⟨7808002930, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨52704020530, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r47710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56281100050 69657034752 :=
  path (face J) hinv route11r47710 (by decide +kernel)

/-- Row (2,11), `t = 47800 + 59049z`: buyer `56387268370 + 69657034752z`. -/
def route11r47800 : Chain :=
  ⟨⟨56387268370, 69657034752⟩, 17,
    [⟨⟨11138225842, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨116023186, 143327232⟩, true, 16, 16⟩,
     ⟨⟨15645464020, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r47800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56387268370 69657034752 :=
  path (face J) hinv route11r47800 (by decide +kernel)

/-- Row (2,11), `t = 47805 + 59049z`: buyer `56393166610 + 69657034752z`. -/
def route11r47805 : Chain :=
  ⟨⟨56393166610, 69657034752⟩, 17,
    [⟨⟨15647100562, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23470650226, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨15647100571, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r47805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56393166610 69657034752 :=
  path (face J) hinv route11r47805 (by decide +kernel)

/-- Row (2,11), `t = 47828 + 59049z`: buyer `56420298514 + 69657034752z`. -/
def route11r47828 : Chain :=
  ⟨⟨56420298514, 69657034752⟩, 17,
    [⟨⟨50151376459, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨13208593042, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7827314356, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r47828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56420298514 69657034752 :=
  path (face J) hinv route11r47828 (by decide +kernel)

/-- Row (2,11), `t = 47931 + 59049z`: buyer `56541802258 + 69657034752z`. -/
def route11r47931 : Chain :=
  ⟨⟨56541802258, 69657034752⟩, 17,
    [⟨⟨7844170834, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8824692187, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14891668084, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r47931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56541802258 69657034752 :=
  path (face J) hinv route11r47931 (by decide +kernel)

/-- Row (2,11), `t = 47968 + 59049z`: buyer `56585449234 + 69657034752z`. -/
def route11r47968 : Chain :=
  ⟨⟨56585449234, 69657034752⟩, 17,
    [⟨⟨44709490747, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9935442388, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨52989026068, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1471917394, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨31400904340, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r47968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56585449234 69657034752 :=
  path (face J) hinv route11r47968 (by decide +kernel)

/-- Row (2,11), `t = 47971 + 59049z`: buyer `56588988178 + 69657034752z`. -/
def route11r47971 : Chain :=
  ⟨⟨56588988178, 69657034752⟩, 17,
    [⟨⟨31402868203, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r47971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56588988178 69657034752 :=
  path (face J) hinv route11r47971 (by decide +kernel)

/-- Row (2,11), `t = 48153 + 59049z`: buyer `56803684114 + 69657034752z`. -/
def route11r48153 : Chain :=
  ⟨⟨56803684114, 69657034752⟩, 17,
    [⟨⟨29921282164, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19947521458, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨985062763, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨31522009195, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r48153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56803684114 69657034752 :=
  path (face J) hinv route11r48153 (by decide +kernel)

/-- Row (2,11), `t = 48255 + 59049z`: buyer `56924008210 + 69657034752z`. -/
def route11r48255 : Chain :=
  ⟨⟨56924008210, 69657034752⟩, 17,
    [⟨⟨53306067124, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨13326516820, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15794390260, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r48255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56924008210 69657034752 :=
  path (face J) hinv route11r48255 (by decide +kernel)

/-- Row (2,11), `t = 48346 + 59049z`: buyer `57031356178 + 69657034752z`. -/
def route11r48346 : Chain :=
  ⟨⟨57031356178, 69657034752⟩, 17,
    [⟨⟨3337912018, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨13351648114, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15824175508, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r48346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57031356178 69657034752 :=
  path (face J) hinv route11r48346 (by decide +kernel)

/-- Row (2,11), `t = 48517 + 59049z`: buyer `57233075986 + 69657034752z`. -/
def route11r48517 : Chain :=
  ⟨⟨57233075986, 69657034752⟩, 17,
    [⟨⟨35730327538, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8932581874, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨31760291179, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r48517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57233075986 69657034752 :=
  path (face J) hinv route11r48517 (by decide +kernel)

/-- Row (2,11), `t = 48561 + 59049z`: buyer `57284980498 + 69657034752z`. -/
def route11r48561 : Chain :=
  ⟨⟨57284980498, 69657034752⟩, 17,
    [⟨⟨30174804523, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨942962644, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2980227691, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨31789094491, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨45262206811, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r48561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57284980498 69657034752 :=
  path (face J) hinv route11r48561 (by decide +kernel)

/-- Row (2,11), `t = 48607 + 59049z`: buyer `57339244306 + 69657034752z`. -/
def route11r48607 : Chain :=
  ⟨⟨57339244306, 69657034752⟩, 17,
    [⟨⟨53694911899, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6711863986, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨31819207051, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r48607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57339244306 69657034752 :=
  path (face J) hinv route11r48607 (by decide +kernel)

/-- Row (2,11), `t = 48619 + 59049z`: buyer `57353400082 + 69657034752z`. -/
def route11r48619 : Chain :=
  ⟨⟨57353400082, 69657034752⟩, 17,
    [⟨⟨33987200050, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1491893515, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨15105422386, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨15913531252, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r48619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57353400082 69657034752 :=
  path (face J) hinv route11r48619 (by decide +kernel)

/-- Row (2,11), `t = 48696 + 59049z`: buyer `57444232978 + 69657034752z`. -/
def route11r48696 : Chain :=
  ⟨⟨57444232978, 69657034752⟩, 17,
    [⟨⟨20172460402, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨11954050651, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨31877468308, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r48696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57444232978 69657034752 :=
  path (face J) hinv route11r48696 (by decide +kernel)

/-- Row (2,11), `t = 48787 + 59049z`: buyer `57551580946 + 69657034752z`. -/
def route11r48787 : Chain :=
  ⟨⟨57551580946, 69657034752⟩, 17,
    [⟨⟨26946876466, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨6736719124, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨31937038804, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r48787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57551580946 69657034752 :=
  path (face J) hinv route11r48787 (by decide +kernel)

/-- Row (2,11), `t = 48892 + 59049z`: buyer `57675443986 + 69657034752z`. -/
def route11r48892 : Chain :=
  ⟨⟨57675443986, 69657034752⟩, 17,
    [⟨⟨54009743572, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨24004330930, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1390708, 1679616⟩, true, 8, 8⟩,
     ⟨⟨16002886996, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r48892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57675443986 69657034752 :=
  path (face J) hinv route11r48892 (by decide +kernel)

/-- Row (2,11), `t = 48936 + 59049z`: buyer `57727348498 + 69657034752z`. -/
def route11r48936 : Chain :=
  ⟨⟨57727348498, 69657034752⟩, 17,
    [⟨⟨13514587291, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨13514587282, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1689323410, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨16017288562, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨48051865963, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r48936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57727348498 69657034752 :=
  path (face J) hinv route11r48936 (by decide +kernel)

/-- Row (2,11), `t = 49056 + 59049z`: buyer `57868906258 + 69657034752z`. -/
def route11r49056 : Chain :=
  ⟨⟨57868906258, 69657034752⟩, 17,
    [⟨⟨32113131787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16056565876, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6021212203, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨27095454964, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r49056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57868906258 69657034752 :=
  path (face J) hinv route11r49056 (by decide +kernel)

/-- Row (2,11), `t = 49165 + 59049z`: buyer `57997487890 + 69657034752z`. -/
def route11r49165 : Chain :=
  ⟨⟨57997487890, 69657034752⟩, 17,
    [⟨⟨48935380402, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨7637529268, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1131485842, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨16092242740, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r49165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57997487890 69657034752 :=
  path (face J) hinv route11r49165 (by decide +kernel)

/-- Row (2,11), `t = 49290 + 59049z`: buyer `58144943890 + 69657034752z`. -/
def route11r49290 : Chain :=
  ⟨⟨58144943890, 69657034752⟩, 17,
    [⟨⟨30627789355, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8066578267, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨45941684059, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r49290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58144943890 69657034752 :=
  path (face J) hinv route11r49290 (by decide +kernel)

/-- Row (2,11), `t = 49333 + 59049z`: buyer `58195668754 + 69657034752z`. -/
def route11r49333 : Chain :=
  ⟨⟨58195668754, 69657034752⟩, 17,
    [⟨⟨54496904203, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3831813586, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨8073615412, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨32294461780, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r49333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58195668754 69657034752 :=
  path (face J) hinv route11r49333 (by decide +kernel)

/-- Row (2,11), `t = 49470 + 59049z`: buyer `58357280530 + 69657034752z`. -/
def route11r49470 : Chain :=
  ⟨⟨58357280530, 69657034752⟩, 17,
    [⟨⟨8096036203, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5763682027, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨27324122203, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r49470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58357280530 69657034752 :=
  path (face J) hinv route11r49470 (by decide +kernel)

/-- Row (2,11), `t = 49515 + 59049z`: buyer `58410364690 + 69657034752z`. -/
def route11r49515 : Chain :=
  ⟨⟨58410364690, 69657034752⟩, 17,
    [⟨⟨24310202059, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16206801364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32413602772, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r49515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58410364690 69657034752 :=
  path (face J) hinv route11r49515 (by decide +kernel)

/-- Row (2,11), `t = 49529 + 59049z`: buyer `58426879762 + 69657034752z`. -/
def route11r49529 : Chain :=
  ⟨⟨58426879762, 69657034752⟩, 17,
    [⟨⟨51935004235, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨16211383435, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16211383732, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r49529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58426879762 69657034752 :=
  path (face J) hinv route11r49529 (by decide +kernel)

/-- Row (2,11), `t = 49544 + 59049z`: buyer `58444574482 + 69657034752z`. -/
def route11r49544 : Chain :=
  ⟨⟨58444574482, 69657034752⟩, 17,
    [⟨⟨4870381204, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨9740762443, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨32432586868, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12162219796, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨12987683218, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r49544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58444574482 69657034752 :=
  path (face J) hinv route11r49544 (by decide +kernel)

/-- Row (2,11), `t = 49589 + 59049z`: buyer `58497658642 + 69657034752z`. -/
def route11r49589 : Chain :=
  ⟨⟨58497658642, 69657034752⟩, 17,
    [⟨⟨4874804884, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨8115511195, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨51997918996, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨361096651, 429981696⟩, true, 16, 16⟩,
     ⟨⟨12999479698, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r49589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58497658642 69657034752 :=
  path (face J) hinv route11r49589 (by decide +kernel)

/-- Row (2,11), `t = 49723 + 59049z`: buyer `58655731474 + 69657034752z`. -/
def route11r49723 : Chain :=
  ⟨⟨58655731474, 69657034752⟩, 17,
    [⟨⟨5149474363, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨34758952075, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2443988818, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨1287368596, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨2034360244, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r49723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58655731474 69657034752 :=
  path (face J) hinv route11r49723 (by decide +kernel)

/-- Row (2,11), `t = 49930 + 59049z`: buyer `58899918610 + 69657034752z`. -/
def route11r49930 : Chain :=
  ⟨⟨58899918610, 69657034752⟩, 17,
    [⟨⟨15512735755, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨18385464619, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨32685270418, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r49930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58899918610 69657034752 :=
  path (face J) hinv route11r49930 (by decide +kernel)

/-- Row (2,11), `t = 50086 + 59049z`: buyer `59083943698 + 69657034752z`. -/
def route11r50086 : Chain :=
  ⟨⟨59083943698, 69657034752⟩, 17,
    [⟨⟨49852077490, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨49181086891, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨36885815218, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16393695634, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r50086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59083943698 69657034752 :=
  path (face J) hinv route11r50086 (by decide +kernel)

/-- Row (2,11), `t = 50167 + 59049z`: buyer `59179495186 + 69657034752z`. -/
def route11r50167 : Chain :=
  ⟨⟨59179495186, 69657034752⟩, 17,
    [⟨⟨16420207762, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3896592274, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨17534665234, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨31172738203, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r50167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59179495186 69657034752 :=
  path (face J) hinv route11r50167 (by decide +kernel)

/-- Row (2,11), `t = 50398 + 59049z`: buyer `59451993874 + 69657034752z`. -/
def route11r50398 : Chain :=
  ⟨⟨59451993874, 69657034752⟩, 17,
    [⟨⟨46974414907, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨24743724724, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8247908242, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r50398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59451993874 69657034752 :=
  path (face J) hinv route11r50398 (by decide +kernel)

/-- Row (2,11), `t = 50425 + 59049z`: buyer `59483844370 + 69657034752z`. -/
def route11r50425 : Chain :=
  ⟨⟨59483844370, 69657034752⟩, 17,
    [⟨⟨5222175634, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5222175643, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨20888702578, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨10444351348, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨33009307732, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r50425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59483844370 69657034752 :=
  path (face J) hinv route11r50425 (by decide +kernel)

/-- Row (2,11), `t = 50473 + 59049z`: buyer `59540467474 + 69657034752z`. -/
def route11r50473 : Chain :=
  ⟨⟨59540467474, 69657034752⟩, 17,
    [⟨⟨11761079995, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨33040729531, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r50473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59540467474 69657034752 :=
  path (face J) hinv route11r50473 (by decide +kernel)

/-- Row (2,11), `t = 50476 + 59049z`: buyer `59544006418 + 69657034752z`. -/
def route11r50476 : Chain :=
  ⟨⟨59544006418, 69657034752⟩, 17,
    [⟨⟨47047116178, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨33042693394, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r50476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59544006418 69657034752 :=
  path (face J) hinv route11r50476 (by decide +kernel)

/-- Row (2,11), `t = 50653 + 59049z`: buyer `59752804114 + 69657034752z`. -/
def route11r50653 : Chain :=
  ⟨⟨59752804114, 69657034752⟩, 17,
    [⟨⟨8289640315, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3934341010, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨17704534546, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨31474728091, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r50653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59752804114 69657034752 :=
  path (face J) hinv route11r50653 (by decide +kernel)

/-- Row (2,11), `t = 50739 + 59049z`: buyer `59854253842 + 69657034752z`. -/
def route11r50739 : Chain :=
  ⟨⟨59854253842, 69657034752⟩, 17,
    [⟨⟨33214858651, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12455571988, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨18683358004, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r50739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59854253842 69657034752 :=
  path (face J) hinv route11r50739 (by decide +kernel)

/-- Row (2,11), `t = 50748 + 59049z`: buyer `59864870674 + 69657034752z`. -/
def route11r50748 : Chain :=
  ⟨⟨59864870674, 69657034752⟩, 17,
    [⟨⟨50510984626, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨10511253010, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨33220750258, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18686672020, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨47300638555, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r50748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59864870674 69657034752 :=
  path (face J) hinv route11r50748 (by decide +kernel)

/-- Row (2,11), `t = 50803 + 59049z`: buyer `59929751314 + 69657034752z`. -/
def route11r50803 : Chain :=
  ⟨⟨59929751314, 69657034752⟩, 17,
    [⟨⟨16628377204, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21045289906, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨6235641451, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r50803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59929751314 69657034752 :=
  path (face J) hinv route11r50803 (by decide +kernel)

/-- Row (2,11), `t = 50985 + 59049z`: buyer `60144447250 + 69657034752z`. -/
def route11r50985 : Chain :=
  ⟨⟨60144447250, 69657034752⟩, 17,
    [⟨⟨37547882290, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3128990194, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨16687947700, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r50985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60144447250 69657034752 :=
  path (face J) hinv route11r50985 (by decide +kernel)

/-- Row (2,11), `t = 51047 + 59049z`: buyer `60217585426 + 69657034752z`. -/
def route11r51047 : Chain :=
  ⟨⟨60217585426, 69657034752⟩, 17,
    [⟨⟨5018132116, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨37593542107, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨33416481835, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨371713483, 429981696⟩, true, 16, 16⟩,
     ⟨⟨13381685650, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r51047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60217585426 69657034752 :=
  path (face J) hinv route11r51047 (by decide +kernel)

/-- Row (2,11), `t = 51126 + 59049z`: buyer `60310777618 + 69657034752z`. -/
def route11r51126 : Chain :=
  ⟨⟨60310777618, 69657034752⟩, 17,
    [⟨⟨28624060468, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨25101147700, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨522940564, 603979776⟩, false, 26, 26⟩,
     ⟨⟨25101147691, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨8367049234, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r51126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60310777618 69657034752 :=
  path (face J) hinv route11r51126 (by decide +kernel)

/-- Row (2,11), `t = 51172 + 59049z`: buyer `60365041426 + 69657034752z`. -/
def route11r51172 : Chain :=
  ⟨⟨60365041426, 69657034752⟩, 17,
    [⟨⟨31797223444, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨16749154747, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r51172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60365041426 69657034752 :=
  path (face J) hinv route11r51172 (by decide +kernel)

/-- Row (2,11), `t = 51245 + 59049z`: buyer `60451155730 + 69657034752z`. -/
def route11r51245 : Chain :=
  ⟨⟨60451155730, 69657034752⟩, 17,
    [⟨⟨5037596308, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨4193262100, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨37739359819, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨331693579, 382205952⟩, false, 19, 19⟩,
     ⟨⟨13433590162, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r51245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60451155730 69657034752 :=
  path (face J) hinv route11r51245 (by decide +kernel)

/-- Row (2,11), `t = 51445 + 59049z`: buyer `60687085330 + 69657034752z`. -/
def route11r51445 : Chain :=
  ⟨⟨60687085330, 69657034752⟩, 17,
    [⟨⟨11987572411, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨16838510491, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r51445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60687085330 69657034752 :=
  path (face J) hinv route11r51445 (by decide +kernel)

/-- Row (2,11), `t = 51451 + 59049z`: buyer `60694163218 + 69657034752z`. -/
def route11r51451 : Chain :=
  ⟨⟨60694163218, 69657034752⟩, 17,
    [⟨⟨21313725355, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2368191691, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3996323506, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨16840474354, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r51451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60694163218 69657034752 :=
  path (face J) hinv route11r51451 (by decide +kernel)

/-- Row (2,11), `t = 51490 + 59049z`: buyer `60740169490 + 69657034752z`. -/
def route11r51490 : Chain :=
  ⟨⟨60740169490, 69657034752⟩, 17,
    [⟨⟨42659762347, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2847195442, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨33706478836, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25279859188, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8426619730, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r51490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60740169490 69657034752 :=
  path (face J) hinv route11r51490 (by decide +kernel)

/-- Row (2,11), `t = 51565 + 59049z`: buyer `60828643090 + 69657034752z`. -/
def route11r51565 : Chain :=
  ⟨⟨60828643090, 69657034752⟩, 17,
    [⟨⟨50633363179, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨18987511186, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨37975022452, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3164585131, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨33755575483, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r51565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60828643090 69657034752 :=
  path (face J) hinv route11r51565 (by decide +kernel)

/-- Row (2,11), `t = 51568 + 59049z`: buyer `60832182034 + 69657034752z`. -/
def route11r51568 : Chain :=
  ⟨⟨60832182034, 69657034752⟩, 17,
    [⟨⟨12659077243, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨21362192884, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨7120730962, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨33757539346, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r51568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60832182034 69657034752 :=
  path (face J) hinv route11r51568 (by decide +kernel)

/-- Row (2,11), `t = 51583 + 59049z`: buyer `60849876754 + 69657034752z`. -/
def route11r51583 : Chain :=
  ⟨⟨60849876754, 69657034752⟩, 17,
    [⟨⟨18029593099, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2852337970, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨12662759467, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨33767358580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8441839666, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14245604434, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r51583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60849876754 69657034752 :=
  path (face J) hinv route11r51583 (by decide +kernel)

/-- Row (2,11), `t = 51657 + 59049z`: buyer `60937170706 + 69657034752z`. -/
def route11r51657 : Chain :=
  ⟨⟨60937170706, 69657034752⟩, 17,
    [⟨⟨51415737778, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨33815800594, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28532081755, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r51657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60937170706 69657034752 :=
  path (face J) hinv route11r51657 (by decide +kernel)

/-- Row (2,11), `t = 51900 + 59049z`: buyer `61223825170 + 69657034752z`. -/
def route11r51900 : Chain :=
  ⟨⟨61223825170, 69657034752⟩, 17,
    [⟨⟨50962310164, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4246859188, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16124793490, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨16987436731, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r51900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61223825170 69657034752 :=
  path (face J) hinv route11r51900 (by decide +kernel)

/-- Row (2,11), `t = 51991 + 59049z`: buyer `61331173138 + 69657034752z`. -/
def route11r51991 : Chain :=
  ⟨⟨61331173138, 69657034752⟩, 17,
    [⟨⟨48459198484, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12762916498, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨38288749618, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨17017221979, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r51991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61331173138 69657034752 :=
  path (face J) hinv route11r51991 (by decide +kernel)

/-- Row (2,11), `t = 52111 + 59049z`: buyer `61472730898 + 69657034752z`. -/
def route11r52111 : Chain :=
  ⟨⟨61472730898, 69657034752⟩, 17,
    [⟨⟨21587131819, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨34112998450, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4047587218, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨18214142482, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨32380697755, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r52111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61472730898 69657034752 :=
  path (face J) hinv route11r52111 (by decide +kernel)

/-- Row (2,11), `t = 52329 + 59049z`: buyer `61729894162 + 69657034752z`. -/
def route11r52329 : Chain :=
  ⟨⟨61729894162, 69657034752⟩, 17,
    [⟨⟨34255705771, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7225812955, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨4281963211, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨21677438827, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r52329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61729894162 69657034752 :=
  path (face J) hinv route11r52329 (by decide +kernel)

/-- Row (2,11), `t = 52446 + 59049z`: buyer `61867912978 + 69657034752z`. -/
def route11r52446 : Chain :=
  ⟨⟨61867912978, 69657034752⟩, 17,
    [⟨⟨51498444628, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14483937556, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨17166148210, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17166148219, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r52446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61867912978 69657034752 :=
  path (face J) hinv route11r52446 (by decide +kernel)

/-- Row (2,11), `t = 52449 + 59049z`: buyer `61871451922 + 69657034752z`. -/
def route11r52449 : Chain :=
  ⟨⟨61871451922, 69657034752⟩, 17,
    [⟨⟨32590723627, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨17167130155, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨43454298196, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨48886085467, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r52449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61871451922 69657034752 :=
  path (face J) hinv route11r52449 (by decide +kernel)

/-- Row (2,11), `t = 52537 + 59049z`: buyer `61975260946 + 69657034752z`. -/
def route11r52537 : Chain :=
  ⟨⟨61975260946, 69657034752⟩, 17,
    [⟨⟨17195933467, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r52537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61975260946 69657034752 :=
  path (face J) hinv route11r52537 (by decide +kernel)

/-- Row (2,11), `t = 52747 + 59049z`: buyer `62222987026 + 69657034752z`. -/
def route11r52747 : Chain :=
  ⟨⟨62222987026, 69657034752⟩, 17,
    [⟨⟨52500645298, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨43701192523, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6474250747, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1079041771, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨34529337307, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r52747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62222987026 69657034752 :=
  path (face J) hinv route11r52747 (by decide +kernel)

/-- Row (2,11), `t = 52810 + 59049z`: buyer `62297304850 + 69657034752z`. -/
def route11r52810 : Chain :=
  ⟨⟨62297304850, 69657034752⟩, 17,
    [⟨⟨52563350962, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨8203760308, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5469173515, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨17285289211, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r52810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62297304850 69657034752 :=
  path (face J) hinv route11r52810 (by decide +kernel)

/-- Row (2,11), `t = 52875 + 59049z`: buyer `62373981970 + 69657034752z`. -/
def route11r52875 : Chain :=
  ⟨⟨62373981970, 69657034752⟩, 17,
    [⟨⟨18481179826, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨34613128747, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38939769874, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r52875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62373981970 69657034752 :=
  path (face J) hinv route11r52875 (by decide +kernel)

/-- Row (2,11), `t = 53089 + 59049z`: buyer `62626426642 + 69657034752z`. -/
def route11r53089 : Chain :=
  ⟨⟨62626426642, 69657034752⟩, 17,
    [⟨⟨16494202891, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨34753217707, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14661513739, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨52129826452, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r53089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62626426642 69657034752 :=
  path (face J) hinv route11r53089 (by decide +kernel)

/-- Row (2,11), `t = 53116 + 59049z`: buyer `62658277138 + 69657034752z`. -/
def route11r53116 : Chain :=
  ⟨⟨62658277138, 69657034752⟩, 17,
    [⟨⟨11001727666, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨8692723099, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r53116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62658277138 69657034752 :=
  path (face J) hinv route11r53116 (by decide +kernel)

/-- Row (2,11), `t = 53206 + 59049z`: buyer `62764445458 + 69657034752z`. -/
def route11r53206 : Chain :=
  ⟨⟨62764445458, 69657034752⟩, 17,
    [⟨⟨52957500850, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨13061178100, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4353726034, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r53206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62764445458 69657034752 :=
  path (face J) hinv route11r53206 (by decide +kernel)

/-- Row (2,11), `t = 53234 + 59049z`: buyer `62797475602 + 69657034752z`. -/
def route11r53234 : Chain :=
  ⟨⟨62797475602, 69657034752⟩, 17,
    [⟨⟨19602077419, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨34848137746, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4900519378, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨13954994578, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r53234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62797475602 69657034752 :=
  path (face J) hinv route11r53234 (by decide +kernel)

/-- Row (2,11), `t = 53432 + 59049z`: buyer `63031045906 + 69657034752z`. -/
def route11r53432 : Chain :=
  ⟨⟨63031045906, 69657034752⟩, 17,
    [⟨⟨17488876276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨34977752587, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26233314580, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9837493138, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨17488875988, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14006899090, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r53432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63031045906 69657034752 :=
  path (face J) hinv route11r53432 (by decide +kernel)

/-- Row (2,11), `t = 53484 + 59049z`: buyer `63092387602 + 69657034752z`. -/
def route11r53484 : Chain :=
  ⟨⟨63092387602, 69657034752⟩, 17,
    [⟨⟨8752948210, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨39388266802, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨59082400459, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r53484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63092387602 69657034752 :=
  path (face J) hinv route11r53484 (by decide +kernel)

/-- Row (2,11), `t = 53611 + 59049z`: buyer `63242202898 + 69657034752z`. -/
def route11r53611 : Chain :=
  ⟨⟨63242202898, 69657034752⟩, 17,
    [⟨⟨29611346923, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2964478258, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨16656382612, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨8773732315, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨35094929707, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r53611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63242202898 69657034752 :=
  path (face J) hinv route11r53611 (by decide +kernel)

/-- Row (2,11), `t = 53826 + 59049z`: buyer `63495827218 + 69657034752z`. -/
def route11r53826 : Chain :=
  ⟨⟨63495827218, 69657034752⟩, 17,
    [⟨⟨44595148843, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1175848651, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨8808918283, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7432524811, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨50169542491, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r53826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63495827218 69657034752 :=
  path (face J) hinv route11r53826 (by decide +kernel)

/-- Row (2,11), `t = 53907 + 59049z`: buyer `63591378706 + 69657034752z`. -/
def route11r53907 : Chain :=
  ⟨⟨63591378706, 69657034752⟩, 17,
    [⟨⟨33496693291, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨13233261556, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8822174356, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨44662257748, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨50245039963, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r53907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63591378706 69657034752 :=
  path (face J) hinv route11r53907 (by decide +kernel)

/-- Row (2,11), `t = 53935 + 59049z`: buyer `63624408850 + 69657034752z`. -/
def route11r53935 : Chain :=
  ⟨⟨63624408850, 69657034752⟩, 17,
    [⟨⟨16757045938, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨13240135099, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8826756724, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨35307026866, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8826756715, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r53935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63624408850 69657034752 :=
  path (face J) hinv route11r53935 (by decide +kernel)

/-- Row (2,11), `t = 53989 + 59049z`: buyer `63688109842 + 69657034752z`. -/
def route11r53989 : Chain :=
  ⟨⟨63688109842, 69657034752⟩, 17,
    [⟨⟨17671188178, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17671188187, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨29820130075, 32614907904⟩, true, 27, 27⟩], 17⟩

theorem row11r53989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63688109842 69657034752 :=
  path (face J) hinv route11r53989 (by decide +kernel)

/-- Row (2,11), `t = 54205 + 59049z`: buyer `63942913810 + 69657034752z`. -/
def route11r54205 : Chain :=
  ⟨⟨63942913810, 69657034752⟩, 17,
    [⟨⟨53951833522, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨44909152075, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨35483774482, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r54205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63942913810 69657034752 :=
  path (face J) hinv route11r54205 (by decide +kernel)

/-- Row (2,11), `t = 54390 + 59049z`: buyer `64161148690 + 69657034752z`. -/
def route11r54390 : Chain :=
  ⟨⟨64161148690, 69657034752⟩, 17,
    [⟨⟨45062425387, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨26703659467, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨53407318987, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨8901219835, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r54390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64161148690 69657034752 :=
  path (face J) hinv route11r54390 (by decide +kernel)

/-- Row (2,11), `t = 54530 + 59049z`: buyer `64326299410 + 69657034752z`. -/
def route11r54530 : Chain :=
  ⟨⟨64326299410, 69657034752⟩, 17,
    [⟨⟨5360524948, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨17848263115, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6693098644, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8924131531, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14294733202, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r54530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64326299410 69657034752 :=
  path (face J) hinv route11r54530 (by decide +kernel)

/-- Row (2,11), `t = 54541 + 59049z`: buyer `64339275538 + 69657034752z`. -/
def route11r54541 : Chain :=
  ⟨⟨64339275538, 69657034752⟩, 17,
    [⟨⟨4462965883, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17851863538, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨33890647195, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r54541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64339275538 69657034752 :=
  path (face J) hinv route11r54541 (by decide +kernel)

/-- Row (2,11), `t = 54630 + 59049z`: buyer `64444264210 + 69657034752z`. -/
def route11r54630 : Chain :=
  ⟨⟨64444264210, 69657034752⟩, 17,
    [⟨⟨19094596786, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3020824882, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨40232236843, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨17880994171, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r54630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64444264210 69657034752 :=
  path (face J) hinv route11r54630 (by decide +kernel)

/-- Row (2,11), `t = 54773 + 59049z`: buyer `64612953874 + 69657034752z`. -/
def route11r54773 : Chain :=
  ⟨⟨64612953874, 69657034752⟩, 17,
    [⟨⟨5384412820, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨35855599195, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨57433736980, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨398845387, 429981696⟩, true, 16, 16⟩,
     ⟨⟨14358434194, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r54773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64612953874 69657034752 :=
  path (face J) hinv route11r54773 (by decide +kernel)

/-- Row (2,11), `t = 54840 + 59049z`: buyer `64691990290 + 69657034752z`. -/
def route11r54840 : Chain :=
  ⟨⟨64691990290, 69657034752⟩, 17,
    [⟨⟨7572542068, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨35899458706, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨35899458715, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r54840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64691990290 69657034752 :=
  path (face J) hinv route11r54840 (by decide +kernel)

/-- Row (2,11), `t = 54883 + 59049z`: buyer `64742715154 + 69657034752z`. -/
def route11r54883 : Chain :=
  ⟨⟨64742715154, 69657034752⟩, 17,
    [⟨⟨8525789650, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨20209279186, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨35927607412, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r54883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64742715154 69657034752 :=
  path (face J) hinv route11r54883 (by decide +kernel)

/-- Row (2,11), `t = 54934 + 59049z`: buyer `64802877202 + 69657034752z`. -/
def route11r54934 : Chain :=
  ⟨⟨64802877202, 69657034752⟩, 17,
    [⟨⟨54677427634, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨45513131851, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨10114029307, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨35960993074, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r54934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64802877202 69657034752 :=
  path (face J) hinv route11r54934 (by decide +kernel)

/-- Row (2,11), `t = 54998 + 59049z`: buyer `64878374674 + 69657034752z`. -/
def route11r54998 : Chain :=
  ⟨⟨64878374674, 69657034752⟩, 17,
    [⟨⟨5406531220, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨36002888884, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18001444564, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3375270811, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨14417416594, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r54998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64878374674 69657034752 :=
  path (face J) hinv route11r54998 (by decide +kernel)

/-- Row (2,11), `t = 55118 + 59049z`: buyer `65019932434 + 69657034752z`. -/
def route11r55118 : Chain :=
  ⟨⟨65019932434, 69657034752⟩, 17,
    [⟨⟨28897747732, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨36081443314, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9020360827, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r55118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65019932434 69657034752 :=
  path (face J) hinv route11r55118 (by decide +kernel)

/-- Row (2,11), `t = 55133 + 59049z`: buyer `65037627154 + 69657034752z`. -/
def route11r55133 : Chain :=
  ⟨⟨65037627154, 69657034752⟩, 17,
    [⟨⟨5419802260, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨60904005643, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨36091262539, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨14452806034, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r55133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65037627154 69657034752 :=
  path (face J) hinv route11r55133 (by decide +kernel)

/-- Row (2,11), `t = 55245 + 59049z`: buyer `65169747730 + 69657034752z`. -/
def route11r55245 : Chain :=
  ⟨⟨65169747730, 69657034752⟩, 17,
    [⟨⟨54986974642, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨36164580148, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5721349618, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨22885398379, 24461180928⟩, false, 25, 25⟩], 17⟩

theorem row11r55245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65169747730 69657034752 :=
  path (face J) hinv route11r55245 (by decide +kernel)

/-- Row (2,11), `t = 55386 + 59049z`: buyer `65336078098 + 69657034752z`. -/
def route11r55386 : Chain :=
  ⟨⟨65336078098, 69657034752⟩, 17,
    [⟨⟨19358837938, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨13596330619, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1911983995, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨36256881691, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r55386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65336078098 69657034752 :=
  path (face J) hinv route11r55386 (by decide +kernel)

/-- Row (2,11), `t = 55513 + 59049z`: buyer `65485893394 + 69657034752z`. -/
def route11r55513 : Chain :=
  ⟨⟨65485893394, 69657034752⟩, 17,
    [⟨⟨36340018507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4311828370, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨19403227666, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨34494626971, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r55513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65485893394 69657034752 :=
  path (face J) hinv route11r55513 (by decide +kernel)

/-- Row (2,11), `t = 55568 + 59049z`: buyer `65550774034 + 69657034752z`. -/
def route11r55568 : Chain :=
  ⟨⟨65550774034, 69657034752⟩, 17,
    [⟨⟨58267354699, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨36376022683, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r55568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65550774034 69657034752 :=
  path (face J) hinv route11r55568 (by decide +kernel)

/-- Row (2,11), `t = 55662 + 59049z`: buyer `65661660946 + 69657034752z`. -/
def route11r55662 : Chain :=
  ⟨⟨65661660946, 69657034752⟩, 17,
    [⟨⟨34587212347, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9109389259, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨36437557042, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r55662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65661660946 69657034752 :=
  path (face J) hinv route11r55662 (by decide +kernel)

/-- Row (2,11), `t = 55753 + 59049z`: buyer `65769008914 + 69657034752z`. -/
def route11r55753 : Chain :=
  ⟨⟨65769008914, 69657034752⟩, 17,
    [⟨⟨17321878891, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨721744939, 764411904⟩, false, 20, 20⟩,
     ⟨⟨23095838539, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨36497127538, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r55753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65769008914 69657034752 :=
  path (face J) hinv route11r55753 (by decide +kernel)

/-- Row (2,11), `t = 55792 + 59049z`: buyer `65815015186 + 69657034752z`. -/
def route11r55792 : Chain :=
  ⟨⟨65815015186, 69657034752⟩, 17,
    [⟨⟨55531419058, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨41087989963, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1083374731, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨36522657748, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46223988715, 48922361856⟩, true, 26, 26⟩], 17⟩

theorem row11r55792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65815015186 69657034752 :=
  path (face J) hinv route11r55792 (by decide +kernel)

/-- Row (2,11), `t = 55793 + 59049z`: buyer `65816194834 + 69657034752z`. -/
def route11r55793 : Chain :=
  ⟨⟨65816194834, 69657034752⟩, 17,
    [⟨⟨58503284299, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨54784967572, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1926033931, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨428007538, 452984832⟩, true, 24, 24⟩,
     ⟨⟨36523312372, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r55793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65816194834 69657034752 :=
  path (face J) hinv route11r55793 (by decide +kernel)

/-- Row (2,11), `t = 55884 + 59049z`: buyer `65923542802 + 69657034752z`. -/
def route11r55884 : Chain :=
  ⟨⟨65923542802, 69657034752⟩, 17,
    [⟨⟨55622989234, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨15433403707, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨228901195, 241864704⟩, false, 12, 12⟩,
     ⟨⟨36582882868, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r55884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65923542802 69657034752 :=
  path (face J) hinv route11r55884 (by decide +kernel)

/-- Row (2,11), `t = 55932 + 59049z`: buyer `65980165906 + 69657034752z`. -/
def route11r55932 : Chain :=
  ⟨⟨65980165906, 69657034752⟩, 17,
    [⟨⟨15446659771, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1221854923, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨18307152370, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4576788082, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨52132476763, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r55932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65980165906 69657034752 :=
  path (face J) hinv route11r55932 (by decide +kernel)

/-- Row (2,11), `t = 55972 + 59049z`: buyer `66027351826 + 69657034752z`. -/
def route11r55972 : Chain :=
  ⟨⟨66027351826, 69657034752⟩, 17,
    [⟨⟨18320244724, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨52169759380, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨46373119435, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨54960734251, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r55972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66027351826 69657034752 :=
  path (face J) hinv route11r55972 (by decide +kernel)

/-- Row (2,11), `t = 55977 + 59049z`: buyer `66033250066 + 69657034752z`. -/
def route11r55977 : Chain :=
  ⟨⟨66033250066, 69657034752⟩, 17,
    [⟨⟨34782946507, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7729543666, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨7729543675, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨36643762603, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r55977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66033250066 69657034752 :=
  path (face J) hinv route11r55977 (by decide +kernel)

/-- Row (2,11), `t = 56013 + 59049z`: buyer `66075717394 + 69657034752z`. -/
def route11r56013 : Chain :=
  ⟨⟨66075717394, 69657034752⟩, 17,
    [⟨⟨20625372523, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨36667328914, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7734514699, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨52207974235, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r56013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66075717394 69657034752 :=
  path (face J) hinv route11r56013 (by decide +kernel)

/-- Row (2,11), `t = 56014 + 59049z`: buyer `66076897042 + 69657034752z`. -/
def route11r56014 : Chain :=
  ⟨⟨66076897042, 69657034752⟩, 17,
    [⟨⟨36667983547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1718811730, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨7734652786, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨41251481524, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r56014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66076897042 69657034752 :=
  path (face J) hinv route11r56014 (by decide +kernel)

/-- Row (2,11), `t = 56026 + 59049z`: buyer `66091052818 + 69657034752z`. -/
def route11r56026 : Chain :=
  ⟨⟨66091052818, 69657034752⟩, 17,
    [⟨⟨55013758507, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨203984731, 214990848⟩, true, 15, 15⟩,
     ⟨⟨36675839026, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66091052818 69657034752 :=
  path (face J) hinv route11r56026 (by decide +kernel)

/-- Row (2,11), `t = 56066 + 59049z`: buyer `66138238738 + 69657034752z`. -/
def route11r56066 : Chain :=
  ⟨⟨66138238738, 69657034752⟩, 17,
    [⟨⟨5511519892, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨4587752971, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨26128687051, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨30967332724, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨36702023860, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66138238738 69657034752 :=
  path (face J) hinv route11r56066 (by decide +kernel)

/-- Row (2,11), `t = 56105 + 59049z`: buyer `66184245010 + 69657034752z`. -/
def route11r56105 : Chain :=
  ⟨⟨66184245010, 69657034752⟩, 17,
    [⟨⟨5515353748, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨18363777076, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23241655819, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9181888372, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14707610002, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r56105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66184245010 69657034752 :=
  path (face J) hinv route11r56105 (by decide +kernel)

/-- Row (2,11), `t = 56107 + 59049z`: buyer `66186604306 + 69657034752z`. -/
def route11r56107 : Chain :=
  ⟨⟨66186604306, 69657034752⟩, 17,
    [⟨⟨61979956786, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨36728863291, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨204279643, 214990848⟩, true, 15, 15⟩,
     ⟨⟨5164996402, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨41319971227, 43486543872⟩, true, 29, 29⟩], 17⟩

theorem row11r56107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66186604306 69657034752 :=
  path (face J) hinv route11r56107 (by decide +kernel)

/-- Row (2,11), `t = 56248 + 59049z`: buyer `66352934674 + 69657034752z`. -/
def route11r56248 : Chain :=
  ⟨⟨66352934674, 69657034752⟩, 17,
    [⟨⟨17475670027, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨41423810482, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨36821164852, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66352934674 69657034752 :=
  path (face J) hinv route11r56248 (by decide +kernel)

/-- Row (2,11), `t = 56296 + 59049z`: buyer `66409557778 + 69657034752z`. -/
def route11r56296 : Chain :=
  ⟨⟨66409557778, 69657034752⟩, 17,
    [⟨⟨55278879922, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨34981166251, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨46641555019, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2459613259, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨18426293362, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨36852586651, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66409557778 69657034752 :=
  path (face J) hinv route11r56296 (by decide +kernel)

/-- Row (2,11), `t = 56299 + 59049z`: buyer `66413096722 + 69657034752z`. -/
def route11r56299 : Chain :=
  ⟨⟨66413096722, 69657034752⟩, 17,
    [⟨⟨56036050354, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨9213637627, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨36854550514, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66413096722 69657034752 :=
  path (face J) hinv route11r56299 (by decide +kernel)

/-- Row (2,11), `t = 56430 + 59049z`: buyer `66567630610 + 69657034752z`. -/
def route11r56430 : Chain :=
  ⟨⟨66567630610, 69657034752⟩, 17,
    [⟨⟨35064430939, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4617538219, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨36940305844, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66567630610 69657034752 :=
  path (face J) hinv route11r56430 (by decide +kernel)

/-- Row (2,11), `t = 56481 + 59049z`: buyer `66627792658 + 69657034752z`. -/
def route11r56481 : Chain :=
  ⟨⟨66627792658, 69657034752⟩, 17,
    [⟨⟨9243422866, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨36973691506, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66627792658 69657034752 :=
  path (face J) hinv route11r56481 (by decide +kernel)

/-- Row (2,11), `t = 56521 + 59049z`: buyer `66674978578 + 69657034752z`. -/
def route11r56521 : Chain :=
  ⟨⟨66674978578, 69657034752⟩, 17,
    [⟨⟨56257013170, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨36999876331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨433592299, 452984832⟩, false, 24, 24⟩,
     ⟨⟨13874953627, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r56521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66674978578 69657034752 :=
  path (face J) hinv route11r56521 (by decide +kernel)

/-- Row (2,11), `t = 56527 + 59049z`: buyer `66682056466 + 69657034752z`. -/
def route11r56527 : Chain :=
  ⟨⟨66682056466, 69657034752⟩, 17,
    [⟨⟨52687056916, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6938213266, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨55505706418, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4625475508, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r56527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66682056466 69657034752 :=
  path (face J) hinv route11r56527 (by decide +kernel)

/-- Row (2,11), `t = 57067 + 59049z`: buyer `67319066386 + 69657034752z`. -/
def route11r57067 : Chain :=
  ⟨⟨67319066386, 69657034752⟩, 17,
    [⟨⟨37357299316, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5253370219, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨14008987243, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r57067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67319066386 69657034752 :=
  path (face J) hinv route11r57067 (by decide +kernel)

/-- Row (2,11), `t = 57121 + 59049z`: buyer `67382767378 + 69657034752z`. -/
def route11r57121 : Chain :=
  ⟨⟨67382767378, 69657034752⟩, 17,
    [⟨⟨14022243307, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨56088973234, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨21033365140, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨37392648850, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5258341243, 5435817984⟩, false, 26, 26⟩], 17⟩

theorem row11r57121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67382767378 69657034752 :=
  path (face J) hinv route11r57121 (by decide +kernel)

/-- Row (2,11), `t = 57214 + 59049z`: buyer `67492474642 + 69657034752z`. -/
def route11r57214 : Chain :=
  ⟨⟨67492474642, 69657034752⟩, 17,
    [⟨⟨23701061035, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨37453528594, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4443948946, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨19997770258, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨35551591579, 36691771392⟩, true, 24, 24⟩], 17⟩

theorem row11r57214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67492474642 69657034752 :=
  path (face J) hinv route11r57214 (by decide +kernel)

/-- Row (2,11), `t = 57256 + 59049z`: buyer `67542019858 + 69657034752z`. -/
def route11r57256 : Chain :=
  ⟨⟨67542019858, 69657034752⟩, 17,
    [⟨⟨18740511316, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨56221534324, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨28110766987, 28991029248⟩, true, 30, 30⟩], 17⟩

theorem row11r57256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67542019858 69657034752 :=
  path (face J) hinv route11r57256 (by decide +kernel)

/-- Row (2,11), `t = 57349 + 59049z`: buyer `67651727122 + 69657034752z`. -/
def route11r57349 : Chain :=
  ⟨⟨67651727122, 69657034752⟩, 17,
    [⟨⟨18770951179, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9385475572, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨63351960283, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r57349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67651727122 69657034752 :=
  path (face J) hinv route11r57349 (by decide +kernel)

/-- Row (2,11), `t = 57381 + 59049z`: buyer `67689475858 + 69657034752z`. -/
def route11r57381 : Chain :=
  ⟨⟨67689475858, 69657034752⟩, 17,
    [⟨⟨37562850235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3521517211, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨42258206539, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r57381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67689475858 69657034752 :=
  path (face J) hinv route11r57381 (by decide +kernel)

/-- Row (2,11), `t = 57388 + 59049z`: buyer `67697733394 + 69657034752z`. -/
def route11r57388 : Chain :=
  ⟨⟨67697733394, 69657034752⟩, 17,
    [⟨⟨26744783563, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨37567432603, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r57388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67697733394 69657034752 :=
  path (face J) hinv route11r57388 (by decide +kernel)

/-- Row (2,11), `t = 57446 + 59049z`: buyer `67766152978 + 69657034752z`. -/
def route11r57446 : Chain :=
  ⟨⟨67766152978, 69657034752⟩, 17,
    [⟨⟨5647179412, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨18802700308, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5288259412, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨21153037771, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨15059145106, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r57446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67766152978 69657034752 :=
  path (face J) hinv route11r57446 (by decide +kernel)

/-- Row (2,11), `t = 57699 + 59049z`: buyer `68064603922 + 69657034752z`. -/
def route11r57699 : Chain :=
  ⟨⟨68064603922, 69657034752⟩, 17,
    [⟨⟨63738595675, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3190528306, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨17926480018, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨18885509803, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨56656529524, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r57699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68064603922 69657034752 :=
  path (face J) hinv route11r57699 (by decide +kernel)

/-- Row (2,11), `t = 57804 + 59049z`: buyer `68188466962 + 69657034752z`. -/
def route11r57804 : Chain :=
  ⟨⟨68188466962, 69657034752⟩, 17,
    [⟨⟨18919877419, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨31927293172, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r57804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68188466962 69657034752 :=
  path (face J) hinv route11r57804 (by decide +kernel)

/-- Row (2,11), `t = 58200 + 59049z`: buyer `68655607570 + 69657034752z`. -/
def route11r58200 : Chain :=
  ⟨⟨68655607570, 69657034752⟩, 17,
    [⟨⟨48219027499, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1271400139, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨9524746171, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8036504587, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨54246405979, 55037657088⟩, true, 23, 23⟩], 17⟩

theorem row11r58200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68655607570 69657034752 :=
  path (face J) hinv route11r58200 (by decide +kernel)

/-- Row (2,11), `t = 58292 + 59049z`: buyer `68764135186 + 69657034752z`. -/
def route11r58292 : Chain :=
  ⟨⟨68764135186, 69657034752⟩, 17,
    [⟨⟨5730344596, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨19079604955, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨61123675924, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨19079604532, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15280918930, 15479341056⟩, false, 18, 18⟩], 17⟩

theorem row11r58292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68764135186 69657034752 :=
  path (face J) hinv route11r58292 (by decide +kernel)

/-- Row (2,11), `t = 58380 + 59049z`: buyer `68867944210 + 69657034752z`. -/
def route11r58380 : Chain :=
  ⟨⟨68867944210, 69657034752⟩, 17,
    [⟨⟨58107327922, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨9554204116, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14331306196, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨30607975252, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6046019803, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨18138059380, 18345885696⟩, false, 23, 23⟩], 17⟩

theorem row11r58380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68867944210 69657034752 :=
  path (face J) hinv route11r58380 (by decide +kernel)

/-- Row (2,11), `t = 58708 + 59049z`: buyer `69254868754 + 69657034752z`. -/
def route11r58708 : Chain :=
  ⟨⟨69254868754, 69657034752⟩, 17,
    [⟨⟨19215766036, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨28823649076, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨48639907819, 48922361856⟩, true, 26, 26⟩], 17⟩

theorem row11r58708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69254868754 69657034752 :=
  path (face J) hinv route11r58708 (by decide +kernel)

/-- Row (2,11), `t = 58746 + 59049z`: buyer `69299695378 + 69657034752z`. -/
def route11r58746 : Chain :=
  ⟨⟨69299695378, 69657034752⟩, 17,
    [⟨⟨38456407666, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3422207179, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨1520980939, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨64895187988, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r58746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69299695378 69657034752 :=
  path (face J) hinv route11r58746 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row11
