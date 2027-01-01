import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,13): 511 new classes

Formalizes the 511 new exact face-price Bottom-helper paths of
n-bd17ffb634 on row (2,13) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 511 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 3816 mod-19683 classes,
whose 11448 lifts are excluded; parents t=6393, 13775, 18878 mod 19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,13), `t = 43 + 59049z`: buyer `207122194 + 278628139008z`. -/
def route13r43 : Chain :=
  ⟨⟨207122194, 278628139008⟩, 19,
    [⟨⟨109101403, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64652500, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨129305458, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨57469051, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207122194 278628139008 :=
  path (face J) hinv route13r43 (by decide +kernel)

/-- Row (2,13), `t = 200 + 59049z`: buyer `947941138 + 278628139008z`. -/
def route13r200 : Chain :=
  ⟨⟨947941138, 278628139008⟩, 19,
    [⟨⟨263019988, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨374494996, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨210653659, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨93623851, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨295897492, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 947941138 278628139008 :=
  path (face J) hinv route13r200 (by decide +kernel)

/-- Row (2,13), `t = 347 + 59049z`: buyer `1641574162 + 278628139008z`. -/
def route13r347 : Chain :=
  ⟨⟨1641574162, 278628139008⟩, 19,
    [⟨⟨288232498, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5066587, 859963392⟩, true, 17, 17⟩,
     ⟨⟨227739259, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1641574162 278628139008 :=
  path (face J) hinv route13r347 (by decide +kernel)

/-- Row (2,13), `t = 505 + 59049z`: buyer `2387111698 + 278628139008z`. -/
def route13r505 : Chain :=
  ⟨⟨2387111698, 278628139008⟩, 19,
    [⟨⟨1324677403, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2387111698 278628139008 :=
  path (face J) hinv route13r505 (by decide +kernel)

/-- Row (2,13), `t = 687 + 59049z`: buyer `3245895442 + 278628139008z`. -/
def route13r687 : Chain :=
  ⟨⟨3245895442, 278628139008⟩, 19,
    [⟨⟨2885240395, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨1801241371, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3245895442 278628139008 :=
  path (face J) hinv route13r687 (by decide +kernel)

/-- Row (2,13), `t = 766 + 59049z`: buyer `3618664210 + 278628139008z`. -/
def route13r766 : Chain :=
  ⟨⟨3618664210, 278628139008⟩, 19,
    [⟨⟨2008101547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2008101556, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3618664210 278628139008 :=
  path (face J) hinv route13r766 (by decide +kernel)

/-- Row (2,13), `t = 869 + 59049z`: buyer `4104679186 + 278628139008z`. -/
def route13r869 : Chain :=
  ⟨⟨4104679186, 278628139008⟩, 19,
    [⟨⟨2277805339, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4104679186 278628139008 :=
  path (face J) hinv route13r869 (by decide +kernel)

/-- Row (2,13), `t = 1061 + 59049z`: buyer `5010648850 + 278628139008z`. -/
def route13r1061 : Chain :=
  ⟨⟨5010648850, 278628139008⟩, 19,
    [⟨⟨2780554132, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨695138482, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4170831211, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r1061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5010648850 278628139008 :=
  path (face J) hinv route13r1061 (by decide +kernel)

/-- Row (2,13), `t = 1130 + 59049z`: buyer `5336231698 + 278628139008z`. -/
def route13r1130 : Chain :=
  ⟨⟨5336231698, 278628139008⟩, 19,
    [⟨⟨1405427275, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨416422900, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨555230539, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2961229492, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r1130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5336231698 278628139008 :=
  path (face J) hinv route13r1130 (by decide +kernel)

/-- Row (2,13), `t = 1142 + 59049z`: buyer `5392854802 + 278628139008z`. -/
def route13r1142 : Chain :=
  ⟨⟨5392854802, 278628139008⟩, 19,
    [⟨⟨2992651291, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r1142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5392854802 278628139008 :=
  path (face J) hinv route13r1142 (by decide +kernel)

/-- Row (2,13), `t = 1319 + 59049z`: buyer `6228045586 + 278628139008z`. -/
def route13r1319 : Chain :=
  ⟨⟨6228045586, 278628139008⟩, 19,
    [⟨⟨3888138187, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1728061426, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨432015355, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r1319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6228045586 278628139008 :=
  path (face J) hinv route13r1319 (by decide +kernel)

/-- Row (2,13), `t = 1455 + 59049z`: buyer `6869774098 + 278628139008z`. -/
def route13r1455 : Chain :=
  ⟨⟨6869774098, 278628139008⟩, 19,
    [⟨⟨5718354859, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨238264786, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3812236651, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6433149259, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5718354868, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r1455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6869774098 278628139008 :=
  path (face J) hinv route13r1455 (by decide +kernel)

/-- Row (2,13), `t = 1532 + 59049z`: buyer `7233105682 + 278628139008z`. -/
def route13r1532 : Chain :=
  ⟨⟨7233105682, 278628139008⟩, 19,
    [⟨⟨1003464946, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨476253874, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1428761620, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨6020789716, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨4515592267, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r1532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7233105682 278628139008 :=
  path (face J) hinv route13r1532 (by decide +kernel)

/-- Row (2,13), `t = 1544 + 59049z`: buyer `7289728786 + 278628139008z`. -/
def route13r1544 : Chain :=
  ⟨⟨7289728786, 278628139008⟩, 19,
    [⟨⟨3839857138, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2022640795, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7289728786 278628139008 :=
  path (face J) hinv route13r1544 (by decide +kernel)

/-- Row (2,13), `t = 1817 + 59049z`: buyer `8577904402 + 278628139008z`. -/
def route13r1817 : Chain :=
  ⟨⟨8577904402, 278628139008⟩, 19,
    [⟨⟨8032715227, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨2380063771, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8577904402 278628139008 :=
  path (face J) hinv route13r1817 (by decide +kernel)

/-- Row (2,13), `t = 1949 + 59049z`: buyer `9200758546 + 278628139008z`. -/
def route13r1949 : Chain :=
  ⟨⟨9200758546, 278628139008⟩, 19,
    [⟨⟨2871994123, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2871994132, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5105767348, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r1949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9200758546 278628139008 :=
  path (face J) hinv route13r1949 (by decide +kernel)

/-- Row (2,13), `t = 1955 + 59049z`: buyer `9229070098 + 278628139008z`. -/
def route13r1955 : Chain :=
  ⟨⟨9229070098, 278628139008⟩, 19,
    [⟨⟨7682217364, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨2560739122, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r1955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9229070098 278628139008 :=
  path (face J) hinv route13r1955 (by decide +kernel)

/-- Row (2,13), `t = 1975 + 59049z`: buyer `9323441938 + 278628139008z`. -/
def route13r1975 : Chain :=
  ⟨⟨9323441938, 278628139008⟩, 19,
    [⟨⟨2586923947, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2071875979, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨323365492, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2586923956, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r1975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9323441938 278628139008 :=
  path (face J) hinv route13r1975 (by decide +kernel)

/-- Row (2,13), `t = 2066 + 59049z`: buyer `9752833810 + 278628139008z`. -/
def route13r2066 : Chain :=
  ⟨⟨9752833810, 278628139008⟩, 19,
    [⟨⟨5779457074, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨3762667, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2706064948, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r2066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9752833810 278628139008 :=
  path (face J) hinv route13r2066 (by decide +kernel)

/-- Row (2,13), `t = 2108 + 59049z`: buyer `9951014674 + 278628139008z`. -/
def route13r2108 : Chain :=
  ⟨⟨9951014674, 278628139008⟩, 19,
    [⟨⟨5522106187, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5522106196, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r2108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9951014674 278628139008 :=
  path (face J) hinv route13r2108 (by decide +kernel)

/-- Row (2,13), `t = 2111 + 59049z`: buyer `9965170450 + 278628139008z`. -/
def route13r2111 : Chain :=
  ⟨⟨9965170450, 278628139008⟩, 19,
    [⟨⟨8408112562, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨2764980820, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2764980658, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1749714427, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r2111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9965170450 278628139008 :=
  path (face J) hinv route13r2111 (by decide +kernel)

/-- Row (2,13), `t = 2137 + 59049z`: buyer `10087853842 + 278628139008z`. -/
def route13r2137 : Chain :=
  ⟨⟨10087853842, 278628139008⟩, 19,
    [⟨⟨8511626674, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨590418514, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2799021106, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r2137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10087853842 278628139008 :=
  path (face J) hinv route13r2137 (by decide +kernel)

/-- Row (2,13), `t = 2199 + 59049z`: buyer `10380406546 + 278628139008z`. -/
def route13r2199 : Chain :=
  ⟨⟨10380406546, 278628139008⟩, 19,
    [⟨⟨9227028043, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨5760388018, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5760388180, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r2199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10380406546 278628139008 :=
  path (face J) hinv route13r2199 (by decide +kernel)

/-- Row (2,13), `t = 2495 + 59049z`: buyer `11777109778 + 278628139008z`. -/
def route13r2495 : Chain :=
  ⟨⟨11777109778, 278628139008⟩, 19,
    [⟨⟨6535459243, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨1378573435, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r2495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11777109778 278628139008 :=
  path (face J) hinv route13r2495 (by decide +kernel)

/-- Row (2,13), `t = 2563 + 59049z`: buyer `12097974034 + 278628139008z`. -/
def route13r2563 : Chain :=
  ⟨⟨12097974034, 278628139008⟩, 19,
    [⟨⟨10207665586, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨6713516107, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6713516116, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r2563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12097974034 278628139008 :=
  path (face J) hinv route13r2563 (by decide +kernel)

/-- Row (2,13), `t = 2572 + 59049z`: buyer `12140441362 + 278628139008z`. -/
def route13r2572 : Chain :=
  ⟨⟨12140441362, 278628139008⟩, 19,
    [⟨⟨1684270612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨56205748, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨3197482516, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨5684413330, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r2572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12140441362 278628139008 :=
  path (face J) hinv route13r2572 (by decide +kernel)

/-- Row (2,13), `t = 2704 + 59049z`: buyer `12763295506 + 278628139008z`. -/
def route13r2704 : Chain :=
  ⟨⟨12763295506, 278628139008⟩, 19,
    [⟨⟨3541361131, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r2704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12763295506 278628139008 :=
  path (face J) hinv route13r2704 (by decide +kernel)

/-- Row (2,13), `t = 3030 + 59049z`: buyer `14301556498 + 278628139008z`. -/
def route13r3030 : Chain :=
  ⟨⟨14301556498, 278628139008⟩, 19,
    [⟨⟨7936347835, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5022220114, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r3030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14301556498 278628139008 :=
  path (face J) hinv route13r3030 (by decide +kernel)

/-- Row (2,13), `t = 3313 + 59049z`: buyer `15636918034 + 278628139008z`. -/
def route13r3313 : Chain :=
  ⟨⟨15636918034, 278628139008⟩, 19,
    [⟨⟨13193649586, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨3298412395, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨8677378612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4524571, 80621568⟩, false, 12, 12⟩,
     ⟨⟨4118365243, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r3313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15636918034 278628139008 :=
  path (face J) hinv route13r3313 (by decide +kernel)

/-- Row (2,13), `t = 3314 + 59049z`: buyer `15641636626 + 278628139008z`. -/
def route13r3314 : Chain :=
  ⟨⟨15641636626, 278628139008⟩, 19,
    [⟨⟨8679997099, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r3314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15641636626 278628139008 :=
  path (face J) hinv route13r3314 (by decide +kernel)

/-- Row (2,13), `t = 3359 + 59049z`: buyer `15853973266 + 278628139008z`. -/
def route13r3359 : Chain :=
  ⟨⟨15853973266, 278628139008⟩, 19,
    [⟨⟨8797828843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4175532091, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6263297812, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨8797828852, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r3359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15853973266 278628139008 :=
  path (face J) hinv route13r3359 (by decide +kernel)

/-- Row (2,13), `t = 3622 + 59049z`: buyer `17094962962 + 278628139008z`. -/
def route13r3622 : Chain :=
  ⟨⟨17094962962, 278628139008⟩, 19,
    [⟨⟨6003169426, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨750396178, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨9486489970, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r3622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17094962962 278628139008 :=
  path (face J) hinv route13r3622 (by decide +kernel)

/-- Row (2,13), `t = 3713 + 59049z`: buyer `17524354834 + 278628139008z`. -/
def route13r3713 : Chain :=
  ⟨⟨17524354834, 278628139008⟩, 19,
    [⟨⟨10384802866, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨911697355, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2596200724, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9724771954, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r3713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17524354834 278628139008 :=
  path (face J) hinv route13r3713 (by decide +kernel)

/-- Row (2,13), `t = 3773 + 59049z`: buyer `17807470354 + 278628139008z`. -/
def route13r3773 : Chain :=
  ⟨⟨17807470354, 278628139008⟩, 19,
    [⟨⟨4940940475, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r3773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17807470354 278628139008 :=
  path (face J) hinv route13r3773 (by decide +kernel)

/-- Row (2,13), `t = 3826 + 59049z`: buyer `18057555730 + 278628139008z`. -/
def route13r3826 : Chain :=
  ⟨⟨18057555730, 278628139008⟩, 19,
    [⟨⟨3566924587, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10020660571, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r3826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18057555730 278628139008 :=
  path (face J) hinv route13r3826 (by decide +kernel)

/-- Row (2,13), `t = 3917 + 59049z`: buyer `18486947602 + 278628139008z`. -/
def route13r3917 : Chain :=
  ⟨⟨18486947602, 278628139008⟩, 19,
    [⟨⟨10258942555, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r3917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18486947602 278628139008 :=
  path (face J) hinv route13r3917 (by decide +kernel)

/-- Row (2,13), `t = 3957 + 59049z`: buyer `18675691282 + 278628139008z`. -/
def route13r3957 : Chain :=
  ⟨⟨18675691282, 278628139008⟩, 19,
    [⟨⟨2186089147, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15545522836, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨5181840946, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8744356594, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r3957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18675691282 278628139008 :=
  path (face J) hinv route13r3957 (by decide +kernel)

/-- Row (2,13), `t = 4008 + 59049z`: buyer `18916339474 + 278628139008z`. -/
def route13r4008 : Chain :=
  ⟨⟨18916339474, 278628139008⟩, 19,
    [⟨⟨10497224539, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r4008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18916339474 278628139008 :=
  path (face J) hinv route13r4008 (by decide +kernel)

/-- Row (2,13), `t = 4042 + 59049z`: buyer `19076771602 + 278628139008z`. -/
def route13r4042 : Chain :=
  ⟨⟨19076771602, 278628139008⟩, 19,
    [⟨⟨10586252971, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5024334907, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r4042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19076771602 278628139008 :=
  path (face J) hinv route13r4042 (by decide +kernel)

/-- Row (2,13), `t = 4069 + 59049z`: buyer `19204173586 + 278628139008z`. -/
def route13r4069 : Chain :=
  ⟨⟨19204173586, 278628139008⟩, 19,
    [⟨⟨16203521458, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨11989071019, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1498633876, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5328476011, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19204173586 278628139008 :=
  path (face J) hinv route13r4069 (by decide +kernel)

/-- Row (2,13), `t = 4251 + 59049z`: buyer `20062957330 + 278628139008z`. -/
def route13r4251 : Chain :=
  ⟨⟨20062957330, 278628139008⟩, 19,
    [⟨⟨4696952059, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5566757995, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20062957330 278628139008 :=
  path (face J) hinv route13r4251 (by decide +kernel)

/-- Row (2,13), `t = 4259 + 59049z`: buyer `20100706066 + 278628139008z`. -/
def route13r4259 : Chain :=
  ⟨⟨20100706066, 278628139008⟩, 19,
    [⟨⟨2788615963, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r4259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20100706066 278628139008 :=
  path (face J) hinv route13r4259 (by decide +kernel)

/-- Row (2,13), `t = 4393 + 59049z`: buyer `20732997394 + 278628139008z`. -/
def route13r4393 : Chain :=
  ⟨⟨20732997394, 278628139008⟩, 19,
    [⟨⟨4095406891, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨20247067, 272097792⟩, false, 9, 9⟩,
     ⟨⟨6471753940, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2876335156, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20732997394 278628139008 :=
  path (face J) hinv route13r4393 (by decide +kernel)

/-- Row (2,13), `t = 4406 + 59049z`: buyer `20794339090 + 278628139008z`. -/
def route13r4406 : Chain :=
  ⟨⟨20794339090, 278628139008⟩, 19,
    [⟨⟨4107523771, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨11539380907, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r4406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20794339090 278628139008 :=
  path (face J) hinv route13r4406 (by decide +kernel)

/-- Row (2,13), `t = 4484 + 59049z`: buyer `21162389266 + 278628139008z`. -/
def route13r4484 : Chain :=
  ⟨⟨21162389266, 278628139008⟩, 19,
    [⟨⟨17855765938, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨2786816692, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2935905652, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21162389266 278628139008 :=
  path (face J) hinv route13r4484 (by decide +kernel)

/-- Row (2,13), `t = 4568 + 59049z`: buyer `21558750994 + 278628139008z`. -/
def route13r4568 : Chain :=
  ⟨⟨21558750994, 278628139008⟩, 19,
    [⟨⟨4258518715, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4486340539, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨5981787604, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21558750994 278628139008 :=
  path (face J) hinv route13r4568 (by decide +kernel)

/-- Row (2,13), `t = 4575 + 59049z`: buyer `21591781138 + 278628139008z`. -/
def route13r4575 : Chain :=
  ⟨⟨21591781138, 278628139008⟩, 19,
    [⟨⟨19192694347, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨5054866066, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2995476148, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21591781138 278628139008 :=
  path (face J) hinv route13r4575 (by decide +kernel)

/-- Row (2,13), `t = 4610 + 59049z`: buyer `21756931858 + 278628139008z`. -/
def route13r4610 : Chain :=
  ⟨⟨21756931858, 278628139008⟩, 19,
    [⟨⟨3820147156, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6036775858, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12073551508, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r4610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21756931858 278628139008 :=
  path (face J) hinv route13r4610 (by decide +kernel)

/-- Row (2,13), `t = 4679 + 59049z`: buyer `22082514706 + 278628139008z`. -/
def route13r4679 : Chain :=
  ⟨⟨22082514706, 278628139008⟩, 19,
    [⟨⟨1531778356, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1723250674, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨12254226859, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r4679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22082514706 278628139008 :=
  path (face J) hinv route13r4679 (by decide +kernel)

/-- Row (2,13), `t = 4792 + 59049z`: buyer `22615715602 + 278628139008z`. -/
def route13r4792 : Chain :=
  ⟨⟨22615715602, 278628139008⟩, 19,
    [⟨⟨7059439954, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14118879538, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨4467301876, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12550115476, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r4792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22615715602 278628139008 :=
  path (face J) hinv route13r4792 (by decide +kernel)

/-- Row (2,13), `t = 5008 + 59049z`: buyer `23634931474 + 278628139008z`. -/
def route13r5008 : Chain :=
  ⟨⟨23634931474, 278628139008⟩, 19,
    [⟨⟨13115707867, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2074946068, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨230549554, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨22132757044, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r5008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23634931474 278628139008 :=
  path (face J) hinv route13r5008 (by decide +kernel)

/-- Row (2,13), `t = 5237 + 59049z`: buyer `24715489042 + 278628139008z`. -/
def route13r5237 : Chain :=
  ⟨⟨24715489042, 278628139008⟩, 19,
    [⟨⟨19528287634, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨13715340562, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r5237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24715489042 278628139008 :=
  path (face J) hinv route13r5237 (by decide +kernel)

/-- Row (2,13), `t = 5261 + 59049z`: buyer `24828735250 + 278628139008z`. -/
def route13r5261 : Chain :=
  ⟨⟨24828735250, 278628139008⟩, 19,
    [⟨⟨6539255371, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6889092148, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6889092427, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20667276244, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r5261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24828735250 278628139008 :=
  path (face J) hinv route13r5261 (by decide +kernel)

/-- Row (2,13), `t = 5315 + 59049z`: buyer `25083539218 + 278628139008z`. -/
def route13r5315 : Chain :=
  ⟨⟨25083539218, 278628139008⟩, 19,
    [⟨⟨13919582251, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10439686747, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨108746731, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨23489295067, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r5315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25083539218 278628139008 :=
  path (face J) hinv route13r5315 (by decide +kernel)

/-- Row (2,13), `t = 5593 + 59049z`: buyer `26395307794 + 278628139008z`. -/
def route13r5593 : Chain :=
  ⟨⟨26395307794, 278628139008⟩, 19,
    [⟨⟨1830940075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7323760315, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r5593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26395307794 278628139008 :=
  path (face J) hinv route13r5593 (by decide +kernel)

/-- Row (2,13), `t = 5929 + 59049z`: buyer `27980754706 + 278628139008z`. -/
def route13r5929 : Chain :=
  ⟨⟨27980754706, 278628139008⟩, 19,
    [⟨⟨15527331019, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17468247412, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r5929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27980754706 278628139008 :=
  path (face J) hinv route13r5929 (by decide +kernel)

/-- Row (2,13), `t = 6328 + 59049z`: buyer `29863472914 + 278628139008z`. -/
def route13r6328 : Chain :=
  ⟨⟨29863472914, 278628139008⟩, 19,
    [⟨⟨16572105883, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r6328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29863472914 278628139008 :=
  path (face J) hinv route13r6328 (by decide +kernel)

/-- Row (2,13), `t = 6342 + 59049z`: buyer `29929533202 + 278628139008z`. -/
def route13r6342 : Chain :=
  ⟨⟨29929533202, 278628139008⟩, 19,
    [⟨⟨8304382324, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨259511851, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨6228286507, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨21020467762, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r6342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29929533202 278628139008 :=
  path (face J) hinv route13r6342 (by decide +kernel)

/-- Row (2,13), `t = 6393 + 59049z`: buyer `30170181394 + 278628139008z`. -/
def route13r6393 : Chain :=
  ⟨⟨30170181394, 278628139008⟩, 19,
    [⟨⟨26817939019, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨9417547540, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16742307250, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨93117844, 859963392⟩, false, 17, 17⟩,
     ⟨⟨28252643572, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r6393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30170181394 278628139008 :=
  path (face J) hinv route13r6393 (by decide +kernel)

/-- Row (2,13), `t = 6419 + 59049z`: buyer `30292864786 + 278628139008z`. -/
def route13r6419 : Chain :=
  ⟨⟨30292864786, 278628139008⟩, 19,
    [⟨⟨16810387867, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r6419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30292864786 278628139008 :=
  path (face J) hinv route13r6419 (by decide +kernel)

/-- Row (2,13), `t = 6485 + 59049z`: buyer `30604291858 + 278628139008z`. -/
def route13r6485 : Chain :=
  ⟨⟨30604291858, 278628139008⟩, 19,
    [⟨⟨25822371250, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨4245801940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨796087828, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5373593083, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r6485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30604291858 278628139008 :=
  path (face J) hinv route13r6485 (by decide +kernel)

/-- Row (2,13), `t = 6510 + 59049z`: buyer `30722256658 + 278628139008z`. -/
def route13r6510 : Chain :=
  ⟨⟨30722256658, 278628139008⟩, 19,
    [⟨⟨27308672587, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨17048669851, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r6510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30722256658 278628139008 :=
  path (face J) hinv route13r6510 (by decide +kernel)

/-- Row (2,13), `t = 6589 + 59049z`: buyer `31095025426 + 278628139008z`. -/
def route13r6589 : Chain :=
  ⟨⟨31095025426, 278628139008⟩, 19,
    [⟨⟨26236427698, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨7279676731, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨107968843, 967458816⟩, false, 14, 14⟩,
     ⟨⟨17255530036, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r6589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31095025426 278628139008 :=
  path (face J) hinv route13r6589 (by decide +kernel)

/-- Row (2,13), `t = 6611 + 59049z`: buyer `31198834450 + 278628139008z`. -/
def route13r6611 : Chain :=
  ⟨⟨31198834450, 278628139008⟩, 19,
    [⟨⟨17313136660, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5477984722, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨25969705003, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r6611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31198834450 278628139008 :=
  path (face J) hinv route13r6611 (by decide +kernel)

/-- Row (2,13), `t = 6680 + 59049z`: buyer `31524417298 + 278628139008z`. -/
def route13r6680 : Chain :=
  ⟨⟨31524417298, 278628139008⟩, 19,
    [⟨⟨8302727188, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6560179570, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨17493812020, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r6680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31524417298 278628139008 :=
  path (face J) hinv route13r6680 (by decide +kernel)

/-- Row (2,13), `t = 6692 + 59049z`: buyer `31581040402 + 278628139008z`. -/
def route13r6692 : Chain :=
  ⟨⟨31581040402, 278628139008⟩, 19,
    [⟨⟨17525233810, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17525233819, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r6692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31581040402 278628139008 :=
  path (face J) hinv route13r6692 (by decide +kernel)

/-- Row (2,13), `t = 6965 + 59049z`: buyer `32869216018 + 278628139008z`. -/
def route13r6965 : Chain :=
  ⟨⟨32869216018, 278628139008⟩, 19,
    [⟨⟨12985369291, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18240079771, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r6965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32869216018 278628139008 :=
  path (face J) hinv route13r6965 (by decide +kernel)

/-- Row (2,13), `t = 7071 + 59049z`: buyer `33369386770 + 278628139008z`. -/
def route13r7071 : Chain :=
  ⟨⟨33369386770, 278628139008⟩, 19,
    [⟨⟨28155420082, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨9258819499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23436386866, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r7071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33369386770 278628139008 :=
  path (face J) hinv route13r7071 (by decide +kernel)

/-- Row (2,13), `t = 7367 + 59049z`: buyer `34766090002 + 278628139008z`. -/
def route13r7367 : Chain :=
  ⟨⟨34766090002, 278628139008⟩, 19,
    [⟨⟨6104334043, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1144562635, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1205794324, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9646355035, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r7367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34766090002 278628139008 :=
  path (face J) hinv route13r7367 (by decide +kernel)

/-- Row (2,13), `t = 7386 + 59049z`: buyer `34855743250 + 278628139008z`. -/
def route13r7386 : Chain :=
  ⟨⟨34855743250, 278628139008⟩, 19,
    [⟨⟨14506845940, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨19342461259, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨21760268914, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r7386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34855743250 278628139008 :=
  path (face J) hinv route13r7386 (by decide +kernel)

/-- Row (2,13), `t = 7454 + 59049z`: buyer `35176607506 + 278628139008z`. -/
def route13r7454 : Chain :=
  ⟨⟨35176607506, 278628139008⟩, 19,
    [⟨⟨19520518123, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r7454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35176607506 278628139008 :=
  path (face J) hinv route13r7454 (by decide +kernel)

/-- Row (2,13), `t = 7636 + 59049z`: buyer `36035391250 + 278628139008z`. -/
def route13r7636 : Chain :=
  ⟨⟨36035391250, 278628139008⟩, 19,
    [⟨⟨19997082091, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r7636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36035391250 278628139008 :=
  path (face J) hinv route13r7636 (by decide +kernel)

/-- Row (2,13), `t = 7798 + 59049z`: buyer `36799803154 + 278628139008z`. -/
def route13r7798 : Chain :=
  ⟨⟨36799803154, 278628139008⟩, 19,
    [⟨⟨10210638187, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8177734027, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨7269096916, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1276329844, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10210638196, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r7798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36799803154 278628139008 :=
  path (face J) hinv route13r7798 (by decide +kernel)

/-- Row (2,13), `t = 7823 + 59049z`: buyer `36917767954 + 278628139008z`. -/
def route13r7823 : Chain :=
  ⟨⟨36917767954, 278628139008⟩, 19,
    [⟨⟨31149366706, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨10243369234, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r7823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36917767954 278628139008 :=
  path (face J) hinv route13r7823 (by decide +kernel)

/-- Row (2,13), `t = 7840 + 59049z`: buyer `36997984018 + 278628139008z`. -/
def route13r7840 : Chain :=
  ⟨⟨36997984018, 278628139008⟩, 19,
    [⟨⟨9744325003, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨8661622258, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨20531252692, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r7840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36997984018 278628139008 :=
  path (face J) hinv route13r7840 (by decide +kernel)

/-- Row (2,13), `t = 7931 + 59049z`: buyer `37427375890 + 278628139008z`. -/
def route13r7931 : Chain :=
  ⟨⟨37427375890, 278628139008⟩, 19,
    [⟨⟨20769534667, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5192383627, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20769534676, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r7931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37427375890 278628139008 :=
  path (face J) hinv route13r7931 (by decide +kernel)

/-- Row (2,13), `t = 7943 + 59049z`: buyer `37483998994 + 278628139008z`. -/
def route13r7943 : Chain :=
  ⟨⟨37483998994, 278628139008⟩, 19,
    [⟨⟨20800956475, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6581552635, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r7943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37483998994 278628139008 :=
  path (face J) hinv route13r7943 (by decide +kernel)

/-- Row (2,13), `t = 8022 + 59049z`: buyer `37856767762 + 278628139008z`. -/
def route13r8022 : Chain :=
  ⟨⟨37856767762, 278628139008⟩, 19,
    [⟨⟨33650460235, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨10503908020, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3938965435, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨21007816660, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r8022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37856767762 278628139008 :=
  path (face J) hinv route13r8022 (by decide +kernel)

/-- Row (2,13), `t = 8051 + 59049z`: buyer `37993606930 + 278628139008z`. -/
def route13r8051 : Chain :=
  ⟨⟨37993606930, 278628139008⟩, 19,
    [⟨⟨7504910011, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10541876212, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1055377972, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨10541876347, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10541876338, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37993606930 278628139008 :=
  path (face J) hinv route13r8051 (by decide +kernel)

/-- Row (2,13), `t = 8324 + 59049z`: buyer `39281782546 + 278628139008z`. -/
def route13r8324 : Chain :=
  ⟨⟨39281782546, 278628139008⟩, 19,
    [⟨⟨2724824827, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16348948939, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨16348948948, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨10899299314, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39281782546 278628139008 :=
  path (face J) hinv route13r8324 (by decide +kernel)

/-- Row (2,13), `t = 8398 + 59049z`: buyer `39630958354 + 278628139008z`. -/
def route13r8398 : Chain :=
  ⟨⟨39630958354, 278628139008⟩, 19,
    [⟨⟨21992366386, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1957084372, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨37112118292, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r8398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39630958354 278628139008 :=
  path (face J) hinv route13r8398 (by decide +kernel)

/-- Row (2,13), `t = 8489 + 59049z`: buyer `40060350226 + 278628139008z`. -/
def route13r8489 : Chain :=
  ⟨⟨40060350226, 278628139008⟩, 19,
    [⟨⟨22230648370, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5275437067, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨22230648379, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r8489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40060350226 278628139008 :=
  path (face J) hinv route13r8489 (by decide +kernel)

/-- Row (2,13), `t = 8659 + 59049z`: buyer `40862510866 + 278628139008z`. -/
def route13r8659 : Chain :=
  ⟨⟨40862510866, 278628139008⟩, 19,
    [⟨⟨34477743538, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨22675790539, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10762142779, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r8659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40862510866 278628139008 :=
  path (face J) hinv route13r8659 (by decide +kernel)

/-- Row (2,13), `t = 8876 + 59049z`: buyer `41886445330 + 278628139008z`. -/
def route13r8876 : Chain :=
  ⟨⟨41886445330, 278628139008⟩, 19,
    [⟨⟨35341688242, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨2905500178, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23244001588, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23244001426, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r8876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41886445330 278628139008 :=
  path (face J) hinv route13r8876 (by decide +kernel)

/-- Row (2,13), `t = 8921 + 59049z`: buyer `42098781970 + 278628139008z`. -/
def route13r8921 : Chain :=
  ⟨⟨42098781970, 278628139008⟩, 19,
    [⟨⟨35520847282, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨9855773371, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2190171826, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨23361833179, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r8921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42098781970 278628139008 :=
  path (face J) hinv route13r8921 (by decide +kernel)

/-- Row (2,13), `t = 8944 + 59049z`: buyer `42207309586 + 278628139008z`. -/
def route13r8944 : Chain :=
  ⟨⟨42207309586, 278628139008⟩, 19,
    [⟨⟨5855514571, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8141842, 53747712⟩, false, 13, 13⟩,
     ⟨⟨3705442804, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨39524723380, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r8944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42207309586 278628139008 :=
  path (face J) hinv route13r8944 (by decide +kernel)

/-- Row (2,13), `t = 9143 + 59049z`: buyer `43146309394 + 278628139008z`. -/
def route13r9143 : Chain :=
  ⟨⟨43146309394, 278628139008⟩, 19,
    [⟨⟨36404698546, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨35914704715, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨1122334507, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨374111506, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨35914704724, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r9143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43146309394 278628139008 :=
  path (face J) hinv route13r9143 (by decide +kernel)

/-- Row (2,13), `t = 9416 + 59049z`: buyer `44434485010 + 278628139008z`. -/
def route13r9416 : Chain :=
  ⟨⟨44434485010, 278628139008⟩, 19,
    [⟨⟨3082247803, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6164495659, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12328991218, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨41610345355, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r9416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44434485010 278628139008 :=
  path (face J) hinv route13r9416 (by decide +kernel)

/-- Row (2,13), `t = 9536 + 59049z`: buyer `45000716050 + 278628139008z`. -/
def route13r9536 : Chain :=
  ⟨⟨45000716050, 278628139008⟩, 19,
    [⟨⟨37969354162, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨6243050107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24972200434, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r9536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45000716050 278628139008 :=
  path (face J) hinv route13r9536 (by decide +kernel)

/-- Row (2,13), `t = 9637 + 59049z`: buyer `45477293842 + 278628139008z`. -/
def route13r9637 : Chain :=
  ⟨⟨45477293842, 278628139008⟩, 19,
    [⟨⟨38371466674, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨10646718994, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨9463750219, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨25236667252, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r9637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45477293842 278628139008 :=
  path (face J) hinv route13r9637 (by decide +kernel)

/-- Row (2,13), `t = 9718 + 59049z`: buyer `45859499794 + 278628139008z`. -/
def route13r9718 : Chain :=
  ⟨⟨45859499794, 278628139008⟩, 19,
    [⟨⟨38693952946, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨6362191099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2684049355, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4026074059, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨25448764402, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r9718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45859499794 278628139008 :=
  path (face J) hinv route13r9718 (by decide +kernel)

/-- Row (2,13), `t = 9740 + 59049z`: buyer `45963308818 + 278628139008z`. -/
def route13r9740 : Chain :=
  ⟨⟨45963308818, 278628139008⟩, 19,
    [⟨⟨28694667403, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨189149419, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨25506371035, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r9740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45963308818 278628139008 :=
  path (face J) hinv route13r9740 (by decide +kernel)

/-- Row (2,13), `t = 9755 + 59049z`: buyer `46034087698 + 278628139008z`. -/
def route13r9755 : Chain :=
  ⟨⟨46034087698, 278628139008⟩, 19,
    [⟨⟨12772824139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16165605556, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r9755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46034087698 278628139008 :=
  path (face J) hinv route13r9755 (by decide +kernel)

/-- Row (2,13), `t = 10229 + 59049z`: buyer `48270700306 + 278628139008z`. -/
def route13r10229 : Chain :=
  ⟨⟨48270700306, 278628139008⟩, 19,
    [⟨⟨11300685211, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨794579419, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨8475513931, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨26786809387, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r10229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48270700306 278628139008 :=
  path (face J) hinv route13r10229 (by decide +kernel)

/-- Row (2,13), `t = 10307 + 59049z`: buyer `48638750482 + 278628139008z`. -/
def route13r10307 : Chain :=
  ⟨⟨48638750482, 278628139008⟩, 19,
    [⟨⟨7591233115, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨13495525588, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6747762772, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48638750482 278628139008 :=
  path (face J) hinv route13r10307 (by decide +kernel)

/-- Row (2,13), `t = 10391 + 59049z`: buyer `49035112210 + 278628139008z`. -/
def route13r10391 : Chain :=
  ⟨⟨49035112210, 278628139008⟩, 19,
    [⟨⟨14528922130, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨13605501835, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨30612379186, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨1362086452, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨13605501844, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49035112210 278628139008 :=
  path (face J) hinv route13r10391 (by decide +kernel)

/-- Row (2,13), `t = 10415 + 59049z`: buyer `49148358418 + 278628139008z`. -/
def route13r10415 : Chain :=
  ⟨⟨49148358418, 278628139008⟩, 19,
    [⟨⟨13636923643, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r10415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49148358418 278628139008 :=
  path (face J) hinv route13r10415 (by decide +kernel)

/-- Row (2,13), `t = 10433 + 59049z`: buyer `49233293074 + 278628139008z`. -/
def route13r10433 : Chain :=
  ⟨⟨49233293074, 278628139008⟩, 19,
    [⟨⟨27320979979, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1440754804, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨27320979988, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r10433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49233293074 278628139008 :=
  path (face J) hinv route13r10433 (by decide +kernel)

/-- Row (2,13), `t = 10767 + 59049z`: buyer `50809302802 + 278628139008z`. -/
def route13r10767 : Chain :=
  ⟨⟨50809302802, 278628139008⟩, 19,
    [⟨⟨45163824715, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨13381874011, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7048888372, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨156818836, 859963392⟩, false, 17, 17⟩,
     ⟨⟨47579996404, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r10767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50809302802 278628139008 :=
  path (face J) hinv route13r10767 (by decide +kernel)

/-- Row (2,13), `t = 10855 + 59049z`: buyer `51224538898 + 278628139008z`. -/
def route13r10855 : Chain :=
  ⟨⟨51224538898, 278628139008⟩, 19,
    [⟨⟨28425979954, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11383230898, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨5996105074, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨47968841179, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r10855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51224538898 278628139008 :=
  path (face J) hinv route13r10855 (by decide +kernel)

/-- Row (2,13), `t = 11281 + 59049z`: buyer `53234659090 + 278628139008z`. -/
def route13r11281 : Chain :=
  ⟨⟨53234659090, 278628139008⟩, 19,
    [⟨⟨1168387579, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14770726930, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r11281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53234659090 278628139008 :=
  path (face J) hinv route13r11281 (by decide +kernel)

/-- Row (2,13), `t = 11359 + 59049z`: buyer `53602709266 + 278628139008z`. -/
def route13r11359 : Chain :=
  ⟨⟨53602709266, 278628139008⟩, 19,
    [⟨⟨22309271668, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7436423890, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r11359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53602709266 278628139008 :=
  path (face J) hinv route13r11359 (by decide +kernel)

/-- Row (2,13), `t = 11507 + 59049z`: buyer `54301060882 + 278628139008z`. -/
def route13r11507 : Chain :=
  ⟨⟨54301060882, 278628139008⟩, 19,
    [⟨⟨28603027954, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨15066615547, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r11507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54301060882 278628139008 :=
  path (face J) hinv route13r11507 (by decide +kernel)

/-- Row (2,13), `t = 11689 + 59049z`: buyer `55159844626 + 278628139008z`. -/
def route13r11689 : Chain :=
  ⟨⟨55159844626, 278628139008⟩, 19,
    [⟨⟨15304897522, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15304897531, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r11689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55159844626 278628139008 :=
  path (face J) hinv route13r11689 (by decide +kernel)

/-- Row (2,13), `t = 11780 + 59049z`: buyer `55589236498 + 278628139008z`. -/
def route13r11780 : Chain :=
  ⟨⟨55589236498, 278628139008⟩, 19,
    [⟨⟨19521048754, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13014032500, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨15424038523, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r11780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55589236498 278628139008 :=
  path (face J) hinv route13r11780 (by decide +kernel)

/-- Row (2,13), `t = 12174 + 59049z`: buyer `57448361746 + 278628139008z`. -/
def route13r12174 : Chain :=
  ⟨⟨57448361746, 278628139008⟩, 19,
    [⟨⟨48472055218, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨31879759474, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40347820594, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r12174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57448361746 278628139008 :=
  path (face J) hinv route13r12174 (by decide +kernel)

/-- Row (2,13), `t = 12485 + 59049z`: buyer `58915843858 + 278628139008z`. -/
def route13r12485 : Chain :=
  ⟨⟨58915843858, 278628139008⟩, 19,
    [⟨⟨49710243250, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨18390435634, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨24520580884, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨16347053899, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58915843858 278628139008 :=
  path (face J) hinv route13r12485 (by decide +kernel)

/-- Row (2,13), `t = 12490 + 59049z`: buyer `58939436818 + 278628139008z`. -/
def route13r12490 : Chain :=
  ⟨⟨58939436818, 278628139008⟩, 19,
    [⟨⟨8176800052, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨51162706, 241864704⟩, true, 12, 12⟩,
     ⟨⟨36795600244, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r12490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58939436818 278628139008 :=
  path (face J) hinv route13r12490 (by decide +kernel)

/-- Row (2,13), `t = 12493 + 59049z`: buyer `58953592594 + 278628139008z`. -/
def route13r12493 : Chain :=
  ⟨⟨58953592594, 278628139008⟩, 19,
    [⟨⟨11645154091, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4089381931, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨20702496178, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨32715055666, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58953592594 278628139008 :=
  path (face J) hinv route13r12493 (by decide +kernel)

/-- Row (2,13), `t = 12503 + 59049z`: buyer `59000778514 + 278628139008z`. -/
def route13r12503 : Chain :=
  ⟨⟨59000778514, 278628139008⟩, 19,
    [⟨⟨49781906866, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨7769649844, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨32741240500, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59000778514 278628139008 :=
  path (face J) hinv route13r12503 (by decide +kernel)

/-- Row (2,13), `t = 12515 + 59049z`: buyer `59057401618 + 278628139008z`. -/
def route13r12515 : Chain :=
  ⟨⟨59057401618, 278628139008⟩, 19,
    [⟨⟨34996978738, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨32772662299, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r12515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59057401618 278628139008 :=
  path (face J) hinv route13r12515 (by decide +kernel)

/-- Row (2,13), `t = 12594 + 59049z`: buyer `59430170386 + 278628139008z`. -/
def route13r12594 : Chain :=
  ⟨⟨59430170386, 278628139008⟩, 19,
    [⟨⟨52826818123, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨18550981396, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨32979522484, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59430170386 278628139008 :=
  path (face J) hinv route13r12594 (by decide +kernel)

/-- Row (2,13), `t = 12667 + 59049z`: buyer `59774627602 + 278628139008z`. -/
def route13r12667 : Chain :=
  ⟨⟨59774627602, 278628139008⟩, 19,
    [⟨⟨50434842034, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨12608710507, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨55975508596, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨276734386, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨16585335883, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59774627602 278628139008 :=
  path (face J) hinv route13r12667 (by decide +kernel)

/-- Row (2,13), `t = 12675 + 59049z`: buyer `59812376338 + 278628139008z`. -/
def route13r12675 : Chain :=
  ⟨⟨59812376338, 278628139008⟩, 19,
    [⟨⟨7001357266, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨33191619634, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59812376338 278628139008 :=
  path (face J) hinv route13r12675 (by decide +kernel)

/-- Row (2,13), `t = 12788 + 59049z`: buyer `60345577234 + 278628139008z`. -/
def route13r12788 : Chain :=
  ⟨⟨60345577234, 278628139008⟩, 19,
    [⟨⟨33487508251, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60345577234 278628139008 :=
  path (face J) hinv route13r12788 (by decide +kernel)

/-- Row (2,13), `t = 12854 + 59049z`: buyer `60657004306 + 278628139008z`. -/
def route13r12854 : Chain :=
  ⟨⟨60657004306, 278628139008⟩, 19,
    [⟨⟨51179347378, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨8415082036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨788914027, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨47926522324, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨14200450939, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r12854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60657004306 278628139008 :=
  path (face J) hinv route13r12854 (by decide +kernel)

/-- Row (2,13), `t = 12958 + 59049z`: buyer `61147737874 + 278628139008z`. -/
def route13r12958 : Chain :=
  ⟨⟨61147737874, 278628139008⟩, 19,
    [⟨⟨19087115860, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨32209508116, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨33932650420, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r12958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61147737874 278628139008 :=
  path (face J) hinv route13r12958 (by decide +kernel)

/-- Row (2,13), `t = 13236 + 59049z`: buyer `62459506450 + 278628139008z`. -/
def route13r13236 : Chain :=
  ⟨⟨62459506450, 278628139008⟩, 19,
    [⟨⟨52700208562, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨14622435892, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17330294395, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨21933653842, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r13236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62459506450 278628139008 :=
  path (face J) hinv route13r13236 (by decide +kernel)

/-- Row (2,13), `t = 13322 + 59049z`: buyer `62865305362 + 278628139008z`. -/
def route13r13322 : Chain :=
  ⟨⟨62865305362, 278628139008⟩, 19,
    [⟨⟨53042601394, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨34885778347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨55880271883, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨33114235186, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨19623250324, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r13322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62865305362 278628139008 :=
  path (face J) hinv route13r13322 (by decide +kernel)

/-- Row (2,13), `t = 13459 + 59049z`: buyer `63511752466 + 278628139008z`. -/
def route13r13459 : Chain :=
  ⟨⟨63511752466, 278628139008⟩, 19,
    [⟨⟨33454750267, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨35244510571, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r13459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63511752466 278628139008 :=
  path (face J) hinv route13r13459 (by decide +kernel)

/-- Row (2,13), `t = 13601 + 59049z`: buyer `64181792530 + 278628139008z`. -/
def route13r13601 : Chain :=
  ⟨⟨64181792530, 278628139008⟩, 19,
    [⟨⟨53424502795, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨35616334996, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨17808167602, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64181792530 278628139008 :=
  path (face J) hinv route13r13601 (by decide +kernel)

/-- Row (2,13), `t = 13621 + 59049z`: buyer `64276164370 + 278628139008z`. -/
def route13r13621 : Chain :=
  ⟨⟨64276164370, 278628139008⟩, 19,
    [⟨⟨3761933716, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17834352436, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64276164370 278628139008 :=
  path (face J) hinv route13r13621 (by decide +kernel)

/-- Row (2,13), `t = 13775 + 59049z`: buyer `65002827538 + 278628139008z`. -/
def route13r13775 : Chain :=
  ⟨⟨65002827538, 278628139008⟩, 19,
    [⟨⟨30435708916, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨20290472596, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨18035975602, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11413390843, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r13775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65002827538 278628139008 :=
  path (face J) hinv route13r13775 (by decide +kernel)

/-- Row (2,13), `t = 13874 + 59049z`: buyer `65469968146 + 278628139008z`. -/
def route13r13874 : Chain :=
  ⟨⟨65469968146, 278628139008⟩, 19,
    [⟨⟨7663608523, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8621559595, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨18165590578, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65469968146 278628139008 :=
  path (face J) hinv route13r13874 (by decide +kernel)

/-- Row (2,13), `t = 13894 + 59049z`: buyer `65564339986 + 278628139008z`. -/
def route13r13894 : Chain :=
  ⟨⟨65564339986, 278628139008⟩, 19,
    [⟨⟨34535948635, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2273971915, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18191775412, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65564339986 278628139008 :=
  path (face J) hinv route13r13894 (by decide +kernel)

/-- Row (2,13), `t = 13936 + 59049z`: buyer `65762520850 + 278628139008z`. -/
def route13r13936 : Chain :=
  ⟨⟨65762520850, 278628139008⟩, 19,
    [⟨⟨6495063787, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4330042507, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨36493527124, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r13936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65762520850 278628139008 :=
  path (face J) hinv route13r13936 (by decide +kernel)

/-- Row (2,13), `t = 14027 + 59049z`: buyer `66191912722 + 278628139008z`. -/
def route13r14027 : Chain :=
  ⟨⟨66191912722, 278628139008⟩, 19,
    [⟨⟨39224837170, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9182952244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨36731809108, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r14027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66191912722 278628139008 :=
  path (face J) hinv route13r14027 (by decide +kernel)

/-- Row (2,13), `t = 14221 + 59049z`: buyer `67107319570 + 278628139008z`. -/
def route13r14221 : Chain :=
  ⟨⟨67107319570, 278628139008⟩, 19,
    [⟨⟨37239794866, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9309948715, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨19417627, 80621568⟩, false, 12, 12⟩,
     ⟨⟨37239794875, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r14221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67107319570 278628139008 :=
  path (face J) hinv route13r14221 (by decide +kernel)

/-- Row (2,13), `t = 14312 + 59049z`: buyer `67536711442 + 278628139008z`. -/
def route13r14312 : Chain :=
  ⟨⟨67536711442, 278628139008⟩, 19,
    [⟨⟨21081418228, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨42162836500, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨47433190834, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨37478076859, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r14312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67536711442 278628139008 :=
  path (face J) hinv route13r14312 (by decide +kernel)

/-- Row (2,13), `t = 14403 + 59049z`: buyer `67966103314 + 278628139008z`. -/
def route13r14403 : Chain :=
  ⟨⟨67966103314, 278628139008⟩, 19,
    [⟨⟨37716358834, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1325965780, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨220994290, 905969664⟩, false, 25, 25⟩,
     ⟨⟨37716358843, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r14403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67966103314 278628139008 :=
  path (face J) hinv route13r14403 (by decide +kernel)

/-- Row (2,13), `t = 14441 + 59049z`: buyer `68145409810 + 278628139008z`. -/
def route13r14441 : Chain :=
  ⟨⟨68145409810, 278628139008⟩, 19,
    [⟨⟨47860699339, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨18907930603, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r14441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68145409810 278628139008 :=
  path (face J) hinv route13r14441 (by decide +kernel)

/-- Row (2,13), `t = 14464 + 59049z`: buyer `68253937426 + 278628139008z`. -/
def route13r14464 : Chain :=
  ⟨⟨68253937426, 278628139008⟩, 19,
    [⟨⟨18938043163, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68253937426 278628139008 :=
  path (face J) hinv route13r14464 (by decide +kernel)

/-- Row (2,13), `t = 14694 + 59049z`: buyer `69339213586 + 278628139008z`. -/
def route13r14694 : Chain :=
  ⟨⟨69339213586, 278628139008⟩, 19,
    [⟨⟨43288129675, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨43288129684, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4809792187, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨24349572946, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r14694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69339213586 278628139008 :=
  path (face J) hinv route13r14694 (by decide +kernel)

/-- Row (2,13), `t = 14892 + 59049z`: buyer `70273494802 + 278628139008z`. -/
def route13r14892 : Chain :=
  ⟨⟨70273494802, 278628139008⟩, 19,
    [⟨⟨8225886907, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨55524737035, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨38996797195, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32903547634, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r14892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70273494802 278628139008 :=
  path (face J) hinv route13r14892 (by decide +kernel)

/-- Row (2,13), `t = 15220 + 59049z`: buyer `71821192978 + 278628139008z`. -/
def route13r15220 : Chain :=
  ⟨⟨71821192978, 278628139008⟩, 19,
    [⟨⟨9963914932, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3152644939, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨18915869755, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r15220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71821192978 278628139008 :=
  path (face J) hinv route13r15220 (by decide +kernel)

/-- Row (2,13), `t = 15233 + 59049z`: buyer `71882534674 + 278628139008z`. -/
def route13r15233 : Chain :=
  ⟨⟨71882534674, 278628139008⟩, 19,
    [⟨⟨4986212500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2493106219, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12621350395, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r15233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71882534674 278628139008 :=
  path (face J) hinv route13r15233 (by decide +kernel)

/-- Row (2,13), `t = 15278 + 59049z`: buyer `72094871314 + 278628139008z`. -/
def route13r15278 : Chain :=
  ⟨⟨72094871314, 278628139008⟩, 19,
    [⟨⟨60830047666, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨16878177460, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨40007531764, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r15278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72094871314 278628139008 :=
  path (face J) hinv route13r15278 (by decide +kernel)

/-- Row (2,13), `t = 15359 + 59049z`: buyer `72477077266 + 278628139008z`. -/
def route13r15359 : Chain :=
  ⟨⟨72477077266, 278628139008⟩, 19,
    [⟨⟨21474689554, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨60329443348, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨40219628914, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r15359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72477077266 278628139008 :=
  path (face J) hinv route13r15359 (by decide +kernel)

/-- Row (2,13), `t = 15745 + 59049z`: buyer `74298453778 + 278628139008z`. -/
def route13r15745 : Chain :=
  ⟨⟨74298453778, 278628139008⟩, 19,
    [⟨⟨35262742708, 132239526912⟩, false, 10, 10⟩,
     ⟨⟨19568317042, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨41230363483, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r15745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74298453778 278628139008 :=
  path (face J) hinv route13r15745 (by decide +kernel)

/-- Row (2,13), `t = 15806 + 59049z`: buyer `74586287890 + 278628139008z`. -/
def route13r15806 : Chain :=
  ⟨⟨74586287890, 278628139008⟩, 19,
    [⟨⟨62932180402, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨46563852331, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨15521284171, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11640963124, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20695045483, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r15806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74586287890 278628139008 :=
  path (face J) hinv route13r15806 (by decide +kernel)

/-- Row (2,13), `t = 15988 + 59049z`: buyer `75445071634 + 278628139008z`. -/
def route13r15988 : Chain :=
  ⟨⟨75445071634, 278628139008⟩, 19,
    [⟨⟨4967576731, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨13246871284, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨20933327467, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r15988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75445071634 278628139008 :=
  path (face J) hinv route13r15988 (by decide +kernel)

/-- Row (2,13), `t = 16130 + 59049z`: buyer `76115111698 + 278628139008z`. -/
def route13r16130 : Chain :=
  ⟨⟨76115111698, 278628139008⟩, 19,
    [⟨⟨40093556779, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨313230907, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨3959857396, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨10559619892, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r16130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76115111698 278628139008 :=
  path (face J) hinv route13r16130 (by decide +kernel)

/-- Row (2,13), `t = 16312 + 59049z`: buyer `76973895442 + 278628139008z`. -/
def route13r16312 : Chain :=
  ⟨⟨76973895442, 278628139008⟩, 19,
    [⟨⟨48054423979, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨54061227154, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨2002267666, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨10678760884, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r16312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76973895442 278628139008 :=
  path (face J) hinv route13r16312 (by decide +kernel)

/-- Row (2,13), `t = 16529 + 59049z`: buyer `77997829906 + 278628139008z`. -/
def route13r16529 : Chain :=
  ⟨⟨77997829906, 278628139008⟩, 19,
    [⟨⟨24346830610, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1283914891, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨7522939, 26873856⟩, true, 12, 12⟩,
     ⟨⟨43283254420, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r16529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77997829906 278628139008 :=
  path (face J) hinv route13r16529 (by decide +kernel)

/-- Row (2,13), `t = 16678 + 59049z`: buyer `78700900114 + 278628139008z`. -/
def route13r16678 : Chain :=
  ⟨⟨78700900114, 278628139008⟩, 19,
    [⟨⟨10918352107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20727809083, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r16678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78700900114 278628139008 :=
  path (face J) hinv route13r16678 (by decide +kernel)

/-- Row (2,13), `t = 16805 + 59049z`: buyer `79300161298 + 278628139008z`. -/
def route13r16805 : Chain :=
  ⟨⟨79300161298, 278628139008⟩, 19,
    [⟨⟨66909511090, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨22002977908, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7832114731, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨16502233483, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨33004466866, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r16805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79300161298 278628139008 :=
  path (face J) hinv route13r16805 (by decide +kernel)

/-- Row (2,13), `t = 17065 + 59049z`: buyer `80526995218 + 278628139008z`. -/
def route13r17065 : Chain :=
  ⟨⟨80526995218, 278628139008⟩, 19,
    [⟨⟨4713056875, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18852227506, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10604377972, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨44686761490, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80526995218 278628139008 :=
  path (face J) hinv route13r17065 (by decide +kernel)

/-- Row (2,13), `t = 17104 + 59049z`: buyer `80711020306 + 278628139008z`. -/
def route13r17104 : Chain :=
  ⟨⟨80711020306, 278628139008⟩, 19,
    [⟨⟨42514446907, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨590478427, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨14171482324, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨22394441170, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r17104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80711020306 278628139008 :=
  path (face J) hinv route13r17104 (by decide +kernel)

/-- Row (2,13), `t = 17156 + 59049z`: buyer `80956387090 + 278628139008z`. -/
def route13r17156 : Chain :=
  ⟨⟨80956387090, 278628139008⟩, 19,
    [⟨⟨4738188178, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12635168500, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨44925043474, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80956387090 278628139008 :=
  path (face J) hinv route13r17156 (by decide +kernel)

/-- Row (2,13), `t = 17247 + 59049z`: buyer `81385778962 + 278628139008z`. -/
def route13r17247 : Chain :=
  ⟨⟨81385778962, 278628139008⟩, 19,
    [⟨⟨72342914635, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨12057152500, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨33872494258, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨22581662770, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨45163325458, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81385778962 278628139008 :=
  path (face J) hinv route13r17247 (by decide +kernel)

/-- Row (2,13), `t = 17330 + 59049z`: buyer `81777422098 + 278628139008z`. -/
def route13r17330 : Chain :=
  ⟨⟨81777422098, 278628139008⟩, 19,
    [⟨⟨28717448635, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨22690329787, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r17330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81777422098 278628139008 :=
  path (face J) hinv route13r17330 (by decide +kernel)

/-- Row (2,13), `t = 17416 + 59049z`: buyer `82183221010 + 278628139008z`. -/
def route13r17416 : Chain :=
  ⟨⟨82183221010, 278628139008⟩, 19,
    [⟨⟨45605849131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨253651915, 859963392⟩, false, 17, 17⟩,
     ⟨⟨76959870427, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r17416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82183221010 278628139008 :=
  path (face J) hinv route13r17416 (by decide +kernel)

/-- Row (2,13), `t = 17438 + 59049z`: buyer `82287030034 + 278628139008z`. -/
def route13r17438 : Chain :=
  ⟨⟨82287030034, 278628139008⟩, 19,
    [⟨⟨45663455764, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45663455890, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨14448202804, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r17438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82287030034 278628139008 :=
  path (face J) hinv route13r17438 (by decide +kernel)

/-- Row (2,13), `t = 17692 + 59049z`: buyer `83485552402 + 278628139008z`. -/
def route13r17692 : Chain :=
  ⟨⟨83485552402, 278628139008⟩, 19,
    [⟨⟨23164275259, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨78179429044, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r17692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83485552402 278628139008 :=
  path (face J) hinv route13r17692 (by decide +kernel)

/-- Row (2,13), `t = 17758 + 59049z`: buyer `83796979474 + 278628139008z`. -/
def route13r17758 : Chain :=
  ⟨⟨83796979474, 278628139008⟩, 19,
    [⟨⟨3678331060, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨46501370443, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83796979474 278628139008 :=
  path (face J) hinv route13r17758 (by decide +kernel)

/-- Row (2,13), `t = 17849 + 59049z`: buyer `84226371346 + 278628139008z`. -/
def route13r17849 : Chain :=
  ⟨⟨84226371346, 278628139008⟩, 19,
    [⟨⟨52582108978, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨46739652427, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84226371346 278628139008 :=
  path (face J) hinv route13r17849 (by decide +kernel)

/-- Row (2,13), `t = 17940 + 59049z`: buyer `84655763218 + 278628139008z`. -/
def route13r17940 : Chain :=
  ⟨⟨84655763218, 278628139008⟩, 19,
    [⟨⟨71428300210, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨35233450804, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨46977934411, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r17940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84655763218 278628139008 :=
  path (face J) hinv route13r17940 (by decide +kernel)

/-- Row (2,13), `t = 18088 + 59049z`: buyer `85354114834 + 278628139008z`. -/
def route13r18088 : Chain :=
  ⟨⟨85354114834, 278628139008⟩, 19,
    [⟨⟨11841367483, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26643076939, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨50580216370, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨59946922900, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r18088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85354114834 278628139008 :=
  path (face J) hinv route13r18088 (by decide +kernel)

/-- Row (2,13), `t = 18089 + 59049z`: buyer `85358833426 + 278628139008z`. -/
def route13r18089 : Chain :=
  ⟨⟨85358833426, 278628139008⟩, 19,
    [⟨⟨71052132628, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨47368088434, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨19983412306, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r18089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85358833426 278628139008 :=
  path (face J) hinv route13r18089 (by decide +kernel)

/-- Row (2,13), `t = 18247 + 59049z`: buyer `86104370962 + 278628139008z`. -/
def route13r18247 : Chain :=
  ⟨⟨86104370962, 278628139008⟩, 19,
    [⟨⟨47781808786, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11945451988, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨47781808795, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r18247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86104370962 278628139008 :=
  path (face J) hinv route13r18247 (by decide +kernel)

/-- Row (2,13), `t = 18417 + 59049z`: buyer `86906531602 + 278628139008z`. -/
def route13r18417 : Chain :=
  ⟨⟨86906531602, 278628139008⟩, 19,
    [⟨⟨77250250315, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨282579787, 905969664⟩, true, 25, 25⟩,
     ⟨⟨48226950964, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r18417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86906531602 278628139008 :=
  path (face J) hinv route13r18417 (by decide +kernel)

/-- Row (2,13), `t = 18580 + 59049z`: buyer `87675662098 + 278628139008z`. -/
def route13r18580 : Chain :=
  ⟨⟨87675662098, 278628139008⟩, 19,
    [⟨⟨27367742098, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19483480468, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨24326881876, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨405905842, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨27367742107, 86973087744⟩, true, 30, 30⟩], 19⟩

theorem row13r18580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87675662098 278628139008 :=
  path (face J) hinv route13r18580 (by decide +kernel)

/-- Row (2,13), `t = 18778 + 59049z`: buyer `88609943314 + 278628139008z`. -/
def route13r18778 : Chain :=
  ⟨⟨88609943314, 278628139008⟩, 19,
    [⟨⟨31116797650, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6146527915, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4375799668, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1640924875, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨55318751380, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r18778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88609943314 278628139008 :=
  path (face J) hinv route13r18778 (by decide +kernel)

/-- Row (2,13), `t = 18878 + 59049z`: buyer `89081802514 + 278628139008z`. -/
def route13r18878 : Chain :=
  ⟨⟨89081802514, 278628139008⟩, 19,
    [⟨⟨6179258971, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15641249275, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r18878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89081802514 278628139008 :=
  path (face J) hinv route13r18878 (by decide +kernel)

/-- Row (2,13), `t = 19100 + 59049z`: buyer `90129329938 + 278628139008z`. -/
def route13r19100 : Chain :=
  ⟨⟨90129329938, 278628139008⟩, 19,
    [⟨⟨76046622130, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨23737765906, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨5275059058, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨50015375083, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90129329938 278628139008 :=
  path (face J) hinv route13r19100 (by decide +kernel)

/-- Row (2,13), `t = 19262 + 59049z`: buyer `90893741842 + 278628139008z`. -/
def route13r19262 : Chain :=
  ⟨⟨90893741842, 278628139008⟩, 19,
    [⟨⟨85116773323, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨25219784692, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r19262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90893741842 278628139008 :=
  path (face J) hinv route13r19262 (by decide +kernel)

/-- Row (2,13), `t = 19282 + 59049z`: buyer `90988113682 + 278628139008z`. -/
def route13r19282 : Chain :=
  ⟨⟨90988113682, 278628139008⟩, 19,
    [⟨⟨8986480363, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨50491939051, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90988113682 278628139008 :=
  path (face J) hinv route13r19282 (by decide +kernel)

/-- Row (2,13), `t = 19373 + 59049z`: buyer `91417505554 + 278628139008z`. -/
def route13r19373 : Chain :=
  ⟨⟨91417505554, 278628139008⟩, 19,
    [⟨⟨50730221035, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91417505554 278628139008 :=
  path (face J) hinv route13r19373 (by decide +kernel)

/-- Row (2,13), `t = 19444 + 59049z`: buyer `91752525586 + 278628139008z`. -/
def route13r19444 : Chain :=
  ⟨⟨91752525586, 278628139008⟩, 19,
    [⟨⟨2013772852, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨25458066676, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r19444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91752525586 278628139008 :=
  path (face J) hinv route13r19444 (by decide +kernel)

/-- Row (2,13), `t = 19532 + 59049z`: buyer `92167761682 + 278628139008z`. -/
def route13r19532 : Chain :=
  ⟨⟨92167761682, 278628139008⟩, 19,
    [⟨⟨10788727474, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨51146559883, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r19532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92167761682 278628139008 :=
  path (face J) hinv route13r19532 (by decide +kernel)

/-- Row (2,13), `t = 19535 + 59049z`: buyer `92181917458 + 278628139008z`. -/
def route13r19535 : Chain :=
  ⟨⟨92181917458, 278628139008⟩, 19,
    [⟨⟨3034795636, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨25577207668, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r19535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92181917458 278628139008 :=
  path (face J) hinv route13r19535 (by decide +kernel)

/-- Row (2,13), `t = 19577 + 59049z`: buyer `92380098322 + 278628139008z`. -/
def route13r19577 : Chain :=
  ⟨⟨92380098322, 278628139008⟩, 19,
    [⟨⟨48661121746, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1201509163, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨51264391636, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92380098322 278628139008 :=
  path (face J) hinv route13r19577 (by decide +kernel)

/-- Row (2,13), `t = 19759 + 59049z`: buyer `93238882066 + 278628139008z`. -/
def route13r19759 : Chain :=
  ⟨⟨93238882066, 278628139008⟩, 19,
    [⟨⟨58208575051, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨38805716692, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨51740955604, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r19759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93238882066 278628139008 :=
  path (face J) hinv route13r19759 (by decide +kernel)

/-- Row (2,13), `t = 19811 + 59049z`: buyer `93484248850 + 278628139008z`. -/
def route13r19811 : Chain :=
  ⟨⟨93484248850, 278628139008⟩, 19,
    [⟨⟨77815675099, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨1823804875, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3242319796, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r19811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93484248850 278628139008 :=
  path (face J) hinv route13r19811 (by decide +kernel)

/-- Row (2,13), `t = 20081 + 59049z`: buyer `94758268690 + 278628139008z`. -/
def route13r20081 : Chain :=
  ⟨⟨94758268690, 278628139008⟩, 19,
    [⟨⟨26292053620, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33275880370, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨9859520107, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r20081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94758268690 278628139008 :=
  path (face J) hinv route13r20081 (by decide +kernel)

/-- Row (2,13), `t = 20243 + 59049z`: buyer `95522680594 + 278628139008z`. -/
def route13r20243 : Chain :=
  ⟨⟨95522680594, 278628139008⟩, 19,
    [⟨⟨33544315819, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3727146187, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6289559218, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨26504150770, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r20243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95522680594 278628139008 :=
  path (face J) hinv route13r20243 (by decide +kernel)

/-- Row (2,13), `t = 20276 + 59049z`: buyer `95678394130 + 278628139008z`. -/
def route13r20276 : Chain :=
  ⟨⟨95678394130, 278628139008⟩, 19,
    [⟨⟨25199247835, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨79642066708, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨13273677874, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22399331410, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r20276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95678394130 278628139008 :=
  path (face J) hinv route13r20276 (by decide +kernel)

/-- Row (2,13), `t = 20567 + 59049z`: buyer `97051504402 + 278628139008z`. -/
def route13r20567 : Chain :=
  ⟨⟨97051504402, 278628139008⟩, 19,
    [⟨⟨81887206834, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨68162373451, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨10098129403, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1683021547, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨53856690139, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r20567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97051504402 278628139008 :=
  path (face J) hinv route13r20567 (by decide +kernel)

/-- Row (2,13), `t = 20864 + 59049z`: buyer `98452926226 + 278628139008z`. -/
def route13r20864 : Chain :=
  ⟨⟨98452926226, 278628139008⟩, 19,
    [⟨⟨25929988795, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨81951569524, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨11524439467, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨13658594923, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r20864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98452926226 278628139008 :=
  path (face J) hinv route13r20864 (by decide +kernel)

/-- Row (2,13), `t = 21101 + 59049z`: buyer `99571232530 + 278628139008z`. -/
def route13r21101 : Chain :=
  ⟨⟨99571232530, 278628139008⟩, 19,
    [⟨⟨13112261074, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨31080915154, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨55254960244, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r21101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99571232530 278628139008 :=
  path (face J) hinv route13r21101 (by decide +kernel)

/-- Row (2,13), `t = 21138 + 59049z`: buyer `99745820434 + 278628139008z`. -/
def route13r21138 : Chain :=
  ⟨⟨99745820434, 278628139008⟩, 19,
    [⟨⟨83027766187, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨6918980500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13837961035, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨93406237003, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨83027766196, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r21138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99745820434 278628139008 :=
  path (face J) hinv route13r21138 (by decide +kernel)

/-- Row (2,13), `t = 21455 + 59049z`: buyer `101241614098 + 278628139008z`. -/
def route13r21455 : Chain :=
  ⟨⟨101241614098, 278628139008⟩, 19,
    [⟨⟨85422611890, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨14045475835, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨56181903346, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r21455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101241614098 278628139008 :=
  path (face J) hinv route13r21455 (by decide +kernel)

/-- Row (2,13), `t = 21647 + 59049z`: buyer `102147583762 + 278628139008z`. -/
def route13r21647 : Chain :=
  ⟨⟨102147583762, 278628139008⟩, 19,
    [⟨⟨56684652148, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7971279211, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨21256744555, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r21647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102147583762 278628139008 :=
  path (face J) hinv route13r21647 (by decide +kernel)

/-- Row (2,13), `t = 22745 + 59049z`: buyer `107328597778 + 278628139008z`. -/
def route13r22745 : Chain :=
  ⟨⟨107328597778, 278628139008⟩, 19,
    [⟨⟨90558504370, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨28267614226, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨59559746482, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨29779873426, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r22745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107328597778 278628139008 :=
  path (face J) hinv route13r22745 (by decide +kernel)

/-- Row (2,13), `t = 22811 + 59049z`: buyer `107640024850 + 278628139008z`. -/
def route13r22811 : Chain :=
  ⟨⟨107640024850, 278628139008⟩, 19,
    [⟨⟨29866283371, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1574979787, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1866642715, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8399892187, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨100798706395, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r22811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107640024850 278628139008 :=
  path (face J) hinv route13r22811 (by decide +kernel)

/-- Row (2,13), `t = 22888 + 59049z`: buyer `108003356434 + 278628139008z`. -/
def route13r22888 : Chain :=
  ⟨⟨108003356434, 278628139008⟩, 19,
    [⟨⟨22475321236, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨59934189970, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r22888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108003356434 278628139008 :=
  path (face J) hinv route13r22888 (by decide +kernel)

/-- Row (2,13), `t = 22927 + 59049z`: buyer `108187381522 + 278628139008z`. -/
def route13r22927 : Chain :=
  ⟨⟨108187381522, 278628139008⟩, 19,
    [⟨⟨10685173483, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨42740693938, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨30018155410, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r22927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108187381522 278628139008 :=
  path (face J) hinv route13r22927 (by decide +kernel)

/-- Row (2,13), `t = 23018 + 59049z`: buyer `108616773394 + 278628139008z`. -/
def route13r23018 : Chain :=
  ⟨⟨108616773394, 278628139008⟩, 19,
    [⟨⟨64365495346, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1883581003, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16091373844, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨30137296402, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r23018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108616773394 278628139008 :=
  path (face J) hinv route13r23018 (by decide +kernel)

/-- Row (2,13), `t = 23070 + 59049z`: buyer `108862140178 + 278628139008z`. -/
def route13r23070 : Chain :=
  ⟨⟨108862140178, 278628139008⟩, 19,
    [⟨⟨96766346827, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨7551344242, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3583938772, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨60410753938, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r23070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108862140178 278628139008 :=
  path (face J) hinv route13r23070 (by decide +kernel)

/-- Row (2,13), `t = 23426 + 59049z`: buyer `110541958930 + 278628139008z`. -/
def route13r23426 : Chain :=
  ⟨⟨110541958930, 278628139008⟩, 19,
    [⟨⟨93269777842, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨58227863131, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨103516201099, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨30671467003, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r23426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110541958930 278628139008 :=
  path (face J) hinv route13r23426 (by decide +kernel)

/-- Row (2,13), `t = 23672 + 59049z`: buyer `111702732562 + 278628139008z`. -/
def route13r23672 : Chain :=
  ⟨⟨111702732562, 278628139008⟩, 19,
    [⟨⟨94249180594, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨46490310676, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨46490310802, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨5811288850, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨61987080916, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨61987080907, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r23672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111702732562 278628139008 :=
  path (face J) hinv route13r23672 (by decide +kernel)

/-- Row (2,13), `t = 24104 + 59049z`: buyer `113741164306 + 278628139008z`. -/
def route13r24104 : Chain :=
  ⟨⟨113741164306, 278628139008⟩, 19,
    [⟨⟨63118265707, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r24104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113741164306 278628139008 :=
  path (face J) hinv route13r24104 (by decide +kernel)

/-- Row (2,13), `t = 24227 + 59049z`: buyer `114321551122 + 278628139008z`. -/
def route13r24227 : Chain :=
  ⟨⟨114321551122, 278628139008⟩, 19,
    [⟨⟨15860084788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5947531732, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨11895063499, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨71370381556, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r24227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114321551122 278628139008 :=
  path (face J) hinv route13r24227 (by decide +kernel)

/-- Row (2,13), `t = 24230 + 59049z`: buyer `114335706898 + 278628139008z`. -/
def route13r24230 : Chain :=
  ⟨⟨114335706898, 278628139008⟩, 19,
    [⟨⟨96470752690, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨26767207099, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨31724097202, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨60226216084, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨63448194610, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114335706898 278628139008 :=
  path (face J) hinv route13r24230 (by decide +kernel)

/-- Row (2,13), `t = 24290 + 59049z`: buyer `114618822418 + 278628139008z`. -/
def route13r24290 : Chain :=
  ⟨⟨114618822418, 278628139008⟩, 19,
    [⟨⟨31802651803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5962997179, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨107333949844, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r24290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114618822418 278628139008 :=
  path (face J) hinv route13r24290 (by decide +kernel)

/-- Row (2,13), `t = 24335 + 59049z`: buyer `114831159058 + 278628139008z`. -/
def route13r24335 : Chain :=
  ⟨⟨114831159058, 278628139008⟩, 19,
    [⟨⟨31861567675, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7965391915, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨40324796596, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r24335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114831159058 278628139008 :=
  path (face J) hinv route13r24335 (by decide +kernel)

/-- Row (2,13), `t = 24343 + 59049z`: buyer `114868907794 + 278628139008z`. -/
def route13r24343 : Chain :=
  ⟨⟨114868907794, 278628139008⟩, 19,
    [⟨⟨60507079003, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨63744083227, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r24343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114868907794 278628139008 :=
  path (face J) hinv route13r24343 (by decide +kernel)

/-- Row (2,13), `t = 24404 + 59049z`: buyer `115156741906 + 278628139008z`. -/
def route13r24404 : Chain :=
  ⟨⟨115156741906, 278628139008⟩, 19,
    [⟨⟨4493236690, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨31951905355, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r24404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115156741906 278628139008 :=
  path (face J) hinv route13r24404 (by decide +kernel)

/-- Row (2,13), `t = 24422 + 59049z`: buyer `115241676562 + 278628139008z`. -/
def route13r24422 : Chain :=
  ⟨⟨115241676562, 278628139008⟩, 19,
    [⟨⟨68291363890, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨15987735892, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨63950943412, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115241676562 278628139008 :=
  path (face J) hinv route13r24422 (by decide +kernel)

/-- Row (2,13), `t = 24616 + 59049z`: buyer `116157083410 + 278628139008z`. -/
def route13r24616 : Chain :=
  ⟨⟨116157083410, 278628139008⟩, 19,
    [⟨⟨64458929179, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116157083410 278628139008 :=
  path (face J) hinv route13r24616 (by decide +kernel)

/-- Row (2,13), `t = 24695 + 59049z`: buyer `116529852178 + 278628139008z`. -/
def route13r24695 : Chain :=
  ⟨⟨116529852178, 278628139008⟩, 19,
    [⟨⟨98322062770, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨64665789355, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3031208875, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨64665789364, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116529852178 278628139008 :=
  path (face J) hinv route13r24695 (by decide +kernel)

/-- Row (2,13), `t = 24707 + 59049z`: buyer `116586475282 + 278628139008z`. -/
def route13r24707 : Chain :=
  ⟨⟨116586475282, 278628139008⟩, 19,
    [⟨⟨64697211163, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r24707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116586475282 278628139008 :=
  path (face J) hinv route13r24707 (by decide +kernel)

/-- Row (2,13), `t = 24824 + 59049z`: buyer `117138550546 + 278628139008z`. -/
def route13r24824 : Chain :=
  ⟨⟨117138550546, 278628139008⟩, 19,
    [⟨⟨16250893426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨73129020427, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r24824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117138550546 278628139008 :=
  path (face J) hinv route13r24824 (by decide +kernel)

/-- Row (2,13), `t = 25157 + 59049z`: buyer `118709841682 + 278628139008z`. -/
def route13r25157 : Chain :=
  ⟨⟨118709841682, 278628139008⟩, 19,
    [⟨⟨74109969739, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨115927579, 272097792⟩, false, 9, 9⟩,
     ⟨⟨6175830763, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8234441083, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r25157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118709841682 278628139008 :=
  path (face J) hinv route13r25157 (by decide +kernel)

/-- Row (2,13), `t = 25196 + 59049z`: buyer `118893866770 + 278628139008z`. -/
def route13r25196 : Chain :=
  ⟨⟨118893866770, 278628139008⟩, 19,
    [⟨⟨100316700082, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨41751481330, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨65977649515, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r25196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118893866770 278628139008 :=
  path (face J) hinv route13r25196 (by decide +kernel)

/-- Row (2,13), `t = 25291 + 59049z`: buyer `119342133010 + 278628139008z`. -/
def route13r25291 : Chain :=
  ⟨⟨119342133010, 278628139008⟩, 19,
    [⟨⟨33113202715, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r25291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119342133010 278628139008 :=
  path (face J) hinv route13r25291 (by decide +kernel)

/-- Row (2,13), `t = 25358 + 59049z`: buyer `119658278674 + 278628139008z`. -/
def route13r25358 : Chain :=
  ⟨⟨119658278674, 278628139008⟩, 19,
    [⟨⟨33200921899, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2334439819, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨84039833908, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨33200921908, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r25358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119658278674 278628139008 :=
  path (face J) hinv route13r25358 (by decide +kernel)

/-- Row (2,13), `t = 25382 + 59049z`: buyer `119771524882 + 278628139008z`. -/
def route13r25382 : Chain :=
  ⟨⟨119771524882, 278628139008⟩, 19,
    [⟨⟨112159160011, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨33232343707, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r25382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119771524882 278628139008 :=
  path (face J) hinv route13r25382 (by decide +kernel)

/-- Row (2,13), `t = 25469 + 59049z`: buyer `120182042386 + 278628139008z`. -/
def route13r25469 : Chain :=
  ⟨⟨120182042386, 278628139008⟩, 19,
    [⟨⟨56271793051, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨66692495467, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r25469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120182042386 278628139008 :=
  path (face J) hinv route13r25469 (by decide +kernel)

/-- Row (2,13), `t = 25473 + 59049z`: buyer `120200916754 + 278628139008z`. -/
def route13r25473 : Chain :=
  ⟨⟨120200916754, 278628139008⟩, 19,
    [⟨⟨106845259339, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨33351484699, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r25473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120200916754 278628139008 :=
  path (face J) hinv route13r25473 (by decide +kernel)

/-- Row (2,13), `t = 25540 + 59049z`: buyer `120517062418 + 278628139008z`. -/
def route13r25540 : Chain :=
  ⟨⟨120517062418, 278628139008⟩, 19,
    [⟨⟨56428656562, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1044975124, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨33439203892, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r25540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120517062418 278628139008 :=
  path (face J) hinv route13r25540 (by decide +kernel)

/-- Row (2,13), `t = 25631 + 59049z`: buyer `120946454290 + 278628139008z`. -/
def route13r25631 : Chain :=
  ⟨⟨120946454290, 278628139008⟩, 19,
    [⟨⟨42472280242, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4194793108, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨33558344884, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r25631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120946454290 278628139008 :=
  path (face J) hinv route13r25631 (by decide +kernel)

/-- Row (2,13), `t = 25764 + 59049z`: buyer `121574027026 + 278628139008z`. -/
def route13r25764 : Chain :=
  ⟨⟨121574027026, 278628139008⟩, 19,
    [⟨⟨67464948043, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7115443732, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨28461775060, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨67464948052, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r25764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121574027026 278628139008 :=
  path (face J) hinv route13r25764 (by decide +kernel)

/-- Row (2,13), `t = 25855 + 59049z`: buyer `122003418898 + 278628139008z`. -/
def route13r25855 : Chain :=
  ⟨⟨122003418898, 278628139008⟩, 19,
    [⟨⟨67703230027, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨105905746, 241864704⟩, false, 12, 12⟩,
     ⟨⟨67703230036, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r25855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122003418898 278628139008 :=
  path (face J) hinv route13r25855 (by decide +kernel)

/-- Row (2,13), `t = 25958 + 59049z`: buyer `122489433874 + 278628139008z`. -/
def route13r25958 : Chain :=
  ⟨⟨122489433874, 278628139008⟩, 19,
    [⟨⟨67972933810, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2124154162, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨67972933819, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r25958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122489433874 278628139008 :=
  path (face J) hinv route13r25958 (by decide +kernel)

/-- Row (2,13), `t = 25976 + 59049z`: buyer `122574368530 + 278628139008z`. -/
def route13r25976 : Chain :=
  ⟨⟨122574368530, 278628139008⟩, 19,
    [⟨⟨76522574836, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34010033266, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨86087896498, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨28695965563, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r25976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122574368530 278628139008 :=
  path (face J) hinv route13r25976 (by decide +kernel)

/-- Row (2,13), `t = 26076 + 59049z`: buyer `123046227730 + 278628139008z`. -/
def route13r26076 : Chain :=
  ⟨⟨123046227730, 278628139008⟩, 19,
    [⟨⟨109374424651, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨34140957355, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨115225731028, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨34140957364, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨115225731316, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r26076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123046227730 278628139008 :=
  path (face J) hinv route13r26076 (by decide +kernel)

/-- Row (2,13), `t = 26140 + 59049z`: buyer `123348217618 + 278628139008z`. -/
def route13r26140 : Chain :=
  ⟨⟨123348217618, 278628139008⟩, 19,
    [⟨⟨17112374443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34224748939, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨571056562, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨68449497787, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123348217618 278628139008 :=
  path (face J) hinv route13r26140 (by decide +kernel)

/-- Row (2,13), `t = 26155 + 59049z`: buyer `123418996498 + 278628139008z`. -/
def route13r26155 : Chain :=
  ⟨⟨123418996498, 278628139008⟩, 19,
    [⟨⟨104134778290, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨34244387515, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32505414715, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r26155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123418996498 278628139008 :=
  path (face J) hinv route13r26155 (by decide +kernel)

/-- Row (2,13), `t = 26174 + 59049z`: buyer `123508649746 + 278628139008z`. -/
def route13r26174 : Chain :=
  ⟨⟨123508649746, 278628139008⟩, 19,
    [⟨⟨21686018059, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨68538526219, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123508649746 278628139008 :=
  path (face J) hinv route13r26174 (by decide +kernel)

/-- Row (2,13), `t = 26201 + 59049z`: buyer `123636051730 + 278628139008z`. -/
def route13r26201 : Chain :=
  ⟨⟨123636051730, 278628139008⟩, 19,
    [⟨⟨115778067634, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨34304612635, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r26201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123636051730 278628139008 :=
  path (face J) hinv route13r26201 (by decide +kernel)

/-- Row (2,13), `t = 26356 + 59049z`: buyer `124367433490 + 278628139008z`. -/
def route13r26356 : Chain :=
  ⟨⟨124367433490, 278628139008⟩, 19,
    [⟨⟨34507545076, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨69015090187, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124367433490 278628139008 :=
  path (face J) hinv route13r26356 (by decide +kernel)

/-- Row (2,13), `t = 26641 + 59049z`: buyer `125712232210 + 278628139008z`. -/
def route13r26641 : Chain :=
  ⟨⟨125712232210, 278628139008⟩, 19,
    [⟨⟨106069695922, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨17440339483, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨33109394491, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r26641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125712232210 278628139008 :=
  path (face J) hinv route13r26641 (by decide +kernel)

/-- Row (2,13), `t = 26765 + 59049z`: buyer `126297337618 + 278628139008z`. -/
def route13r26765 : Chain :=
  ⟨⟨126297337618, 278628139008⟩, 19,
    [⟨⟨70086049867, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52564537522, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨78846806107, 173946175488⟩, true, 31, 31⟩], 19⟩

theorem row13r26765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126297337618 278628139008 :=
  path (face J) hinv route13r26765 (by decide +kernel)

/-- Row (2,13), `t = 26924 + 59049z`: buyer `127047593746 + 278628139008z`. -/
def route13r26924 : Chain :=
  ⟨⟨127047593746, 278628139008⟩, 19,
    [⟨⟨25095820987, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17625597067, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3529099828, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨11153698219, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨70502388724, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r26924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127047593746 278628139008 :=
  path (face J) hinv route13r26924 (by decide +kernel)

/-- Row (2,13), `t = 27134 + 59049z`: buyer `128038498066 + 278628139008z`. -/
def route13r27134 : Chain :=
  ⟨⟨128038498066, 278628139008⟩, 19,
    [⟨⟨9991725499, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨26644601332, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨35526135115, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨39966902002, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r27134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128038498066 278628139008 :=
  path (face J) hinv route13r27134 (by decide +kernel)

/-- Row (2,13), `t = 27254 + 59049z`: buyer `128604729106 + 278628139008z`. -/
def route13r27254 : Chain :=
  ⟨⟨128604729106, 278628139008⟩, 19,
    [⟨⟨108510240178, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨71366488219, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨67742408818, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨20071824715, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨40143649627, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r27254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128604729106 278628139008 :=
  path (face J) hinv route13r27254 (by decide +kernel)

/-- Row (2,13), `t = 27391 + 59049z`: buyer `129251176210 + 278628139008z`. -/
def route13r27391 : Chain :=
  ⟨⟨129251176210, 278628139008⟩, 19,
    [⟨⟨71725220443, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r27391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129251176210 278628139008 :=
  path (face J) hinv route13r27391 (by decide +kernel)

/-- Row (2,13), `t = 27452 + 59049z`: buyer `129539010322 + 278628139008z`. -/
def route13r27452 : Chain :=
  ⟨⟨129539010322, 278628139008⟩, 19,
    [⟨⟨109298539954, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨80870566411, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨35942473963, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r27452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129539010322 278628139008 :=
  path (face J) hinv route13r27452 (by decide +kernel)

/-- Row (2,13), `t = 27482 + 59049z`: buyer `129680568082 + 278628139008z`. -/
def route13r27482 : Chain :=
  ⟨⟨129680568082, 278628139008⟩, 19,
    [⟨⟨71963502427, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r27482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129680568082 278628139008 :=
  path (face J) hinv route13r27482 (by decide +kernel)

/-- Row (2,13), `t = 27551 + 59049z`: buyer `130006150930 + 278628139008z`. -/
def route13r27551 : Chain :=
  ⟨⟨130006150930, 278628139008⟩, 19,
    [⟨⟨68480606251, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨18036044443, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r27551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130006150930 278628139008 :=
  path (face J) hinv route13r27551 (by decide +kernel)

/-- Row (2,13), `t = 27634 + 59049z`: buyer `130397794066 + 278628139008z`. -/
def route13r27634 : Chain :=
  ⟨⟨130397794066, 278628139008⟩, 19,
    [⟨⟨110023138738, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨81406700875, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨36180755947, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r27634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130397794066 278628139008 :=
  path (face J) hinv route13r27634 (by decide +kernel)

/-- Row (2,13), `t = 27644 + 59049z`: buyer `130444979986 + 278628139008z`. -/
def route13r27644 : Chain :=
  ⟨⟨130444979986, 278628139008⟩, 19,
    [⟨⟨38650364434, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨18096924178, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨402607963, 859963392⟩, true, 17, 17⟩,
     ⟨⟨22903919668, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r27644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130444979986 278628139008 :=
  path (face J) hinv route13r27644 (by decide +kernel)

/-- Row (2,13), `t = 27725 + 59049z`: buyer `130827185938 + 278628139008z`. -/
def route13r27725 : Chain :=
  ⟨⟨130827185938, 278628139008⟩, 19,
    [⟨⟨30628038043, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨36299896939, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r27725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130827185938 278628139008 :=
  path (face J) hinv route13r27725 (by decide +kernel)

/-- Row (2,13), `t = 27733 + 59049z`: buyer `130864934674 + 278628139008z`. -/
def route13r27733 : Chain :=
  ⟨⟨130864934674, 278628139008⟩, 19,
    [⟨⟨72620741746, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1276536475, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨18155185435, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r27733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130864934674 278628139008 :=
  path (face J) hinv route13r27733 (by decide +kernel)

/-- Row (2,13), `t = 28049 + 59049z`: buyer `132356009746 + 278628139008z`. -/
def route13r28049 : Chain :=
  ⟨⟨132356009746, 278628139008⟩, 19,
    [⟨⟨23239463986, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨408506203, 859963392⟩, true, 17, 17⟩,
     ⟨⟨82629205426, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨18362045620, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r28049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132356009746 278628139008 :=
  path (face J) hinv route13r28049 (by decide +kernel)

/-- Row (2,13), `t = 28153 + 59049z`: buyer `132846743314 + 278628139008z`. -/
def route13r28153 : Chain :=
  ⟨⟨132846743314, 278628139008⟩, 19,
    [⟨⟨112089439666, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨93302513812, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨73720504882, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73720504747, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r28153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132846743314 278628139008 :=
  path (face J) hinv route13r28153 (by decide +kernel)

/-- Row (2,13), `t = 28244 + 59049z`: buyer `133276135186 + 278628139008z`. -/
def route13r28244 : Chain :=
  ⟨⟨133276135186, 278628139008⟩, 19,
    [⟨⟨35101533547, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨73958786731, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r28244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133276135186 278628139008 :=
  path (face J) hinv route13r28244 (by decide +kernel)

/-- Row (2,13), `t = 28315 + 59049z`: buyer `133611155218 + 278628139008z`. -/
def route13r28315 : Chain :=
  ⟨⟨133611155218, 278628139008⟩, 19,
    [⟨⟨112734412210, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨41706393211, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11455003, 23887872⟩, true, 15, 15⟩,
     ⟨⟨37072349524, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r28315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133611155218 278628139008 :=
  path (face J) hinv route13r28315 (by decide +kernel)

/-- Row (2,13), `t = 28406 + 59049z`: buyer `134040547090 + 278628139008z`. -/
def route13r28406 : Chain :=
  ⟨⟨134040547090, 278628139008⟩, 19,
    [⟨⟨113096711602, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨41840426827, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨37191490507, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13238572564, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨37191490516, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r28406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134040547090 278628139008 :=
  path (face J) hinv route13r28406 (by decide +kernel)

/-- Row (2,13), `t = 28497 + 59049z`: buyer `134469938962 + 278628139008z`. -/
def route13r28497 : Chain :=
  ⟨⟨134469938962, 278628139008⟩, 19,
    [⟨⟨119528834635, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨37310631211, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨37310631508, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r28497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134469938962 278628139008 :=
  path (face J) hinv route13r28497 (by decide +kernel)

/-- Row (2,13), `t = 28664 + 59049z`: buyer `135257943826 + 278628139008z`. -/
def route13r28664 : Chain :=
  ⟨⟨135257943826, 278628139008⟩, 19,
    [⟨⟨75058549723, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨14073478075, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨126661302676, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r28664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135257943826 278628139008 :=
  path (face J) hinv route13r28664 (by decide +kernel)

/-- Row (2,13), `t = 28687 + 59049z`: buyer `135366471442 + 278628139008z`. -/
def route13r28687 : Chain :=
  ⟨⟨135366471442, 278628139008⟩, 19,
    [⟨⟨75118774843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15845366548, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨31690733140, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r28687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135366471442 278628139008 :=
  path (face J) hinv route13r28687 (by decide +kernel)

/-- Row (2,13), `t = 28724 + 59049z`: buyer `135541059346 + 278628139008z`. -/
def route13r28724 : Chain :=
  ⟨⟨135541059346, 278628139008⟩, 19,
    [⟨⟨114362768818, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨37607829364, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨56411744050, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r28724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135541059346 278628139008 :=
  path (face J) hinv route13r28724 (by decide +kernel)

/-- Row (2,13), `t = 28816 + 59049z`: buyer `135975169810 + 278628139008z`. -/
def route13r28816 : Chain :=
  ⟨⟨135975169810, 278628139008⟩, 19,
    [⟨⟨37728279595, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨629514676, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨35812390420, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨63666471826, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r28816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135975169810 278628139008 :=
  path (face J) hinv route13r28816 (by decide +kernel)

/-- Row (2,13), `t = 28826 + 59049z`: buyer `136022355730 + 278628139008z`. -/
def route13r28826 : Chain :=
  ⟨⟨136022355730, 278628139008⟩, 19,
    [⟨⟨31844282635, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨127377130699, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨37741372075, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨113224116052, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r28826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136022355730 278628139008 :=
  path (face J) hinv route13r28826 (by decide +kernel)

/-- Row (2,13), `t = 28984 + 59049z`: buyer `136767893266 + 278628139008z`. -/
def route13r28984 : Chain :=
  ⟨⟨136767893266, 278628139008⟩, 19,
    [⟨⟨48028231378, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨27015880114, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16009410475, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨750441115, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨75896464402, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r28984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136767893266 278628139008 :=
  path (face J) hinv route13r28984 (by decide +kernel)

/-- Row (2,13), `t = 29438 + 59049z`: buyer `138910134034 + 278628139008z`. -/
def route13r29438 : Chain :=
  ⟨⟨138910134034, 278628139008⟩, 19,
    [⟨⟨77085255826, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨677507131, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨48780513460, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r29438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138910134034 278628139008 :=
  path (face J) hinv route13r29438 (by decide +kernel)

/-- Row (2,13), `t = 29677 + 59049z`: buyer `140037877522 + 278628139008z`. -/
def route13r29677 : Chain :=
  ⟨⟨140037877522, 278628139008⟩, 19,
    [⟨⟨77711073364, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77711073355, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r29677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140037877522 278628139008 :=
  path (face J) hinv route13r29677 (by decide +kernel)

/-- Row (2,13), `t = 29722 + 59049z`: buyer `140250214162 + 278628139008z`. -/
def route13r29722 : Chain :=
  ⟨⟨140250214162, 278628139008⟩, 19,
    [⟨⟨77828905099, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨43778759122, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r29722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140250214162 278628139008 :=
  path (face J) hinv route13r29722 (by decide +kernel)

/-- Row (2,13), `t = 29893 + 59049z`: buyer `141057093394 + 278628139008z`. -/
def route13r29893 : Chain :=
  ⟨⟨141057093394, 278628139008⟩, 19,
    [⟨⟨13931564779, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨78276665755, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r29893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141057093394 278628139008 :=
  path (face J) hinv route13r29893 (by decide +kernel)

/-- Row (2,13), `t = 29933 + 59049z`: buyer `141245837074 + 278628139008z`. -/
def route13r29933 : Chain :=
  ⟨⟨141245837074, 278628139008⟩, 19,
    [⟨⟨37200549682, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨39190702555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨117572107636, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r29933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141245837074 278628139008 :=
  path (face J) hinv route13r29933 (by decide +kernel)

/-- Row (2,13), `t = 29984 + 59049z`: buyer `141486485266 + 278628139008z`. -/
def route13r29984 : Chain :=
  ⟨⟨141486485266, 278628139008⟩, 19,
    [⟨⟨11041164523, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨78514947739, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r29984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141486485266 278628139008 :=
  path (face J) hinv route13r29984 (by decide +kernel)

/-- Row (2,13), `t = 30154 + 59049z`: buyer `142288645906 + 278628139008z`. -/
def route13r30154 : Chain :=
  ⟨⟨142288645906, 278628139008⟩, 19,
    [⟨⟨12491732971, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨31619699083, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨2775940660, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨78960089908, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142288645906 278628139008 :=
  path (face J) hinv route13r30154 (by decide +kernel)

/-- Row (2,13), `t = 30245 + 59049z`: buyer `142718037778 + 278628139008z`. -/
def route13r30245 : Chain :=
  ⟨⟨142718037778, 278628139008⟩, 19,
    [⟨⟨28191217339, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4698536203, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1321463314, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨79198371892, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142718037778 278628139008 :=
  path (face J) hinv route13r30245 (by decide +kernel)

/-- Row (2,13), `t = 30317 + 59049z`: buyer `143057776402 + 278628139008z`. -/
def route13r30317 : Chain :=
  ⟨⟨143057776402, 278628139008⟩, 19,
    [⟨⟨42387489298, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨39693451339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29770088212, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨44655132763, 86973087744⟩, true, 30, 30⟩], 19⟩

theorem row13r30317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143057776402 278628139008 :=
  path (face J) hinv route13r30317 (by decide +kernel)

/-- Row (2,13), `t = 30439 + 59049z`: buyer `143633444626 + 278628139008z`. -/
def route13r30439 : Chain :=
  ⟨⟨143633444626, 278628139008⟩, 19,
    [⟨⟨9963294706, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22417413067, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨79706357659, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143633444626 278628139008 :=
  path (face J) hinv route13r30439 (by decide +kernel)

/-- Row (2,13), `t = 30530 + 59049z`: buyer `144062836498 + 278628139008z`. -/
def route13r30530 : Chain :=
  ⟨⟨144062836498, 278628139008⟩, 19,
    [⟨⟨79944639643, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144062836498 278628139008 :=
  path (face J) hinv route13r30530 (by decide +kernel)

/-- Row (2,13), `t = 30599 + 59049z`: buyer `144388419346 + 278628139008z`. -/
def route13r30599 : Chain :=
  ⟨⟨144388419346, 278628139008⟩, 19,
    [⟨⟨20031328747, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨80125314994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45070489684, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r30599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144388419346 278628139008 :=
  path (face J) hinv route13r30599 (by decide +kernel)

/-- Row (2,13), `t = 30621 + 59049z`: buyer `144492228370 + 278628139008z`. -/
def route13r30621 : Chain :=
  ⟨⟨144492228370, 278628139008⟩, 19,
    [⟨⟨80182921627, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r30621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144492228370 278628139008 :=
  path (face J) hinv route13r30621 (by decide +kernel)

/-- Row (2,13), `t = 30746 + 59049z`: buyer `145082052370 + 278628139008z`. -/
def route13r30746 : Chain :=
  ⟨⟨145082052370, 278628139008⟩, 19,
    [⟨⟨80510232043, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r30746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145082052370 278628139008 :=
  path (face J) hinv route13r30746 (by decide +kernel)

/-- Row (2,13), `t = 31019 + 59049z`: buyer `146370227986 + 278628139008z`. -/
def route13r31019 : Chain :=
  ⟨⟨146370227986, 278628139008⟩, 19,
    [⟨⟨81225077995, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146370227986 278628139008 :=
  path (face J) hinv route13r31019 (by decide +kernel)

/-- Row (2,13), `t = 31178 + 59049z`: buyer `147120484114 + 278628139008z`. -/
def route13r31178 : Chain :=
  ⟨⟨147120484114, 278628139008⟩, 19,
    [⟨⟨51663709099, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨130773764107, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨10897813675, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨81641416843, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r31178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147120484114 278628139008 :=
  path (face J) hinv route13r31178 (by decide +kernel)

/-- Row (2,13), `t = 31181 + 59049z`: buyer `147134639890 + 278628139008z`. -/
def route13r31181 : Chain :=
  ⟨⟨147134639890, 278628139008⟩, 19,
    [⟨⟨51668680123, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨19375755058, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨40824636148, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r31181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147134639890 278628139008 :=
  path (face J) hinv route13r31181 (by decide +kernel)

/-- Row (2,13), `t = 31205 + 59049z`: buyer `147247886098 + 278628139008z`. -/
def route13r31205 : Chain :=
  ⟨⟨147247886098, 278628139008⟩, 19,
    [⟨⟨103416896683, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨40856057947, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r31205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147247886098 278628139008 :=
  path (face J) hinv route13r31205 (by decide +kernel)

/-- Row (2,13), `t = 31223 + 59049z`: buyer `147332820754 + 278628139008z`. -/
def route13r31223 : Chain :=
  ⟨⟨147332820754, 278628139008⟩, 19,
    [⟨⟨38803705876, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨40879624114, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81759248596, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147332820754 278628139008 :=
  path (face J) hinv route13r31223 (by decide +kernel)

/-- Row (2,13), `t = 31252 + 59049z`: buyer `147469659922 + 278628139008z`. -/
def route13r31252 : Chain :=
  ⟨⟨147469659922, 278628139008⟩, 19,
    [⟨⟨10229398075, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨138096874036, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r31252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147469659922 278628139008 :=
  path (face J) hinv route13r31252 (by decide +kernel)

/-- Row (2,13), `t = 31292 + 59049z`: buyer `147658403602 + 278628139008z`. -/
def route13r31292 : Chain :=
  ⟨⟨147658403602, 278628139008⟩, 19,
    [⟨⟨77778912178, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨58334184235, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨17284202740, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨81939923515, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨144197659, 272097792⟩, true, 9, 9⟩,
     ⟨⟨81939923947, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147658403602 278628139008 :=
  path (face J) hinv route13r31292 (by decide +kernel)

/-- Row (2,13), `t = 31405 + 59049z`: buyer `148191604498 + 278628139008z`. -/
def route13r31405 : Chain :=
  ⟨⟨148191604498, 278628139008⟩, 19,
    [⟨⟨92515289131, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨686072242, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨82235812564, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148191604498 278628139008 :=
  path (face J) hinv route13r31405 (by decide +kernel)

/-- Row (2,13), `t = 31409 + 59049z`: buyer `148210478866 + 278628139008z`. -/
def route13r31409 : Chain :=
  ⟨⟨148210478866, 278628139008⟩, 19,
    [⟨⟨41123143243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2891470987, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨144736795, 272097792⟩, true, 9, 9⟩,
     ⟨⟨46263536155, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r31409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148210478866 278628139008 :=
  path (face J) hinv route13r31409 (by decide +kernel)

/-- Row (2,13), `t = 31451 + 59049z`: buyer `148408659730 + 278628139008z`. -/
def route13r31451 : Chain :=
  ⟨⟨148408659730, 278628139008⟩, 19,
    [⟨⟨34744048363, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨82356262795, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r31451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148408659730 278628139008 :=
  path (face J) hinv route13r31451 (by decide +kernel)

/-- Row (2,13), `t = 31454 + 59049z`: buyer `148422815506 + 278628139008z`. -/
def route13r31454 : Chain :=
  ⟨⟨148422815506, 278628139008⟩, 19,
    [⟨⟨138989449522, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨34747362379, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨41182059124, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r31454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148422815506 278628139008 :=
  path (face J) hinv route13r31454 (by decide +kernel)

/-- Row (2,13), `t = 31496 + 59049z`: buyer `148620996370 + 278628139008z`. -/
def route13r31496 : Chain :=
  ⟨⟨148620996370, 278628139008⟩, 19,
    [⟨⟨88071701554, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨20618523595, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨82474094548, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148620996370 278628139008 :=
  path (face J) hinv route13r31496 (by decide +kernel)

/-- Row (2,13), `t = 31637 + 59049z`: buyer `149286317842 + 278628139008z`. -/
def route13r31637 : Chain :=
  ⟨⟨149286317842, 278628139008⟩, 19,
    [⟨⟨41421650347, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r31637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149286317842 278628139008 :=
  path (face J) hinv route13r31637 (by decide +kernel)

/-- Row (2,13), `t = 31889 + 59049z`: buyer `150475403026 + 278628139008z`. -/
def route13r31889 : Chain :=
  ⟨⟨150475403026, 278628139008⟩, 19,
    [⟨⟨126963621298, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨125254737739, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨41751579259, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨41751579250, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r31889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150475403026 278628139008 :=
  path (face J) hinv route13r31889 (by decide +kernel)

/-- Row (2,13), `t = 31963 + 59049z`: buyer `150824578834 + 278628139008z`. -/
def route13r31963 : Chain :=
  ⟨⟨150824578834, 278628139008⟩, 19,
    [⟨⟨83696926258, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7448127346, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨83696926267, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r31963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150824578834 278628139008 :=
  path (face J) hinv route13r31963 (by decide +kernel)

/-- Row (2,13), `t = 32000 + 59049z`: buyer `150999166738 + 278628139008z`. -/
def route13r32000 : Chain :=
  ⟨⟨150999166738, 278628139008⟩, 19,
    [⟨⟨41896905076, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨981958708, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨59653991476, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨23567008978, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨26512885243, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r32000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150999166738 278628139008 :=
  path (face J) hinv route13r32000 (by decide +kernel)

/-- Row (2,13), `t = 32145 + 59049z`: buyer `151683362578 + 278628139008z`. -/
def route13r32145 : Chain :=
  ⟨⟨151683362578, 278628139008⟩, 19,
    [⟨⟨26633018395, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨84173490235, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r32145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151683362578 278628139008 :=
  path (face J) hinv route13r32145 (by decide +kernel)

/-- Row (2,13), `t = 32236 + 59049z`: buyer `152112754450 + 278628139008z`. -/
def route13r32236 : Chain :=
  ⟨⟨152112754450, 278628139008⟩, 19,
    [⟨⟨21102943051, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨142444865620, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r32236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152112754450 278628139008 :=
  path (face J) hinv route13r32236 (by decide +kernel)

/-- Row (2,13), `t = 32388 + 59049z`: buyer `152829980434 + 278628139008z`. -/
def route13r32388 : Chain :=
  ⟨⟨152829980434, 278628139008⟩, 19,
    [⟨⟨17889563323, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨120754552843, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨42404890843, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨71558253298, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r32388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152829980434 278628139008 :=
  path (face J) hinv route13r32388 (by decide +kernel)

/-- Row (2,13), `t = 33020 + 59049z`: buyer `155812130578 + 278628139008z`. -/
def route13r33020 : Chain :=
  ⟨⟨155812130578, 278628139008⟩, 19,
    [⟨⟨72954559531, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨32424248683, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨54715919572, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨86464663156, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r33020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155812130578 278628139008 :=
  path (face J) hinv route13r33020 (by decide +kernel)

/-- Row (2,13), `t = 33032 + 59049z`: buyer `155868753682 + 278628139008z`. -/
def route13r33032 : Chain :=
  ⟨⟨155868753682, 278628139008⟩, 19,
    [⟨⟨73976771764, 132239526912⟩, false, 10, 10⟩,
     ⟨⟨97308095572, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨86496084955, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r33032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155868753682 278628139008 :=
  path (face J) hinv route13r33032 (by decide +kernel)

/-- Row (2,13), `t = 33202 + 59049z`: buyer `156670914322 + 278628139008z`. -/
def route13r33202 : Chain :=
  ⟨⟨156670914322, 278628139008⟩, 19,
    [⟨⟨132191083954, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨86941227115, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10315780363, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨34815758770, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨1934208811, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨41263121467, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r33202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156670914322 278628139008 :=
  path (face J) hinv route13r33202 (by decide +kernel)

/-- Row (2,13), `t = 33293 + 59049z`: buyer `157100306194 + 278628139008z`. -/
def route13r33293 : Chain :=
  ⟨⟨157100306194, 278628139008⟩, 19,
    [⟨⟨27584141554, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨32692315915, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨87179508658, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨66276691732, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨87179509108, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r33293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157100306194 278628139008 :=
  path (face J) hinv route13r33293 (by decide +kernel)

/-- Row (2,13), `t = 33419 + 59049z`: buyer `157694848786 + 278628139008z`. -/
def route13r33419 : Chain :=
  ⟨⟨157694848786, 278628139008⟩, 19,
    [⟨⟨133055028658, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨87509438002, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r33419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157694848786 278628139008 :=
  path (face J) hinv route13r33419 (by decide +kernel)

/-- Row (2,13), `t = 33458 + 59049z`: buyer `157878873874 + 278628139008z`. -/
def route13r33458 : Chain :=
  ⟨⟨157878873874, 278628139008⟩, 19,
    [⟨⟨73922252788, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨49281501844, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨24640750900, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨21902889691, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27720844795, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r33458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157878873874 278628139008 :=
  path (face J) hinv route13r33458 (by decide +kernel)

/-- Row (2,13), `t = 33599 + 59049z`: buyer `158544195346 + 278628139008z`. -/
def route13r33599 : Chain :=
  ⟨⟨158544195346, 278628139008⟩, 19,
    [⟨⟨98978360626, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨32992786738, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨21995191252, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r33599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158544195346 278628139008 :=
  path (face J) hinv route13r33599 (by decide +kernel)

/-- Row (2,13), `t = 33781 + 59049z`: buyer `159402979090 + 278628139008z`. -/
def route13r33781 : Chain :=
  ⟨⟨159402979090, 278628139008⟩, 19,
    [⟨⟨99514495090, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨345536443, 603979776⟩, true, 26, 26⟩,
     ⟨⟨22114332244, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r33781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159402979090 278628139008 :=
  path (face J) hinv route13r33781 (by decide +kernel)

/-- Row (2,13), `t = 33889 + 59049z`: buyer `159912587026 + 278628139008z`. -/
def route13r33889 : Chain :=
  ⟨⟨159912587026, 278628139008⟩, 19,
    [⟨⟨44370062587, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r33889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159912587026 278628139008 :=
  path (face J) hinv route13r33889 (by decide +kernel)

/-- Row (2,13), `t = 34625 + 59049z`: buyer `163385470738 + 278628139008z`. -/
def route13r34625 : Chain :=
  ⟨⟨163385470738, 278628139008⟩, 19,
    [⟨⟨43031564308, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨90667328914, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r34625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163385470738 278628139008 :=
  path (face J) hinv route13r34625 (by decide +kernel)

/-- Row (2,13), `t = 34664 + 59049z`: buyer `163569495826 + 278628139008z`. -/
def route13r34664 : Chain :=
  ⟨⟨163569495826, 278628139008⟩, 19,
    [⟨⟨43080031819, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨102115631026, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨45384724882, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r34664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163569495826 278628139008 :=
  path (face J) hinv route13r34664 (by decide +kernel)

/-- Row (2,13), `t = 34742 + 59049z`: buyer `163937546002 + 278628139008z`. -/
def route13r34742 : Chain :=
  ⟨⟨163937546002, 278628139008⟩, 19,
    [⟨⟨68230268596, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨22743422866, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r34742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163937546002 278628139008 :=
  path (face J) hinv route13r34742 (by decide +kernel)

/-- Row (2,13), `t = 34807 + 59049z`: buyer `164244254482 + 278628139008z`. -/
def route13r34807 : Chain :=
  ⟨⟨164244254482, 278628139008⟩, 19,
    [⟨⟨38451329803, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨91143892882, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r34807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164244254482 278628139008 :=
  path (face J) hinv route13r34807 (by decide +kernel)

/-- Row (2,13), `t = 34820 + 59049z`: buyer `164305596178 + 278628139008z`. -/
def route13r34820 : Chain :=
  ⟨⟨164305596178, 278628139008⟩, 19,
    [⟨⟨138632846770, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨45588966580, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8547931243, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨76931381179, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨68383449874, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r34820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164305596178 278628139008 :=
  path (face J) hinv route13r34820 (by decide +kernel)

/-- Row (2,13), `t = 34924 + 59049z`: buyer `164796329746 + 278628139008z`. -/
def route13r34924 : Chain :=
  ⟨⟨164796329746, 278628139008⟩, 19,
    [⟨⟨28935432379, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨36621406603, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨28935432370, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨22862563858, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r34924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164796329746 278628139008 :=
  path (face J) hinv route13r34924 (by decide +kernel)

/-- Row (2,13), `t = 35254 + 59049z`: buyer `166353465106 + 278628139008z`. -/
def route13r35254 : Chain :=
  ⟨⟨166353465106, 278628139008⟩, 19,
    [⟨⟨38945118484, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨138471532372, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨38945118475, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨46157177467, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r35254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166353465106 278628139008 :=
  path (face J) hinv route13r35254 (by decide +kernel)

/-- Row (2,13), `t = 35345 + 59049z`: buyer `166782856978 + 278628139008z`. -/
def route13r35345 : Chain :=
  ⟨⟨166782856978, 278628139008⟩, 19,
    [⟨⟨140723035570, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨21963174580, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14642116363, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨46276318459, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r35345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166782856978 278628139008 :=
  path (face J) hinv route13r35345 (by decide +kernel)

/-- Row (2,13), `t = 35377 + 59049z`: buyer `166933851922 + 278628139008z`. -/
def route13r35377 : Chain :=
  ⟨⟨166933851922, 278628139008⟩, 19,
    [⟨⟨23159107090, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨78161986450, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r35377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166933851922 278628139008 :=
  path (face J) hinv route13r35377 (by decide +kernel)

/-- Row (2,13), `t = 35444 + 59049z`: buyer `167249997586 + 278628139008z`. -/
def route13r35444 : Chain :=
  ⟨⟨167249997586, 278628139008⟩, 19,
    [⟨⟨141117185458, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨34804450036, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11601483346, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r35444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167249997586 278628139008 :=
  path (face J) hinv route13r35444 (by decide +kernel)

/-- Row (2,13), `t = 35740 + 59049z`: buyer `168646700818 + 278628139008z`. -/
def route13r35740 : Chain :=
  ⟨⟨168646700818, 278628139008⟩, 19,
    [⟨⟨33312928555, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨13160663083, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨37477044658, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨23396734459, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r35740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168646700818 278628139008 :=
  path (face J) hinv route13r35740 (by decide +kernel)

/-- Row (2,13), `t = 35800 + 59049z`: buyer `168929816338 + 278628139008z`. -/
def route13r35800 : Chain :=
  ⟨⟨168929816338, 278628139008⟩, 19,
    [⟨⟨29661202315, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨46872023419, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r35800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168929816338 278628139008 :=
  path (face J) hinv route13r35800 (by decide +kernel)

/-- Row (2,13), `t = 35876 + 59049z`: buyer `169288429330 + 278628139008z`. -/
def route13r35876 : Chain :=
  ⟨⟨169288429330, 278628139008⟩, 19,
    [⟨⟨142837112242, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨118896674635, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨26421483259, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨93943051570, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r35876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169288429330 278628139008 :=
  path (face J) hinv route13r35876 (by decide +kernel)

/-- Row (2,13), `t = 35922 + 59049z`: buyer `169505484562 + 278628139008z`. -/
def route13r35922 : Chain :=
  ⟨⟨169505484562, 278628139008⟩, 19,
    [⟨⟨150671541835, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨141095252530, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨33482564875, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨94063501810, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨23515875451, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r35922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169505484562 278628139008 :=
  path (face J) hinv route13r35922 (by decide +kernel)

/-- Row (2,13), `t = 35989 + 59049z`: buyer `169821630226 + 278628139008z`. -/
def route13r35989 : Chain :=
  ⟨⟨169821630226, 278628139008⟩, 19,
    [⟨⟨94238940187, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r35989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169821630226 278628139008 :=
  path (face J) hinv route13r35989 (by decide +kernel)

/-- Row (2,13), `t = 36058 + 59049z`: buyer `170147213074 + 278628139008z`. -/
def route13r36058 : Chain :=
  ⟨⟨170147213074, 278628139008⟩, 19,
    [⟨⟨19916637652, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨94419615538, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r36058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170147213074 278628139008 :=
  path (face J) hinv route13r36058 (by decide +kernel)

/-- Row (2,13), `t = 36118 + 59049z`: buyer `170430328594 + 278628139008z`. -/
def route13r36118 : Chain :=
  ⟨⟨170430328594, 278628139008⟩, 19,
    [⟨⟨47288362267, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨49314331, 80621568⟩, false, 12, 12⟩,
     ⟨⟨44887000123, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r36118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170430328594 278628139008 :=
  path (face J) hinv route13r36118 (by decide +kernel)

/-- Row (2,13), `t = 36159 + 59049z`: buyer `170623790866 + 278628139008z`. -/
def route13r36159 : Chain :=
  ⟨⟨170623790866, 278628139008⟩, 19,
    [⟨⟨14979317716, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨67406929867, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨79889694580, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨94684082356, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r36159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170623790866 278628139008 :=
  path (face J) hinv route13r36159 (by decide +kernel)

/-- Row (2,13), `t = 36250 + 59049z`: buyer `171053182738 + 278628139008z`. -/
def route13r36250 : Chain :=
  ⟨⟨171053182738, 278628139008⟩, 19,
    [⟨⟨53393829940, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨94922364340, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r36250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171053182738 278628139008 :=
  path (face J) hinv route13r36250 (by decide +kernel)

/-- Row (2,13), `t = 36785 + 59049z`: buyer `173577629458 + 278628139008z`. -/
def route13r36785 : Chain :=
  ⟨⟨173577629458, 278628139008⟩, 19,
    [⟨⟨96323252923, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r36785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173577629458 278628139008 :=
  path (face J) hinv route13r36785 (by decide +kernel)

/-- Row (2,13), `t = 36967 + 59049z`: buyer `174436413202 + 278628139008z`. -/
def route13r36967 : Chain :=
  ⟨⟨174436413202, 278628139008⟩, 19,
    [⟨⟨96799816882, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨96799816891, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r36967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174436413202 278628139008 :=
  path (face J) hinv route13r36967 (by decide +kernel)

/-- Row (2,13), `t = 37028 + 59049z`: buyer `174724247314 + 278628139008z`. -/
def route13r37028 : Chain :=
  ⟨⟨174724247314, 278628139008⟩, 19,
    [⟨⟨48479772187, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r37028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174724247314 278628139008 :=
  path (face J) hinv route13r37028 (by decide +kernel)

/-- Row (2,13), `t = 37115 + 59049z`: buyer `175134764818 + 278628139008z`. -/
def route13r37115 : Chain :=
  ⟨⟨175134764818, 278628139008⟩, 19,
    [⟨⟨147769957810, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨27333942868, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨12148419115, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1081078795, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨97187352427, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175134764818 278628139008 :=
  path (face J) hinv route13r37115 (by decide +kernel)

/-- Row (2,13), `t = 37210 + 59049z`: buyer `175583031058 + 278628139008z`. -/
def route13r37210 : Chain :=
  ⟨⟨175583031058, 278628139008⟩, 19,
    [⟨⟨48718054162, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8230454578, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨5780511307, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨812884402, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨48718054171, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r37210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175583031058 278628139008 :=
  path (face J) hinv route13r37210 (by decide +kernel)

/-- Row (2,13), `t = 37319 + 59049z`: buyer `176097357586 + 278628139008z`. -/
def route13r37319 : Chain :=
  ⟨⟨176097357586, 278628139008⟩, 19,
    [⟨⟨69569326450, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18322785595, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨97721523028, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176097357586 278628139008 :=
  path (face J) hinv route13r37319 (by decide +kernel)

/-- Row (2,13), `t = 37501 + 59049z`: buyer `176956141330 + 278628139008z`. -/
def route13r37501 : Chain :=
  ⟨⟨176956141330, 278628139008⟩, 19,
    [⟨⟨98198086987, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨728214571, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2301517684, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨98198086996, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176956141330 278628139008 :=
  path (face J) hinv route13r37501 (by decide +kernel)

/-- Row (2,13), `t = 37550 + 59049z`: buyer `177187352338 + 278628139008z`. -/
def route13r37550 : Chain :=
  ⟨⟨177187352338, 278628139008⟩, 19,
    [⟨⟨27654297940, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11666657044, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨36872397298, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨49163196340, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r37550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177187352338 278628139008 :=
  path (face J) hinv route13r37550 (by decide +kernel)

/-- Row (2,13), `t = 37592 + 59049z`: buyer `177385533202 + 278628139008z`. -/
def route13r37592 : Chain :=
  ⟨⟨177385533202, 278628139008⟩, 19,
    [⟨⟨98436368971, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨98436368980, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177385533202 278628139008 :=
  path (face J) hinv route13r37592 (by decide +kernel)

/-- Row (2,13), `t = 37604 + 59049z`: buyer `177442156306 + 278628139008z`. -/
def route13r37604 : Chain :=
  ⟨⟨177442156306, 278628139008⟩, 19,
    [⟨⟨98467790770, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨98467790779, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177442156306 278628139008 :=
  path (face J) hinv route13r37604 (by decide +kernel)

/-- Row (2,13), `t = 37712 + 59049z`: buyer `177951764242 + 278628139008z`. -/
def route13r37712 : Chain :=
  ⟨⟨177951764242, 278628139008⟩, 19,
    [⟨⟨150146801074, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨148125880459, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨9257867506, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨49375293490, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r37712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177951764242 278628139008 :=
  path (face J) hinv route13r37712 (by decide +kernel)

/-- Row (2,13), `t = 37796 + 59049z`: buyer `178348125970 + 278628139008z`. -/
def route13r37796 : Chain :=
  ⟨⟨178348125970, 278628139008⟩, 19,
    [⟨⟨52843889170, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨98970539563, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨148455809371, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r37796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178348125970 278628139008 :=
  path (face J) hinv route13r37796 (by decide +kernel)

/-- Row (2,13), `t = 37877 + 59049z`: buyer `178730331922 + 278628139008z`. -/
def route13r37877 : Chain :=
  ⟨⟨178730331922, 278628139008⟩, 19,
    [⟨⟨62764012306, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨99182636731, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r37877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178730331922 278628139008 :=
  path (face J) hinv route13r37877 (by decide +kernel)

/-- Row (2,13), `t = 37939 + 59049z`: buyer `179022884626 + 278628139008z`. -/
def route13r37939 : Chain :=
  ⟨⟨179022884626, 278628139008⟩, 19,
    [⟨⟨49672491346, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r37939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179022884626 278628139008 :=
  path (face J) hinv route13r37939 (by decide +kernel)

/-- Row (2,13), `t = 38093 + 59049z`: buyer `179749547794 + 278628139008z`. -/
def route13r38093 : Chain :=
  ⟨⟨179749547794, 278628139008⟩, 19,
    [⟨⟨53259125266, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨74811171835, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨74811171826, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨554782555, 859963392⟩, true, 17, 17⟩,
     ⟨⟨99748229131, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r38093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179749547794 278628139008 :=
  path (face J) hinv route13r38093 (by decide +kernel)

/-- Row (2,13), `t = 38263 + 59049z`: buyer `180551708434 + 278628139008z`. -/
def route13r38263 : Chain :=
  ⟨⟨180551708434, 278628139008⟩, 19,
    [⟨⟨56358771346, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨12524171410, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨835887538, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨56358771355, 86973087744⟩, true, 30, 30⟩], 19⟩

theorem row13r38263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180551708434 278628139008 :=
  path (face J) hinv route13r38263 (by decide +kernel)

/-- Row (2,13), `t = 38279 + 59049z`: buyer `180627205906 + 278628139008z`. -/
def route13r38279 : Chain :=
  ⟨⟨180627205906, 278628139008⟩, 19,
    [⟨⟨50117633515, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r38279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180627205906 278628139008 :=
  path (face J) hinv route13r38279 (by decide +kernel)

/-- Row (2,13), `t = 38561 + 59049z`: buyer `181957848850 + 278628139008z`. -/
def route13r38561 : Chain :=
  ⟨⟨181957848850, 278628139008⟩, 19,
    [⟨⟨151460518996, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨3155427604, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨37865129428, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨37865129419, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨31948703227, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r38561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181957848850 278628139008 :=
  path (face J) hinv route13r38561 (by decide +kernel)

/-- Row (2,13), `t = 38603 + 59049z`: buyer `182156029714 + 278628139008z`. -/
def route13r38603 : Chain :=
  ⟨⟨182156029714, 278628139008⟩, 19,
    [⟨⟨25270913908, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨42644667250, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1686629899, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨113719112587, 173946175488⟩, true, 31, 31⟩], 19⟩

theorem row13r38603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182156029714 278628139008 :=
  path (face J) hinv route13r38603 (by decide +kernel)

/-- Row (2,13), `t = 38734 + 59049z`: buyer `182774165266 + 278628139008z`. -/
def route13r38734 : Chain :=
  ⟨⟨182774165266, 278628139008⟩, 19,
    [⟨⟨50713338475, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3008628235, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨114105011572, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r38734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182774165266 278628139008 :=
  path (face J) hinv route13r38734 (by decide +kernel)

/-- Row (2,13), `t = 38764 + 59049z`: buyer `182915723026 + 278628139008z`. -/
def route13r38764 : Chain :=
  ⟨⟨182915723026, 278628139008⟩, 19,
    [⟨⟨101505231451, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r38764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182915723026 278628139008 :=
  path (face J) hinv route13r38764 (by decide +kernel)

/-- Row (2,13), `t = 38810 + 59049z`: buyer `183132778258 + 278628139008z`. -/
def route13r38810 : Chain :=
  ⟨⟨183132778258, 278628139008⟩, 19,
    [⟨⟨101625681682, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r38810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183132778258 278628139008 :=
  path (face J) hinv route13r38810 (by decide +kernel)

/-- Row (2,13), `t = 38845 + 59049z`: buyer `183297928978 + 278628139008z`. -/
def route13r38845 : Chain :=
  ⟨⟨183297928978, 278628139008⟩, 19,
    [⟨⟨114431994676, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨50858664283, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8592090418, 13060694016⟩, true, 13, 13⟩,
     ⟨⟨38143998235, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨38143998226, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r38845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183297928978 278628139008 :=
  path (face J) hinv route13r38845 (by decide +kernel)

/-- Row (2,13), `t = 38855 + 59049z`: buyer `183345114898 + 278628139008z`. -/
def route13r38855 : Chain :=
  ⟨⟨183345114898, 278628139008⟩, 19,
    [⟨⟨101743513435, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r38855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183345114898 278628139008 :=
  path (face J) hinv route13r38855 (by decide +kernel)

/-- Row (2,13), `t = 38946 + 59049z`: buyer `183774506770 + 278628139008z`. -/
def route13r38946 : Chain :=
  ⟨⟨183774506770, 278628139008⟩, 19,
    [⟨⟨163355117131, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨101981795419, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r38946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183774506770 278628139008 :=
  path (face J) hinv route13r38946 (by decide +kernel)

/-- Row (2,13), `t = 38992 + 59049z`: buyer `183991562002 + 278628139008z`. -/
def route13r38992 : Chain :=
  ⟨⟨183991562002, 278628139008⟩, 19,
    [⟨⟨102102245650, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r38992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183991562002 278628139008 :=
  path (face J) hinv route13r38992 (by decide +kernel)

/-- Row (2,13), `t = 39098 + 59049z`: buyer `184491732754 + 278628139008z`. -/
def route13r39098 : Chain :=
  ⟨⟨184491732754, 278628139008⟩, 19,
    [⟨⟨51189902443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨43191480187, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r39098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184491732754 278628139008 :=
  path (face J) hinv route13r39098 (by decide +kernel)

/-- Row (2,13), `t = 39116 + 59049z`: buyer `184576667410 + 278628139008z`. -/
def route13r39116 : Chain :=
  ⟨⟨184576667410, 278628139008⟩, 19,
    [⟨⟨102426937579, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨54689382955, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨48612784843, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨36459588628, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨102426937588, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r39116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184576667410 278628139008 :=
  path (face J) hinv route13r39116 (by decide +kernel)

/-- Row (2,13), `t = 39197 + 59049z`: buyer `184958873362 + 278628139008z`. -/
def route13r39197 : Chain :=
  ⟨⟨184958873362, 278628139008⟩, 19,
    [⟨⟨64951264171, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25659758683, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r39197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184958873362 278628139008 :=
  path (face J) hinv route13r39197 (by decide +kernel)

/-- Row (2,13), `t = 39288 + 59049z`: buyer `185388265234 + 278628139008z`. -/
def route13r39288 : Chain :=
  ⟨⟨185388265234, 278628139008⟩, 19,
    [⟨⟨156421348786, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨86802735979, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨102877316722, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r39288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185388265234 278628139008 :=
  path (face J) hinv route13r39288 (by decide +kernel)

/-- Row (2,13), `t = 39290 + 59049z`: buyer `185397702418 + 278628139008z`. -/
def route13r39290 : Chain :=
  ⟨⟨185397702418, 278628139008⟩, 19,
    [⟨⟨115742872882, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨25720638418, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32552683003, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r39290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185397702418 278628139008 :=
  path (face J) hinv route13r39290 (by decide +kernel)

/-- Row (2,13), `t = 39470 + 59049z`: buyer `186247048978 + 278628139008z`. -/
def route13r39470 : Chain :=
  ⟨⟨186247048978, 278628139008⟩, 19,
    [⟨⟨157145947570, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨87204836827, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨25838470171, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r39470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186247048978 278628139008 :=
  path (face J) hinv route13r39470 (by decide +kernel)

/-- Row (2,13), `t = 39622 + 59049z`: buyer `186964274962 + 278628139008z`. -/
def route13r39622 : Chain :=
  ⟨⟨186964274962, 278628139008⟩, 19,
    [⟨⟨12968986267, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨43770328660, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r39622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186964274962 278628139008 :=
  path (face J) hinv route13r39622 (by decide +kernel)

/-- Row (2,13), `t = 39695 + 59049z`: buyer `187308732178 + 278628139008z`. -/
def route13r39695 : Chain :=
  ⟨⟨187308732178, 278628139008⟩, 19,
    [⟨⟨98664681970, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨65776454578, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨1734340114, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨25985759860, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r39695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187308732178 278628139008 :=
  path (face J) hinv route13r39695 (by decide +kernel)

/-- Row (2,13), `t = 39890 + 59049z`: buyer `188228857618 + 278628139008z`. -/
def route13r39890 : Chain :=
  ⟨⟨188228857618, 278628139008⟩, 19,
    [⟨⟨58755174571, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7344396820, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6528352690, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨104453643691, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r39890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188228857618 278628139008 :=
  path (face J) hinv route13r39890 (by decide +kernel)

/-- Row (2,13), `t = 39968 + 59049z`: buyer `188596907794 + 278628139008z`. -/
def route13r39968 : Chain :=
  ⟨⟨188596907794, 278628139008⟩, 19,
    [⟨⟨117740121067, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨9811676692, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨129353140, 191102976⟩, false, 18, 18⟩,
     ⟨⟨39246700852, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨26164471348, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r39968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188596907794 278628139008 :=
  path (face J) hinv route13r39968 (by decide +kernel)

/-- Row (2,13), `t = 40052 + 59049z`: buyer `188993269522 + 278628139008z`. -/
def route13r40052 : Chain :=
  ⟨⟨188993269522, 278628139008⟩, 19,
    [⟨⟨159463071154, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨58993783867, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨29496891979, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨52438918996, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r40052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188993269522 278628139008 :=
  path (face J) hinv route13r40052 (by decide +kernel)

/-- Row (2,13), `t = 40072 + 59049z`: buyer `189087641362 + 278628139008z`. -/
def route13r40072 : Chain :=
  ⟨⟨189087641362, 278628139008⟩, 19,
    [⟨⟨66401147035, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨104930207659, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189087641362 278628139008 :=
  path (face J) hinv route13r40072 (by decide +kernel)

/-- Row (2,13), `t = 40234 + 59049z`: buyer `189852053266 + 278628139008z`. -/
def route13r40234 : Chain :=
  ⟨⟨189852053266, 278628139008⟩, 19,
    [⟨⟨160187669938, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨59261851099, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13169300338, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨52677200980, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r40234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189852053266 278628139008 :=
  path (face J) hinv route13r40234 (by decide +kernel)

/-- Row (2,13), `t = 40276 + 59049z`: buyer `190050234130 + 278628139008z`. -/
def route13r40276 : Chain :=
  ⟨⟨190050234130, 278628139008⟩, 19,
    [⟨⟨37540786987, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨25027191307, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨80177442580, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨105464378260, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190050234130 278628139008 :=
  path (face J) hinv route13r40276 (by decide +kernel)

/-- Row (2,13), `t = 40367 + 59049z`: buyer `190479626002 + 278628139008z`. -/
def route13r40367 : Chain :=
  ⟨⟨190479626002, 278628139008⟩, 19,
    [⟨⟨59457746386, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨52851329812, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨105702660244, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190479626002 278628139008 :=
  path (face J) hinv route13r40367 (by decide +kernel)

/-- Row (2,13), `t = 40458 + 59049z`: buyer `190909017874 + 278628139008z`. -/
def route13r40458 : Chain :=
  ⟨⟨190909017874, 278628139008⟩, 19,
    [⟨⟨169696904779, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨4965981652, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨105940942228, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190909017874 278628139008 :=
  path (face J) hinv route13r40458 (by decide +kernel)

/-- Row (2,13), `t = 40565 + 59049z`: buyer `191413907218 + 278628139008z`. -/
def route13r40565 : Chain :=
  ⟨⟨191413907218, 278628139008⟩, 19,
    [⟨⟨79665839956, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨59749379659, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨186927643, 272097792⟩, true, 9, 9⟩,
     ⟨⟨6638819995, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨26555279986, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r40565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191413907218 278628139008 :=
  path (face J) hinv route13r40565 (by decide +kernel)

/-- Row (2,13), `t = 40630 + 59049z`: buyer `191720615698 + 278628139008z`. -/
def route13r40630 : Chain :=
  ⟨⟨191720615698, 278628139008⟩, 19,
    [⟨⟨100988637076, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨106391321362, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191720615698 278628139008 :=
  path (face J) hinv route13r40630 (by decide +kernel)

/-- Row (2,13), `t = 40735 + 59049z`: buyer `192216067858 + 278628139008z`. -/
def route13r40735 : Chain :=
  ⟨⟨192216067858, 278628139008⟩, 19,
    [⟨⟨53333131051, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨42714681778, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨2373037867, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨50624807995, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r40735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192216067858 278628139008 :=
  path (face J) hinv route13r40735 (by decide +kernel)

/-- Row (2,13), `t = 40812 + 59049z`: buyer `192579399442 + 278628139008z`. -/
def route13r40812 : Chain :=
  ⟨⟨192579399442, 278628139008⟩, 19,
    [⟨⟨67627333684, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨90169778251, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨106867885330, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192579399442 278628139008 :=
  path (face J) hinv route13r40812 (by decide +kernel)

/-- Row (2,13), `t = 40903 + 59049z`: buyer `193008791314 + 278628139008z`. -/
def route13r40903 : Chain :=
  ⟨⟨193008791314, 278628139008⟩, 19,
    [⟨⟨33889060747, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨107106167314, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r40903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193008791314 278628139008 :=
  path (face J) hinv route13r40903 (by decide +kernel)

/-- Row (2,13), `t = 41077 + 59049z`: buyer `193829826322 + 278628139008z`. -/
def route13r41077 : Chain :=
  ⟨⟨193829826322, 278628139008⟩, 19,
    [⟨⟨153149492404, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨53780891707, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r41077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193829826322 278628139008 :=
  path (face J) hinv route13r41077 (by decide +kernel)

/-- Row (2,13), `t = 41141 + 59049z`: buyer `194131816210 + 278628139008z`. -/
def route13r41141 : Chain :=
  ⟨⟨194131816210, 278628139008⟩, 19,
    [⟨⟨30298884283, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨107729366194, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12782341810, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨107729366347, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194131816210 278628139008 :=
  path (face J) hinv route13r41141 (by decide +kernel)

/-- Row (2,13), `t = 41323 + 59049z`: buyer `194990599954 + 278628139008z`. -/
def route13r41323 : Chain :=
  ⟨⟨194990599954, 278628139008⟩, 19,
    [⟨⟨121731671602, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3381435307, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨108205930315, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194990599954 278628139008 :=
  path (face J) hinv route13r41323 (by decide +kernel)

/-- Row (2,13), `t = 41334 + 59049z`: buyer `195042504466 + 278628139008z`. -/
def route13r41334 : Chain :=
  ⟨⟨195042504466, 278628139008⟩, 19,
    [⟨⟨164567113138, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨108234733627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨136984584754, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r41334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195042504466 278628139008 :=
  path (face J) hinv route13r41334 (by decide +kernel)

/-- Row (2,13), `t = 41414 + 59049z`: buyer `195419991826 + 278628139008z`. -/
def route13r41414 : Chain :=
  ⟨⟨195419991826, 278628139008⟩, 19,
    [⟨⟨81333159220, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨108444212299, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195419991826 278628139008 :=
  path (face J) hinv route13r41414 (by decide +kernel)

/-- Row (2,13), `t = 41416 + 59049z`: buyer `195429429010 + 278628139008z`. -/
def route13r41416 : Chain :=
  ⟨⟨195429429010, 278628139008⟩, 19,
    [⟨⟨54224724628, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30501407602, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨137256334228, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r41416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195429429010 278628139008 :=
  path (face J) hinv route13r41416 (by decide +kernel)

/-- Row (2,13), `t = 41488 + 59049z`: buyer `195769167634 + 278628139008z`. -/
def route13r41488 : Chain :=
  ⟨⟨195769167634, 278628139008⟩, 19,
    [⟨⟨54318990034, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨162956970100, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r41488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195769167634 278628139008 :=
  path (face J) hinv route13r41488 (by decide +kernel)

/-- Row (2,13), `t = 41699 + 59049z`: buyer `196764790546 + 278628139008z`. -/
def route13r41699 : Chain :=
  ⟨⟨196764790546, 278628139008⟩, 19,
    [⟨⟨166020292018, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨51822825490, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨30709822411, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨109190480050, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196764790546 278628139008 :=
  path (face J) hinv route13r41699 (by decide +kernel)

/-- Row (2,13), `t = 41881 + 59049z`: buyer `197623574290 + 278628139008z`. -/
def route13r41881 : Chain :=
  ⟨⟨197623574290, 278628139008⟩, 19,
    [⟨⟨19518377707, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨185063137012, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨109667044018, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197623574290 278628139008 :=
  path (face J) hinv route13r41881 (by decide +kernel)

/-- Row (2,13), `t = 41891 + 59049z`: buyer `197670760210 + 278628139008z`. -/
def route13r41891 : Chain :=
  ⟨⟨197670760210, 278628139008⟩, 19,
    [⟨⟨6507679348, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨109693228852, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197670760210 278628139008 :=
  path (face J) hinv route13r41891 (by decide +kernel)

/-- Row (2,13), `t = 41903 + 59049z`: buyer `197727383314 + 278628139008z`. -/
def route13r41903 : Chain :=
  ⟨⟨197727383314, 278628139008⟩, 19,
    [⟨⟨52076347867, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨109724650651, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r41903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197727383314 278628139008 :=
  path (face J) hinv route13r41903 (by decide +kernel)

/-- Row (2,13), `t = 41982 + 59049z`: buyer `198100152082 + 278628139008z`. -/
def route13r41982 : Chain :=
  ⟨⟨198100152082, 278628139008⟩, 19,
    [⟨⟨69566034196, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨23188678066, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨33016692043, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨61836474898, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨109931510836, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r41982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198100152082 278628139008 :=
  path (face J) hinv route13r41982 (by decide +kernel)

/-- Row (2,13), `t = 42145 + 59049z`: buyer `198869282578 + 278628139008z`. -/
def route13r42145 : Chain :=
  ⟨⟨198869282578, 278628139008⟩, 19,
    [⟨⟨55179161803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41384371339, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨23278708882, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨139672253332, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r42145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198869282578 278628139008 :=
  path (face J) hinv route13r42145 (by decide +kernel)

/-- Row (2,13), `t = 42146 + 59049z`: buyer `198874001170 + 278628139008z`. -/
def route13r42146 : Chain :=
  ⟨⟨198874001170, 278628139008⟩, 19,
    [⟨⟨167799938482, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨58925629972, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨55180471051, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46558522450, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r42146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198874001170 278628139008 :=
  path (face J) hinv route13r42146 (by decide +kernel)

/-- Row (2,13), `t = 42164 + 59049z`: buyer `198958935826 + 278628139008z`. -/
def route13r42164 : Chain :=
  ⟨⟨198958935826, 278628139008⟩, 19,
    [⟨⟨167871602098, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨110408074795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4366725643, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨110408074804, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r42164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198958935826 278628139008 :=
  path (face J) hinv route13r42164 (by decide +kernel)

/-- Row (2,13), `t = 42176 + 59049z`: buyer `199015558930 + 278628139008z`. -/
def route13r42176 : Chain :=
  ⟨⟨199015558930, 278628139008⟩, 19,
    [⟨⟨110439496594, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨110439496603, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r42176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199015558930 278628139008 :=
  path (face J) hinv route13r42176 (by decide +kernel)

/-- Row (2,13), `t = 42221 + 59049z`: buyer `199227895570 + 278628139008z`. -/
def route13r42221 : Chain :=
  ⟨⟨199227895570, 278628139008⟩, 19,
    [⟨⟨168098536882, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨110557328347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨186565491595, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r42221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199227895570 278628139008 :=
  path (face J) hinv route13r42221 (by decide +kernel)

/-- Row (2,13), `t = 42301 + 59049z`: buyer `199605382930 + 278628139008z`. -/
def route13r42301 : Chain :=
  ⟨⟨199605382930, 278628139008⟩, 19,
    [⟨⟨39428223787, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨110766807019, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r42301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199605382930 278628139008 :=
  path (face J) hinv route13r42301 (by decide +kernel)

/-- Row (2,13), `t = 42483 + 59049z`: buyer `200464166674 + 278628139008z`. -/
def route13r42483 : Chain :=
  ⟨⟨200464166674, 278628139008⟩, 19,
    [⟨⟨178190370379, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨111243370987, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r42483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200464166674 278628139008 :=
  path (face J) hinv route13r42483 (by decide +kernel)

/-- Row (2,13), `t = 43142 + 59049z`: buyer `203573718802 + 278628139008z`. -/
def route13r43142 : Chain :=
  ⟨⟨203573718802, 278628139008⟩, 19,
    [⟨⟨60318138898, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨15886258804, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨112968951508, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r43142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203573718802 278628139008 :=
  path (face J) hinv route13r43142 (by decide +kernel)

/-- Row (2,13), `t = 43373 + 59049z`: buyer `204663713554 + 278628139008z`. -/
def route13r43373 : Chain :=
  ⟨⟨204663713554, 278628139008⟩, 19,
    [⟨⟨53903200276, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨56786910130, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨170360732116, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨56786910580, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204663713554 278628139008 :=
  path (face J) hinv route13r43373 (by decide +kernel)

/-- Row (2,13), `t = 43415 + 59049z`: buyer `204861894418 + 278628139008z`. -/
def route13r43415 : Chain :=
  ⟨⟨204861894418, 278628139008⟩, 19,
    [⟨⟨80933094091, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨7105237291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22228939, 30233088⟩, true, 9, 9⟩,
     ⟨⟨113683797460, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r43415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204861894418 278628139008 :=
  path (face J) hinv route13r43415 (by decide +kernel)

/-- Row (2,13), `t = 43535 + 59049z`: buyer `205428125458 + 278628139008z`. -/
def route13r43535 : Chain :=
  ⟨⟨205428125458, 278628139008⟩, 19,
    [⟨⟨192371651083, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨192371649940, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨1001935675, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨56999007730, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205428125458 278628139008 :=
  path (face J) hinv route13r43535 (by decide +kernel)

/-- Row (2,13), `t = 43670 + 59049z`: buyer `206065135378 + 278628139008z`. -/
def route13r43670 : Chain :=
  ⟨⟨206065135378, 278628139008⟩, 19,
    [⟨⟨144726130747, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨57175755355, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206065135378 278628139008 :=
  path (face J) hinv route13r43670 (by decide +kernel)

/-- Row (2,13), `t = 43700 + 59049z`: buyer `206206693138 + 278628139008z`. -/
def route13r43700 : Chain :=
  ⟨⟨206206693138, 278628139008⟩, 19,
    [⟨⟨27154790866, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨114430065211, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r43700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206206693138 278628139008 :=
  path (face J) hinv route13r43700 (by decide +kernel)

/-- Row (2,13), `t = 43717 + 59049z`: buyer `206286909202 + 278628139008z`. -/
def route13r43717 : Chain :=
  ⟨⟨206286909202, 278628139008⟩, 19,
    [⟨⟨14309322427, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨57237289714, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206286909202 278628139008 :=
  path (face J) hinv route13r43717 (by decide +kernel)

/-- Row (2,13), `t = 43852 + 59049z`: buyer `206923919122 + 278628139008z`. -/
def route13r43852 : Chain :=
  ⟨⟨206923919122, 278628139008⟩, 19,
    [⟨⟨174592056754, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨18166160251, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨57414037339, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r43852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206923919122 278628139008 :=
  path (face J) hinv route13r43852 (by decide +kernel)

/-- Row (2,13), `t = 43882 + 59049z`: buyer `207065476882 + 278628139008z`. -/
def route13r43882 : Chain :=
  ⟨⟨207065476882, 278628139008⟩, 19,
    [⟨⟨28726657291, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24238117108, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9089293915, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨114906629179, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r43882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207065476882 278628139008 :=
  path (face J) hinv route13r43882 (by decide +kernel)

/-- Row (2,13), `t = 43973 + 59049z`: buyer `207494868754 + 278628139008z`. -/
def route13r43973 : Chain :=
  ⟨⟨207494868754, 278628139008⟩, 19,
    [⟨⟨194307037579, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨115144911154, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨115144911163, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r43973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207494868754 278628139008 :=
  path (face J) hinv route13r43973 (by decide +kernel)

/-- Row (2,13), `t = 43996 + 59049z`: buyer `207603396370 + 278628139008z`. -/
def route13r43996 : Chain :=
  ⟨⟨207603396370, 278628139008⟩, 19,
    [⟨⟨175165365682, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨14400642034, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨86403852235, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨48602166868, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r43996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207603396370 278628139008 :=
  path (face J) hinv route13r43996 (by decide +kernel)

/-- Row (2,13), `t = 44125 + 59049z`: buyer `208212094738 + 278628139008z`. -/
def route13r44125 : Chain :=
  ⟨⟨208212094738, 278628139008⟩, 19,
    [⟨⟨57771460306, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨97489339282, 130459631616⟩, false, 29, 29⟩], 19⟩

theorem row13r44125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208212094738 278628139008 :=
  path (face J) hinv route13r44125 (by decide +kernel)

/-- Row (2,13), `t = 44354 + 59049z`: buyer `209292652306 + 278628139008z`. -/
def route13r44354 : Chain :=
  ⟨⟨209292652306, 278628139008⟩, 19,
    [⟨⟨14517819163, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r44354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209292652306 278628139008 :=
  path (face J) hinv route13r44354 (by decide +kernel)

/-- Row (2,13), `t = 44374 + 59049z`: buyer `209387024146 + 278628139008z`. -/
def route13r44374 : Chain :=
  ⟨⟨209387024146, 278628139008⟩, 19,
    [⟨⟨58097461483, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨21786548059, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨58097461492, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨196078932532, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r44374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209387024146 278628139008 :=
  path (face J) hinv route13r44374 (by decide +kernel)

/-- Row (2,13), `t = 44627 + 59049z`: buyer `210580827922 + 278628139008z`. -/
def route13r44627 : Chain :=
  ⟨⟨210580827922, 278628139008⟩, 19,
    [⟨⟨14607174907, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32866143499, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨175286098900, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r44627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210580827922 278628139008 :=
  path (face J) hinv route13r44627 (by decide +kernel)

/-- Row (2,13), `t = 44747 + 59049z`: buyer `211147058962 + 278628139008z`. -/
def route13r44747 : Chain :=
  ⟨⟨211147058962, 278628139008⟩, 19,
    [⟨⟨29292904315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7323226075, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨74147664052, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r44747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211147058962 278628139008 :=
  path (face J) hinv route13r44747 (by decide +kernel)

/-- Row (2,13), `t = 44804 + 59049z`: buyer `211416018706 + 278628139008z`. -/
def route13r44804 : Chain :=
  ⟨⟨211416018706, 278628139008⟩, 19,
    [⟨⟨111363170347, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨4124561842, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨14665108852, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r44804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211416018706 278628139008 :=
  path (face J) hinv route13r44804 (by decide +kernel)

/-- Row (2,13), `t = 44921 + 59049z`: buyer `211968093970 + 278628139008z`. -/
def route13r44921 : Chain :=
  ⟨⟨211968093970, 278628139008⟩, 19,
    [⟨⟨178848079282, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨132330637531, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨581531122, 764411904⟩, true, 20, 20⟩,
     ⟨⟨58813616683, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r44921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211968093970 278628139008 :=
  path (face J) hinv route13r44921 (by decide +kernel)

/-- Row (2,13), `t = 45030 + 59049z`: buyer `212482420498 + 278628139008z`. -/
def route13r45030 : Chain :=
  ⟨⟨212482420498, 278628139008⟩, 19,
    [⟨⟨117912648043, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨655809940, 859963392⟩, true, 17, 17⟩,
     ⟨⟨117912648052, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r45030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212482420498 278628139008 :=
  path (face J) hinv route13r45030 (by decide +kernel)

/-- Row (2,13), `t = 45293 + 59049z`: buyer `213723410194 + 278628139008z`. -/
def route13r45293 : Chain :=
  ⟨⟨213723410194, 278628139008⟩, 19,
    [⟨⟨7036161652, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨25017463666, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨31662727444, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨118601309170, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r45293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213723410194 278628139008 :=
  path (face J) hinv route13r45293 (by decide +kernel)

/-- Row (2,13), `t = 45295 + 59049z`: buyer `213732847378 + 278628139008z`. -/
def route13r45295 : Chain :=
  ⟨⟨213732847378, 278628139008⟩, 19,
    [⟨⟨29651636530, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨133432364404, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r45295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213732847378 278628139008 :=
  path (face J) hinv route13r45295 (by decide +kernel)

/-- Row (2,13), `t = 45326 + 59049z`: buyer `213879123730 + 278628139008z`. -/
def route13r45326 : Chain :=
  ⟨⟨213879123730, 278628139008⟩, 19,
    [⟨⟨118687719115, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r45326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213879123730 278628139008 :=
  path (face J) hinv route13r45326 (by decide +kernel)

/-- Row (2,13), `t = 45659 + 59049z`: buyer `215450414866 + 278628139008z`. -/
def route13r45659 : Chain :=
  ⟨⟨215450414866, 278628139008⟩, 19,
    [⟨⟨134504633332, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨21279053323, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨119559674098, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨151317712306, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨50439237499, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r45659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215450414866 278628139008 :=
  path (face J) hinv route13r45659 (by decide +kernel)

/-- Row (2,13), `t = 45759 + 59049z`: buyer `215922274066 + 278628139008z`. -/
def route13r45759 : Chain :=
  ⟨⟨215922274066, 278628139008⟩, 19,
    [⟨⟨191930910283, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨119821522546, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨202198819060, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r45759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215922274066 278628139008 :=
  path (face J) hinv route13r45759 (by decide +kernel)

/-- Row (2,13), `t = 45790 + 59049z`: buyer `216068550418 + 278628139008z`. -/
def route13r45790 : Chain :=
  ⟨⟨216068550418, 278628139008⟩, 19,
    [⟨⟨29975673844, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44963510779, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨151751848852, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r45790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216068550418 278628139008 :=
  path (face J) hinv route13r45790 (by decide +kernel)

/-- Row (2,13), `t = 46190 + 59049z`: buyer `217955987218 + 278628139008z`. -/
def route13r46190 : Chain :=
  ⟨⟨217955987218, 278628139008⟩, 19,
    [⟨⟨120950088715, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨51025818763, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨120950088724, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r46190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217955987218 278628139008 :=
  path (face J) hinv route13r46190 (by decide +kernel)

/-- Row (2,13), `t = 46235 + 59049z`: buyer `218168323858 + 278628139008z`. -/
def route13r46235 : Chain :=
  ⟨⟨218168323858, 278628139008⟩, 19,
    [⟨⟨184079523250, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨121067920468, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨177345586, 226492416⟩, false, 23, 23⟩,
     ⟨⟨90800940340, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨25537764466, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨25537764475, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r46235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218168323858 278628139008 :=
  path (face J) hinv route13r46235 (by decide +kernel)

/-- Row (2,13), `t = 46271 + 59049z`: buyer `218338193170 + 278628139008z`. -/
def route13r46271 : Chain :=
  ⟨⟨218338193170, 278628139008⟩, 19,
    [⟨⟨68153729554, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨121162185874, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r46271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218338193170 278628139008 :=
  path (face J) hinv route13r46271 (by decide +kernel)

/-- Row (2,13), `t = 46544 + 59049z`: buyer `219626368786 + 278628139008z`. -/
def route13r46544 : Chain :=
  ⟨⟨219626368786, 278628139008⟩, 19,
    [⟨⟨185309748658, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨45703886932, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨115687964116, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨121877031826, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r46544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219626368786 278628139008 :=
  path (face J) hinv route13r46544 (by decide +kernel)

/-- Row (2,13), `t = 46567 + 59049z`: buyer `219734896402 + 278628139008z`. -/
def route13r46567 : Chain :=
  ⟨⟨219734896402, 278628139008⟩, 19,
    [⟨⟨30484314235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨48829977010, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨2712776491, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨57872565307, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r46567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219734896402 278628139008 :=
  path (face J) hinv route13r46567 (by decide +kernel)

/-- Row (2,13), `t = 46817 + 59049z`: buyer `220914544402 + 278628139008z`. -/
def route13r46817 : Chain :=
  ⟨⟨220914544402, 278628139008⟩, 19,
    [⟨⟨17239482811, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨122591877778, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨68957931250, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r46817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220914544402 278628139008 :=
  path (face J) hinv route13r46817 (by decide +kernel)

/-- Row (2,13), `t = 47146 + 59049z`: buyer `222466961170 + 278628139008z`. -/
def route13r47146 : Chain :=
  ⟨⟨222466961170, 278628139008⟩, 19,
    [⟨⟨21972045547, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨87888182194, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨123453358795, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r47146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222466961170 278628139008 :=
  path (face J) hinv route13r47146 (by decide +kernel)

/-- Row (2,13), `t = 47327 + 59049z`: buyer `223321026322 + 278628139008z`. -/
def route13r47327 : Chain :=
  ⟨⟨223321026322, 278628139008⟩, 19,
    [⟨⟨66169192978, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨123927304267, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨123927304555, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨39211373620, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r47327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223321026322 278628139008 :=
  path (face J) hinv route13r47327 (by decide +kernel)

/-- Row (2,13), `t = 47477 + 59049z`: buyer `224028815122 + 278628139008z`. -/
def route13r47477 : Chain :=
  ⟨⟨224028815122, 278628139008⟩, 19,
    [⟨⟨118006947883, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2185313842, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨186480115291, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨31080019195, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r47477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224028815122 278628139008 :=
  path (face J) hinv route13r47477 (by decide +kernel)

/-- Row (2,13), `t = 47659 + 59049z`: buyer `224887598866 + 278628139008z`. -/
def route13r47659 : Chain :=
  ⟨⟨224887598866, 278628139008⟩, 19,
    [⟨⟨187194961099, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨31199160187, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r47659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224887598866 278628139008 :=
  path (face J) hinv route13r47659 (by decide +kernel)

/-- Row (2,13), `t = 47675 + 59049z`: buyer `224963096338 + 278628139008z`. -/
def route13r47675 : Chain :=
  ⟨⟨224963096338, 278628139008⟩, 19,
    [⟨⟨105332515156, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨231443515, 286654464⟩, false, 17, 17⟩,
     ⟨⟨7802408530, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r47675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224963096338 278628139008 :=
  path (face J) hinv route13r47675 (by decide +kernel)

/-- Row (2,13), `t = 47782 + 59049z`: buyer `225467985682 + 278628139008z`. -/
def route13r47782 : Chain :=
  ⟨⟨225467985682, 278628139008⟩, 19,
    [⟨⟨125118714196, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11729879380, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨100207993042, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨105568914484, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨59382514747, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r47782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225467985682 278628139008 :=
  path (face J) hinv route13r47782 (by decide +kernel)

/-- Row (2,13), `t = 47792 + 59049z`: buyer `225515171602 + 278628139008z`. -/
def route13r47792 : Chain :=
  ⟨⟨225515171602, 278628139008⟩, 19,
    [⟨⟨31286224756, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨309348658, 382205952⟩, false, 19, 19⟩,
     ⟨⟨140788011412, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r47792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225515171602 278628139008 :=
  path (face J) hinv route13r47792 (by decide +kernel)

/-- Row (2,13), `t = 47795 + 59049z`: buyer `225529327378 + 278628139008z`. -/
def route13r47795 : Chain :=
  ⟨⟨225529327378, 278628139008⟩, 19,
    [⟨⟨190290369970, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨79198227442, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨31288188619, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨125152754482, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r47795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225529327378 278628139008 :=
  path (face J) hinv route13r47795 (by decide +kernel)

/-- Row (2,13), `t = 47896 + 59049z`: buyer `226005905170 + 278628139008z`. -/
def route13r47896 : Chain :=
  ⟨⟨226005905170, 278628139008⟩, 19,
    [⟨⟨125417221291, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8818398379, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨125417221300, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r47896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226005905170 278628139008 :=
  path (face J) hinv route13r47896 (by decide +kernel)

/-- Row (2,13), `t = 47999 + 59049z`: buyer `226491920146 + 278628139008z`. -/
def route13r47999 : Chain :=
  ⟨⟨226491920146, 278628139008⟩, 19,
    [⟨⟨125686925083, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r47999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226491920146 278628139008 :=
  path (face J) hinv route13r47999 (by decide +kernel)

/-- Row (2,13), `t = 48025 + 59049z`: buyer `226614603538 + 278628139008z`. -/
def route13r48025 : Chain :=
  ⟨⟨226614603538, 278628139008⟩, 19,
    [⟨⟨31438751410, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29842252372, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨59684504635, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r48025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226614603538 278628139008 :=
  path (face J) hinv route13r48025 (by decide +kernel)

/-- Row (2,13), `t = 48181 + 59049z`: buyer `227350703890 + 278628139008z`. -/
def route13r48181 : Chain :=
  ⟨⟨227350703890, 278628139008⟩, 19,
    [⟨⟨126163489051, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r48181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227350703890 278628139008 :=
  path (face J) hinv route13r48181 (by decide +kernel)

/-- Row (2,13), `t = 48242 + 59049z`: buyer `227638538002 + 278628139008z`. -/
def route13r48242 : Chain :=
  ⟨⟨227638538002, 278628139008⟩, 19,
    [⟨⟨192070016434, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨213170427892, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨189484824340, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨63161608267, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r48242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227638538002 278628139008 :=
  path (face J) hinv route13r48242 (by decide +kernel)

/-- Row (2,13), `t = 48310 + 59049z`: buyer `227959402258 + 278628139008z`. -/
def route13r48310 : Chain :=
  ⟨⟨227959402258, 278628139008⟩, 19,
    [⟨⟨63250636699, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1976582395, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨213470898868, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r48310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227959402258 278628139008 :=
  path (face J) hinv route13r48310 (by decide +kernel)

/-- Row (2,13), `t = 48407 + 59049z`: buyer `228417105682 + 278628139008z`. -/
def route13r48407 : Chain :=
  ⟨⟨228417105682, 278628139008⟩, 19,
    [⟨⟨67679142418, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨126755266267, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23766612427, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨95066449714, 115964116992⟩, false, 32, 32⟩], 19⟩

theorem row13r48407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228417105682 278628139008 :=
  path (face J) hinv route13r48407 (by decide +kernel)

/-- Row (2,13), `t = 48431 + 59049z`: buyer `228530351890 + 278628139008z`. -/
def route13r48431 : Chain :=
  ⟨⟨228530351890, 278628139008⟩, 19,
    [⟨⟨126818109883, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r48431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228530351890 278628139008 :=
  path (face J) hinv route13r48431 (by decide +kernel)

/-- Row (2,13), `t = 48624 + 59049z`: buyer `229441040146 + 278628139008z`. -/
def route13r48624 : Chain :=
  ⟨⟨229441040146, 278628139008⟩, 19,
    [⟨⟨127323477163, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨13428647956, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨161143775794, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r48624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229441040146 278628139008 :=
  path (face J) hinv route13r48624 (by decide +kernel)

/-- Row (2,13), `t = 48631 + 59049z`: buyer `229474070290 + 278628139008z`. -/
def route13r48631 : Chain :=
  ⟨⟨229474070290, 278628139008⟩, 19,
    [⟨⟨143259532372, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨95506354900, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨30218807602, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15917725819, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r48631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229474070290 278628139008 :=
  path (face J) hinv route13r48631 (by decide +kernel)

/-- Row (2,13), `t = 48674 + 59049z`: buyer `229676969746 + 278628139008z`. -/
def route13r48674 : Chain :=
  ⟨⟨229676969746, 278628139008⟩, 19,
    [⟨⟨63727200667, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r48674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229676969746 278628139008 :=
  path (face J) hinv route13r48674 (by decide +kernel)

/-- Row (2,13), `t = 48704 + 59049z`: buyer `229818527506 + 278628139008z`. -/
def route13r48704 : Chain :=
  ⟨⟨229818527506, 278628139008⟩, 19,
    [⟨⟨161408897227, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨127532955835, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r48704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229818527506 278628139008 :=
  path (face J) hinv route13r48704 (by decide +kernel)

/-- Row (2,13), `t = 48856 + 59049z`: buyer `230535753490 + 278628139008z`. -/
def route13r48856 : Chain :=
  ⟨⟨230535753490, 278628139008⟩, 19,
    [⟨⟨215883503947, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨63965482651, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r48856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230535753490 278628139008 :=
  path (face J) hinv route13r48856 (by decide +kernel)

/-- Row (2,13), `t = 48943 + 59049z`: buyer `230946270994 + 278628139008z`. -/
def route13r48943 : Chain :=
  ⟨⟨230946270994, 278628139008⟩, 19,
    [⟨⟨45619016491, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨128158773355, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r48943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230946270994 278628139008 :=
  path (face J) hinv route13r48943 (by decide +kernel)

/-- Row (2,13), `t = 48947 + 59049z`: buyer `230965145362 + 278628139008z`. -/
def route13r48947 : Chain :=
  ⟨⟨230965145362, 278628139008⟩, 19,
    [⟨⟨54071401195, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨712855387, 859963392⟩, true, 17, 17⟩,
     ⟨⟨96126935707, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24031733707, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨64084623643, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r48947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230965145362 278628139008 :=
  path (face J) hinv route13r48947 (by decide +kernel)

/-- Row (2,13), `t = 49025 + 59049z`: buyer `231333195538 + 278628139008z`. -/
def route13r49025 : Chain :=
  ⟨⟨231333195538, 278628139008⟩, 19,
    [⟨⟨32093372242, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10843743538, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨216630262612, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨192560233483, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r49025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231333195538 278628139008 :=
  path (face J) hinv route13r49025 (by decide +kernel)

/-- Row (2,13), `t = 49105 + 59049z`: buyer `231710682898 + 278628139008z`. -/
def route13r49105 : Chain :=
  ⟨⟨231710682898, 278628139008⟩, 19,
    [⟨⟨10171113652, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨64291483828, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r49105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231710682898 278628139008 :=
  path (face J) hinv route13r49105 (by decide +kernel)

/-- Row (2,13), `t = 49196 + 59049z`: buyer `232140074770 + 278628139008z`. -/
def route13r49196 : Chain :=
  ⟨⟨232140074770, 278628139008⟩, 19,
    [⟨⟨195868188082, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨30569886388, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨64410624820, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r49196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232140074770 278628139008 :=
  path (face J) hinv route13r49196 (by decide +kernel)

/-- Row (2,13), `t = 49287 + 59049z`: buyer `232569466642 + 278628139008z`. -/
def route13r49287 : Chain :=
  ⟨⟨232569466642, 278628139008⟩, 19,
    [⟨⟨206728414795, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨64529765515, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨64529765812, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r49287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232569466642 278628139008 :=
  path (face J) hinv route13r49287 (by decide +kernel)

/-- Row (2,13), `t = 49379 + 59049z`: buyer `233003577106 + 278628139008z`. -/
def route13r49379 : Chain :=
  ⟨⟨233003577106, 278628139008⟩, 19,
    [⟨⟨64650216043, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨54548619787, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨218194479154, 260919263232⟩, false, 30, 30⟩], 19⟩

theorem row13r49379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233003577106 278628139008 :=
  path (face J) hinv route13r49379 (by decide +kernel)

/-- Row (2,13), `t = 49403 + 59049z`: buyer `233116823314 + 278628139008z`. -/
def route13r49403 : Chain :=
  ⟨⟨233116823314, 278628139008⟩, 19,
    [⟨⟨81862697899, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2158489099, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨48511228411, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨54575131924, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨64681637842, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r49403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233116823314 278628139008 :=
  path (face J) hinv route13r49403 (by decide +kernel)

/-- Row (2,13), `t = 49523 + 59049z`: buyer `233683054354 + 278628139008z`. -/
def route13r49523 : Chain :=
  ⟨⟨233683054354, 278628139008⟩, 19,
    [⟨⟨46159615675, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨129677493691, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r49523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 233683054354 278628139008 :=
  path (face J) hinv route13r49523 (by decide +kernel)

/-- Row (2,13), `t = 49651 + 59049z`: buyer `234287034130 + 278628139008z`. -/
def route13r49651 : Chain :=
  ⟨⟨234287034130, 278628139008⟩, 19,
    [⟨⟨41136818059, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨12188686834, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨65006329780, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r49651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234287034130 278628139008 :=
  path (face J) hinv route13r49651 (by decide +kernel)

/-- Row (2,13), `t = 49676 + 59049z`: buyer `234404998930 + 278628139008z`. -/
def route13r49676 : Chain :=
  ⟨⟨234404998930, 278628139008⟩, 19,
    [⟨⟨65039060818, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r49676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234404998930 278628139008 :=
  path (face J) hinv route13r49676 (by decide +kernel)

/-- Row (2,13), `t = 50039 + 59049z`: buyer `236117847826 + 278628139008z`. -/
def route13r50039 : Chain :=
  ⟨⟨236117847826, 278628139008⟩, 19,
    [⟨⟨65514315547, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r50039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236117847826 278628139008 :=
  path (face J) hinv route13r50039 (by decide +kernel)

/-- Row (2,13), `t = 50456 + 59049z`: buyer `238085500690 + 278628139008z`. -/
def route13r50456 : Chain :=
  ⟨⟨238085500690, 278628139008⟩, 19,
    [⟨⟨200884641202, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨167215056715, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨132120538642, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r50456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238085500690 278628139008 :=
  path (face J) hinv route13r50456 (by decide +kernel)

/-- Row (2,13), `t = 50557 + 59049z`: buyer `238562078482 + 278628139008z`. -/
def route13r50557 : Chain :=
  ⟨⟨238562078482, 278628139008⟩, 19,
    [⟨⟨132385005460, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨223399696843, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨3102773554, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨55849924180, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r50557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238562078482 278628139008 :=
  path (face J) hinv route13r50557 (by decide +kernel)

/-- Row (2,13), `t = 50671 + 59049z`: buyer `239099997970 + 278628139008z`. -/
def route13r50671 : Chain :=
  ⟨⟨239099997970, 278628139008⟩, 19,
    [⟨⟨49756317211, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4664654731, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨132683512564, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r50671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239099997970 278628139008 :=
  path (face J) hinv route13r50671 (by decide +kernel)

/-- Row (2,13), `t = 50717 + 59049z`: buyer `239317053202 + 278628139008z`. -/
def route13r50717 : Chain :=
  ⟨⟨239317053202, 278628139008⟩, 19,
    [⟨⟨132803962795, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r50717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239317053202 278628139008 :=
  path (face J) hinv route13r50717 (by decide +kernel)

/-- Row (2,13), `t = 50729 + 59049z`: buyer `239373676306 + 278628139008z`. -/
def route13r50729 : Chain :=
  ⟨⟨239373676306, 278628139008⟩, 19,
    [⟨⟨132835384594, 154618822656⟩, true, 34, 34⟩], 19⟩

theorem row13r50729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239373676306 278628139008 :=
  path (face J) hinv route13r50729 (by decide +kernel)

/-- Row (2,13), `t = 50843 + 59049z`: buyer `239911595794 + 278628139008z`. -/
def route13r50843 : Chain :=
  ⟨⟨239911595794, 278628139008⟩, 19,
    [⟨⟨63186593131, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨234288667, 272097792⟩, false, 9, 9⟩,
     ⟨⟨99850418452, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨84248790859, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨133133891698, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r50843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239911595794 278628139008 :=
  path (face J) hinv route13r50843 (by decide +kernel)

/-- Row (2,13), `t = 50853 + 59049z`: buyer `239958781714 + 278628139008z`. -/
def route13r50853 : Chain :=
  ⟨⟨239958781714, 278628139008⟩, 19,
    [⟨⟨56176907284, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨133160076532, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r50853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239958781714 278628139008 :=
  path (face J) hinv route13r50853 (by decide +kernel)

/-- Row (2,13), `t = 51025 + 59049z`: buyer `240770379538 + 278628139008z`. -/
def route13r51025 : Chain :=
  ⟨⟨240770379538, 278628139008⟩, 19,
    [⟨⟨203150007730, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨112733821963, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨5284397899, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨5944947643, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨133610455666, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r51025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240770379538 278628139008 :=
  path (face J) hinv route13r51025 (by decide +kernel)

/-- Row (2,13), `t = 51185 + 59049z`: buyer `241525354258 + 278628139008z`. -/
def route13r51185 : Chain :=
  ⟨⟨241525354258, 278628139008⟩, 19,
    [⟨⟨169630975828, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨75391544980, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨186362155, 214990848⟩, true, 15, 15⟩,
     ⟨⟨134029413010, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨18847886203, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r51185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241525354258 278628139008 :=
  path (face J) hinv route13r51185 (by decide +kernel)

/-- Row (2,13), `t = 51242 + 59049z`: buyer `241794314002 + 278628139008z`. -/
def route13r51242 : Chain :=
  ⟨⟨241794314002, 278628139008⟩, 19,
    [⟨⟨71642759698, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨67089333268, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33544666612, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨226426499803, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r51242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241794314002 278628139008 :=
  path (face J) hinv route13r51242 (by decide +kernel)

/-- Row (2,13), `t = 51540 + 59049z`: buyer `243200454418 + 278628139008z`. -/
def route13r51540 : Chain :=
  ⟨⟨243200454418, 278628139008⟩, 19,
    [⟨⟨67479487291, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12652403851, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨170807452210, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r51540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243200454418 278628139008 :=
  path (face J) hinv route13r51540 (by decide +kernel)

/-- Row (2,13), `t = 51809 + 59049z`: buyer `244469755666 + 278628139008z`. -/
def route13r51809 : Chain :=
  ⟨⟨244469755666, 278628139008⟩, 19,
    [⟨⟨16957918324, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨152621264818, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨135663346603, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r51809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244469755666 278628139008 :=
  path (face J) hinv route13r51809 (by decide +kernel)

/-- Row (2,13), `t = 51887 + 59049z`: buyer `244837805842 + 278628139008z`. -/
def route13r51887 : Chain :=
  ⟨⟨244837805842, 278628139008⟩, 19,
    [⟨⟨152851036843, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨101900690740, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨8060503915, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨33966897076, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r51887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244837805842 278628139008 :=
  path (face J) hinv route13r51887 (by decide +kernel)

/-- Row (2,13), `t = 51971 + 59049z`: buyer `245234167570 + 278628139008z`. -/
def route13r51971 : Chain :=
  ⟨⟨245234167570, 278628139008⟩, 19,
    [⟨⟨72661975570, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨68043770443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨129176845714, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨68043770452, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r51971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245234167570 278628139008 :=
  path (face J) hinv route13r51971 (by decide +kernel)

/-- Row (2,13), `t = 52195 + 59049z`: buyer `246291132178 + 278628139008z`. -/
def route13r52195 : Chain :=
  ⟨⟨246291132178, 278628139008⟩, 19,
    [⟨⟨16216700059, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨54731362699, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨11544896818, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨68337040555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨136674081172, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r52195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246291132178 278628139008 :=
  path (face J) hinv route13r52195 (by decide +kernel)

/-- Row (2,13), `t = 52211 + 59049z`: buyer `246366629650 + 278628139008z`. -/
def route13r52211 : Chain :=
  ⟨⟨246366629650, 278628139008⟩, 19,
    [⟨⟨102536982676, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨34178994226, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r52211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246366629650 278628139008 :=
  path (face J) hinv route13r52211 (by decide +kernel)

/-- Row (2,13), `t = 52269 + 59049z`: buyer `246640307986 + 278628139008z`. -/
def route13r52269 : Chain :=
  ⟨⟨246640307986, 278628139008⟩, 19,
    [⟨⟨68433924466, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨136867848724, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨25662721627, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨173223371314, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r52269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246640307986 278628139008 :=
  path (face J) hinv route13r52269 (by decide +kernel)

/-- Row (2,13), `t = 52367 + 59049z`: buyer `247102730002 + 278628139008z`. -/
def route13r52367 : Chain :=
  ⟨⟨247102730002, 278628139008⟩, 19,
    [⟨⟨36607811851, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨137124460306, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r52367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247102730002 278628139008 :=
  path (face J) hinv route13r52367 (by decide +kernel)

/-- Row (2,13), `t = 52549 + 59049z`: buyer `247961513746 + 278628139008z`. -/
def route13r52549 : Chain :=
  ⟨⟨247961513746, 278628139008⟩, 19,
    [⟨⟨130613472244, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨174151296370, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨87075648244, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨645733108, 725594112⟩, false, 12, 12⟩,
     ⟨⟨65306736091, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨137601024274, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r52549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247961513746 278628139008 :=
  path (face J) hinv route13r52549 (by decide +kernel)

/-- Row (2,13), `t = 52640 + 59049z`: buyer `248390905618 + 278628139008z`. -/
def route13r52640 : Chain :=
  ⟨⟨248390905618, 278628139008⟩, 19,
    [⟨⟨174452871979, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨8614956619, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨137839306420, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨137839306258, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r52640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248390905618 278628139008 :=
  path (face J) hinv route13r52640 (by decide +kernel)

/-- Row (2,13), `t = 53060 + 59049z`: buyer `250372714258 + 278628139008z`. -/
def route13r53060 : Chain :=
  ⟨⟨250372714258, 278628139008⟩, 19,
    [⟨⟨87922379764, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨138939069259, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250372714258 278628139008 :=
  path (face J) hinv route13r53060 (by decide +kernel)

/-- Row (2,13), `t = 53141 + 59049z`: buyer `250754920210 + 278628139008z`. -/
def route13r53141 : Chain :=
  ⟨⟨250754920210, 278628139008⟩, 19,
    [⟨⟨117408796660, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨78272531092, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨69575583124, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11007074674, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨44028298747, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r53141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250754920210 278628139008 :=
  path (face J) hinv route13r53141 (by decide +kernel)

/-- Row (2,13), `t = 53333 + 59049z`: buyer `251660889874 + 278628139008z`. -/
def route13r53333 : Chain :=
  ⟨⟨251660889874, 278628139008⟩, 19,
    [⟨⟨19638831826, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨139653915211, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251660889874 278628139008 :=
  path (face J) hinv route13r53333 (by decide +kernel)

/-- Row (2,13), `t = 53345 + 59049z`: buyer `251717512978 + 278628139008z`. -/
def route13r53345 : Chain :=
  ⟨⟨251717512978, 278628139008⟩, 19,
    [⟨⟨212386651570, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨34921334251, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r53345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251717512978 278628139008 :=
  path (face J) hinv route13r53345 (by decide +kernel)

/-- Row (2,13), `t = 53618 + 59049z`: buyer `253005688594 + 278628139008z`. -/
def route13r53618 : Chain :=
  ⟨⟨253005688594, 278628139008⟩, 19,
    [⟨⟨66635243083, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨88846990795, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨88846990804, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨140400182962, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253005688594 278628139008 :=
  path (face J) hinv route13r53618 (by decide +kernel)

/-- Row (2,13), `t = 53719 + 59049z`: buyer `253482266386 + 278628139008z`. -/
def route13r53719 : Chain :=
  ⟨⟨253482266386, 278628139008⟩, 19,
    [⟨⟨3708931195, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨220036690, 241864704⟩, false, 12, 12⟩,
     ⟨⟨140664649780, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253482266386 278628139008 :=
  path (face J) hinv route13r53719 (by decide +kernel)

/-- Row (2,13), `t = 53741 + 59049z`: buyer `253586075410 + 278628139008z`. -/
def route13r53741 : Chain :=
  ⟨⟨253586075410, 278628139008⟩, 19,
    [⟨⟨140722256404, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨347854699, 382205952⟩, true, 19, 19⟩,
     ⟨⟨211083384619, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r53741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253586075410 278628139008 :=
  path (face J) hinv route13r53741 (by decide +kernel)

/-- Row (2,13), `t = 53810 + 59049z`: buyer `253911658258 + 278628139008z`. -/
def route13r53810 : Chain :=
  ⟨⟨253911658258, 278628139008⟩, 19,
    [⟨⟨66873852379, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨550402075, 603979776⟩, true, 26, 26⟩,
     ⟨⟨140902931764, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r53810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253911658258 278628139008 :=
  path (face J) hinv route13r53810 (by decide +kernel)

/-- Row (2,13), `t = 54004 + 59049z`: buyer `254827065106 + 278628139008z`. -/
def route13r54004 : Chain :=
  ⟨⟨254827065106, 278628139008⟩, 19,
    [⟨⟨141410917531, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254827065106 278628139008 :=
  path (face J) hinv route13r54004 (by decide +kernel)

/-- Row (2,13), `t = 54095 + 59049z`: buyer `255256456978 + 278628139008z`. -/
def route13r54095 : Chain :=
  ⟨⟨255256456978, 278628139008⟩, 19,
    [⟨⟨141649199515, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255256456978 278628139008 :=
  path (face J) hinv route13r54095 (by decide +kernel)

/-- Row (2,13), `t = 54265 + 59049z`: buyer `256058617618 + 278628139008z`. -/
def route13r54265 : Chain :=
  ⟨⟨256058617618, 278628139008⟩, 19,
    [⟨⟨142094341675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6322435003, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨142094341963, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨142094341684, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256058617618 278628139008 :=
  path (face J) hinv route13r54265 (by decide +kernel)

/-- Row (2,13), `t = 54343 + 59049z`: buyer `256426667794 + 278628139008z`. -/
def route13r54343 : Chain :=
  ⟨⟨256426667794, 278628139008⟩, 19,
    [⟨⟨216360000946, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨35574645844, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨71149291732, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨56983703986, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨3165761323, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨67536241723, 73383542784⟩, false, 25, 25⟩], 19⟩

theorem row13r54343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256426667794 278628139008 :=
  path (face J) hinv route13r54343 (by decide +kernel)

/-- Row (2,13), `t = 54407 + 59049z`: buyer `256728657682 + 278628139008z`. -/
def route13r54407 : Chain :=
  ⟨⟨256728657682, 278628139008⟩, 19,
    [⟨⟨71233083154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨60102913915, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r54407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256728657682 278628139008 :=
  path (face J) hinv route13r54407 (by decide +kernel)

/-- Row (2,13), `t = 54497 + 59049z`: buyer `257153330962 + 278628139008z`. -/
def route13r54497 : Chain :=
  ⟨⟨257153330962, 278628139008⟩, 19,
    [⟨⟨71350914907, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r54497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257153330962 278628139008 :=
  path (face J) hinv route13r54497 (by decide +kernel)

/-- Row (2,13), `t = 54679 + 59049z`: buyer `258012114706 + 278628139008z`. -/
def route13r54679 : Chain :=
  ⟨⟨258012114706, 278628139008⟩, 19,
    [⟨⟨25482677995, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨71589196891, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r54679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258012114706 278628139008 :=
  path (face J) hinv route13r54679 (by decide +kernel)

/-- Row (2,13), `t = 54766 + 59049z`: buyer `258422632210 + 278628139008z`. -/
def route13r54766 : Chain :=
  ⟨⟨258422632210, 278628139008⟩, 19,
    [⟨⟨204185783476, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨143406201970, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨143406201835, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258422632210 278628139008 :=
  path (face J) hinv route13r54766 (by decide +kernel)

/-- Row (2,13), `t = 54928 + 59049z`: buyer `259187044114 + 278628139008z`. -/
def route13r54928 : Chain :=
  ⟨⟨259187044114, 278628139008⟩, 19,
    [⟨⟨204789763252, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨91017672562, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨230388483700, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨71915198068, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r54928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259187044114 278628139008 :=
  path (face J) hinv route13r54928 (by decide +kernel)

/-- Row (2,13), `t = 54953 + 59049z`: buyer `259305008914 + 278628139008z`. -/
def route13r54953 : Chain :=
  ⟨⟨259305008914, 278628139008⟩, 19,
    [⟨⟨218788601266, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨71947929106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3794129074, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨91059097780, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r54953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259305008914 278628139008 :=
  path (face J) hinv route13r54953 (by decide +kernel)

/-- Row (2,13), `t = 54983 + 59049z`: buyer `259446566674 + 278628139008z`. -/
def route13r54983 : Chain :=
  ⟨⟨259446566674, 278628139008⟩, 19,
    [⟨⟨35993603179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30369602683, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r54983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259446566674 278628139008 :=
  path (face J) hinv route13r54983 (by decide +kernel)

/-- Row (2,13), `t = 54993 + 59049z`: buyer `259493752594 + 278628139008z`. -/
def route13r54993 : Chain :=
  ⟨⟨259493752594, 278628139008⟩, 19,
    [⟨⟨230661113419, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨68344033627, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨15187563028, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨144000597556, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r54993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259493752594 278628139008 :=
  path (face J) hinv route13r54993 (by decide +kernel)

/-- Row (2,13), `t = 55019 + 59049z`: buyer `259616435986 + 278628139008z`. -/
def route13r55019 : Chain :=
  ⟨⟨259616435986, 278628139008⟩, 19,
    [⟨⟨219051367858, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨243115894315, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨108051508594, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨54025754356, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨20259657883, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨72034339060, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r55019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259616435986 278628139008 :=
  path (face J) hinv route13r55019 (by decide +kernel)

/-- Row (2,13), `t = 55110 + 59049z`: buyer `260045827858 + 278628139008z`. -/
def route13r55110 : Chain :=
  ⟨⟨260045827858, 278628139008⟩, 19,
    [⟨⟨231151846987, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨2536645771, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨72153480052, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r55110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260045827858 278628139008 :=
  path (face J) hinv route13r55110 (by decide +kernel)

/-- Row (2,13), `t = 55181 + 59049z`: buyer `260380847890 + 278628139008z`. -/
def route13r55181 : Chain :=
  ⟨⟨260380847890, 278628139008⟩, 19,
    [⟨⟨243831722203, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨91436895892, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨72246436210, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r55181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260380847890 278628139008 :=
  path (face J) hinv route13r55181 (by decide +kernel)

/-- Row (2,13), `t = 55267 + 59049z`: buyer `260786646802 + 278628139008z`. -/
def route13r55267 : Chain :=
  ⟨⟨260786646802, 278628139008⟩, 19,
    [⟨⟨18089757748, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22358251, 23887872⟩, false, 15, 15⟩,
     ⟨⟨30526466068, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨108538546546, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨183158797204, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r55267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260786646802 278628139008 :=
  path (face J) hinv route13r55267 (by decide +kernel)

/-- Row (2,13), `t = 55316 + 59049z`: buyer `261017857810 + 278628139008z`. -/
def route13r55316 : Chain :=
  ⟨⟨261017857810, 278628139008⟩, 19,
    [⟨⟨220233817522, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨81476081812, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨54317387890, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨72423183835, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r55316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261017857810 278628139008 :=
  path (face J) hinv route13r55316 (by decide +kernel)

/-- Row (2,13), `t = 55334 + 59049z`: buyer `261102792466 + 278628139008z`. -/
def route13r55334 : Chain :=
  ⟨⟨261102792466, 278628139008⟩, 19,
    [⟨⟨183380836411, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨61126945300, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨91690418251, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨144893500372, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r55334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261102792466 278628139008 :=
  path (face J) hinv route13r55334 (by decide +kernel)

/-- Row (2,13), `t = 55454 + 59049z`: buyer `261669023506 + 278628139008z`. -/
def route13r55454 : Chain :=
  ⟨⟨261669023506, 278628139008⟩, 19,
    [⟨⟨245038024747, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨130834511794, 139314069504⟩, false, 18, 18⟩,
     ⟨⟨183778518619, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨72603859186, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r55454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261669023506 278628139008 :=
  path (face J) hinv route13r55454 (by decide +kernel)

/-- Row (2,13), `t = 55619 + 59049z`: buyer `262447591186 + 278628139008z`. -/
def route13r55619 : Chain :=
  ⟨⟨262447591186, 278628139008⟩, 19,
    [⟨⟨25920749746, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨145639768123, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r55619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262447591186 278628139008 :=
  path (face J) hinv route13r55619 (by decide +kernel)

/-- Row (2,13), `t = 56455 + 59049z`: buyer `266392334098 + 278628139008z`. -/
def route13r56455 : Chain :=
  ⟨⟨266392334098, 278628139008⟩, 19,
    [⟨⟨18478602523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨36957204811, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9365355442, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨36957204820, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨221743230292, 231928233984⟩, false, 33, 33⟩], 19⟩

theorem row13r56455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 266392334098 278628139008 :=
  path (face J) hinv route13r56455 (by decide +kernel)

/-- Row (2,13), `t = 56666 + 59049z`: buyer `267387957010 + 278628139008z`. -/
def route13r56666 : Chain :=
  ⟨⟨267387957010, 278628139008⟩, 19,
    [⟨⟨225608588722, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨37095330043, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r56666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267387957010 278628139008 :=
  path (face J) hinv route13r56666 (by decide +kernel)

/-- Row (2,13), `t = 56723 + 59049z`: buyer `267656916754 + 278628139008z`. -/
def route13r56723 : Chain :=
  ⟨⟨267656916754, 278628139008⟩, 19,
    [⟨⟨83548447723, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨74265286420, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨111397933396, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨31330668763, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨18566321716, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r56723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267656916754 278628139008 :=
  path (face J) hinv route13r56723 (by decide +kernel)

/-- Row (2,13), `t = 56848 + 59049z`: buyer `268246740754 + 278628139008z`. -/
def route13r56848 : Chain :=
  ⟨⟨268246740754, 278628139008⟩, 19,
    [⟨⟨94199129812, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨148857884146, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r56848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268246740754 278628139008 :=
  path (face J) hinv route13r56848 (by decide +kernel)

/-- Row (2,13), `t = 57121 + 59049z`: buyer `269534916370 + 278628139008z`. -/
def route13r57121 : Chain :=
  ⟨⟨269534916370, 278628139008⟩, 19,
    [⟨⟨94651493266, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨149572730098, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r57121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269534916370 278628139008 :=
  path (face J) hinv route13r57121 (by decide +kernel)

/-- Row (2,13), `t = 57290 + 59049z`: buyer `270332358418 + 278628139008z`. -/
def route13r57290 : Chain :=
  ⟨⟨270332358418, 278628139008⟩, 19,
    [⟨⟨150015253771, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨834359131, 859963392⟩, true, 17, 17⟩,
     ⟨⟨150015253906, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28127860084, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r57290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270332358418 278628139008 :=
  path (face J) hinv route13r57290 (by decide +kernel)

/-- Row (2,13), `t = 57521 + 59049z`: buyer `271422353170 + 278628139008z`. -/
def route13r57521 : Chain :=
  ⟨⟨271422353170, 278628139008⟩, 19,
    [⟨⟨190628593723, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨63542864404, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨95314296907, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨75310061716, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r57521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271422353170 278628139008 :=
  path (face J) hinv route13r57521 (by decide +kernel)

/-- Row (2,13), `t = 57530 + 59049z`: buyer `271464820498 + 278628139008z`. -/
def route13r57530 : Chain :=
  ⟨⟨271464820498, 278628139008⟩, 19,
    [⟨⟨37660922443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨150643689778, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨254211226507, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r57530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271464820498 278628139008 :=
  path (face J) hinv route13r57530 (by decide +kernel)

/-- Row (2,13), `t = 57541 + 59049z`: buyer `271516725010 + 278628139008z`. -/
def route13r57541 : Chain :=
  ⟨⟨271516725010, 278628139008⟩, 19,
    [⟨⟨5297079835, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨150672493099, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r57541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271516725010 278628139008 :=
  path (face J) hinv route13r57541 (by decide +kernel)

/-- Row (2,13), `t = 57703 + 59049z`: buyer `272281136914 + 278628139008z`. -/
def route13r57703 : Chain :=
  ⟨⟨272281136914, 278628139008⟩, 19,
    [⟨⟨5311992916, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨75548343700, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r57703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272281136914 278628139008 :=
  path (face J) hinv route13r57703 (by decide +kernel)

/-- Row (2,13), `t = 57803 + 59049z`: buyer `272752996114 + 278628139008z`. -/
def route13r57803 : Chain :=
  ⟨⟨272752996114, 278628139008⟩, 19,
    [⟨⟨151358535730, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨255417529051, 260919263232⟩, true, 30, 30⟩], 19⟩

theorem row13r57803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272752996114 278628139008 :=
  path (face J) hinv route13r57803 (by decide +kernel)

/-- Row (2,13), `t = 58144 + 59049z`: buyer `274362035986 + 278628139008z`. -/
def route13r58144 : Chain :=
  ⟨⟨274362035986, 278628139008⟩, 19,
    [⟨⟨96346613458, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨152251438555, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1505415835, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨171282868372, 173946175488⟩, false, 31, 31⟩], 19⟩

theorem row13r58144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274362035986 278628139008 :=
  path (face J) hinv route13r58144 (by decide +kernel)

/-- Row (2,13), `t = 58190 + 59049z`: buyer `274579091218 + 278628139008z`. -/
def route13r58190 : Chain :=
  ⟨⟨274579091218, 278628139008⟩, 19,
    [⟨⟨54237845179, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨85709187442, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨152371888786, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r58190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274579091218 278628139008 :=
  path (face J) hinv route13r58190 (by decide +kernel)

/-- Row (2,13), `t = 58244 + 59049z`: buyer `274833895186 + 278628139008z`. -/
def route13r58244 : Chain :=
  ⟨⟨274833895186, 278628139008⟩, 19,
    [⟨⟨228769930324, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨76256650162, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨76256643412, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨48256157179, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r58244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274833895186 278628139008 :=
  path (face J) hinv route13r58244 (by decide +kernel)

/-- Row (2,13), `t = 58411 + 59049z`: buyer `275621900050 + 278628139008z`. -/
def route13r58411 : Chain :=
  ⟨⟨275621900050, 278628139008⟩, 19,
    [⟨⟨229425860395, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨54443832148, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨76475286802, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r58411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275621900050 278628139008 :=
  path (face J) hinv route13r58411 (by decide +kernel)

/-- Row (2,13), `t = 58463 + 59049z`: buyer `275867266834 + 278628139008z`. -/
def route13r58463 : Chain :=
  ⟨⟨275867266834, 278628139008⟩, 19,
    [⟨⟨145312798987, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨28703762731, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨153086734738, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r58463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275867266834 278628139008 :=
  path (face J) hinv route13r58463 (by decide +kernel)

/-- Row (2,13), `t = 58528 + 59049z`: buyer `276173975314 + 278628139008z`. -/
def route13r58528 : Chain :=
  ⟨⟨276173975314, 278628139008⟩, 19,
    [⟨⟨172414053172, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨38314234027, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨57471351067, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨57471351058, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r58528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276173975314 278628139008 :=
  path (face J) hinv route13r58528 (by decide +kernel)

/-- Row (2,13), `t = 58593 + 59049z`: buyer `276480683794 + 278628139008z`. -/
def route13r58593 : Chain :=
  ⟨⟨276480683794, 278628139008⟩, 19,
    [⟨⟨233280576946, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨163840405204, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨122880303892, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨58320144244, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨109226936818, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨76713568786, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r58593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276480683794 278628139008 :=
  path (face J) hinv route13r58593 (by decide +kernel)

/-- Row (2,13), `t = 58598 + 59049z`: buyer `276504276754 + 278628139008z`. -/
def route13r58598 : Chain :=
  ⟨⟨276504276754, 278628139008⟩, 19,
    [⟨⟨153440229979, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨57540086290, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨97098895540, 97844723712⟩, false, 27, 27⟩], 19⟩

theorem row13r58598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276504276754 278628139008 :=
  path (face J) hinv route13r58598 (by decide +kernel)

/-- Row (2,13), `t = 58610 + 59049z`: buyer `276560899858 + 278628139008z`. -/
def route13r58610 : Chain :=
  ⟨⟨276560899858, 278628139008⟩, 19,
    [⟨⟨129491706196, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨153471651787, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r58610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276560899858 278628139008 :=
  path (face J) hinv route13r58610 (by decide +kernel)

/-- Row (2,13), `t = 58819 + 59049z`: buyer `277547085586 + 278628139008z`. -/
def route13r58819 : Chain :=
  ⟨⟨277547085586, 278628139008⟩, 19,
    [⟨⟨77009457394, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨24366273643, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨115514185771, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨271042075, 272097792⟩, true, 9, 9⟩,
     ⟨⟨77009457403, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r58819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277547085586 278628139008 :=
  path (face J) hinv route13r58819 (by decide +kernel)

/-- Row (2,13), `t = 58883 + 59049z`: buyer `277849075474 + 278628139008z`. -/
def route13r58883 : Chain :=
  ⟨⟨277849075474, 278628139008⟩, 19,
    [⟨⟨97571143099, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨154186497739, 154618822656⟩, false, 34, 34⟩], 19⟩

theorem row13r58883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277849075474 278628139008 :=
  path (face J) hinv route13r58883 (by decide +kernel)

/-- Row (2,13), `t = 58912 + 59049z`: buyer `277985914642 + 278628139008z`. -/
def route13r58912 : Chain :=
  ⟨⟨277985914642, 278628139008⟩, 19,
    [⟨⟨19282804219, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨195238392724, 195689447424⟩, false, 28, 28⟩], 19⟩

theorem row13r58912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277985914642 278628139008 :=
  path (face J) hinv route13r58912 (by decide +kernel)

/-- Row (2,13), `t = 58918 + 59049z`: buyer `278014226194 + 278628139008z`. -/
def route13r58918 : Chain :=
  ⟨⟨278014226194, 278628139008⟩, 19,
    [⟨⟨234574503346, 235092492288⟩, false, 14, 14⟩,
     ⟨⟨57854304244, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨19284768082, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r58918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278014226194 278628139008 :=
  path (face J) hinv route13r58918 (by decide +kernel)

/-- Row (2,13), `t = 58973 + 59049z`: buyer `278273748754 + 278628139008z`. -/
def route13r58973 : Chain :=
  ⟨⟨278273748754, 278628139008⟩, 19,
    [⟨⟨173724931378, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨154422161227, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77211080596, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨82451481076, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨16286712283, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨48860136955, 48922361856⟩, false, 26, 26⟩], 19⟩

theorem row13r58973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278273748754 278628139008 :=
  path (face J) hinv route13r58973 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row13
