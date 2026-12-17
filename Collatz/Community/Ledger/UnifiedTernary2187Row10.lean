import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,10): 56 new classes

Formalizes the 56 new exact face-price Bottom-helper paths of
n-8c5161e217 on row (2,10) at `t = 22, 29, 128, 145, 155, 167,
170, 241, 371, 443, 524, 591, 614, 645, 708, 720, 722, 750, 753,
821, 875, 881, 884, 935, 1010, 1037, 1064, 1065, 1068, 1100,
1118, 1188, 1213, 1251, 1280, 1352, 1451, 1467, 1586, 1593,
1775, 1794, 1829, 1848, 1901, 1902, 1910, 1937, 1950, 1955,
2031, 2064, 2072, 2088, 2094, 2180 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
56 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes of n-4d926c8692, which
are excluded; the parents `371, 722 (mod 729)` have all three lifts
paid by separate certificates, which is not a mod-729 certificate):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary2187Row10
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,10), `t = 22 + 2187z`: buyer `13365010 + 1289945088z`. -/
def route10r22 : Chain :=
  ⟨⟨13365010, 1289945088⟩, 16,
    [⟨⟨12515563, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r22_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13365010 1289945088 :=
  path (face J) hinv route10r22 (by decide +kernel)

/-- Row (2,10), `t = 29 + 2187z`: buyer `17493778 + 1289945088z`. -/
def route10r29 : Chain :=
  ⟨⟨17493778, 1289945088⟩, 16,
    [⟨⟨8302708, 612220032⟩, false, 7, 7⟩,
     ⟨⟨8190955, 603979776⟩, true, 26, 26⟩,
     ⟨⟨485938, 35831808⟩, true, 14, 14⟩,
     ⟨⟨2915659, 214990848⟩, false, 15, 15⟩,
     ⟨⟨6143275, 452984832⟩, false, 24, 24⟩,
     ⟨⟨15550228, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨23995, 1769472⟩, false, 16, 16⟩,
     ⟨⟨23986, 1769472⟩, true, 16, 16⟩,
     ⟨⟨287956, 21233664⟩, false, 18, 18⟩,
     ⟨⟨3887506, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r29_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17493778 1289945088 :=
  path (face J) hinv route10r29 (by decide +kernel)

/-- Row (2,10), `t = 128 + 2187z`: buyer `75886354 + 1289945088z`. -/
def route10r128 : Chain :=
  ⟨⟨75886354, 1289945088⟩, 16,
    [⟨⟨64029106, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨39973051, 679477248⟩, true, 23, 23⟩,
     ⟨⟨2107954, 35831808⟩, true, 14, 14⟩,
     ⟨⟨71063218, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨16863634, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75886354 1289945088 :=
  path (face J) hinv route10r128 (by decide +kernel)

/-- Row (2,10), `t = 145 + 2187z`: buyer `85913362 + 1289945088z`. -/
def route10r145 : Chain :=
  ⟨⟨85913362, 1289945088⟩, 16,
    [⟨⟨60339700, 905969664⟩, true, 25, 25⟩,
     ⟨⟨5656843, 84934656⟩, false, 20, 20⟩,
     ⟨⟨80452756, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨22627387, 339738624⟩, false, 22, 22⟩], 16⟩

theorem row10r145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85913362 1289945088 :=
  path (face J) hinv route10r145 (by decide +kernel)

/-- Row (2,10), `t = 155 + 2187z`: buyer `91811602 + 1289945088z`. -/
def route10r155 : Chain :=
  ⟨⟨91811602, 1289945088⟩, 16,
    [⟨⟨77466034, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨32241106, 452984832⟩, true, 24, 24⟩,
     ⟨⟨36271243, 509607936⟩, false, 21, 21⟩,
     ⟨⟨36271252, 509607936⟩, false, 21, 21⟩,
     ⟨⟨85976299, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨20402578, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91811602 1289945088 :=
  path (face J) hinv route10r155 (by decide +kernel)

/-- Row (2,10), `t = 167 + 2187z`: buyer `98889490 + 1289945088z`. -/
def route10r167 : Chain :=
  ⟨⟨98889490, 1289945088⟩, 16,
    [⟨⟨92604331, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98889490 1289945088 :=
  path (face J) hinv route10r167 (by decide +kernel)

/-- Row (2,10), `t = 170 + 2187z`: buyer `100658962 + 1289945088z`. -/
def route10r170 : Chain :=
  ⟨⟨100658962, 1289945088⟩, 16,
    [⟨⟨89474635, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨94261339, 1207959552⟩, true, 27, 27⟩], 16⟩

theorem row10r170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100658962 1289945088 :=
  path (face J) hinv route10r170 (by decide +kernel)

/-- Row (2,10), `t = 241 + 2187z`: buyer `142536466 + 1289945088z`. -/
def route10r241 : Chain :=
  ⟨⟨142536466, 1289945088⟩, 16,
    [⟨⟨120265138, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨16684651, 150994944⟩, true, 24, 24⟩,
     ⟨⟨56310706, 509607936⟩, true, 21, 21⟩,
     ⟨⟨37540468, 339738624⟩, false, 22, 22⟩], 16⟩

theorem row10r241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142536466 1289945088 :=
  path (face J) hinv route10r241 (by decide +kernel)

/-- Row (2,10), `t = 371 + 2187z`: buyer `219213586 + 1289945088z`. -/
def route10r371 : Chain :=
  ⟨⟨219213586, 1289945088⟩, 16,
    [⟨⟨184961458, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨115470523, 679477248⟩, true, 23, 23⟩,
     ⟨⟨6089266, 35831808⟩, true, 14, 14⟩,
     ⟨⟨12830059, 75497472⟩, false, 23, 23⟩,
     ⟨⟨48714130, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219213586 1289945088 :=
  path (face J) hinv route10r371 (by decide +kernel)

/-- Row (2,10), `t = 443 + 2187z`: buyer `261680914 + 1289945088z`. -/
def route10r443 : Chain :=
  ⟨⟨261680914, 1289945088⟩, 16,
    [⟨⟨61262290, 301989888⟩, true, 25, 25⟩,
     ⟨⟨45946738, 226492416⟩, true, 23, 23⟩,
     ⟨⟨232605460, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨30631051, 150994944⟩, true, 24, 24⟩,
     ⟨⟨255547, 1259712⟩, true, 6, 6⟩,
     ⟨⟨58151314, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261680914 1289945088 :=
  path (face J) hinv route10r443 (by decide +kernel)

/-- Row (2,10), `t = 524 + 2187z`: buyer `309456658 + 1289945088z`. -/
def route10r524 : Chain :=
  ⟨⟨309456658, 1289945088⟩, 16,
    [⟨⟨261104050, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨144894196, 603979776⟩, true, 26, 26⟩,
     ⟨⟨8596018, 35831808⟩, false, 14, 14⟩,
     ⟨⟨217341298, 905969664⟩, true, 25, 25⟩,
     ⟨⟨68768146, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309456658 1289945088 :=
  path (face J) hinv route10r524 (by decide +kernel)

/-- Row (2,10), `t = 591 + 2187z`: buyer `348974866 + 1289945088z`. -/
def route10r591 : Chain :=
  ⟨⟨348974866, 1289945088⟩, 16,
    [⟨⟨163397467, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348974866 1289945088 :=
  path (face J) hinv route10r591 (by decide +kernel)

/-- Row (2,10), `t = 614 + 2187z`: buyer `362540818 + 1289945088z`. -/
def route10r614 : Chain :=
  ⟨⟨362540818, 1289945088⟩, 16,
    [⟨⟨305893810, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨190967995, 679477248⟩, true, 23, 23⟩,
     ⟨⟨42437332, 150994944⟩, true, 24, 24⟩,
     ⟨⟨190968148, 679477248⟩, false, 23, 23⟩,
     ⟨⟨80564626, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362540818 1289945088 :=
  path (face J) hinv route10r614 (by decide +kernel)

/-- Row (2,10), `t = 645 + 2187z`: buyer `380825362 + 1289945088z`. -/
def route10r645 : Chain :=
  ⟨⟨380825362, 1289945088⟩, 16,
    [⟨⟨225674290, 764411904⟩, true, 20, 20⟩,
     ⟨⟨56418571, 191102976⟩, false, 18, 18⟩,
     ⟨⟨12537460, 42467328⟩, true, 19, 19⟩,
     ⟨⟨178310548, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380825362 1289945088 :=
  path (face J) hinv route10r645 (by decide +kernel)

/-- Row (2,10), `t = 708 + 2187z`: buyer `417984274 + 1289945088z`. -/
def route10r708 : Chain :=
  ⟨⟨417984274, 1289945088⟩, 16,
    [⟨⟨82564795, 254803968⟩, true, 20, 20⟩,
     ⟨⟨97854571, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417984274 1289945088 :=
  path (face J) hinv route10r708 (by decide +kernel)

/-- Row (2,10), `t = 720 + 2187z`: buyer `425062162 + 1289945088z`. -/
def route10r720 : Chain :=
  ⟨⟨425062162, 1289945088⟩, 16,
    [⟨⟨335851579, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨99511579, 301989888⟩, true, 25, 25⟩], 16⟩

theorem row10r720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 425062162 1289945088 :=
  path (face J) hinv route10r720 (by decide +kernel)

/-- Row (2,10), `t = 722 + 2187z`: buyer `426241810 + 1289945088z`. -/
def route10r722 : Chain :=
  ⟨⟨426241810, 1289945088⟩, 16,
    [⟨⟨202298356, 612220032⟩, false, 7, 7⟩,
     ⟨⟨149681620, 452984832⟩, true, 24, 24⟩,
     ⟨⟨74840788, 226492416⟩, false, 23, 23⟩,
     ⟨⟨6236731, 18874368⟩, true, 21, 21⟩,
     ⟨⟨112261042, 339738624⟩, false, 22, 22⟩,
     ⟨⟨416251, 1259712⟩, true, 6, 6⟩,
     ⟨⟨94720402, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 426241810 1289945088 :=
  path (face J) hinv route10r722 (by decide +kernel)

/-- Row (2,10), `t = 750 + 2187z`: buyer `442756882 + 1289945088z`. -/
def route10r750 : Chain :=
  ⟨⟨442756882, 1289945088⟩, 16,
    [⟨⟨414616411, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 442756882 1289945088 :=
  path (face J) hinv route10r750 (by decide +kernel)

/-- Row (2,10), `t = 753 + 2187z`: buyer `444526354 + 1289945088z`. -/
def route10r753 : Chain :=
  ⟨⟨444526354, 1289945088⟩, 16,
    [⟨⟨263423026, 764411904⟩, true, 20, 20⟩,
     ⟨⟨263423188, 764411904⟩, true, 20, 20⟩,
     ⟨⟨87807700, 254803968⟩, false, 20, 20⟩,
     ⟨⟨156102580, 452984832⟩, true, 24, 24⟩,
     ⟨⟨52034194, 150994944⟩, false, 24, 24⟩,
     ⟨⟨416273419, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444526354 1289945088 :=
  path (face J) hinv route10r753 (by decide +kernel)

/-- Row (2,10), `t = 821 + 2187z`: buyer `484634386 + 1289945088z`. -/
def route10r821 : Chain :=
  ⟨⟨484634386, 1289945088⟩, 16,
    [⟨⟨226916146, 603979776⟩, true, 26, 26⟩,
     ⟨⟨56729044, 150994944⟩, true, 24, 24⟩,
     ⟨⟨3988756, 10616832⟩, false, 17, 17⟩,
     ⟨⟨107696530, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484634386 1289945088 :=
  path (face J) hinv route10r821 (by decide +kernel)

/-- Row (2,10), `t = 875 + 2187z`: buyer `516484882 + 1289945088z`. -/
def route10r875 : Chain :=
  ⟨⟨516484882, 1289945088⟩, 16,
    [⟨⟨241829227, 603979776⟩, true, 26, 26⟩,
     ⟨⟨114774418, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516484882 1289945088 :=
  path (face J) hinv route10r875 (by decide +kernel)

/-- Row (2,10), `t = 881 + 2187z`: buyer `520023826 + 1289945088z`. -/
def route10r881 : Chain :=
  ⟨⟨520023826, 1289945088⟩, 16,
    [⟨⟨243486235, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520023826 1289945088 :=
  path (face J) hinv route10r881 (by decide +kernel)

/-- Row (2,10), `t = 884 + 2187z`: buyer `521793298 + 1289945088z`. -/
def route10r884 : Chain :=
  ⟨⟨521793298, 1289945088⟩, 16,
    [⟨⟨440263090, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨183236050, 452984832⟩, true, 24, 24⟩,
     ⟨⟨206140555, 509607936⟩, false, 21, 21⟩,
     ⟨⟨7634836, 18874368⟩, true, 21, 21⟩,
     ⟨⟨22904596, 56623104⟩, true, 21, 21⟩,
     ⟨⟨477172, 1179648⟩, false, 17, 17⟩,
     ⟨⟨2147275, 5308416⟩, true, 16, 16⟩,
     ⟨⟨3220939, 7962624⟩, true, 15, 15⟩,
     ⟨⟨115954066, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 521793298 1289945088 :=
  path (face J) hinv route10r884 (by decide +kernel)

/-- Row (2,10), `t = 935 + 2187z`: buyer `551874322 + 1289945088z`. -/
def route10r935 : Chain :=
  ⟨⟨551874322, 1289945088⟩, 16,
    [⟨⟨490554955, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨378514, 884736⟩, true, 15, 15⟩,
     ⟨⟨258399316, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 551874322 1289945088 :=
  path (face J) hinv route10r935 (by decide +kernel)

/-- Row (2,10), `t = 1010 + 2187z`: buyer `596111122 + 1289945088z`. -/
def route10r1010 : Chain :=
  ⟨⟨596111122, 1289945088⟩, 16,
    [⟨⟨139555963, 301989888⟩, true, 25, 25⟩,
     ⟨⟨132469138, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 596111122 1289945088 :=
  path (face J) hinv route10r1010 (by decide +kernel)

/-- Row (2,10), `t = 1037 + 2187z`: buyer `612036370 + 1289945088z`. -/
def route10r1037 : Chain :=
  ⟨⟨612036370, 1289945088⟩, 16,
    [⟨⟨573136939, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨136008082, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 612036370 1289945088 :=
  path (face J) hinv route10r1037 (by decide +kernel)

/-- Row (2,10), `t = 1064 + 2187z`: buyer `627961618 + 1289945088z`. -/
def route10r1064 : Chain :=
  ⟨⟨627961618, 1289945088⟩, 16,
    [⟨⟨298036468, 612220032⟩, false, 7, 7⟩,
     ⟨⟨588050011, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨17443378, 35831808⟩, true, 14, 14⟩,
     ⟨⟨496167346, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨558188308, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨41347252, 84934656⟩, false, 20, 20⟩,
     ⟨⟨186062635, 382205952⟩, true, 19, 19⟩,
     ⟨⟨139547026, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 627961618 1289945088 :=
  path (face J) hinv route10r1064 (by decide +kernel)

/-- Row (2,10), `t = 1065 + 2187z`: buyer `628551442 + 1289945088z`. -/
def route10r1065 : Chain :=
  ⟨⟨628551442, 1289945088⟩, 16,
    [⟨⟨530340274, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨186237460, 382205952⟩, true, 19, 19⟩,
     ⟨⟨294301234, 603979776⟩, true, 26, 26⟩,
     ⟨⟨73575316, 150994944⟩, true, 24, 24⟩,
     ⟨⟨147150667, 301989888⟩, false, 25, 25⟩,
     ⟨⟨235706923, 483729408⟩, true, 13, 13⟩,
     ⟨⟨110362987, 226492416⟩, false, 23, 23⟩,
     ⟨⟨220725883, 452984832⟩, false, 24, 24⟩], 16⟩

theorem row10r1065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 628551442 1289945088 :=
  path (face J) hinv route10r1065 (by decide +kernel)

/-- Row (2,10), `t = 1068 + 2187z`: buyer `630320914 + 1289945088z`. -/
def route10r1068 : Chain :=
  ⟨⟨630320914, 1289945088⟩, 16,
    [⟨⟨531833266, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨295129675, 603979776⟩, true, 26, 26⟩,
     ⟨⟨41502610, 84934656⟩, false, 20, 20⟩,
     ⟨⟨186761746, 382205952⟩, true, 19, 19⟩,
     ⟨⟨332020891, 679477248⟩, true, 23, 23⟩], 16⟩

theorem row10r1068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 630320914 1289945088 :=
  path (face J) hinv route10r1068 (by decide +kernel)

/-- Row (2,10), `t = 1100 + 2187z`: buyer `649195282 + 1289945088z`. -/
def route10r1100 : Chain :=
  ⟨⟨649195282, 1289945088⟩, 16,
    [⟨⟨547758514, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨341962939, 679477248⟩, true, 23, 23⟩,
     ⟨⟨18033202, 35831808⟩, true, 14, 14⟩,
     ⟨⟨85490731, 169869312⟩, false, 21, 21⟩,
     ⟨⟨455950450, 905969664⟩, false, 25, 25⟩,
     ⟨⟨303966964, 603979776⟩, true, 26, 26⟩,
     ⟨⟨144265618, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 649195282 1289945088 :=
  path (face J) hinv route10r1100 (by decide +kernel)

/-- Row (2,10), `t = 1118 + 2187z`: buyer `659812114 + 1289945088z`. -/
def route10r1118 : Chain :=
  ⟨⟨659812114, 1289945088⟩, 16,
    [⟨⟨154469044, 301989888⟩, true, 25, 25⟩,
     ⟨⟨48874996, 95551488⟩, false, 17, 17⟩,
     ⟨⟨617876443, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨146624914, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 659812114 1289945088 :=
  path (face J) hinv route10r1118 (by decide +kernel)

/-- Row (2,10), `t = 1188 + 2187z`: buyer `701099794 + 1289945088z`. -/
def route10r1188 : Chain :=
  ⟨⟨701099794, 1289945088⟩, 16,
    [⟨⟨332748532, 612220032⟩, false, 7, 7⟩,
     ⟨⟨492404788, 905969664⟩, true, 25, 25⟩,
     ⟨⟨656539723, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r1188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 701099794 1289945088 :=
  path (face J) hinv route10r1188 (by decide +kernel)

/-- Row (2,10), `t = 1213 + 2187z`: buyer `715845394 + 1289945088z`. -/
def route10r1213 : Chain :=
  ⟨⟨715845394, 1289945088⟩, 16,
    [⟨⟨335174068, 603979776⟩, true, 26, 26⟩,
     ⟨⟨188535412, 339738624⟩, false, 22, 22⟩], 16⟩

theorem row10r1213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 715845394 1289945088 :=
  path (face J) hinv route10r1213 (by decide +kernel)

/-- Row (2,10), `t = 1251 + 2187z`: buyer `738258706 + 1289945088z`. -/
def route10r1251 : Chain :=
  ⟨⟨738258706, 1289945088⟩, 16,
    [⟨⟨622905778, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨97219252, 169869312⟩, true, 21, 21⟩,
     ⟨⟨172834228, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r1251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 738258706 1289945088 :=
  path (face J) hinv route10r1251 (by decide +kernel)

/-- Row (2,10), `t = 1280 + 2187z`: buyer `755363602 + 1289945088z`. -/
def route10r1280 : Chain :=
  ⟨⟨755363602, 1289945088⟩, 16,
    [⟨⟨353677330, 603979776⟩, true, 26, 26⟩,
     ⟨⟨167858578, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 755363602 1289945088 :=
  path (face J) hinv route10r1280 (by decide +kernel)

/-- Row (2,10), `t = 1352 + 2187z`: buyer `797830930 + 1289945088z`. -/
def route10r1352 : Chain :=
  ⟨⟨797830930, 1289945088⟩, 16,
    [⟨⟨673169842, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨373561435, 603979776⟩, false, 26, 26⟩,
     ⟨⟨315192466, 509607936⟩, true, 21, 21⟩,
     ⟨⟨177295762, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 797830930 1289945088 :=
  path (face J) hinv route10r1352 (by decide +kernel)

/-- Row (2,10), `t = 1451 + 2187z`: buyer `856223506 + 1289945088z`. -/
def route10r1451 : Chain :=
  ⟨⟨856223506, 1289945088⟩, 16,
    [⟨⟨406371700, 612220032⟩, false, 7, 7⟩,
     ⟨⟨300676564, 452984832⟩, true, 24, 24⟩,
     ⟨⟨801804052, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨190271890, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 856223506 1289945088 :=
  path (face J) hinv route10r1451 (by decide +kernel)

/-- Row (2,10), `t = 1467 + 2187z`: buyer `865660690 + 1289945088z`. -/
def route10r1467 : Chain :=
  ⟨⟨865660690, 1289945088⟩, 16,
    [⟨⟨730401202, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨303990580, 452984832⟩, true, 24, 24⟩,
     ⟨⟨405320779, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r1467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 865660690 1289945088 :=
  path (face J) hinv route10r1467 (by decide +kernel)

/-- Row (2,10), `t = 1586 + 2187z`: buyer `935849746 + 1289945088z`. -/
def route10r1586 : Chain :=
  ⟨⟨935849746, 1289945088⟩, 16,
    [⟨⟨789623218, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨492957883, 679477248⟩, true, 23, 23⟩,
     ⟨⟨25995826, 35831808⟩, true, 14, 14⟩,
     ⟨⟨123239467, 169869312⟩, false, 21, 21⟩,
     ⟨⟨131603860, 181398528⟩, false, 10, 10⟩,
     ⟨⟨438184756, 603979776⟩, true, 26, 26⟩,
     ⟨⟨109546228, 150994944⟩, false, 24, 24⟩,
     ⟨⟨207966610, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 935849746 1289945088 :=
  path (face J) hinv route10r1586 (by decide +kernel)

/-- Row (2,10), `t = 1593 + 2187z`: buyer `939978514 + 1289945088z`. -/
def route10r1593 : Chain :=
  ⟨⟨939978514, 1289945088⟩, 16,
    [⟨⟨495132715, 679477248⟩, true, 23, 23⟩,
     ⟨⟨440118091, 603979776⟩, true, 26, 26⟩,
     ⟨⟨110029492, 150994944⟩, false, 24, 24⟩], 16⟩

theorem row10r1593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 939978514 1289945088 :=
  path (face J) hinv route10r1593 (by decide +kernel)

/-- Row (2,10), `t = 1775 + 2187z`: buyer `1047326482 + 1289945088z`. -/
def route10r1775 : Chain :=
  ⟨⟨1047326482, 1289945088⟩, 16,
    [⟨⟨490380571, 603979776⟩, false, 26, 26⟩,
     ⟨⟨29092402, 35831808⟩, true, 14, 14⟩,
     ⟨⟨245190322, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2873323, 3538944⟩, false, 17, 17⟩,
     ⟨⟨232739218, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1047326482 1289945088 :=
  path (face J) hinv route10r1775 (by decide +kernel)

/-- Row (2,10), `t = 1794 + 2187z`: buyer `1058533138 + 1289945088z`. -/
def route10r1794 : Chain :=
  ⟨⟨1058533138, 1289945088⟩, 16,
    [⟨⟨893137330, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨313639444, 382205952⟩, true, 19, 19⟩,
     ⟨⟨991255474, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨12404683, 15116544⟩, false, 8, 8⟩,
     ⟨⟨156819700, 191102976⟩, true, 18, 18⟩,
     ⟨⟨371720827, 452984832⟩, false, 24, 24⟩], 16⟩

theorem row10r1794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1058533138 1289945088 :=
  path (face J) hinv route10r1794 (by decide +kernel)

/-- Row (2,10), `t = 1829 + 2187z`: buyer `1079176978 + 1289945088z`. -/
def route10r1829 : Chain :=
  ⟨⟨1079176978, 1289945088⟩, 16,
    [⟨⟨910555570, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨568455355, 679477248⟩, true, 23, 23⟩,
     ⟨⟨505293652, 603979776⟩, true, 26, 26⟩,
     ⟨⟨26646292, 31850496⟩, false, 17, 17⟩,
     ⟨⟨11842804, 14155776⟩, true, 19, 19⟩,
     ⟨⟨15790411, 18874368⟩, false, 21, 21⟩,
     ⟨⟨239817106, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1079176978 1289945088 :=
  path (face J) hinv route10r1829 (by decide +kernel)

/-- Row (2,10), `t = 1848 + 2187z`: buyer `1090383634 + 1289945088z`. -/
def route10r1848 : Chain :=
  ⟨⟨1090383634, 1289945088⟩, 16,
    [⟨⟨920011186, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨323076628, 382205952⟩, true, 19, 19⟩,
     ⟨⟨510540850, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r1848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1090383634 1289945088 :=
  path (face J) hinv route10r1848 (by decide +kernel)

/-- Row (2,10), `t = 1901 + 2187z`: buyer `1121644306 + 1289945088z`. -/
def route10r1901 : Chain :=
  ⟨⟨1121644306, 1289945088⟩, 16,
    [⟨⟨946387378, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨787766635, 905969664⟩, true, 25, 25⟩,
     ⟨⟨31156786, 35831808⟩, true, 14, 14⟩,
     ⟨⟨525177748, 603979776⟩, false, 26, 26⟩,
     ⟨⟨590824882, 679477248⟩, true, 23, 23⟩,
     ⟨⟨249254290, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1121644306 1289945088 :=
  path (face J) hinv route10r1901 (by decide +kernel)

/-- Row (2,10), `t = 1902 + 2187z`: buyer `1122234130 + 1289945088z`. -/
def route10r1902 : Chain :=
  ⟨⟨1122234130, 1289945088⟩, 16,
    [⟨⟨443351755, 509607936⟩, true, 21, 21⟩,
     ⟨⟨525453931, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r1902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1122234130 1289945088 :=
  path (face J) hinv route10r1902 (by decide +kernel)

/-- Row (2,10), `t = 1910 + 2187z`: buyer `1126952722 + 1289945088z`. -/
def route10r1910 : Chain :=
  ⟨⟨1126952722, 1289945088⟩, 16,
    [⟨⟨1055326555, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨250433938, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1126952722 1289945088 :=
  path (face J) hinv route10r1910 (by decide +kernel)

/-- Row (2,10), `t = 1937 + 2187z`: buyer `1142877970 + 1289945088z`. -/
def route10r1937 : Chain :=
  ⟨⟨1142877970, 1289945088⟩, 16,
    [⟨⟨1070239636, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨100334962, 113246208⟩, false, 22, 22⟩,
     ⟨⟨66889963, 75497472⟩, false, 23, 23⟩,
     ⟨⟨253972882, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1142877970 1289945088 :=
  path (face J) hinv route10r1937 (by decide +kernel)

/-- Row (2,10), `t = 1950 + 2187z`: buyer `1150545682 + 1289945088z`. -/
def route10r1950 : Chain :=
  ⟨⟨1150545682, 1289945088⟩, 16,
    [⟨⟨538710004, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1077420052, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨404032402, 452984832⟩, false, 24, 24⟩,
     ⟨⟨50504050, 56623104⟩, true, 21, 21⟩,
     ⟨⟨202016251, 226492416⟩, false, 23, 23⟩], 16⟩

theorem row10r1950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1150545682 1289945088 :=
  path (face J) hinv route10r1950 (by decide +kernel)

/-- Row (2,10), `t = 1955 + 2187z`: buyer `1153494802 + 1289945088z`. -/
def route10r1955 : Chain :=
  ⟨⟨1153494802, 1289945088⟩, 16,
    [⟨⟨973261234, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨1080181675, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨32041522, 35831808⟩, true, 14, 14⟩,
     ⟨⟨202534066, 226492416⟩, false, 23, 23⟩,
     ⟨⟨256332178, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r1955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1153494802 1289945088 :=
  path (face J) hinv route10r1955 (by decide +kernel)

/-- Row (2,10), `t = 2031 + 2187z`: buyer `1198321426 + 1289945088z`. -/
def route10r2031 : Chain :=
  ⟨⟨1198321426, 1289945088⟩, 16,
    [⟨⟨1011083698, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨157803643, 169869312⟩, true, 21, 21⟩,
     ⟨⟨631214578, 679477248⟩, false, 23, 23⟩,
     ⟨⟨420809716, 452984832⟩, true, 24, 24⟩,
     ⟨⟨140269906, 150994944⟩, false, 24, 24⟩], 16⟩

theorem row10r2031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1198321426 1289945088 :=
  path (face J) hinv route10r2031 (by decide +kernel)

/-- Row (2,10), `t = 2064 + 2187z`: buyer `1217785618 + 1289945088z`. -/
def route10r2064 : Chain :=
  ⟨⟨1217785618, 1289945088⟩, 16,
    [⟨⟨1027506610, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨360825364, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1140386347, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r2064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1217785618 1289945088 :=
  path (face J) hinv route10r2064 (by decide +kernel)

/-- Row (2,10), `t = 2072 + 2187z`: buyer `1222504210 + 1289945088z`. -/
def route10r2072 : Chain :=
  ⟨⟨1222504210, 1289945088⟩, 16,
    [⟨⟨1031487922, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨643952827, 679477248⟩, true, 23, 23⟩,
     ⟨⟨33958450, 35831808⟩, true, 14, 14⟩,
     ⟨⟨160988203, 169869312⟩, false, 21, 21⟩,
     ⟨⟨14326219, 15116544⟩, false, 8, 8⟩,
     ⟨⟨1144804852, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨271667602, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r2072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1222504210 1289945088 :=
  path (face J) hinv route10r2072 (by decide +kernel)

/-- Row (2,10), `t = 2088 + 2187z`: buyer `1231941394 + 1289945088z`. -/
def route10r2088 : Chain :=
  ⟨⟨1231941394, 1289945088⟩, 16,
    [⟨⟨216307954, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1153642420, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r2088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1231941394 1289945088 :=
  path (face J) hinv route10r2088 (by decide +kernel)

/-- Row (2,10), `t = 2094 + 2187z`: buyer `1235480338 + 1289945088z`. -/
def route10r2094 : Chain :=
  ⟨⟨1235480338, 1289945088⟩, 16,
    [⟨⟨1042436530, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨1156956427, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3813211, 3981312⟩, true, 14, 14⟩,
     ⟨⟨216929332, 226492416⟩, false, 23, 23⟩], 16⟩

theorem row10r2094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1235480338 1289945088 :=
  path (face J) hinv route10r2094 (by decide +kernel)

/-- Row (2,10), `t = 2180 + 2187z`: buyer `1286205202 + 1289945088z`. -/
def route10r2180 : Chain :=
  ⟨⟨1286205202, 1289945088⟩, 16,
    [⟨⟨610445044, 612220032⟩, false, 7, 7⟩,
     ⟨⟨451671508, 452984832⟩, true, 24, 24⟩,
     ⟨⟨301114459, 301989888⟩, true, 25, 25⟩,
     ⟨⟨762195988, 764411904⟩, true, 20, 20⟩,
     ⟨⟨7939531, 7962624⟩, true, 15, 15⟩,
     ⟨⟨285823378, 286654464⟩, false, 17, 17⟩], 16⟩

theorem row10r2180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1286205202 1289945088 :=
  path (face J) hinv route10r2180 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row10
