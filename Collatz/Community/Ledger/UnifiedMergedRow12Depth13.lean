import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12): 68 merged classes at depth 13

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map
n-70e7a5cbda). The 68 whole residue classes below
(`n = 39, 57, 119, 1078, 1185, 1257, 1580, 1668, 1824, 1985, 2110, 2312, 2385, 2402, 2446, 2449, 2633, 2644, 2838, 2918, 3040, 3163, 3322, 3335, 3372, 3580, 3707, 3860, 3898, 4057, 4123, 4174, 4312, 4584, 4764, 4828, 4890, 4983, 5287, 5351, 5432, 5538, 5850, 5860, 5962, 5966, 6040, 6121, 6134, 6161, 6174, 6273, 6312, 6376, 6471, 6506, 6650, 6697, 6849, 6922, 7358, 7422, 7708, 7782, 7832, 8044, 8086, 8150 (mod 8192)`) have arms `B` and `9B - 1` meeting at
equal clock 31 with no helpers, so the empty-hop chain pays
each at every Unified rank `WalletUnifiedResidual.V J` via
anton's `WalletBottomFork.path`/`face`, with an explicit
`hinv` binder per theorem. Together they are 68/8192 of the
row parameter, pairwise disjoint, disjoint from the depth
at most 12 classes formalized separately and from mali's
largest paid row-(2,12) class `n = 5 (mod 8)` (11 further
minimal depth-13 classes [741, 1141, 1205, 4829, 4917, 5029, 5229, 5605, 6845, 7037, 8133] are subclasses of it and excluded).
Identification is by exact recomputation here; the minimality
scan in verify.py finds exactly 79 minimal equal-clock
classes at depth 13, these 68 plus the 11 largest
subclasses, and no completeness claim is made beyond that
scan. Ternary overlap is not computed, so no net new
coverage is claimed beyond these classes. The rest of row
(2,12), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 39 (mod 8192): B = 92696338 (mod 19327352832), arms meet at
clock 31, endpoint 619373 + 129140163 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨92696338, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92696338 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 57 (mod 8192): B = 135163666 (mod 19327352832), arms meet at
clock 31, endpoint 301043 + 43046721 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨135163666, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135163666 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 119 (mod 8192): B = 281440018 (mod 19327352832), arms meet at
clock 31, endpoint 1880507 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨281440018, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281440018 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1078 (mod 8192): B = 2544004882 (mod 19327352832), arms meet at
clock 31, endpoint 16998356 + 129140163 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨2544004882, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2544004882 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1185 (mod 8192): B = 2796449554 (mod 19327352832), arms meet at
clock 31, endpoint 56055368 + 387420489 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨2796449554, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2796449554 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1257 (mod 8192): B = 2966318866 (mod 19327352832), arms meet at
clock 31, endpoint 19820144 + 129140163 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨2966318866, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2966318866 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1580 (mod 8192): B = 3728371474 (mod 19327352832), arms meet at
clock 31, endpoint 24911975 + 129140163 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨3728371474, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3728371474 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1668 (mod 8192): B = 3935989522 (mod 19327352832), arms meet at
clock 31, endpoint 710078987 + 3486784401 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨3935989522, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3935989522 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1824 (mod 8192): B = 4304039698 (mod 19327352832), arms meet at
clock 31, endpoint 9586145 + 43046721 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨4304039698, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4304039698 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1985 (mod 8192): B = 4683886354 (mod 19327352832), arms meet at
clock 31, endpoint 31296467 + 129140163 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨4683886354, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4683886354 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2110 (mod 8192): B = 4978798354 (mod 19327352832), arms meet at
clock 31, endpoint 33266990 + 129140163 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨4978798354, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4978798354 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2312 (mod 8192): B = 5455376146 (mod 19327352832), arms meet at
clock 31, endpoint 12150452 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨5455376146, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5455376146 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2385 (mod 8192): B = 5627604754 (mod 19327352832), arms meet at
clock 31, endpoint 112806416 + 387420489 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨5627604754, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5627604754 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2402 (mod 8192): B = 5667712786 (mod 19327352832), arms meet at
clock 31, endpoint 37870130 + 129140163 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨5667712786, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5667712786 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2446 (mod 8192): B = 5771521810 (mod 19327352832), arms meet at
clock 31, endpoint 12854585 + 43046721 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨5771521810, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5771521810 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2449 (mod 8192): B = 5778599698 (mod 19327352832), arms meet at
clock 31, endpoint 347499416 + 1162261467 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨5778599698, 19327352832⟩, 31, [], 31⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5778599698 19327352832 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2633 (mod 8192): B = 6212710162 (mod 19327352832), arms meet at
clock 31, endpoint 41511656 + 129140163 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨6212710162, 19327352832⟩, 31, [], 31⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6212710162 19327352832 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2644 (mod 8192): B = 6238662418 (mod 19327352832), arms meet at
clock 31, endpoint 13895021 + 43046721 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨6238662418, 19327352832⟩, 31, [], 31⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6238662418 19327352832 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2838 (mod 8192): B = 6696365842 (mod 19327352832), arms meet at
clock 31, endpoint 44743313 + 129140163 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨6696365842, 19327352832⟩, 31, [], 31⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6696365842 19327352832 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2918 (mod 8192): B = 6885109522 (mod 19327352832), arms meet at
clock 31, endpoint 46004447 + 129140163 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨6885109522, 19327352832⟩, 31, [], 31⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6885109522 19327352832 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3040 (mod 8192): B = 7172943634 (mod 19327352832), arms meet at
clock 31, endpoint 15975893 + 43046721 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨7172943634, 19327352832⟩, 31, [], 31⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7172943634 19327352832 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3163 (mod 8192): B = 7463137042 (mod 19327352832), arms meet at
clock 31, endpoint 49866671 + 129140163 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨7463137042, 19327352832⟩, 31, [], 31⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7463137042 19327352832 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3322 (mod 8192): B = 7838265106 (mod 19327352832), arms meet at
clock 31, endpoint 157119527 + 387420489 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨7838265106, 19327352832⟩, 31, [], 31⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7838265106 19327352832 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3335 (mod 8192): B = 7868935954 (mod 19327352832), arms meet at
clock 31, endpoint 52578110 + 129140163 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨7868935954, 19327352832⟩, 31, [], 31⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7868935954 19327352832 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3372 (mod 8192): B = 7956229906 (mod 19327352832), arms meet at
clock 31, endpoint 17720462 + 43046721 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨7956229906, 19327352832⟩, 31, [], 31⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7956229906 19327352832 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3580 (mod 8192): B = 8446963474 (mod 19327352832), arms meet at
clock 31, endpoint 507963008 + 1162261467 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨8446963474, 19327352832⟩, 31, [], 31⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8446963474 19327352832 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3707 (mod 8192): B = 8746594066 (mod 19327352832), arms meet at
clock 31, endpoint 175327154 + 387420489 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨8746594066, 19327352832⟩, 31, [], 31⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8746594066 19327352832 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3860 (mod 8192): B = 9107566354 (mod 19327352832), arms meet at
clock 31, endpoint 20284769 + 43046721 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨9107566354, 19327352832⟩, 31, [], 31⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9107566354 19327352832 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3898 (mod 8192): B = 9197219602 (mod 19327352832), arms meet at
clock 31, endpoint 553080089 + 1162261467 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨9197219602, 19327352832⟩, 31, [], 31⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9197219602 19327352832 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4057 (mod 8192): B = 9572347666 (mod 19327352832), arms meet at
clock 31, endpoint 1726915889 + 3486784401 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨9572347666, 19327352832⟩, 31, [], 31⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9572347666 19327352832 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4123 (mod 8192): B = 9728061202 (mod 19327352832), arms meet at
clock 31, endpoint 195000851 + 387420489 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨9728061202, 19327352832⟩, 31, [], 31⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9728061202 19327352832 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4174 (mod 8192): B = 9848385298 (mod 19327352832), arms meet at
clock 31, endpoint 65804258 + 129140163 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨9848385298, 19327352832⟩, 31, [], 31⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9848385298 19327352832 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4312 (mod 8192): B = 10173968146 (mod 19327352832), arms meet at
clock 31, endpoint 22659905 + 43046721 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨10173968146, 19327352832⟩, 31, [], 31⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10173968146 19327352832 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4584 (mod 8192): B = 10815696658 (mod 19327352832), arms meet at
clock 31, endpoint 72267572 + 129140163 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨10815696658, 19327352832⟩, 31, [], 31⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10815696658 19327352832 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4764 (mod 8192): B = 11240369938 (mod 19327352832), arms meet at
clock 31, endpoint 225315371 + 387420489 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨11240369938, 19327352832⟩, 31, [], 31⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11240369938 19327352832 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4828 (mod 8192): B = 11391364882 (mod 19327352832), arms meet at
clock 31, endpoint 25371344 + 43046721 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨11391364882, 19327352832⟩, 31, [], 31⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11391364882 19327352832 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4890 (mod 8192): B = 11537641234 (mod 19327352832), arms meet at
clock 31, endpoint 77091410 + 129140163 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨11537641234, 19327352832⟩, 31, [], 31⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11537641234 19327352832 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4983 (mod 8192): B = 11757055762 (mod 19327352832), arms meet at
clock 31, endpoint 235672436 + 387420489 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨11757055762, 19327352832⟩, 31, [], 31⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11757055762 19327352832 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5287 (mod 8192): B = 12474281746 (mod 19327352832), arms meet at
clock 31, endpoint 250049369 + 387420489 z, no helpers. -/
def route38 : Chain :=
  ⟨⟨12474281746, 19327352832⟩, 31, [], 31⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12474281746 19327352832 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5351 (mod 8192): B = 12625276690 (mod 19327352832), arms meet at
clock 31, endpoint 28119566 + 43046721 z, no helpers. -/
def route39 : Chain :=
  ⟨⟨12625276690, 19327352832⟩, 31, [], 31⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12625276690 19327352832 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5432 (mod 8192): B = 12816379666 (mod 19327352832), arms meet at
clock 31, endpoint 85635596 + 129140163 z, no helpers. -/
def route40 : Chain :=
  ⟨⟨12816379666, 19327352832⟩, 31, [], 31⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12816379666 19327352832 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5538 (mod 8192): B = 13066465042 (mod 19327352832), arms meet at
clock 31, endpoint 87306599 + 129140163 z, no helpers. -/
def route41 : Chain :=
  ⟨⟨13066465042, 19327352832⟩, 31, [], 31⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13066465042 19327352832 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5850 (mod 8192): B = 13802565394 (mod 19327352832), arms meet at
clock 31, endpoint 276675068 + 387420489 z, no helpers. -/
def route42 : Chain :=
  ⟨⟨13802565394, 19327352832⟩, 31, [], 31⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13802565394 19327352832 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5860 (mod 8192): B = 13826158354 (mod 19327352832), arms meet at
clock 31, endpoint 30794222 + 43046721 z, no helpers. -/
def route43 : Chain :=
  ⟨⟨13826158354, 19327352832⟩, 31, [], 31⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13826158354 19327352832 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5962 (mod 8192): B = 14066806546 (mod 19327352832), arms meet at
clock 31, endpoint 93990611 + 129140163 z, no helpers. -/
def route44 : Chain :=
  ⟨⟨14066806546, 19327352832⟩, 31, [], 31⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14066806546 19327352832 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5966 (mod 8192): B = 14076243730 (mod 19327352832), arms meet at
clock 31, endpoint 31351223 + 43046721 z, no helpers. -/
def route45 : Chain :=
  ⟨⟨14076243730, 19327352832⟩, 31, [], 31⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14076243730 19327352832 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6040 (mod 8192): B = 14250831634 (mod 19327352832), arms meet at
clock 31, endpoint 95220218 + 129140163 z, no helpers. -/
def route46 : Chain :=
  ⟨⟨14250831634, 19327352832⟩, 31, [], 31⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14250831634 19327352832 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6121 (mod 8192): B = 14441934610 (mod 19327352832), arms meet at
clock 31, endpoint 289491347 + 387420489 z, no helpers. -/
def route47 : Chain :=
  ⟨⟨14441934610, 19327352832⟩, 31, [], 31⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14441934610 19327352832 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6134 (mod 8192): B = 14472605458 (mod 19327352832), arms meet at
clock 31, endpoint 96702050 + 129140163 z, no helpers. -/
def route48 : Chain :=
  ⟨⟨14472605458, 19327352832⟩, 31, [], 31⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14472605458 19327352832 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6161 (mod 8192): B = 14536306450 (mod 19327352832), arms meet at
clock 31, endpoint 291383048 + 387420489 z, no helpers. -/
def route49 : Chain :=
  ⟨⟨14536306450, 19327352832⟩, 31, [], 31⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14536306450 19327352832 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6174 (mod 8192): B = 14566977298 (mod 19327352832), arms meet at
clock 31, endpoint 875993555 + 1162261467 z, no helpers. -/
def route50 : Chain :=
  ⟨⟨14566977298, 19327352832⟩, 31, [], 31⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14566977298 19327352832 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6273 (mod 8192): B = 14800547602 (mod 19327352832), arms meet at
clock 31, endpoint 98893271 + 129140163 z, no helpers. -/
def route51 : Chain :=
  ⟨⟨14800547602, 19327352832⟩, 31, [], 31⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14800547602 19327352832 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6312 (mod 8192): B = 14892560146 (mod 19327352832), arms meet at
clock 31, endpoint 298524224 + 387420489 z, no helpers. -/
def route52 : Chain :=
  ⟨⟨14892560146, 19327352832⟩, 31, [], 31⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14892560146 19327352832 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6376 (mod 8192): B = 15043555090 (mod 19327352832), arms meet at
clock 31, endpoint 33505661 + 43046721 z, no helpers. -/
def route53 : Chain :=
  ⟨⟨15043555090, 19327352832⟩, 31, [], 31⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15043555090 19327352832 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6471 (mod 8192): B = 15267688210 (mod 19327352832), arms meet at
clock 31, endpoint 102014579 + 129140163 z, no helpers. -/
def route54 : Chain :=
  ⟨⟨15267688210, 19327352832⟩, 31, [], 31⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15267688210 19327352832 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6506 (mod 8192): B = 15350263570 (mod 19327352832), arms meet at
clock 31, endpoint 307698974 + 387420489 z, no helpers. -/
def route55 : Chain :=
  ⟨⟨15350263570, 19327352832⟩, 31, [], 31⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15350263570 19327352832 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6650 (mod 8192): B = 15690002194 (mod 19327352832), arms meet at
clock 31, endpoint 104836367 + 129140163 z, no helpers. -/
def route56 : Chain :=
  ⟨⟨15690002194, 19327352832⟩, 31, [], 31⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15690002194 19327352832 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6697 (mod 8192): B = 15800889106 (mod 19327352832), arms meet at
clock 31, endpoint 950195549 + 1162261467 z, no helpers. -/
def route57 : Chain :=
  ⟨⟨15800889106, 19327352832⟩, 31, [], 31⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15800889106 19327352832 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6849 (mod 8192): B = 16159502098 (mod 19327352832), arms meet at
clock 31, endpoint 323920316 + 387420489 z, no helpers. -/
def route58 : Chain :=
  ⟨⟨16159502098, 19327352832⟩, 31, [], 31⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16159502098 19327352832 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6922 (mod 8192): B = 16331730706 (mod 19327352832), arms meet at
clock 31, endpoint 327372671 + 387420489 z, no helpers. -/
def route59 : Chain :=
  ⟨⟨16331730706, 19327352832⟩, 31, [], 31⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16331730706 19327352832 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7358 (mod 8192): B = 17360383762 (mod 19327352832), arms meet at
clock 31, endpoint 347992220 + 387420489 z, no helpers. -/
def route60 : Chain :=
  ⟨⟨17360383762, 19327352832⟩, 31, [], 31⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17360383762 19327352832 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7422 (mod 8192): B = 17511378706 (mod 19327352832), arms meet at
clock 31, endpoint 39002105 + 43046721 z, no helpers. -/
def route61 : Chain :=
  ⟨⟨17511378706, 19327352832⟩, 31, [], 31⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17511378706 19327352832 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7708 (mod 8192): B = 18186137362 (mod 19327352832), arms meet at
clock 31, endpoint 121514870 + 129140163 z, no helpers. -/
def route62 : Chain :=
  ⟨⟨18186137362, 19327352832⟩, 31, [], 31⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18186137362 19327352832 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7782 (mod 8192): B = 18360725266 (mod 19327352832), arms meet at
clock 31, endpoint 368044256 + 387420489 z, no helpers. -/
def route63 : Chain :=
  ⟨⟨18360725266, 19327352832⟩, 31, [], 31⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18360725266 19327352832 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7832 (mod 8192): B = 18478690066 (mod 19327352832), arms meet at
clock 31, endpoint 41156543 + 43046721 z, no helpers. -/
def route64 : Chain :=
  ⟨⟨18478690066, 19327352832⟩, 31, [], 31⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18478690066 19327352832 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8044 (mod 8192): B = 18978860818 (mod 19327352832), arms meet at
clock 31, endpoint 42270545 + 43046721 z, no helpers. -/
def route65 : Chain :=
  ⟨⟨18978860818, 19327352832⟩, 31, [], 31⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18978860818 19327352832 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8086 (mod 8192): B = 19077951250 (mod 19327352832), arms meet at
clock 31, endpoint 382421189 + 387420489 z, no helpers. -/
def route66 : Chain :=
  ⟨⟨19077951250, 19327352832⟩, 31, [], 31⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19077951250 19327352832 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8150 (mod 8192): B = 19228946194 (mod 19327352832), arms meet at
clock 31, endpoint 42827546 + 43046721 z, no helpers. -/
def route67 : Chain :=
  ⟨⟨19228946194, 19327352832⟩, 31, [], 31⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19228946194 19327352832 :=
  path (face J) hinv route67 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth13
