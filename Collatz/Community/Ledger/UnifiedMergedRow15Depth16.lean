import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 16: 280 merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow15Depth15 n-2cae995ddc and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 460, 801, 869, 1564, 1576, 1756, 1853, 2352, 2668, 2976, 3060, 3265, 3445, 3464, 3497, 3665, 4220, 4304, 4317, 4533, 4840, 4852, 5141, 5149, 5333, 5445, 5464, 6096, 6552, 6688, 6708, 6845, 7256, 7341, 7344, 7952, 8308, 8605, 8933, 9037, 9132, 9552, 9645, 9816, 9832, 9888, 10295, 10309, 10517, 10695, 11036, 11132, 11325, 12300, 12332, 12576, 12864, 13020, 13173, 13432, 13916, 14316, 14704, 14792, 14845, 14924, 14968, 15019, 15420, 15772, 15797, 16397, 16541, 16693, 16945, 17192, 17409, 19404, 19609, 19636, 19805, 19989, 19996, 20016, 20085, 20285, 20528, 20547, 20880, 20924, 20989, 21021, 21317, 21373, 21640, 21708, 21763, 22349, 22415, 22504, 22748, 22772, 23016, 23299, 24016, 24261, 25303, 25525, 25765, 26480, 27144, 27160, 27169, 27345, 27401, 27681, 28037, 28236, 28272, 28507, 28615, 28949, 28968, 29053, 29057, 29835, 29896, 30256, 30749, 30760, 30832, 31163, 31941, 32044, 32236, 32323, 32348, 32477, 32700, 32744, 32973, 33320, 33577, 34021, 34036, 34273, 34300, 34812, 35124, 35125, 35280, 35332, 35736, 36056, 36368, 36576, 37013, 37300, 37420, 37612, 37812, 37921, 38220, 38296, 38544, 38583, 38812, 38920, 38953, 39056, 39232, 39436, 39744, 40708, 41053, 41387, 41637, 41899, 41952, 42012, 42789, 43253, 43608, 43765, 43996, 44673, 45052, 45573, 45688, 45833, 46296, 46336, 46373, 46565, 46745, 46773, 46781, 46892, 47181, 47520, 47540, 47809, 48229, 48764, 48784, 48876, 48983, 49485, 49772, 49984, 50061, 50965, 51365, 51497, 51628, 51861, 51965, 52011, 52139, 52453, 52643, 52893, 52949, 52976, 53068, 53252, 54005, 54019, 54165, 54193, 54304, 54496, 54917, 55045, 55464, 55845, 55852, 56449, 56472, 56627, 57385, 57717, 57925, 58029, 58241, 58604, 58784, 59140, 59224, 59449, 59680, 60028, 60384, 60440, 60616, 60801, 60803, 61492, 61724, 61872, 61916, 61976, 62004, 62157, 62596, 62653, 62736, 62780, 63248, 63805, 63840, 64005, 64084, 64360, 64624, 64693, 64805, 64909, 65157, 65400 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 37, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 280/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-15 class `n = 2 (mod 4)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 460 (mod 65536): B = 8688791314 (mod 1236950581248), clock 37, endpoint 73477331 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨8688791314, 1236950581248⟩, 37, [], 37⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8688791314 1236950581248 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 801 (mod 65536): B = 15124950802 (mod 1236950581248), clock 37, endpoint 42635045 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨15124950802, 1236950581248⟩, 37, [], 37⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15124950802 1236950581248 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 869 (mod 65536): B = 16408407826 (mod 1236950581248), clock 37, endpoint 1248828941 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨16408407826, 1236950581248⟩, 37, [], 37⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16408407826 1236950581248 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1564 (mod 65536): B = 29526093586 (mod 1236950581248), clock 37, endpoint 83229779 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨29526093586, 1236950581248⟩, 37, [], 37⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29526093586 1236950581248 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1576 (mod 65536): B = 29752586002 (mod 1236950581248), clock 37, endpoint 83868230 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨29752586002, 1236950581248⟩, 37, [], 37⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29752586002 1236950581248 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1756 (mod 65536): B = 33149972242 (mod 1236950581248), clock 37, endpoint 93444968 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨33149972242, 1236950581248⟩, 37, [], 37⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33149972242 1236950581248 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1853 (mod 65536): B = 34980785938 (mod 1236950581248), clock 37, endpoint 98605766 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨34980785938, 1236950581248⟩, 37, [], 37⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34980785938 1236950581248 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2352 (mod 65536): B = 44399095570 (mod 1236950581248), clock 37, endpoint 41718206 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨44399095570, 1236950581248⟩, 37, [], 37⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44399095570 1236950581248 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2668 (mod 65536): B = 50363395858 (mod 1236950581248), clock 37, endpoint 425901341 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨50363395858, 1236950581248⟩, 37, [], 37⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50363395858 1236950581248 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2976 (mod 65536): B = 56176701202 (mod 1236950581248), clock 37, endpoint 52784660 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨56176701202, 1236950581248⟩, 37, [], 37⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56176701202 1236950581248 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3060 (mod 65536): B = 57762148114 (mod 1236950581248), clock 37, endpoint 162823124 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨57762148114, 1236950581248⟩, 37, [], 37⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57762148114 1236950581248 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3265 (mod 65536): B = 61631393554 (mod 1236950581248), clock 37, endpoint 57909989 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨61631393554, 1236950581248⟩, 37, [], 37⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61631393554 1236950581248 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3445 (mod 65536): B = 65028779794 (mod 1236950581248), clock 37, endpoint 549920117 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨65028779794, 1236950581248⟩, 37, [], 37⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65028779794 1236950581248 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3464 (mod 65536): B = 65387392786 (mod 1236950581248), clock 37, endpoint 61439195 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨65387392786, 1236950581248⟩, 37, [], 37⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65387392786 1236950581248 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3497 (mod 65536): B = 66010246930 (mod 1236950581248), clock 37, endpoint 186073319 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨66010246930, 1236950581248⟩, 37, [], 37⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66010246930 1236950581248 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3665 (mod 65536): B = 69181140754 (mod 1236950581248), clock 37, endpoint 65003870 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨69181140754, 1236950581248⟩, 37, [], 37⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69181140754 1236950581248 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4220 (mod 65536): B = 79656414994 (mod 1236950581248), clock 37, endpoint 74846630 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨79656414994, 1236950581248⟩, 37, [], 37⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79656414994 1236950581248 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4304 (mod 65536): B = 81241861906 (mod 1236950581248), clock 37, endpoint 229009034 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨81241861906, 1236950581248⟩, 37, [], 37⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81241861906 1236950581248 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4317 (mod 65536): B = 81487228690 (mod 1236950581248), clock 37, endpoint 2067306182 + 31381059609 z. -/
def route18 : Chain :=
  ⟨⟨81487228690, 1236950581248⟩, 37, [], 37⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81487228690 1236950581248 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4533 (mod 65536): B = 85564092178 (mod 1236950581248), clock 37, endpoint 241192775 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨85564092178, 1236950581248⟩, 37, [], 37⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85564092178 1236950581248 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4840 (mod 65536): B = 91358523154 (mod 1236950581248), clock 37, endpoint 85842146 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨91358523154, 1236950581248⟩, 37, [], 37⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91358523154 1236950581248 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4852 (mod 65536): B = 91585015570 (mod 1236950581248), clock 37, endpoint 258164885 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨91585015570, 1236950581248⟩, 37, [], 37⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91585015570 1236950581248 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5141 (mod 65536): B = 97039707922 (mod 1236950581248), clock 37, endpoint 273540872 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨97039707922, 1236950581248⟩, 37, [], 37⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97039707922 1236950581248 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5149 (mod 65536): B = 97190702866 (mod 1236950581248), clock 37, endpoint 821899514 + 10460353203 z. -/
def route23 : Chain :=
  ⟨⟨97190702866, 1236950581248⟩, 37, [], 37⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97190702866 1236950581248 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5333 (mod 65536): B = 100663586578 (mod 1236950581248), clock 37, endpoint 283756061 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨100663586578, 1236950581248⟩, 37, [], 37⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100663586578 1236950581248 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5445 (mod 65536): B = 102777515794 (mod 1236950581248), clock 37, endpoint 869144762 + 10460353203 z. -/
def route25 : Chain :=
  ⟨⟨102777515794, 1236950581248⟩, 37, [], 37⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102777515794 1236950581248 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5464 (mod 65536): B = 103136128786 (mod 1236950581248), clock 37, endpoint 96908600 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨103136128786, 1236950581248⟩, 37, [], 37⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103136128786 1236950581248 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6096 (mod 65536): B = 115064729362 (mod 1236950581248), clock 37, endpoint 324350795 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨115064729362, 1236950581248⟩, 37, [], 37⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115064729362 1236950581248 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6552 (mod 65536): B = 123671441170 (mod 1236950581248), clock 37, endpoint 348611870 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨123671441170, 1236950581248⟩, 37, [], 37⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123671441170 1236950581248 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6688 (mod 65536): B = 126238355218 (mod 1236950581248), clock 37, endpoint 355847627 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨126238355218, 1236950581248⟩, 37, [], 37⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126238355218 1236950581248 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6708 (mod 65536): B = 126615842578 (mod 1236950581248), clock 37, endpoint 118970570 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨126615842578, 1236950581248⟩, 37, [], 37⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126615842578 1236950581248 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6845 (mod 65536): B = 129201630994 (mod 1236950581248), clock 37, endpoint 3277806041 + 31381059609 z. -/
def route31 : Chain :=
  ⟨⟨129201630994, 1236950581248⟩, 37, [], 37⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129201630994 1236950581248 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7256 (mod 65536): B = 136958996242 (mod 1236950581248), clock 37, endpoint 42896396 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨136958996242, 1236950581248⟩, 37, [], 37⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136958996242 1236950581248 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7341 (mod 65536): B = 138563317522 (mod 1236950581248), clock 37, endpoint 1171769726 + 10460353203 z. -/
def route33 : Chain :=
  ⟨⟨138563317522, 1236950581248⟩, 37, [], 37⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138563317522 1236950581248 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7344 (mod 65536): B = 138619940626 (mod 1236950581248), clock 37, endpoint 43416614 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨138619940626, 1236950581248⟩, 37, [], 37⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138619940626 1236950581248 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7952 (mod 65536): B = 150095556370 (mod 1236950581248), clock 37, endpoint 141032540 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨150095556370, 1236950581248⟩, 37, [], 37⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150095556370 1236950581248 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8308 (mod 65536): B = 156814831378 (mod 1236950581248), clock 37, endpoint 147346094 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨156814831378, 1236950581248⟩, 37, [], 37⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156814831378 1236950581248 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8605 (mod 65536): B = 162420518674 (mod 1236950581248), clock 37, endpoint 1373519702 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨162420518674, 1236950581248⟩, 37, [], 37⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162420518674 1236950581248 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8933 (mod 65536): B = 168611311378 (mod 1236950581248), clock 37, endpoint 4277617634 + 31381059609 z. -/
def route38 : Chain :=
  ⟨⟨168611311378, 1236950581248⟩, 37, [], 37⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168611311378 1236950581248 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9037 (mod 65536): B = 170574245650 (mod 1236950581248), clock 37, endpoint 4327416677 + 31381059609 z. -/
def route39 : Chain :=
  ⟨⟨170574245650, 1236950581248⟩, 37, [], 37⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170574245650 1236950581248 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9132 (mod 65536): B = 172367310610 (mod 1236950581248), clock 37, endpoint 485878466 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨172367310610, 1236950581248⟩, 37, [], 37⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172367310610 1236950581248 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9552 (mod 65536): B = 180294545170 (mod 1236950581248), clock 37, endpoint 169408064 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨180294545170, 1236950581248⟩, 37, [], 37⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180294545170 1236950581248 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9645 (mod 65536): B = 182049861394 (mod 1236950581248), clock 37, endpoint 1539516518 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨182049861394, 1236950581248⟩, 37, [], 37⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182049861394 1236950581248 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9816 (mod 65536): B = 185277378322 (mod 1236950581248), clock 37, endpoint 174090026 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨185277378322, 1236950581248⟩, 37, [], 37⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185277378322 1236950581248 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9832 (mod 65536): B = 185579368210 (mod 1236950581248), clock 37, endpoint 58124594 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨185579368210, 1236950581248⟩, 37, [], 37⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185579368210 1236950581248 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9888 (mod 65536): B = 186636332818 (mod 1236950581248), clock 37, endpoint 4734906941 + 31381059609 z. -/
def route45 : Chain :=
  ⟨⟨186636332818, 1236950581248⟩, 37, [], 37⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186636332818 1236950581248 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10295 (mod 65536): B = 194318200594 (mod 1236950581248), clock 37, endpoint 547754843 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨194318200594, 1236950581248⟩, 37, [], 37⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194318200594 1236950581248 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10309 (mod 65536): B = 194582441746 (mod 1236950581248), clock 37, endpoint 548499701 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨194582441746, 1236950581248⟩, 37, [], 37⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194582441746 1236950581248 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10517 (mod 65536): B = 198508310290 (mod 1236950581248), clock 37, endpoint 559566155 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨198508310290, 1236950581248⟩, 37, [], 37⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198508310290 1236950581248 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10695 (mod 65536): B = 201867947794 (mod 1236950581248), clock 37, endpoint 569036486 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨201867947794, 1236950581248⟩, 37, [], 37⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201867947794 1236950581248 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11036 (mod 65536): B = 208304107282 (mod 1236950581248), clock 37, endpoint 1761537260 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨208304107282, 1236950581248⟩, 37, [], 37⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208304107282 1236950581248 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11132 (mod 65536): B = 210116046610 (mod 1236950581248), clock 37, endpoint 5330580131 + 31381059609 z. -/
def route51 : Chain :=
  ⟨⟨210116046610, 1236950581248⟩, 37, [], 37⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210116046610 1236950581248 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11325 (mod 65536): B = 213758799634 (mod 1236950581248), clock 37, endpoint 1807665221 + 10460353203 z. -/
def route52 : Chain :=
  ⟨⟨213758799634, 1236950581248⟩, 37, [], 37⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213758799634 1236950581248 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12300 (mod 65536): B = 232161308434 (mod 1236950581248), clock 37, endpoint 1963287236 + 10460353203 z. -/
def route53 : Chain :=
  ⟨⟨232161308434, 1236950581248⟩, 37, [], 37⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232161308434 1236950581248 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12332 (mod 65536): B = 232765288210 (mod 1236950581248), clock 37, endpoint 5905184492 + 31381059609 z. -/
def route54 : Chain :=
  ⟨⟨232765288210, 1236950581248⟩, 37, [], 37⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232765288210 1236950581248 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12576 (mod 65536): B = 237370634002 (mod 1236950581248), clock 37, endpoint 2007340238 + 10460353203 z. -/
def route55 : Chain :=
  ⟨⟨237370634002, 1236950581248⟩, 37, [], 37⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237370634002 1236950581248 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12864 (mod 65536): B = 242806451986 (mod 1236950581248), clock 37, endpoint 684436196 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨242806451986, 1236950581248⟩, 37, [], 37⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242806451986 1236950581248 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13020 (mod 65536): B = 245750853394 (mod 1236950581248), clock 37, endpoint 2078208110 + 10460353203 z. -/
def route57 : Chain :=
  ⟨⟨245750853394, 1236950581248⟩, 37, [], 37⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245750853394 1236950581248 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13173 (mod 65536): B = 248638631698 (mod 1236950581248), clock 37, endpoint 233625422 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨248638631698, 1236950581248⟩, 37, [], 37⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248638631698 1236950581248 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13432 (mod 65536): B = 253527093010 (mod 1236950581248), clock 37, endpoint 79406237 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨253527093010, 1236950581248⟩, 37, [], 37⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253527093010 1236950581248 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 13916 (mod 65536): B = 262662287122 (mod 1236950581248), clock 37, endpoint 740406917 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨262662287122, 1236950581248⟩, 37, [], 37⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262662287122 1236950581248 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14316 (mod 65536): B = 270212034322 (mod 1236950581248), clock 37, endpoint 761688560 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨270212034322, 1236950581248⟩, 37, [], 37⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270212034322 1236950581248 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14704 (mod 65536): B = 277535289106 (mod 1236950581248), clock 37, endpoint 260777252 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨277535289106, 1236950581248⟩, 37, [], 37⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277535289106 1236950581248 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14792 (mod 65536): B = 279196233490 (mod 1236950581248), clock 37, endpoint 262337906 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨279196233490, 1236950581248⟩, 37, [], 37⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279196233490 1236950581248 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 14845 (mod 65536): B = 280196574994 (mod 1236950581248), clock 37, endpoint 2369500598 + 10460353203 z. -/
def route64 : Chain :=
  ⟨⟨280196574994, 1236950581248⟩, 37, [], 37⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280196574994 1236950581248 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 14924 (mod 65536): B = 281687650066 (mod 1236950581248), clock 37, endpoint 7146329915 + 31381059609 z. -/
def route65 : Chain :=
  ⟨⟨281687650066, 1236950581248⟩, 37, [], 37⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281687650066 1236950581248 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14968 (mod 65536): B = 282518122258 (mod 1236950581248), clock 37, endpoint 265459214 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨282518122258, 1236950581248⟩, 37, [], 37⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282518122258 1236950581248 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15019 (mod 65536): B = 283480715026 (mod 1236950581248), clock 37, endpoint 799091048 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨283480715026, 1236950581248⟩, 37, [], 37⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283480715026 1236950581248 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15420 (mod 65536): B = 291049336594 (mod 1236950581248), clock 37, endpoint 22151499158 + 94143178827 z. -/
def route68 : Chain :=
  ⟨⟨291049336594, 1236950581248⟩, 37, [], 37⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291049336594 1236950581248 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15772 (mod 65536): B = 297693114130 (mod 1236950581248), clock 37, endpoint 279717914 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨297693114130, 1236950581248⟩, 37, [], 37⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297693114130 1236950581248 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15797 (mod 65536): B = 298164973330 (mod 1236950581248), clock 37, endpoint 2521451531 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨298164973330, 1236950581248⟩, 37, [], 37⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298164973330 1236950581248 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 16397 (mod 65536): B = 309489594130 (mod 1236950581248), clock 37, endpoint 872406308 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨309489594130, 1236950581248⟩, 37, [], 37⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309489594130 1236950581248 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 16541 (mod 65536): B = 312207503122 (mod 1236950581248), clock 37, endpoint 7920609293 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨312207503122, 1236950581248⟩, 37, [], 37⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312207503122 1236950581248 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 16693 (mod 65536): B = 315076407058 (mod 1236950581248), clock 37, endpoint 888154724 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨315076407058, 1236950581248⟩, 37, [], 37⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315076407058 1236950581248 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16945 (mod 65536): B = 319832747794 (mod 1236950581248), clock 37, endpoint 901562159 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨319832747794, 1236950581248⟩, 37, [], 37⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319832747794 1236950581248 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 17192 (mod 65536): B = 324494716690 (mod 1236950581248), clock 37, endpoint 304901192 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨324494716690, 1236950581248⟩, 37, [], 37⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324494716690 1236950581248 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 17409 (mod 65536): B = 328590454546 (mod 1236950581248), clock 37, endpoint 102916541 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨328590454546, 1236950581248⟩, 37, [], 37⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328590454546 1236950581248 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 19404 (mod 65536): B = 366244818706 (mod 1236950581248), clock 37, endpoint 3097173179 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨366244818706, 1236950581248⟩, 37, [], 37⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366244818706 1236950581248 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19609 (mod 65536): B = 370114064146 (mod 1236950581248), clock 37, endpoint 3129893705 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨370114064146, 1236950581248⟩, 37, [], 37⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370114064146 1236950581248 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19636 (mod 65536): B = 370623672082 (mod 1236950581248), clock 37, endpoint 348244805 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨370623672082, 1236950581248⟩, 37, [], 37⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370623672082 1236950581248 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19805 (mod 65536): B = 373813440274 (mod 1236950581248), clock 37, endpoint 3161177720 + 10460353203 z. -/
def route80 : Chain :=
  ⟨⟨373813440274, 1236950581248⟩, 37, [], 37⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373813440274 1236950581248 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19989 (mod 65536): B = 377286323986 (mod 1236950581248), clock 37, endpoint 3190546388 + 10460353203 z. -/
def route81 : Chain :=
  ⟨⟨377286323986, 1236950581248⟩, 37, [], 37⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377286323986 1236950581248 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 19996 (mod 65536): B = 377418444562 (mod 1236950581248), clock 37, endpoint 3191663675 + 10460353203 z. -/
def route82 : Chain :=
  ⟨⟨377418444562, 1236950581248⟩, 37, [], 37⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377418444562 1236950581248 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 20016 (mod 65536): B = 377795931922 (mod 1236950581248), clock 37, endpoint 1064951975 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨377795931922, 1236950581248⟩, 37, [], 37⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377795931922 1236950581248 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 20085 (mod 65536): B = 379098263314 (mod 1236950581248), clock 37, endpoint 9617607515 + 31381059609 z. -/
def route84 : Chain :=
  ⟨⟨379098263314, 1236950581248⟩, 37, [], 37⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379098263314 1236950581248 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 20285 (mod 65536): B = 382873136914 (mod 1236950581248), clock 37, endpoint 3237791636 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨382873136914, 1236950581248⟩, 37, [], 37⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382873136914 1236950581248 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 20528 (mod 65536): B = 387459608338 (mod 1236950581248), clock 37, endpoint 3276577433 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨387459608338, 1236950581248⟩, 37, [], 37⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387459608338 1236950581248 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 20547 (mod 65536): B = 387818221330 (mod 1236950581248), clock 37, endpoint 364401119 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨387818221330, 1236950581248⟩, 37, [], 37⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387818221330 1236950581248 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 20880 (mod 65536): B = 394103385874 (mod 1236950581248), clock 37, endpoint 370306775 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨394103385874, 1236950581248⟩, 37, [], 37⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394103385874 1236950581248 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20924 (mod 65536): B = 394933858066 (mod 1236950581248), clock 37, endpoint 371087102 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨394933858066, 1236950581248⟩, 37, [], 37⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394933858066 1236950581248 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 20989 (mod 65536): B = 396160691986 (mod 1236950581248), clock 37, endpoint 10050476132 + 31381059609 z. -/
def route90 : Chain :=
  ⟨⟨396160691986, 1236950581248⟩, 37, [], 37⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396160691986 1236950581248 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 21021 (mod 65536): B = 396764671762 (mod 1236950581248), clock 37, endpoint 3355266305 + 10460353203 z. -/
def route91 : Chain :=
  ⟨⟨396764671762, 1236950581248⟩, 37, [], 37⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396764671762 1236950581248 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 21317 (mod 65536): B = 402351484690 (mod 1236950581248), clock 37, endpoint 3402511553 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨402351484690, 1236950581248⟩, 37, [], 37⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402351484690 1236950581248 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21373 (mod 65536): B = 403408449298 (mod 1236950581248), clock 37, endpoint 1137149948 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨403408449298, 1236950581248⟩, 37, [], 37⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403408449298 1236950581248 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21640 (mod 65536): B = 408447905554 (mod 1236950581248), clock 37, endpoint 31086597008 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨408447905554, 1236950581248⟩, 37, [], 37⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408447905554 1236950581248 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21708 (mod 65536): B = 409731362578 (mod 1236950581248), clock 37, endpoint 3464919971 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨409731362578, 1236950581248⟩, 37, [], 37⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409731362578 1236950581248 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21763 (mod 65536): B = 410769452818 (mod 1236950581248), clock 37, endpoint 128655506 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨410769452818, 1236950581248⟩, 37, [], 37⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410769452818 1236950581248 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 22349 (mod 65536): B = 421829832466 (mod 1236950581248), clock 37, endpoint 3567231470 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨421829832466, 1236950581248⟩, 37, [], 37⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421829832466 1236950581248 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 22415 (mod 65536): B = 423075540754 (mod 1236950581248), clock 37, endpoint 397529543 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨423075540754, 1236950581248⟩, 37, [], 37⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423075540754 1236950581248 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 22504 (mod 65536): B = 424755359506 (mod 1236950581248), clock 37, endpoint 1197323795 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨424755359506, 1236950581248⟩, 37, [], 37⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424755359506 1236950581248 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 22748 (mod 65536): B = 429360705298 (mod 1236950581248), clock 37, endpoint 403435199 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨429360705298, 1236950581248⟩, 37, [], 37⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429360705298 1236950581248 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 22772 (mod 65536): B = 429813690130 (mod 1236950581248), clock 37, endpoint 1211582495 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨429813690130, 1236950581248⟩, 37, [], 37⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429813690130 1236950581248 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 23016 (mod 65536): B = 434419035922 (mod 1236950581248), clock 37, endpoint 3673692893 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨434419035922, 1236950581248⟩, 37, [], 37⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434419035922 1236950581248 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 23299 (mod 65536): B = 439760482066 (mod 1236950581248), clock 37, endpoint 413207021 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨439760482066, 1236950581248⟩, 37, [], 37⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439760482066 1236950581248 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 24016 (mod 65536): B = 453293403922 (mod 1236950581248), clock 37, endpoint 1277768405 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨453293403922, 1236950581248⟩, 37, [], 37⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453293403922 1236950581248 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 24261 (mod 65536): B = 457917624082 (mod 1236950581248), clock 37, endpoint 1290803411 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨457917624082, 1236950581248⟩, 37, [], 37⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457917624082 1236950581248 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 25303 (mod 65536): B = 477584715538 (mod 1236950581248), clock 37, endpoint 448747364 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨477584715538, 1236950581248⟩, 37, [], 37⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477584715538 1236950581248 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 25525 (mod 65536): B = 481774825234 (mod 1236950581248), clock 37, endpoint 452684468 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨481774825234, 1236950581248⟩, 37, [], 37⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481774825234 1236950581248 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 25765 (mod 65536): B = 486304673554 (mod 1236950581248), clock 37, endpoint 4112467166 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨486304673554, 1236950581248⟩, 37, [], 37⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486304673554 1236950581248 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 26480 (mod 65536): B = 499799846674 (mod 1236950581248), clock 37, endpoint 469621109 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨499799846674, 1236950581248⟩, 37, [], 37⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499799846674 1236950581248 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 27144 (mod 65536): B = 512332427026 (mod 1236950581248), clock 37, endpoint 481396952 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨512332427026, 1236950581248⟩, 37, [], 37⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512332427026 1236950581248 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 27160 (mod 65536): B = 512634416914 (mod 1236950581248), clock 37, endpoint 160560236 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨512634416914, 1236950581248⟩, 37, [], 37⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512634416914 1236950581248 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 27169 (mod 65536): B = 512804286226 (mod 1236950581248), clock 37, endpoint 481840319 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨512804286226, 1236950581248⟩, 37, [], 37⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512804286226 1236950581248 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 27345 (mod 65536): B = 516126174994 (mod 1236950581248), clock 37, endpoint 484961627 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨516126174994, 1236950581248⟩, 37, [], 37⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516126174994 1236950581248 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 27401 (mod 65536): B = 517183139602 (mod 1236950581248), clock 37, endpoint 1457864309 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨517183139602, 1236950581248⟩, 37, [], 37⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517183139602 1236950581248 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 27681 (mod 65536): B = 522467962642 (mod 1236950581248), clock 37, endpoint 1472761460 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨522467962642, 1236950581248⟩, 37, [], 37⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522467962642 1236950581248 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 28037 (mod 65536): B = 529187237650 (mod 1236950581248), clock 37, endpoint 1491702122 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨529187237650, 1236950581248⟩, 37, [], 37⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529187237650 1236950581248 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 28236 (mod 65536): B = 532943236882 (mod 1236950581248), clock 37, endpoint 4506869216 + 10460353203 z. -/
def route117 : Chain :=
  ⟨⟨532943236882, 1236950581248⟩, 37, [], 37⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532943236882 1236950581248 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 28272 (mod 65536): B = 533622714130 (mod 1236950581248), clock 37, endpoint 167133899 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨533622714130, 1236950581248⟩, 37, [], 37⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533622714130 1236950581248 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 28507 (mod 65536): B = 538058190610 (mod 1236950581248), clock 37, endpoint 1516708052 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨538058190610, 1236950581248⟩, 37, [], 37⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538058190610 1236950581248 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 28615 (mod 65536): B = 540096622354 (mod 1236950581248), clock 37, endpoint 1522454096 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨540096622354, 1236950581248⟩, 37, [], 37⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540096622354 1236950581248 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 28949 (mod 65536): B = 546400661266 (mod 1236950581248), clock 37, endpoint 4620672803 + 10460353203 z. -/
def route121 : Chain :=
  ⟨⟨546400661266, 1236950581248⟩, 37, [], 37⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546400661266 1236950581248 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 28968 (mod 65536): B = 546759274258 (mod 1236950581248), clock 37, endpoint 513745049 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨546759274258, 1236950581248⟩, 37, [], 37⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546759274258 1236950581248 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 29053 (mod 65536): B = 548363595538 (mod 1236950581248), clock 37, endpoint 4637272484 + 10460353203 z. -/
def route123 : Chain :=
  ⟨⟨548363595538, 1236950581248⟩, 37, [], 37⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548363595538 1236950581248 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 29057 (mod 65536): B = 548439093010 (mod 1236950581248), clock 37, endpoint 1545970313 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨548439093010, 1236950581248⟩, 37, [], 37⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548439093010 1236950581248 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 29835 (mod 65536): B = 563123351314 (mod 1236950581248), clock 37, endpoint 529121036 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨563123351314, 1236950581248⟩, 37, [], 37⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563123351314 1236950581248 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 29896 (mod 65536): B = 564274687762 (mod 1236950581248), clock 37, endpoint 530202854 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨564274687762, 1236950581248⟩, 37, [], 37⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564274687762 1236950581248 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 30256 (mod 65536): B = 571069460242 (mod 1236950581248), clock 37, endpoint 536587346 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨571069460242, 1236950581248⟩, 37, [], 37⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571069460242 1236950581248 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 30749 (mod 65536): B = 580374523666 (mod 1236950581248), clock 37, endpoint 14723924951 + 31381059609 z. -/
def route128 : Chain :=
  ⟨⟨580374523666, 1236950581248⟩, 37, [], 37⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580374523666 1236950581248 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 30760 (mod 65536): B = 580582141714 (mod 1236950581248), clock 37, endpoint 181841879 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨580582141714, 1236950581248⟩, 37, [], 37⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580582141714 1236950581248 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 30832 (mod 65536): B = 581941096210 (mod 1236950581248), clock 37, endpoint 546802535 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨581941096210, 1236950581248⟩, 37, [], 37⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581941096210 1236950581248 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 31163 (mod 65536): B = 588188512018 (mod 1236950581248), clock 37, endpoint 1658018162 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨588188512018, 1236950581248⟩, 37, [], 37⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588188512018 1236950581248 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 31941 (mod 65536): B = 602872770322 (mod 1236950581248), clock 37, endpoint 5098232873 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨602872770322, 1236950581248⟩, 37, [], 37⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602872770322 1236950581248 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 32044 (mod 65536): B = 604816830226 (mod 1236950581248), clock 37, endpoint 1704890981 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨604816830226, 1236950581248⟩, 37, [], 37⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604816830226 1236950581248 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 32236 (mod 65536): B = 608440708882 (mod 1236950581248), clock 37, endpoint 1715106170 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨608440708882, 1236950581248⟩, 37, [], 37⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608440708882 1236950581248 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 32323 (mod 65536): B = 610082778898 (mod 1236950581248), clock 37, endpoint 573244976 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨610082778898, 1236950581248⟩, 37, [], 37⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610082778898 1236950581248 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 32348 (mod 65536): B = 610554638098 (mod 1236950581248), clock 37, endpoint 5163195089 + 10460353203 z. -/
def route136 : Chain :=
  ⟨⟨610554638098, 1236950581248⟩, 37, [], 37⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610554638098 1236950581248 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 32477 (mod 65536): B = 612989431570 (mod 1236950581248), clock 37, endpoint 15551355233 + 31381059609 z. -/
def route137 : Chain :=
  ⟨⟨612989431570, 1236950581248⟩, 37, [], 37⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612989431570 1236950581248 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 32700 (mod 65536): B = 617198415634 (mod 1236950581248), clock 37, endpoint 579930959 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨617198415634, 1236950581248⟩, 37, [], 37⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617198415634 1236950581248 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 32744 (mod 65536): B = 618028887826 (mod 1236950581248), clock 37, endpoint 580711286 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨618028887826, 1236950581248⟩, 37, [], 37⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618028887826 1236950581248 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 32973 (mod 65536): B = 622351118098 (mod 1236950581248), clock 37, endpoint 5262952790 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨622351118098, 1236950581248⟩, 37, [], 37⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622351118098 1236950581248 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 33320 (mod 65536): B = 628900523794 (mod 1236950581248), clock 37, endpoint 590926475 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨628900523794, 1236950581248⟩, 37, [], 37⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628900523794 1236950581248 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 33577 (mod 65536): B = 633751236370 (mod 1236950581248), clock 37, endpoint 1786452878 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨633751236370, 1236950581248⟩, 37, [], 37⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633751236370 1236950581248 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 34021 (mod 65536): B = 642131455762 (mod 1236950581248), clock 37, endpoint 1810075502 + 3486784401 z. -/
def route143 : Chain :=
  ⟨⟨642131455762, 1236950581248⟩, 37, [], 37⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642131455762 1236950581248 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 34036 (mod 65536): B = 642414571282 (mod 1236950581248), clock 37, endpoint 5432620691 + 10460353203 z. -/
def route144 : Chain :=
  ⟨⟨642414571282, 1236950581248⟩, 37, [], 37⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642414571282 1236950581248 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 34273 (mod 65536): B = 646887796498 (mod 1236950581248), clock 37, endpoint 1823482937 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨646887796498, 1236950581248⟩, 37, [], 37⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646887796498 1236950581248 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 34300 (mod 65536): B = 647397404434 (mod 1236950581248), clock 37, endpoint 608306483 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨647397404434, 1236950581248⟩, 37, [], 37⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647397404434 1236950581248 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 34812 (mod 65536): B = 657061080850 (mod 1236950581248), clock 37, endpoint 1852159952 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨657061080850, 1236950581248⟩, 37, [], 37⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657061080850 1236950581248 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 35124 (mod 65536): B = 662949883666 (mod 1236950581248), clock 37, endpoint 1868759633 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨662949883666, 1236950581248⟩, 37, [], 37⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662949883666 1236950581248 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 35125 (mod 65536): B = 662968758034 (mod 1236950581248), clock 37, endpoint 5606438510 + 10460353203 z. -/
def route149 : Chain :=
  ⟨⟨662968758034, 1236950581248⟩, 37, [], 37⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662968758034 1236950581248 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 35280 (mod 65536): B = 665894285074 (mod 1236950581248), clock 37, endpoint 5631178421 + 10460353203 z. -/
def route150 : Chain :=
  ⟨⟨665894285074, 1236950581248⟩, 37, [], 37⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665894285074 1236950581248 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 35332 (mod 65536): B = 666875752210 (mod 1236950581248), clock 37, endpoint 1879826087 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨666875752210, 1236950581248⟩, 37, [], 37⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666875752210 1236950581248 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 35736 (mod 65536): B = 674500996882 (mod 1236950581248), clock 37, endpoint 211257839 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨674500996882, 1236950581248⟩, 37, [], 37⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674500996882 1236950581248 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 36056 (mod 65536): B = 680540794642 (mod 1236950581248), clock 37, endpoint 1918345862 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨680540794642, 1236950581248⟩, 37, [], 37⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680540794642 1236950581248 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 36368 (mod 65536): B = 686429597458 (mod 1236950581248), clock 37, endpoint 1934945543 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨686429597458, 1236950581248⟩, 37, [], 37⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686429597458 1236950581248 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 36576 (mod 65536): B = 690355466002 (mod 1236950581248), clock 37, endpoint 1946011997 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨690355466002, 1236950581248⟩, 37, [], 37⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690355466002 1236950581248 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 37013 (mod 65536): B = 698603564818 (mod 1236950581248), clock 37, endpoint 1969262192 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨698603564818, 1236950581248⟩, 37, [], 37⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698603564818 1236950581248 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 37300 (mod 65536): B = 704020508434 (mod 1236950581248), clock 37, endpoint 1984531772 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨704020508434, 1236950581248⟩, 37, [], 37⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704020508434 1236950581248 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 37420 (mod 65536): B = 706285432594 (mod 1236950581248), clock 37, endpoint 1990916264 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨706285432594, 1236950581248⟩, 37, [], 37⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706285432594 1236950581248 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 37612 (mod 65536): B = 709909311250 (mod 1236950581248), clock 37, endpoint 2001131453 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨709909311250, 1236950581248⟩, 37, [], 37⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709909311250 1236950581248 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 37812 (mod 65536): B = 713684184850 (mod 1236950581248), clock 37, endpoint 6035316824 + 10460353203 z. -/
def route160 : Chain :=
  ⟨⟨713684184850, 1236950581248⟩, 37, [], 37⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713684184850 1236950581248 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 37921 (mod 65536): B = 715741490962 (mod 1236950581248), clock 37, endpoint 672523841 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨715741490962, 1236950581248⟩, 37, [], 37⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715741490962 1236950581248 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 38220 (mod 65536): B = 721384926994 (mod 1236950581248), clock 37, endpoint 2033479550 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨721384926994, 1236950581248⟩, 37, [], 37⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721384926994 1236950581248 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 38296 (mod 65536): B = 722819378962 (mod 1236950581248), clock 37, endpoint 679174355 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨722819378962, 1236950581248⟩, 37, [], 37⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722819378962 1236950581248 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 38544 (mod 65536): B = 727500222226 (mod 1236950581248), clock 37, endpoint 2050717682 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨727500222226, 1236950581248⟩, 37, [], 37⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727500222226 1236950581248 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 38583 (mod 65536): B = 728236322578 (mod 1236950581248), clock 37, endpoint 2052792641 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨728236322578, 1236950581248⟩, 37, [], 37⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728236322578 1236950581248 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 38812 (mod 65536): B = 732558552850 (mod 1236950581248), clock 37, endpoint 2064976382 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨732558552850, 1236950581248⟩, 37, [], 37⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732558552850 1236950581248 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 38920 (mod 65536): B = 734596984594 (mod 1236950581248), clock 37, endpoint 690240809 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨734596984594, 1236950581248⟩, 37, [], 37⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734596984594 1236950581248 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 38953 (mod 65536): B = 735219838738 (mod 1236950581248), clock 37, endpoint 2072478161 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨735219838738, 1236950581248⟩, 37, [], 37⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735219838738 1236950581248 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 39056 (mod 65536): B = 737163898642 (mod 1236950581248), clock 37, endpoint 6233874554 + 10460353203 z. -/
def route169 : Chain :=
  ⟨⟨737163898642, 1236950581248⟩, 37, [], 37⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737163898642 1236950581248 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 39232 (mod 65536): B = 740485787410 (mod 1236950581248), clock 37, endpoint 695774036 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨740485787410, 1236950581248⟩, 37, [], 37⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740485787410 1236950581248 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 39436 (mod 65536): B = 744336158482 (mod 1236950581248), clock 37, endpoint 6294527234 + 10460353203 z. -/
def route171 : Chain :=
  ⟨⟨744336158482, 1236950581248⟩, 37, [], 37⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744336158482 1236950581248 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 39744 (mod 65536): B = 750149463826 (mod 1236950581248), clock 37, endpoint 2114562611 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨750149463826, 1236950581248⟩, 37, [], 37⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750149463826 1236950581248 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 40708 (mod 65536): B = 768344354578 (mod 1236950581248), clock 37, endpoint 2165851370 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨768344354578, 1236950581248⟩, 37, [], 37⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768344354578 1236950581248 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 41053 (mod 65536): B = 774856011538 (mod 1236950581248), clock 37, endpoint 6552620360 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨774856011538, 1236950581248⟩, 37, [], 37⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774856011538 1236950581248 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 41387 (mod 65536): B = 781160050450 (mod 1236950581248), clock 37, endpoint 733992320 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨781160050450, 1236950581248⟩, 37, [], 37⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781160050450 1236950581248 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 41637 (mod 65536): B = 785878642450 (mod 1236950581248), clock 37, endpoint 6645833957 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨785878642450, 1236950581248⟩, 37, [], 37⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785878642450 1236950581248 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 41899 (mod 65536): B = 790823726866 (mod 1236950581248), clock 37, endpoint 2229217463 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨790823726866, 1236950581248⟩, 37, [], 37⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790823726866 1236950581248 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 41952 (mod 65536): B = 791824068370 (mod 1236950581248), clock 37, endpoint 2232037280 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨791824068370, 1236950581248⟩, 37, [], 37⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791824068370 1236950581248 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 42012 (mod 65536): B = 792956530450 (mod 1236950581248), clock 37, endpoint 20117065736 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨792956530450, 1236950581248⟩, 37, [], 37⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792956530450 1236950581248 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 42789 (mod 65536): B = 807621914386 (mod 1236950581248), clock 37, endpoint 2276569118 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨807621914386, 1236950581248⟩, 37, [], 37⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807621914386 1236950581248 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 43253 (mod 65536): B = 816379621138 (mod 1236950581248), clock 37, endpoint 767085275 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨816379621138, 1236950581248⟩, 37, [], 37⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816379621138 1236950581248 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 43608 (mod 65536): B = 823080021778 (mod 1236950581248), clock 37, endpoint 2320143284 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨823080021778, 1236950581248⟩, 37, [], 37⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823080021778 1236950581248 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 43765 (mod 65536): B = 826043297554 (mod 1236950581248), clock 37, endpoint 2328496328 + 3486784401 z. -/
def route183 : Chain :=
  ⟨⟨826043297554, 1236950581248⟩, 37, [], 37⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826043297554 1236950581248 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 43996 (mod 65536): B = 830403276562 (mod 1236950581248), clock 37, endpoint 2340786476 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨830403276562, 1236950581248⟩, 37, [], 37⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830403276562 1236950581248 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 44673 (mod 65536): B = 843181223698 (mod 1236950581248), clock 37, endpoint 792268553 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨843181223698, 1236950581248⟩, 37, [], 37⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843181223698 1236950581248 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 45052 (mod 65536): B = 850334609170 (mod 1236950581248), clock 37, endpoint 798990005 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨850334609170, 1236950581248⟩, 37, [], 37⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850334609170 1236950581248 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 45573 (mod 65536): B = 860168154898 (mod 1236950581248), clock 37, endpoint 2424689354 + 3486784401 z. -/
def route187 : Chain :=
  ⟨⟨860168154898, 1236950581248⟩, 37, [], 37⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860168154898 1236950581248 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 45688 (mod 65536): B = 862338707218 (mod 1236950581248), clock 37, endpoint 270089759 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨862338707218, 1236950581248⟩, 37, [], 37⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862338707218 1236950581248 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 45833 (mod 65536): B = 865075490578 (mod 1236950581248), clock 37, endpoint 7315567265 + 10460353203 z. -/
def route189 : Chain :=
  ⟨⟨865075490578, 1236950581248⟩, 37, [], 37⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 865075490578 1236950581248 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 46296 (mod 65536): B = 873814322962 (mod 1236950581248), clock 37, endpoint 821051975 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨873814322962, 1236950581248⟩, 37, [], 37⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873814322962 1236950581248 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 46336 (mod 65536): B = 874569297682 (mod 1236950581248), clock 37, endpoint 2465284088 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨874569297682, 1236950581248⟩, 37, [], 37⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874569297682 1236950581248 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 46373 (mod 65536): B = 875267649298 (mod 1236950581248), clock 37, endpoint 2467252640 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨875267649298, 1236950581248⟩, 37, [], 37⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875267649298 1236950581248 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 46565 (mod 65536): B = 878891527954 (mod 1236950581248), clock 37, endpoint 2477467829 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨878891527954, 1236950581248⟩, 37, [], 37⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878891527954 1236950581248 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 46745 (mod 65536): B = 882288914194 (mod 1236950581248), clock 37, endpoint 7461133703 + 10460353203 z. -/
def route194 : Chain :=
  ⟨⟨882288914194, 1236950581248⟩, 37, [], 37⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882288914194 1236950581248 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 46773 (mod 65536): B = 882817396498 (mod 1236950581248), clock 37, endpoint 2488534283 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨882817396498, 1236950581248⟩, 37, [], 37⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882817396498 1236950581248 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 46781 (mod 65536): B = 882968391442 (mod 1236950581248), clock 37, endpoint 7466879747 + 10460353203 z. -/
def route196 : Chain :=
  ⟨⟨882968391442, 1236950581248⟩, 37, [], 37⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882968391442 1236950581248 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 46892 (mod 65536): B = 885063446290 (mod 1236950581248), clock 37, endpoint 7484596715 + 10460353203 z. -/
def route197 : Chain :=
  ⟨⟨885063446290, 1236950581248⟩, 37, [], 37⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885063446290 1236950581248 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 47181 (mod 65536): B = 890518138642 (mod 1236950581248), clock 37, endpoint 7530724676 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨890518138642, 1236950581248⟩, 37, [], 37⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890518138642 1236950581248 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 47520 (mod 65536): B = 896916549394 (mod 1236950581248), clock 37, endpoint 2528277752 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨896916549394, 1236950581248⟩, 37, [], 37⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896916549394 1236950581248 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 47540 (mod 65536): B = 897294036754 (mod 1236950581248), clock 37, endpoint 843113945 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨897294036754, 1236950581248⟩, 37, [], 37⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897294036754 1236950581248 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 47809 (mod 65536): B = 902371241746 (mod 1236950581248), clock 37, endpoint 2543653739 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨902371241746, 1236950581248⟩, 37, [], 37⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902371241746 1236950581248 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 48229 (mod 65536): B = 910298476306 (mod 1236950581248), clock 37, endpoint 855333155 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨910298476306, 1236950581248⟩, 37, [], 37⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910298476306 1236950581248 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 48764 (mod 65536): B = 920396263186 (mod 1236950581248), clock 37, endpoint 2594463662 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨920396263186, 1236950581248⟩, 37, [], 37⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920396263186 1236950581248 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 48784 (mod 65536): B = 920773750546 (mod 1236950581248), clock 37, endpoint 865175915 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨920773750546, 1236950581248⟩, 37, [], 37⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920773750546 1236950581248 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 48876 (mod 65536): B = 922510192402 (mod 1236950581248), clock 37, endpoint 7801267565 + 10460353203 z. -/
def route205 : Chain :=
  ⟨⟨922510192402, 1236950581248⟩, 37, [], 37⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922510192402 1236950581248 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 48983 (mod 65536): B = 924529749778 (mod 1236950581248), clock 37, endpoint 868705121 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨924529749778, 1236950581248⟩, 37, [], 37⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924529749778 1236950581248 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 49485 (mod 65536): B = 934004682514 (mod 1236950581248), clock 37, endpoint 7898471468 + 10460353203 z. -/
def route207 : Chain :=
  ⟨⟨934004682514, 1236950581248⟩, 37, [], 37⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934004682514 1236950581248 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 49772 (mod 65536): B = 939421626130 (mod 1236950581248), clock 37, endpoint 2648093402 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨939421626130, 1236950581248⟩, 37, [], 37⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939421626130 1236950581248 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 49984 (mod 65536): B = 943422992146 (mod 1236950581248), clock 37, endpoint 886457558 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨943422992146, 1236950581248⟩, 37, [], 37⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943422992146 1236950581248 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 50061 (mod 65536): B = 944876318482 (mod 1236950581248), clock 37, endpoint 2663469389 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨944876318482, 1236950581248⟩, 37, [], 37⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944876318482 1236950581248 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 50965 (mod 65536): B = 961938747154 (mod 1236950581248), clock 37, endpoint 24404093120 + 31381059609 z. -/
def route211 : Chain :=
  ⟨⟨961938747154, 1236950581248⟩, 37, [], 37⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961938747154 1236950581248 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 51365 (mod 65536): B = 969488494354 (mod 1236950581248), clock 37, endpoint 24595627907 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨969488494354, 1236950581248⟩, 37, [], 37⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969488494354 1236950581248 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 51497 (mod 65536): B = 971979910930 (mod 1236950581248), clock 37, endpoint 2739870488 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨971979910930, 1236950581248⟩, 37, [], 37⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971979910930 1236950581248 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 51628 (mod 65536): B = 974452453138 (mod 1236950581248), clock 37, endpoint 915613409 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨974452453138, 1236950581248⟩, 37, [], 37⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974452453138 1236950581248 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 51861 (mod 65536): B = 978850180882 (mod 1236950581248), clock 37, endpoint 8277710348 + 10460353203 z. -/
def route215 : Chain :=
  ⟨⟨978850180882, 1236950581248⟩, 37, [], 37⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978850180882 1236950581248 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 51965 (mod 65536): B = 980813115154 (mod 1236950581248), clock 37, endpoint 74648790263 + 94143178827 z. -/
def route216 : Chain :=
  ⟨⟨980813115154, 1236950581248⟩, 37, [], 37⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980813115154 1236950581248 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 52011 (mod 65536): B = 981681336082 (mod 1236950581248), clock 37, endpoint 2767217399 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨981681336082, 1236950581248⟩, 37, [], 37⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981681336082 1236950581248 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 52139 (mod 65536): B = 984097255186 (mod 1236950581248), clock 37, endpoint 924675842 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨984097255186, 1236950581248⟩, 37, [], 37⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984097255186 1236950581248 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 52453 (mod 65536): B = 990023806738 (mod 1236950581248), clock 37, endpoint 8372200844 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨990023806738, 1236950581248⟩, 37, [], 37⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990023806738 1236950581248 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 52643 (mod 65536): B = 993609936658 (mod 1236950581248), clock 37, endpoint 311204711 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨993609936658, 1236950581248⟩, 37, [], 37⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993609936658 1236950581248 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 52893 (mod 65536): B = 998328528658 (mod 1236950581248), clock 37, endpoint 8442430265 + 10460353203 z. -/
def route221 : Chain :=
  ⟨⟨998328528658, 1236950581248⟩, 37, [], 37⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998328528658 1236950581248 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 52949 (mod 65536): B = 999385493266 (mod 1236950581248), clock 37, endpoint 2817122852 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨999385493266, 1236950581248⟩, 37, [], 37⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999385493266 1236950581248 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 52976 (mod 65536): B = 999895101202 (mod 1236950581248), clock 37, endpoint 313173263 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨999895101202, 1236950581248⟩, 37, [], 37⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999895101202 1236950581248 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 53068 (mod 65536): B = 1001631543058 (mod 1236950581248), clock 37, endpoint 8470362422 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨1001631543058, 1236950581248⟩, 37, [], 37⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001631543058 1236950581248 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 53252 (mod 65536): B = 1005104426770 (mod 1236950581248), clock 37, endpoint 2833243697 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨1005104426770, 1236950581248⟩, 37, [], 37⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005104426770 1236950581248 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 54005 (mod 65536): B = 1019316825874 (mod 1236950581248), clock 37, endpoint 957768797 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨1019316825874, 1236950581248⟩, 37, [], 37⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019316825874 1236950581248 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 54019 (mod 65536): B = 1019581067026 (mod 1236950581248), clock 37, endpoint 319339028 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨1019581067026, 1236950581248⟩, 37, [], 37⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019581067026 1236950581248 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 54165 (mod 65536): B = 1022336724754 (mod 1236950581248), clock 37, endpoint 8645457140 + 10460353203 z. -/
def route228 : Chain :=
  ⟨⟨1022336724754, 1236950581248⟩, 37, [], 37⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022336724754 1236950581248 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 54193 (mod 65536): B = 1022865207058 (mod 1236950581248), clock 37, endpoint 2883308762 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨1022865207058, 1236950581248⟩, 37, [], 37⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022865207058 1236950581248 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 54304 (mod 65536): B = 1024960261906 (mod 1236950581248), clock 37, endpoint 2889214418 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨1024960261906, 1236950581248⟩, 37, [], 37⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024960261906 1236950581248 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 54496 (mod 65536): B = 1028584140562 (mod 1236950581248), clock 37, endpoint 2899429607 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨1028584140562, 1236950581248⟩, 37, [], 37⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028584140562 1236950581248 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 54917 (mod 65536): B = 1036530249490 (mod 1236950581248), clock 37, endpoint 2921828537 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨1036530249490, 1236950581248⟩, 37, [], 37⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036530249490 1236950581248 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 55045 (mod 65536): B = 1038946168594 (mod 1236950581248), clock 37, endpoint 8785915985 + 10460353203 z. -/
def route233 : Chain :=
  ⟨⟨1038946168594, 1236950581248⟩, 37, [], 37⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038946168594 1236950581248 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 55464 (mod 65536): B = 1046854528786 (mod 1236950581248), clock 37, endpoint 327881243 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨1046854528786, 1236950581248⟩, 37, [], 37⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046854528786 1236950581248 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 55845 (mod 65536): B = 1054045662994 (mod 1236950581248), clock 37, endpoint 8913605843 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨1054045662994, 1236950581248⟩, 37, [], 37⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054045662994 1236950581248 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 55852 (mod 65536): B = 1054177783570 (mod 1236950581248), clock 37, endpoint 8914723130 + 10460353203 z. -/
def route236 : Chain :=
  ⟨⟨1054177783570, 1236950581248⟩, 37, [], 37⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054177783570 1236950581248 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 56449 (mod 65536): B = 1065445781266 (mod 1236950581248), clock 37, endpoint 1001112410 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨1065445781266, 1236950581248⟩, 37, [], 37⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065445781266 1236950581248 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 56472 (mod 65536): B = 1065879891730 (mod 1236950581248), clock 37, endpoint 9013682774 + 10460353203 z. -/
def route238 : Chain :=
  ⟨⟨1065879891730, 1236950581248⟩, 37, [], 37⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065879891730 1236950581248 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 56627 (mod 65536): B = 1068805418770 (mod 1236950581248), clock 37, endpoint 1004269187 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨1068805418770, 1236950581248⟩, 37, [], 37⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068805418770 1236950581248 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 57385 (mod 65536): B = 1083112189714 (mod 1236950581248), clock 37, endpoint 9159408821 + 10460353203 z. -/
def route240 : Chain :=
  ⟨⟨1083112189714, 1236950581248⟩, 37, [], 37⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083112189714 1236950581248 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 57717 (mod 65536): B = 1089378479890 (mod 1236950581248), clock 37, endpoint 3070800038 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨1089378479890, 1236950581248⟩, 37, [], 37⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089378479890 1236950581248 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 57925 (mod 65536): B = 1093304348434 (mod 1236950581248), clock 37, endpoint 3081866492 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨1093304348434, 1236950581248⟩, 37, [], 37⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093304348434 1236950581248 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 58029 (mod 65536): B = 1095267282706 (mod 1236950581248), clock 37, endpoint 3087399719 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨1095267282706, 1236950581248⟩, 37, [], 37⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095267282706 1236950581248 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 58241 (mod 65536): B = 1099268648722 (mod 1236950581248), clock 37, endpoint 344297666 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨1099268648722, 1236950581248⟩, 37, [], 37⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099268648722 1236950581248 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 58604 (mod 65536): B = 1106120044306 (mod 1236950581248), clock 37, endpoint 1039330694 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨1106120044306, 1236950581248⟩, 37, [], 37⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106120044306 1236950581248 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 58784 (mod 65536): B = 1109517430546 (mod 1236950581248), clock 37, endpoint 9382706462 + 10460353203 z. -/
def route246 : Chain :=
  ⟨⟨1109517430546, 1236950581248⟩, 37, [], 37⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109517430546 1236950581248 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 59140 (mod 65536): B = 1116236705554 (mod 1236950581248), clock 37, endpoint 9439528448 + 10460353203 z. -/
def route247 : Chain :=
  ⟨⟨1116236705554, 1236950581248⟩, 37, [], 37⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116236705554 1236950581248 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 59224 (mod 65536): B = 1117822152466 (mod 1236950581248), clock 37, endpoint 1050326210 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨1117822152466, 1236950581248⟩, 37, [], 37⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117822152466 1236950581248 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 59449 (mod 65536): B = 1122068885266 (mod 1236950581248), clock 37, endpoint 9488848655 + 10460353203 z. -/
def route249 : Chain :=
  ⟨⟨1122068885266, 1236950581248⟩, 37, [], 37⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122068885266 1236950581248 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 59680 (mod 65536): B = 1126428864274 (mod 1236950581248), clock 37, endpoint 3175239701 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨1126428864274, 1236950581248⟩, 37, [], 37⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126428864274 1236950581248 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 60028 (mod 65536): B = 1132997144338 (mod 1236950581248), clock 37, endpoint 9581264192 + 10460353203 z. -/
def route251 : Chain :=
  ⟨⟨1132997144338, 1236950581248⟩, 37, [], 37⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132997144338 1236950581248 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 60384 (mod 65536): B = 1139716419346 (mod 1236950581248), clock 37, endpoint 9638086178 + 10460353203 z. -/
def route252 : Chain :=
  ⟨⟨1139716419346, 1236950581248⟩, 37, [], 37⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139716419346 1236950581248 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 60440 (mod 65536): B = 1140773383954 (mod 1236950581248), clock 37, endpoint 357297203 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨1140773383954, 1236950581248⟩, 37, [], 37⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140773383954 1236950581248 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 60616 (mod 65536): B = 1144095272722 (mod 1236950581248), clock 37, endpoint 358337639 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨1144095272722, 1236950581248⟩, 37, [], 37⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144095272722 1236950581248 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 60801 (mod 65536): B = 1147587030802 (mod 1236950581248), clock 37, endpoint 1078293836 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨1147587030802, 1236950581248⟩, 37, [], 37⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147587030802 1236950581248 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 60803 (mod 65536): B = 1147624779538 (mod 1236950581248), clock 37, endpoint 1078329305 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨1147624779538, 1236950581248⟩, 37, [], 37⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147624779538 1236950581248 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 61492 (mod 65536): B = 1160629219090 (mod 1236950581248), clock 37, endpoint 1090548515 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨1160629219090, 1236950581248⟩, 37, [], 37⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160629219090 1236950581248 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 61724 (mod 65536): B = 1165008072466 (mod 1236950581248), clock 37, endpoint 3283988897 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨1165008072466, 1236950581248⟩, 37, [], 37⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165008072466 1236950581248 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 61872 (mod 65536): B = 1167801478930 (mod 1236950581248), clock 37, endpoint 29626767947 + 31381059609 z. -/
def route259 : Chain :=
  ⟨⟨1167801478930, 1236950581248⟩, 37, [], 37⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167801478930 1236950581248 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 61916 (mod 65536): B = 1168631951122 (mod 1236950581248), clock 37, endpoint 3294204086 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨1168631951122, 1236950581248⟩, 37, [], 37⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1168631951122 1236950581248 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 61976 (mod 65536): B = 1169764413202 (mod 1236950581248), clock 37, endpoint 1099132112 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨1169764413202, 1236950581248⟩, 37, [], 37⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169764413202 1236950581248 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 62004 (mod 65536): B = 1170292895506 (mod 1236950581248), clock 37, endpoint 3298886048 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨1170292895506, 1236950581248⟩, 37, [], 37⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170292895506 1236950581248 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 62157 (mod 65536): B = 1173180673810 (mod 1236950581248), clock 37, endpoint 29763236477 + 31381059609 z. -/
def route263 : Chain :=
  ⟨⟨1173180673810, 1236950581248⟩, 37, [], 37⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173180673810 1236950581248 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 62596 (mod 65536): B = 1181466521362 (mod 1236950581248), clock 37, endpoint 9991148636 + 10460353203 z. -/
def route264 : Chain :=
  ⟨⟨1181466521362, 1236950581248⟩, 37, [], 37⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181466521362 1236950581248 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 62653 (mod 65536): B = 1182542360338 (mod 1236950581248), clock 37, endpoint 10000246538 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨1182542360338, 1236950581248⟩, 37, [], 37⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182542360338 1236950581248 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 62736 (mod 65536): B = 1184108932882 (mod 1236950581248), clock 37, endpoint 1112610485 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨1184108932882, 1236950581248⟩, 37, [], 37⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184108932882 1236950581248 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 62780 (mod 65536): B = 1184939405074 (mod 1236950581248), clock 37, endpoint 1113390812 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨1184939405074, 1236950581248⟩, 37, [], 37⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184939405074 1236950581248 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 63248 (mod 65536): B = 1193772609298 (mod 1236950581248), clock 37, endpoint 3365071958 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨1193772609298, 1236950581248⟩, 37, [], 37⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193772609298 1236950581248 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 63805 (mod 65536): B = 1204285632274 (mod 1236950581248), clock 37, endpoint 3394706645 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨1204285632274, 1236950581248⟩, 37, [], 37⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204285632274 1236950581248 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 63840 (mod 65536): B = 1204946235154 (mod 1236950581248), clock 37, endpoint 10189706366 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨1204946235154, 1236950581248⟩, 37, [], 37⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204946235154 1236950581248 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 64005 (mod 65536): B = 1208060505874 (mod 1236950581248), clock 37, endpoint 10216042400 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨1208060505874, 1236950581248⟩, 37, [], 37⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208060505874 1236950581248 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 64084 (mod 65536): B = 1209551580946 (mod 1236950581248), clock 37, endpoint 378838955 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨1209551580946, 1236950581248⟩, 37, [], 37⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209551580946 1236950581248 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 64360 (mod 65536): B = 1214760906514 (mod 1236950581248), clock 37, endpoint 30818114327 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨1214760906514, 1236950581248⟩, 37, [], 37⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214760906514 1236950581248 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 64624 (mod 65536): B = 1219743739666 (mod 1236950581248), clock 37, endpoint 3438280811 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨1219743739666, 1236950581248⟩, 37, [], 37⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219743739666 1236950581248 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 64693 (mod 65536): B = 1221046071058 (mod 1236950581248), clock 37, endpoint 3441951893 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨1221046071058, 1236950581248⟩, 37, [], 37⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221046071058 1236950581248 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 64805 (mod 65536): B = 1223160000274 (mod 1236950581248), clock 37, endpoint 10343732258 + 10460353203 z. -/
def route276 : Chain :=
  ⟨⟨1223160000274, 1236950581248⟩, 37, [], 37⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223160000274 1236950581248 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 64909 (mod 65536): B = 1225122934546 (mod 1236950581248), clock 37, endpoint 10360331939 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨1225122934546, 1236950581248⟩, 37, [], 37⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225122934546 1236950581248 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 65157 (mod 65536): B = 1229803777810 (mod 1236950581248), clock 37, endpoint 1155546200 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨1229803777810, 1236950581248⟩, 37, [], 37⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229803777810 1236950581248 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 65400 (mod 65536): B = 1234390249234 (mod 1236950581248), clock 37, endpoint 1159855733 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨1234390249234, 1236950581248⟩, 37, [], 37⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234390249234 1236950581248 :=
  path (face J) hinv route279 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth16
