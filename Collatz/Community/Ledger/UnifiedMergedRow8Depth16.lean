import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 16: 232 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow8Depth15 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 186, 1670, 1774, 2231, 2394, 3015, 3310, 3429, 3498, 4327, 5054, 5403, 5674, 5699, 5703, 6013, 6590, 6717, 6894, 7114, 7395, 7626, 7965, 8122, 8613, 8839, 9190, 9266, 9355, 10174, 10723, 11127, 11245, 11301, 11869, 12458, 12485, 12805, 13079, 13150, 13306, 13701, 14437, 14455, 14525, 14790, 14958, 15035, 15107, 15230, 15415, 15802, 15882, 16698, 16730, 17093, 17322, 17595, 17687, 17693, 18074, 18238, 18394, 18403, 19147, 19214, 19299, 19355, 19383, 19498, 20010, 20053, 20231, 20349, 20462, 20683, 21050, 21086, 21635, 22013, 22135, 22202, 22422, 22526, 22990, 23031, 23131, 23171, 23907, 24062, 24253, 24366, 24378, 24690, 24971, 25829, 26006, 26226, 27022, 27639, 27646, 27866, 27869, 28078, 28378, 28675, 29383, 29566, 30045, 30190, 30211, 30642, 30666, 30854, 30926, 31258, 31485, 31658, 31691, 31997, 32005, 33237, 33354, 33605, 33690, 34179, 34202, 34981, 35669, 35678, 36181, 36743, 36747, 36750, 36829, 37182, 37911, 38071, 38213, 38539, 39109, 40253, 41027, 41099, 41214, 41351, 41693, 41842, 42174, 42341, 42542, 43162, 43323, 43835, 43869, 44311, 44381, 44999, 45141, 45511, 45518, 46135, 46642, 46949, 47178, 47245, 47259, 47882, 48133, 48645, 48818, 49130, 49778, 49867, 50011, 50117, 50531, 50597, 50942, 51090, 51109, 51387, 51418, 52355, 52466, 52750, 53019, 53034, 53754, 53767, 54075, 54106, 54243, 54263, 54471, 54711, 55037, 55110, 55602, 55690, 56029, 56366, 56878, 57158, 57242, 57725, 57882, 57975, 58437, 58542, 58858, 59221, 59365, 59710, 59742, 59861, 60069, 60087, 60251, 60466, 60931, 61114, 61514, 62642, 63154, 63178, 63243, 63367, 63814, 64781, 64837, 65418 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 232/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
vadymshvydun's landed largest row-8 class `n = 0 (mod 4)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 186 (mod 65536): B = 27447058 (mod 9663676416), clock 30, endpoint 3301094 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨27447058, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27447058 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1670 (mod 65536): B = 246271762 (mod 9663676416), clock 30, endpoint 365672 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨246271762, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246271762 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1774 (mod 65536): B = 261607186 (mod 9663676416), clock 30, endpoint 3495980 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨261607186, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261607186 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2231 (mod 65536): B = 328994578 (mod 9663676416), clock 30, endpoint 13189520 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨328994578, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328994578 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2394 (mod 65536): B = 353029906 (mod 9663676416), clock 30, endpoint 4717703 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨353029906, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353029906 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3015 (mod 65536): B = 444600082 (mod 9663676416), clock 30, endpoint 5941397 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨444600082, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444600082 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3310 (mod 65536): B = 488099602 (mod 9663676416), clock 30, endpoint 724745 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨488099602, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488099602 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3429 (mod 65536): B = 505646866 (mod 9663676416), clock 30, endpoint 6757193 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨505646866, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505646866 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3498 (mod 65536): B = 515821330 (mod 9663676416), clock 30, endpoint 2297720 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨515821330, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515821330 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4327 (mod 65536): B = 638062354 (mod 9663676416), clock 30, endpoint 947414 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨638062354, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638062354 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5054 (mod 65536): B = 745262866 (mod 9663676416), clock 30, endpoint 9959294 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨745262866, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745262866 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5403 (mod 65536): B = 796725010 (mod 9663676416), clock 30, endpoint 287469101 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨796725010, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796725010 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5674 (mod 65536): B = 836685586 (mod 9663676416), clock 30, endpoint 11181017 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨836685586, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836685586 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5699 (mod 65536): B = 840371986 (mod 9663676416), clock 30, endpoint 33690836 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨840371986, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840371986 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5703 (mod 65536): B = 840961810 (mod 9663676416), clock 30, endpoint 3746054 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨840961810, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840961810 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6013 (mod 65536): B = 886673170 (mod 9663676416), clock 30, endpoint 11849024 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨886673170, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886673170 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6590 (mod 65536): B = 971755282 (mod 9663676416), clock 30, endpoint 1442891 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨971755282, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971755282 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6717 (mod 65536): B = 990482194 (mod 9663676416), clock 30, endpoint 357379310 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨990482194, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990482194 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6894 (mod 65536): B = 1016581906 (mod 9663676416), clock 30, endpoint 4528352 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨1016581906, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016581906 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7114 (mod 65536): B = 1049022226 (mod 9663676416), clock 30, endpoint 42055706 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨1049022226, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049022226 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7395 (mod 65536): B = 1090457362 (mod 9663676416), clock 30, endpoint 393451688 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨1090457362, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090457362 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7626 (mod 65536): B = 1124519698 (mod 9663676416), clock 30, endpoint 5009159 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨1124519698, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124519698 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7965 (mod 65536): B = 1174507282 (mod 9663676416), clock 30, endpoint 5231828 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨1174507282, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174507282 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8122 (mod 65536): B = 1197657874 (mod 9663676416), clock 30, endpoint 16004855 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨1197657874, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197657874 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 8613 (mod 65536): B = 1270058770 (mod 9663676416), clock 30, endpoint 16972382 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨1270058770, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270058770 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 8839 (mod 65536): B = 1303383826 (mod 9663676416), clock 30, endpoint 17417720 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨1303383826, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303383826 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9190 (mod 65536): B = 1355140882 (mod 9663676416), clock 30, endpoint 670718 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨1355140882, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355140882 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9266 (mod 65536): B = 1366347538 (mod 9663676416), clock 30, endpoint 6086378 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨1366347538, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366347538 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9355 (mod 65536): B = 1379471122 (mod 9663676416), clock 30, endpoint 497731736 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨1379471122, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379471122 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10174 (mod 65536): B = 1500237586 (mod 9663676416), clock 30, endpoint 6682790 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨1500237586, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500237586 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10723 (mod 65536): B = 1581190930 (mod 9663676416), clock 30, endpoint 21130184 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨1581190930, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581190930 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 11127 (mod 65536): B = 1640763154 (mod 9663676416), clock 30, endpoint 592009418 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨1640763154, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640763154 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 11245 (mod 65536): B = 1658162962 (mod 9663676416), clock 30, endpoint 7386266 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨1658162962, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658162962 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11301 (mod 65536): B = 1666420498 (mod 9663676416), clock 30, endpoint 7423049 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨1666420498, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666420498 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 11869 (mod 65536): B = 1750175506 (mod 9663676416), clock 30, endpoint 7796135 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨1750175506, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750175506 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12458 (mod 65536): B = 1837027090 (mod 9663676416), clock 30, endpoint 24549041 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨1837027090, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837027090 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 12485 (mod 65536): B = 1841008402 (mod 9663676416), clock 30, endpoint 73806734 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨1841008402, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841008402 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 12805 (mod 65536): B = 1888194322 (mod 9663676416), clock 30, endpoint 75698435 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨1888194322, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888194322 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13079 (mod 65536): B = 1928597266 (mod 9663676416), clock 30, endpoint 25772735 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨1928597266, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1928597266 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13150 (mod 65536): B = 1939066642 (mod 9663676416), clock 30, endpoint 2879183 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨1939066642, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939066642 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13306 (mod 65536): B = 1962069778 (mod 9663676416), clock 30, endpoint 26220044 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨1962069778, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962069778 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 13701 (mod 65536): B = 2020314898 (mod 9663676416), clock 30, endpoint 26998400 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨2020314898, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020314898 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 14437 (mod 65536): B = 2128842514 (mod 9663676416), clock 30, endpoint 28448705 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨2128842514, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128842514 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 14455 (mod 65536): B = 2131496722 (mod 9663676416), clock 30, endpoint 28484174 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨2131496722, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131496722 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 14525 (mod 65536): B = 2141818642 (mod 9663676416), clock 30, endpoint 9540704 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨2141818642, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141818642 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 14790 (mod 65536): B = 2180894482 (mod 9663676416), clock 30, endpoint 3238256 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨2180894482, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180894482 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14958 (mod 65536): B = 2205667090 (mod 9663676416), clock 30, endpoint 3275039 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨2205667090, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205667090 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15035 (mod 65536): B = 2217021202 (mod 9663676416), clock 30, endpoint 88881230 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨2217021202, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217021202 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 15107 (mod 65536): B = 2227638034 (mod 9663676416), clock 30, endpoint 267920588 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨2227638034, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227638034 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 15230 (mod 65536): B = 2245775122 (mod 9663676416), clock 30, endpoint 30011330 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨2245775122, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245775122 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 15415 (mod 65536): B = 2273054482 (mod 9663676416), clock 30, endpoint 273382877 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨2273054482, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273054482 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 15802 (mod 65536): B = 2330119954 (mod 9663676416), clock 30, endpoint 93415403 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨2330119954, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330119954 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 15882 (mod 65536): B = 2341916434 (mod 9663676416), clock 30, endpoint 10432037 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨2341916434, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341916434 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 16698 (mod 65536): B = 2462240530 (mod 9663676416), clock 30, endpoint 32904056 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨2462240530, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462240530 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 16730 (mod 65536): B = 2466959122 (mod 9663676416), clock 30, endpoint 10989038 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨2466959122, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466959122 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17093 (mod 65536): B = 2520485650 (mod 9663676416), clock 30, endpoint 303141710 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨2520485650, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520485650 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 17322 (mod 65536): B = 2554253074 (mod 9663676416), clock 30, endpoint 34133663 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨2554253074, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2554253074 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 17595 (mod 65536): B = 2594508562 (mod 9663676416), clock 30, endpoint 312044528 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨2594508562, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594508562 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 17687 (mod 65536): B = 2608074514 (mod 9663676416), clock 30, endpoint 104558708 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨2608074514, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608074514 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 17693 (mod 65536): B = 2608959250 (mod 9663676416), clock 30, endpoint 11621576 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨2608959250, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608959250 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 18074 (mod 65536): B = 2665139986 (mod 9663676416), clock 30, endpoint 35615495 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨2665139986, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665139986 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 18238 (mod 65536): B = 2689322770 (mod 9663676416), clock 30, endpoint 3993185 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨2689322770, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2689322770 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 18394 (mod 65536): B = 2712325906 (mod 9663676416), clock 30, endpoint 326214560 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨2712325906, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712325906 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 18403 (mod 65536): B = 2713653010 (mod 9663676416), clock 30, endpoint 108791390 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨2713653010, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713653010 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 19147 (mod 65536): B = 2823360274 (mod 9663676416), clock 30, endpoint 339568787 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨2823360274, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823360274 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 19214 (mod 65536): B = 2833239826 (mod 9663676416), clock 30, endpoint 1022271050 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨2833239826, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833239826 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 19299 (mod 65536): B = 2845773586 (mod 9663676416), clock 30, endpoint 38029385 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨2845773586, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845773586 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 19355 (mod 65536): B = 2854031122 (mod 9663676416), clock 30, endpoint 1029772811 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨2854031122, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854031122 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 19383 (mod 65536): B = 2858159890 (mod 9663676416), clock 30, endpoint 114584726 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨2858159890, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858159890 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 19498 (mod 65536): B = 2875117330 (mod 9663676416), clock 30, endpoint 115264559 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨2875117330, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2875117330 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 20010 (mod 65536): B = 2950614802 (mod 9663676416), clock 30, endpoint 13143476 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨2950614802, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950614802 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 20053 (mod 65536): B = 2956955410 (mod 9663676416), clock 30, endpoint 39515159 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨2956955410, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956955410 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 20231 (mod 65536): B = 2983202578 (mod 9663676416), clock 30, endpoint 1076379617 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨2983202578, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983202578 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 20349 (mod 65536): B = 3000602386 (mod 9663676416), clock 30, endpoint 13366145 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨3000602386, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000602386 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 20462 (mod 65536): B = 3017264914 (mod 9663676416), clock 30, endpoint 13440368 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨3017264914, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017264914 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 20683 (mod 65536): B = 3049852690 (mod 9663676416), clock 30, endpoint 1100427869 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨3049852690, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049852690 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 21050 (mod 65536): B = 3103969042 (mod 9663676416), clock 30, endpoint 124439309 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨3103969042, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103969042 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 21086 (mod 65536): B = 3109277458 (mod 9663676416), clock 30, endpoint 13850237 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨3109277458, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109277458 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 21635 (mod 65536): B = 3190230802 (mod 9663676416), clock 30, endpoint 383692727 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨3190230802, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190230802 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 22013 (mod 65536): B = 3245969170 (mod 9663676416), clock 30, endpoint 390396449 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨3245969170, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245969170 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 22135 (mod 65536): B = 3263958802 (mod 9663676416), clock 30, endpoint 130853360 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨3263958802, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263958802 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 22202 (mod 65536): B = 3273838354 (mod 9663676416), clock 30, endpoint 43749812 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨3273838354, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273838354 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 22422 (mod 65536): B = 3306278674 (mod 9663676416), clock 30, endpoint 4909259 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨3306278674, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3306278674 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 22526 (mod 65536): B = 3321614098 (mod 9663676416), clock 30, endpoint 44388263 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨3321614098, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3321614098 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 22990 (mod 65536): B = 3390033682 (mod 9663676416), clock 30, endpoint 5033621 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨3390033682, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3390033682 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 23031 (mod 65536): B = 3396079378 (mod 9663676416), clock 30, endpoint 45383375 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨3396079378, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396079378 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 23131 (mod 65536): B = 3410824978 (mod 9663676416), clock 30, endpoint 1230671522 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨3410824978, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410824978 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 23171 (mod 65536): B = 3416723218 (mod 9663676416), clock 30, endpoint 1232799689 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨3416723218, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416723218 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 23907 (mod 65536): B = 3525250834 (mod 9663676416), clock 30, endpoint 141328658 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨3525250834, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525250834 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 24062 (mod 65536): B = 3548106514 (mod 9663676416), clock 30, endpoint 5268332 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨3548106514, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548106514 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 24253 (mod 65536): B = 3576270610 (mod 9663676416), clock 30, endpoint 15930452 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨3576270610, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576270610 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 24366 (mod 65536): B = 3592933138 (mod 9663676416), clock 30, endpoint 16004675 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨3592933138, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592933138 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 24378 (mod 65536): B = 3594702610 (mod 9663676416), clock 30, endpoint 144113006 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨3594702610, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594702610 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 24690 (mod 65536): B = 3640708882 (mod 9663676416), clock 30, endpoint 48652472 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨3640708882, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640708882 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 24971 (mod 65536): B = 3682144018 (mod 9663676416), clock 30, endpoint 442855694 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨3682144018, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3682144018 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 25829 (mod 65536): B = 3808661266 (mod 9663676416), clock 30, endpoint 1374216212 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨3808661266, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808661266 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 26006 (mod 65536): B = 3834760978 (mod 9663676416), clock 30, endpoint 17081894 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨3834760978, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3834760978 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 26226 (mod 65536): B = 3867201298 (mod 9663676416), clock 30, endpoint 155037584 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨3867201298, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867201298 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 27022 (mod 65536): B = 3984576274 (mod 9663676416), clock 30, endpoint 17749244 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨3984576274, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3984576274 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 27639 (mod 65536): B = 4075556626 (mod 9663676416), clock 30, endpoint 163390628 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨4075556626, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4075556626 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 27646 (mod 65536): B = 4076588818 (mod 9663676416), clock 30, endpoint 18159113 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨4076588818, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076588818 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 27866 (mod 65536): B = 4109029138 (mod 9663676416), clock 30, endpoint 164732555 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨4109029138, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109029138 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 27869 (mod 65536): B = 4109471506 (mod 9663676416), clock 30, endpoint 18305588 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨4109471506, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109471506 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 28078 (mod 65536): B = 4140289810 (mod 9663676416), clock 30, endpoint 6147623 + 14348907 z. -/
def route103 : Chain :=
  ⟨⟨4140289810, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140289810 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 28378 (mod 65536): B = 4184526610 (mod 9663676416), clock 30, endpoint 18639920 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨4184526610, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184526610 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 28675 (mod 65536): B = 4228321042 (mod 9663676416), clock 30, endpoint 169515011 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨4228321042, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228321042 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 29383 (mod 65536): B = 4332719890 (mod 9663676416), clock 30, endpoint 57900134 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨4332719890, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332719890 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 29566 (mod 65536): B = 4359704338 (mod 9663676416), clock 30, endpoint 19420247 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨4359704338, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4359704338 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 30045 (mod 65536): B = 4430335762 (mod 9663676416), clock 30, endpoint 59204621 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨4430335762, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4430335762 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 30190 (mod 65536): B = 4451716882 (mod 9663676416), clock 30, endpoint 19830116 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨4451716882, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451716882 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 30211 (mod 65536): B = 4454813458 (mod 9663676416), clock 30, endpoint 535785536 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨4454813458, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454813458 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 30642 (mod 65536): B = 4518366994 (mod 9663676416), clock 30, endpoint 20127008 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨4518366994, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4518366994 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 30666 (mod 65536): B = 4521905938 (mod 9663676416), clock 30, endpoint 60428315 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨4521905938, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521905938 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 30854 (mod 65536): B = 4549627666 (mod 9663676416), clock 30, endpoint 6755420 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨4549627666, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549627666 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 30926 (mod 65536): B = 4560244498 (mod 9663676416), clock 30, endpoint 20313551 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨4560244498, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4560244498 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 31258 (mod 65536): B = 4609199890 (mod 9663676416), clock 30, endpoint 184784591 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨4609199890, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609199890 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 31485 (mod 65536): B = 4642672402 (mod 9663676416), clock 30, endpoint 186126518 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨4642672402, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642672402 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 31658 (mod 65536): B = 4668182290 (mod 9663676416), clock 30, endpoint 20794358 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨4668182290, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668182290 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 31691 (mod 65536): B = 4673048338 (mod 9663676416), clock 30, endpoint 187344299 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨4673048338, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673048338 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 31997 (mod 65536): B = 4718169874 (mod 9663676416), clock 30, endpoint 21017027 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨4718169874, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718169874 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 32005 (mod 65536): B = 4719349522 (mod 9663676416), clock 30, endpoint 189200531 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨4719349522, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4719349522 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 33237 (mod 65536): B = 4901015314 (mod 9663676416), clock 30, endpoint 196483583 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨4901015314, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4901015314 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 33354 (mod 65536): B = 4918267666 (mod 9663676416), clock 30, endpoint 21908360 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨4918267666, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918267666 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 33605 (mod 65536): B = 4955279122 (mod 9663676416), clock 30, endpoint 66219680 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨4955279122, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4955279122 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 33690 (mod 65536): B = 4967812882 (mod 9663676416), clock 30, endpoint 199161524 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨4967812882, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967812882 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 34179 (mod 65536): B = 5039918866 (mod 9663676416), clock 30, endpoint 202052279 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨5039918866, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039918866 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 34202 (mod 65536): B = 5043310354 (mod 9663676416), clock 30, endpoint 22465361 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨5043310354, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5043310354 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 34981 (mod 65536): B = 5158178578 (mod 9663676416), clock 30, endpoint 68931119 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨5158178578, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5158178578 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 35669 (mod 65536): B = 5259628306 (mod 9663676416), clock 30, endpoint 210860516 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨5259628306, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5259628306 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 35678 (mod 65536): B = 5260955410 (mod 9663676416), clock 30, endpoint 23434859 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨5260955410, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5260955410 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 36181 (mod 65536): B = 5335125778 (mod 9663676416), clock 30, endpoint 23765249 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨5335125778, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335125778 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 36743 (mod 65536): B = 5417996050 (mod 9663676416), clock 30, endpoint 217209539 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨5417996050, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5417996050 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 36747 (mod 65536): B = 5418585874 (mod 9663676416), clock 30, endpoint 651699551 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨5418585874, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5418585874 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 36750 (mod 65536): B = 5419028242 (mod 9663676416), clock 30, endpoint 24138992 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨5419028242, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419028242 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 36829 (mod 65536): B = 5430677266 (mod 9663676416), clock 30, endpoint 72572645 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨5430677266, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430677266 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 37182 (mod 65536): B = 5482729234 (mod 9663676416), clock 30, endpoint 8140916 + 14348907 z. -/
def route135 : Chain :=
  ⟨⟨5482729234, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482729234 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 37911 (mod 65536): B = 5590224658 (mod 9663676416), clock 30, endpoint 224114249 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨5590224658, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5590224658 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 38071 (mod 65536): B = 5613817618 (mod 9663676416), clock 30, endpoint 675180299 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨5613817618, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5613817618 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 38213 (mod 65536): B = 5634756370 (mod 9663676416), clock 30, endpoint 225899543 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨5634756370, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634756370 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 38539 (mod 65536): B = 5682827026 (mod 9663676416), clock 30, endpoint 227826713 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨5682827026, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682827026 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 39109 (mod 65536): B = 5766876946 (mod 9663676416), clock 30, endpoint 77065436 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨5766876946, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766876946 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 40253 (mod 65536): B = 5935566610 (mod 9663676416), clock 30, endpoint 26439905 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨5935566610, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935566610 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 41027 (mod 65536): B = 6049697554 (mod 9663676416), clock 30, endpoint 242534693 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨6049697554, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049697554 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 41099 (mod 65536): B = 6060314386 (mod 9663676416), clock 30, endpoint 728880977 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨6060314386, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6060314386 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 41214 (mod 65536): B = 6077271826 (mod 9663676416), clock 30, endpoint 27071129 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨6077271826, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6077271826 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 41351 (mod 65536): B = 6097473298 (mod 9663676416), clock 30, endpoint 733350125 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨6097473298, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097473298 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 41693 (mod 65536): B = 6147903250 (mod 9663676416), clock 30, endpoint 82157267 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨6147903250, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6147903250 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 41842 (mod 65536): B = 6169874194 (mod 9663676416), clock 30, endpoint 82450874 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨6169874194, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6169874194 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 42174 (mod 65536): B = 6218829586 (mod 9663676416), clock 30, endpoint 249315266 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨6218829586, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218829586 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 42341 (mod 65536): B = 6243454738 (mod 9663676416), clock 30, endpoint 250302494 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨6243454738, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6243454738 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 42542 (mod 65536): B = 6273093394 (mod 9663676416), clock 30, endpoint 83830241 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨6273093394, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273093394 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 43162 (mod 65536): B = 6364516114 (mod 9663676416), clock 30, endpoint 85051964 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨6364516114, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364516114 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 43323 (mod 65536): B = 6388256530 (mod 9663676416), clock 30, endpoint 768322955 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨6388256530, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6388256530 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 43835 (mod 65536): B = 6463754002 (mod 9663676416), clock 30, endpoint 2332209368 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨6463754002, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6463754002 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 43869 (mod 65536): B = 6468767506 (mod 9663676416), clock 30, endpoint 259335371 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨6468767506, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468767506 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 44311 (mod 65536): B = 6533943058 (mod 9663676416), clock 30, endpoint 87316094 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨6533943058, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533943058 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 44381 (mod 65536): B = 6544264978 (mod 9663676416), clock 30, endpoint 29151344 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨6544264978, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6544264978 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 44999 (mod 65536): B = 6635392786 (mod 9663676416), clock 30, endpoint 266015441 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨6635392786, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6635392786 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 45141 (mod 65536): B = 6656331538 (mod 9663676416), clock 30, endpoint 88951628 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨6656331538, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656331538 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 45511 (mod 65536): B = 6710890258 (mod 9663676416), clock 30, endpoint 29893574 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨6710890258, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710890258 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 45518 (mod 65536): B = 6711922450 (mod 9663676416), clock 30, endpoint 29898173 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨6711922450, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711922450 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 46135 (mod 65536): B = 6802902802 (mod 9663676416), clock 30, endpoint 272730980 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨6802902802, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802902802 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 46642 (mod 65536): B = 6877662994 (mod 9663676416), clock 30, endpoint 30636461 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨6877662994, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6877662994 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 46949 (mod 65536): B = 6922931986 (mod 9663676416), clock 30, endpoint 832628990 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨6922931986, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6922931986 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 47178 (mod 65536): B = 6956699410 (mod 9663676416), clock 30, endpoint 92965583 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨6956699410, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6956699410 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 47245 (mod 65536): B = 6966578962 (mod 9663676416), clock 30, endpoint 10344179 + 14348907 z. -/
def route165 : Chain :=
  ⟨⟨6966578962, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6966578962 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 47259 (mod 65536): B = 6968643346 (mod 9663676416), clock 30, endpoint 203664798731 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨6968643346, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968643346 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 47882 (mod 65536): B = 7060508434 (mod 9663676416), clock 30, endpoint 2547526403 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨7060508434, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060508434 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 48133 (mod 65536): B = 7097519890 (mod 9663676416), clock 30, endpoint 284542292 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨7097519890, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7097519890 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 48645 (mod 65536): B = 7173017362 (mod 9663676416), clock 30, endpoint 862707044 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨7173017362, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7173017362 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 48818 (mod 65536): B = 7198527250 (mod 9663676416), clock 30, endpoint 96197240 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨7198527250, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198527250 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 49130 (mod 65536): B = 7244533522 (mod 9663676416), clock 30, endpoint 32270681 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨7244533522, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7244533522 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 49778 (mod 65536): B = 7340085010 (mod 9663676416), clock 30, endpoint 98088941 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨7340085010, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7340085010 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 49867 (mod 65536): B = 7353208594 (mod 9663676416), clock 30, endpoint 294792950 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨7353208594, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353208594 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 50011 (mod 65536): B = 7374442258 (mod 9663676416), clock 30, endpoint 2660797937 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨7374442258, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374442258 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 50117 (mod 65536): B = 7390072594 (mod 9663676416), clock 30, endpoint 98756948 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨7390072594, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390072594 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 50531 (mod 65536): B = 7451119378 (mod 9663676416), clock 30, endpoint 99572744 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨7451119378, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451119378 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 50597 (mod 65536): B = 7460851474 (mod 9663676416), clock 30, endpoint 299108396 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨7460851474, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460851474 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 50942 (mod 65536): B = 7511723794 (mod 9663676416), clock 30, endpoint 33460877 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨7511723794, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511723794 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 51090 (mod 65536): B = 7533547282 (mod 9663676416), clock 30, endpoint 11186030 + 14348907 z. -/
def route179 : Chain :=
  ⟨⟨7533547282, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533547282 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 51109 (mod 65536): B = 7536348946 (mod 9663676416), clock 30, endpoint 33570569 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨7536348946, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7536348946 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 51387 (mod 65536): B = 7577341714 (mod 9663676416), clock 30, endpoint 2734006790 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨7577341714, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7577341714 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 51418 (mod 65536): B = 7581912850 (mod 9663676416), clock 30, endpoint 101320598 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨7581912850, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7581912850 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 52355 (mod 65536): B = 7720079122 (mod 9663676416), clock 30, endpoint 309500930 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨7720079122, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7720079122 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 52466 (mod 65536): B = 7736446738 (mod 9663676416), clock 30, endpoint 34461902 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨7736446738, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7736446738 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 52750 (mod 65536): B = 7778324242 (mod 9663676416), clock 30, endpoint 34648445 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨7778324242, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778324242 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 53019 (mod 65536): B = 7817989906 (mod 9663676416), clock 30, endpoint 2820835892 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨7817989906, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7817989906 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 53034 (mod 65536): B = 7820201746 (mod 9663676416), clock 30, endpoint 34834988 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨7820201746, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7820201746 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 53754 (mod 65536): B = 7926370066 (mod 9663676416), clock 30, endpoint 105923738 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨7926370066, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926370066 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 53767 (mod 65536): B = 7928286994 (mod 9663676416), clock 30, endpoint 35316452 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨7928286994, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928286994 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 54075 (mod 65536): B = 7973703442 (mod 9663676416), clock 30, endpoint 959006477 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨7973703442, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7973703442 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 54106 (mod 65536): B = 7978274578 (mod 9663676416), clock 30, endpoint 35539121 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨7978274578, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978274578 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 54243 (mod 65536): B = 7998476050 (mod 9663676416), clock 30, endpoint 961985909 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨7998476050, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7998476050 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 54263 (mod 65536): B = 8001425170 (mod 9663676416), clock 30, endpoint 106926734 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨8001425170, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8001425170 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 54471 (mod 65536): B = 8032096018 (mod 9663676416), clock 30, endpoint 107336603 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨8032096018, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032096018 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 54711 (mod 65536): B = 8067485458 (mod 9663676416), clock 30, endpoint 323428583 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨8067485458, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8067485458 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 55037 (mod 65536): B = 8115556114 (mod 9663676416), clock 30, endpoint 108451919 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨8115556114, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115556114 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 55110 (mod 65536): B = 8126320402 (mod 9663676416), clock 30, endpoint 4022066 + 4782969 z. -/
def route197 : Chain :=
  ⟨⟨8126320402, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8126320402 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 55602 (mod 65536): B = 8198868754 (mod 9663676416), clock 30, endpoint 109565264 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨8198868754, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8198868754 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 55690 (mod 65536): B = 8211844882 (mod 9663676416), clock 30, endpoint 36579557 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨8211844882, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8211844882 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 56029 (mod 65536): B = 8261832466 (mod 9663676416), clock 30, endpoint 36802226 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨8261832466, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261832466 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 56366 (mod 65536): B = 8311525138 (mod 9663676416), clock 30, endpoint 333212231 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨8311525138, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311525138 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 56878 (mod 65536): B = 8387022610 (mod 9663676416), clock 30, endpoint 37359884 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨8387022610, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8387022610 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 57158 (mod 65536): B = 8428310290 (mod 9663676416), clock 30, endpoint 12514601 + 14348907 z. -/
def route203 : Chain :=
  ⟨⟨8428310290, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428310290 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 57242 (mod 65536): B = 8440696594 (mod 9663676416), clock 30, endpoint 112796921 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨8440696594, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440696594 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 57725 (mod 65536): B = 8511917842 (mod 9663676416), clock 30, endpoint 37916228 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨8511917842, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511917842 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 57882 (mod 65536): B = 8535068434 (mod 9663676416), clock 30, endpoint 114058055 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨8535068434, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535068434 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 57975 (mod 65536): B = 8548781842 (mod 9663676416), clock 30, endpoint 1028171819 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨8548781842, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8548781842 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 58437 (mod 65536): B = 8616906514 (mod 9663676416), clock 30, endpoint 345455084 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨8616906514, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616906514 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 58542 (mod 65536): B = 8632389394 (mod 9663676416), clock 30, endpoint 1038227402 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨8632389394, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8632389394 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 58858 (mod 65536): B = 8678985490 (mod 9663676416), clock 30, endpoint 38660429 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨8678985490, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8678985490 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 59221 (mod 65536): B = 8732512018 (mod 9663676416), clock 30, endpoint 116696585 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨8732512018, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8732512018 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 59365 (mod 65536): B = 8753745682 (mod 9663676416), clock 30, endpoint 38993447 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨8753745682, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753745682 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 59710 (mod 65536): B = 8804618002 (mod 9663676416), clock 30, endpoint 39220058 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨8804618002, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8804618002 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 59742 (mod 65536): B = 8809336594 (mod 9663676416), clock 30, endpoint 13080359 + 14348907 z. -/
def route214 : Chain :=
  ⟨⟨8809336594, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8809336594 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 59861 (mod 65536): B = 8826883858 (mod 9663676416), clock 30, endpoint 117957719 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨8826883858, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826883858 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 60069 (mod 65536): B = 8857554706 (mod 9663676416), clock 30, endpoint 118367588 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨8857554706, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8857554706 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 60087 (mod 65536): B = 8860208914 (mod 9663676416), clock 30, endpoint 118403057 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨8860208914, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8860208914 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 60251 (mod 65536): B = 8884391698 (mod 9663676416), clock 30, endpoint 1068536000 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨8884391698, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884391698 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 60466 (mod 65536): B = 8916094738 (mod 9663676416), clock 30, endpoint 119149886 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨8916094738, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8916094738 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 60931 (mod 65536): B = 8984661778 (mod 9663676416), clock 30, endpoint 360198533 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨8984661778, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8984661778 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 61114 (mod 65536): B = 9011646226 (mod 9663676416), clock 30, endpoint 361280351 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨9011646226, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9011646226 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 61514 (mod 65536): B = 9070628626 (mod 9663676416), clock 30, endpoint 40404998 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨9070628626, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070628626 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 62642 (mod 65536): B = 9236958994 (mod 9663676416), clock 30, endpoint 370313228 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨9236958994, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9236958994 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 63154 (mod 65536): B = 9312456466 (mod 9663676416), clock 30, endpoint 41482217 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨9312456466, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312456466 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 63178 (mod 65536): B = 9315995410 (mod 9663676416), clock 30, endpoint 1120445480 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨9315995410, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315995410 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 63243 (mod 65536): B = 9325580050 (mod 9663676416), clock 30, endpoint 373866077 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨9325580050, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9325580050 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 63367 (mod 65536): B = 9343864594 (mod 9663676416), clock 30, endpoint 124866371 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨9343864594, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343864594 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 63814 (mod 65536): B = 9409777426 (mod 9663676416), clock 30, endpoint 4657304 + 4782969 z. -/
def route228 : Chain :=
  ⟨⟨9409777426, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9409777426 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 64781 (mod 65536): B = 9552367378 (mod 9663676416), clock 30, endpoint 14183633 + 14348907 z. -/
def route229 : Chain :=
  ⟨⟨9552367378, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552367378 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 64837 (mod 65536): B = 9560624914 (mod 9663676416), clock 30, endpoint 127763039 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨9560624914, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9560624914 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 65418 (mod 65536): B = 9646296850 (mod 9663676416), clock 30, endpoint 42969305 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨9646296850, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646296850 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth16
