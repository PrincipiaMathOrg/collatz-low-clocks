import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11) depth 18: 403 merged classes

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(through UnifiedMergedRow11Depth17 n-845007506c); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 67, 219, 262, 531, 761, 1033, 1741, 3351, 3547, 4177, 5507, 6251, 7337, 7347, 7433, 7505, 9529, 9641, 9835, 10645, 10842, 13133, 13183, 14674, 15263, 15673, 15781, 16691, 17650, 19179, 22265, 24141, 24155, 24947, 25323, 25779, 27555, 28221, 28267, 29138, 29363, 29603, 30269, 30805, 30889, 31607, 31794, 33586, 34071, 34345, 35187, 35834, 37387, 37554, 37655, 39090, 41193, 41993, 42505, 42566, 43531, 44204, 45018, 46642, 46659, 46793, 47339, 47603, 50067, 50141, 50169, 50604, 51430, 53443, 54249, 55090, 56121, 56425, 56745, 57579, 58226, 58937, 59558, 60930, 61097, 62045, 63075, 63423, 63442, 63737, 63963, 64514, 65911, 66003, 66697, 66867, 67391, 67921, 68491, 68821, 69036, 69177, 69995, 70107, 70335, 70345, 70666, 71026, 71849, 71974, 72055, 73074, 73395, 73663, 73993, 74065, 74331, 74883, 74971, 78345, 78601, 79859, 80213, 80297, 80349, 80361, 81015, 82515, 83265, 83979, 84307, 84863, 85810, 86505, 88617, 91401, 94749, 94761, 96081, 96266, 96747, 96867, 97746, 98153, 98915, 99697, 102251, 104230, 104989, 105993, 106321, 106675, 107227, 107698, 107861, 108521, 110329, 111305, 111817, 114163, 114610, 114665, 114773, 115366, 115633, 116698, 116799, 117113, 117770, 117938, 118131, 118409, 118778, 119427, 120169, 120202, 120637, 120909, 121137, 121257, 121394, 121769, 122635, 124586, 124697, 126313, 127213, 130537, 130673, 131177, 131671, 132275, 132565, 134079, 134706, 134763, 135066, 135667, 136555, 137554, 137730, 138325, 138534, 138546, 138553, 139571, 140223, 140373, 140523, 141170, 141531, 142059, 142483, 142502, 143131, 144139, 144269, 145165, 145489, 145674, 146187, 147035, 148995, 149611, 149932, 151125, 153731, 154229, 154418, 155571, 155820, 158059, 158909, 159020, 160038, 161869, 161906, 162239, 162381, 162397, 163035, 163093, 163923, 164006, 164181, 165426, 165513, 166387, 166409, 166411, 166531, 167383, 167817, 168169, 168402, 169010, 170345, 170924, 172146, 172459, 172479, 173635, 173851, 173865, 173875, 173949, 174043, 175532, 175829, 177833, 178354, 178773, 179285, 181339, 181791, 182310, 183097, 183746, 184498, 185011, 186101, 186434, 186573, 186610, 186843, 187442, 188073, 188779, 189065, 189265, 189283, 190458, 190758, 190801, 191549, 192742, 193565, 193755, 193769, 195831, 196850, 197737, 198221, 199235, 202242, 203241, 203443, 203477, 204290, 205139, 205834, 206295, 206514, 208003, 208179, 209301, 210667, 210955, 211647, 211789, 212618, 212665, 212850, 213626, 214147, 214283, 214921, 215273, 215643, 216586, 216754, 217051, 217401, 217579, 217594, 217641, 218578, 219123, 219241, 219731, 220739, 220907, 222295, 222377, 222690, 224363, 224577, 225869, 226679, 227555, 229170, 230025, 230201, 230249, 230821, 233737, 234995, 235093, 235349, 235514, 236351, 237305, 237545, 237675, 238163, 238507, 240951, 241151, 241515, 243049, 243491, 243494, 245259, 246491, 246591, 247571, 248643, 249882, 249961, 252435, 253545, 253990, 254595, 255423, 255451, 255922, 255923, 256573, 256745, 256959, 257387, 257411, 257906, 258059, 259366, 259409, 259797, 260195, 260401, 260722, 260777, 261426, 261833 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 403/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-11 class `n = 59 (mod 64)`; the
32 further depth-18 minimal classes n = 13563, 38267, 43195, 44667, 50171, 52923, 54971, 63099, 66683, 79611, 90811, 98043, 102779, 104827, 110715, 112635, 114683, 143995, 147131, 147707, 149691, 150523, 169595, 186107, 206843, 217595, 222331, 223611, 227195, 230139, 240763, 252603 (mod 262144)
are largest subclasses and were excluded. Ternary overlap not
computed, no net coverage claimed. Rest of row, both callbacks,
Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 67 (mod 262144): B = 79130386 (mod 309237645312), clock 35, endpoint 99137 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨79130386, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79130386 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 219 (mod 262144): B = 258436882 (mod 309237645312), clock 35, endpoint 323777 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨258436882, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258436882 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 262 (mod 262144): B = 309161746 (mod 309237645312), clock 35, endpoint 387326 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨309161746, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309161746 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 531 (mod 262144): B = 626487058 (mod 309237645312), clock 35, endpoint 2354636 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨626487058, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626487058 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 761 (mod 262144): B = 897806098 (mod 309237645312), clock 35, endpoint 3374381 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨897806098, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897806098 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1033 (mod 262144): B = 1218670354 (mod 309237645312), clock 35, endpoint 13741022 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨1218670354, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218670354 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1741 (mod 262144): B = 2053861138 (mod 309237645312), clock 35, endpoint 7719383 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨2053861138, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053861138 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3351 (mod 262144): B = 3953094418 (mod 309237645312), clock 35, endpoint 1650845 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨3953094418, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953094418 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3547 (mod 262144): B = 4184305426 (mod 309237645312), clock 35, endpoint 15726602 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨4184305426, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184305426 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4177 (mod 262144): B = 4927483666 (mod 309237645312), clock 35, endpoint 6173273 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨4927483666, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4927483666 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5507 (mod 262144): B = 6496415506 (mod 309237645312), clock 35, endpoint 24416606 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨6496415506, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6496415506 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6251 (mod 262144): B = 7374073618 (mod 309237645312), clock 35, endpoint 9238421 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨7374073618, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374073618 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7337 (mod 262144): B = 8655171346 (mod 309237645312), clock 35, endpoint 32530232 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨8655171346, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8655171346 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7347 (mod 262144): B = 8666967826 (mod 309237645312), clock 35, endpoint 3619397 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨8666967826, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8666967826 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7433 (mod 262144): B = 8768417554 (mod 309237645312), clock 35, endpoint 98867594 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨8768417554, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8768417554 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7505 (mod 262144): B = 8853352210 (mod 309237645312), clock 35, endpoint 33275090 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨8853352210, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853352210 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 9529 (mod 262144): B = 11240959762 (mod 309237645312), clock 35, endpoint 14082950 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨11240959762, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11240959762 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 9641 (mod 262144): B = 11373080338 (mod 309237645312), clock 35, endpoint 42745421 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨11373080338, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11373080338 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 9835 (mod 262144): B = 11601932050 (mod 309237645312), clock 35, endpoint 4845062 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨11601932050, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11601932050 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 10645 (mod 262144): B = 12557446930 (mod 309237645312), clock 35, endpoint 141590492 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨12557446930, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12557446930 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 10842 (mod 262144): B = 12789837586 (mod 309237645312), clock 35, endpoint 16023422 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨12789837586, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12789837586 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 13133 (mod 262144): B = 15492411154 (mod 309237645312), clock 35, endpoint 174683447 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨15492411154, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15492411154 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 13183 (mod 262144): B = 15551393554 (mod 309237645312), clock 35, endpoint 58449500 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨15551393554, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15551393554 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 14674 (mod 262144): B = 17310248722 (mod 309237645312), clock 35, endpoint 65060111 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨17310248722, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17310248722 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 15263 (mod 262144): B = 18005061394 (mod 309237645312), clock 35, endpoint 7519061 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨18005061394, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18005061394 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 15673 (mod 262144): B = 18488717074 (mod 309237645312), clock 35, endpoint 69489353 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨18488717074, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18488717074 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 15781 (mod 262144): B = 18616119058 (mod 309237645312), clock 35, endpoint 69968189 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨18616119058, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18616119058 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 16691 (mod 262144): B = 19689598738 (mod 309237645312), clock 35, endpoint 74002835 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨19689598738, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19689598738 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 17650 (mod 262144): B = 20820881170 (mod 309237645312), clock 35, endpoint 78254729 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨20820881170, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20820881170 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 19179 (mod 262144): B = 22624562962 (mod 309237645312), clock 35, endpoint 85033820 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨22624562962, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22624562962 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 22265 (mod 262144): B = 26264956690 (mod 309237645312), clock 35, endpoint 98716142 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨26264956690, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26264956690 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 24141 (mod 262144): B = 28477976338 (mod 309237645312), clock 35, endpoint 963303455 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨28477976338, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28477976338 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 24155 (mod 262144): B = 28494491410 (mod 309237645312), clock 35, endpoint 107095790 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨28494491410, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28494491410 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 24947 (mod 262144): B = 29428772626 (mod 309237645312), clock 35, endpoint 36869087 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨29428772626, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29428772626 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 25323 (mod 262144): B = 29872320274 (mod 309237645312), clock 35, endpoint 336822968 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨29872320274, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29872320274 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 25779 (mod 262144): B = 30410239762 (mod 309237645312), clock 35, endpoint 38098694 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨30410239762, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30410239762 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 27555 (mod 262144): B = 32505294610 (mod 309237645312), clock 35, endpoint 122170286 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨32505294610, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32505294610 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 28221 (mod 262144): B = 33290940178 (mod 309237645312), clock 35, endpoint 125123114 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨33290940178, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33290940178 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 28267 (mod 262144): B = 33345203986 (mod 309237645312), clock 35, endpoint 41775689 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨33345203986, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33345203986 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 29138 (mod 262144): B = 34372677394 (mod 309237645312), clock 35, endpoint 43062932 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨34372677394, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34372677394 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 29363 (mod 262144): B = 34638098194 (mod 309237645312), clock 35, endpoint 14465153 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨34638098194, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34638098194 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 29603 (mod 262144): B = 34921213714 (mod 309237645312), clock 35, endpoint 393751361 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨34921213714, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34921213714 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 30269 (mod 262144): B = 35706859282 (mod 309237645312), clock 35, endpoint 402609845 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨35706859282, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35706859282 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 30805 (mod 262144): B = 36339150610 (mod 309237645312), clock 35, endpoint 409739195 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨36339150610, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36339150610 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 30889 (mod 262144): B = 36438241042 (mod 309237645312), clock 35, endpoint 410856482 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨36438241042, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36438241042 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 31607 (mod 262144): B = 37285228306 (mod 309237645312), clock 35, endpoint 46711847 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨37285228306, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37285228306 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 31794 (mod 262144): B = 37505822482 (mod 309237645312), clock 35, endpoint 15662738 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨37505822482, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37505822482 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 33586 (mod 262144): B = 39619751698 (mod 309237645312), clock 35, endpoint 49636595 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨39619751698, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39619751698 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 34071 (mod 262144): B = 40191880978 (mod 309237645312), clock 35, endpoint 50353373 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨40191880978, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40191880978 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 34345 (mod 262144): B = 40515104530 (mod 309237645312), clock 35, endpoint 152274944 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨40515104530, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40515104530 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 35187 (mod 262144): B = 41508368146 (mod 309237645312), clock 35, endpoint 156008099 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨41508368146, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41508368146 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 35834 (mod 262144): B = 42271600402 (mod 309237645312), clock 35, endpoint 158876687 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨42271600402, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42271600402 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 37387 (mod 262144): B = 44103593746 (mod 309237645312), clock 35, endpoint 55254062 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨44103593746, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44103593746 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 37554 (mod 262144): B = 44300594962 (mod 309237645312), clock 35, endpoint 166502609 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨44300594962, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44300594962 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 37655 (mod 262144): B = 44419739410 (mod 309237645312), clock 35, endpoint 18550046 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨44419739410, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44419739410 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 39090 (mod 262144): B = 46112534290 (mod 309237645312), clock 35, endpoint 57770912 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨46112534290, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46112534290 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 41193 (mod 262144): B = 48593334034 (mod 309237645312), clock 35, endpoint 547910264 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨48593334034, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48593334034 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 41993 (mod 262144): B = 49537052434 (mod 309237645312), clock 35, endpoint 186183695 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨49537052434, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49537052434 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 42505 (mod 262144): B = 50141032210 (mod 309237645312), clock 35, endpoint 565361210 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨50141032210, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50141032210 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 42566 (mod 262144): B = 50212990738 (mod 309237645312), clock 35, endpoint 62908064 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨50212990738, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50212990738 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 43531 (mod 262144): B = 51351351058 (mod 309237645312), clock 35, endpoint 193002689 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨51351351058, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51351351058 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 44204 (mod 262144): B = 52145254162 (mod 309237645312), clock 35, endpoint 65328851 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨52145254162, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52145254162 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 45018 (mod 262144): B = 53105487634 (mod 309237645312), clock 35, endpoint 199595564 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨53105487634, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53105487634 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 46642 (mod 262144): B = 55021235986 (mod 309237645312), clock 35, endpoint 206795855 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨55021235986, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55021235986 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 46659 (mod 262144): B = 55041290002 (mod 309237645312), clock 35, endpoint 620613677 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨55041290002, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55041290002 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 46793 (mod 262144): B = 55199362834 (mod 309237645312), clock 35, endpoint 207465338 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨55199362834, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55199362834 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 47339 (mod 262144): B = 55843450642 (mod 309237645312), clock 35, endpoint 69962042 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨55843450642, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55843450642 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 47603 (mod 262144): B = 56154877714 (mod 309237645312), clock 35, endpoint 211056617 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨56154877714, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56154877714 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 50067 (mod 262144): B = 59061530386 (mod 309237645312), clock 35, endpoint 221981192 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨59061530386, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59061530386 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 50141 (mod 262144): B = 59148824338 (mod 309237645312), clock 35, endpoint 74103095 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨59148824338, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59148824338 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 50169 (mod 262144): B = 59181854482 (mod 309237645312), clock 35, endpoint 222433427 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨59181854482, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59181854482 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 50604 (mod 262144): B = 59695001362 (mod 309237645312), clock 35, endpoint 24929120 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨59695001362, 309237645312⟩, 35, [], 35⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59695001362 309237645312 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 51430 (mod 262144): B = 60669390610 (mod 309237645312), clock 35, endpoint 76008098 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨60669390610, 309237645312⟩, 35, [], 35⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60669390610 309237645312 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 53443 (mod 262144): B = 63044022034 (mod 309237645312), clock 35, endpoint 236949281 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨63044022034, 309237645312⟩, 35, [], 35⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63044022034 309237645312 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 54249 (mod 262144): B = 63994818322 (mod 309237645312), clock 35, endpoint 240522824 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨63994818322, 309237645312⟩, 35, [], 35⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63994818322 309237645312 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 55090 (mod 262144): B = 64986902290 (mod 309237645312), clock 35, endpoint 27139061 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨64986902290, 309237645312⟩, 35, [], 35⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64986902290 309237645312 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 56121 (mod 262144): B = 66203119378 (mod 309237645312), clock 35, endpoint 746467994 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨66203119378, 309237645312⟩, 35, [], 35⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66203119378 309237645312 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 56425 (mod 262144): B = 66561732370 (mod 309237645312), clock 35, endpoint 83390168 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨66561732370, 309237645312⟩, 35, [], 35⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66561732370 309237645312 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 56745 (mod 262144): B = 66939219730 (mod 309237645312), clock 35, endpoint 251589278 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨66939219730, 309237645312⟩, 35, [], 35⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66939219730 309237645312 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 57579 (mod 262144): B = 67923046162 (mod 309237645312), clock 35, endpoint 255286964 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨67923046162, 309237645312⟩, 35, [], 35⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67923046162 309237645312 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 58226 (mod 262144): B = 68686278418 (mod 309237645312), clock 35, endpoint 258155552 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨68686278418, 309237645312⟩, 35, [], 35⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68686278418 309237645312 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 58937 (mod 262144): B = 69525008146 (mod 309237645312), clock 35, endpoint 87102632 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨69525008146, 309237645312⟩, 35, [], 35⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69525008146 309237645312 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 59558 (mod 262144): B = 70257569554 (mod 309237645312), clock 35, endpoint 264061208 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨70257569554, 309237645312⟩, 35, [], 35⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70257569554 309237645312 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 60930 (mod 262144): B = 71876046610 (mod 309237645312), clock 35, endpoint 90048071 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨71876046610, 309237645312⟩, 35, [], 35⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71876046610 309237645312 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 61097 (mod 262144): B = 72073047826 (mod 309237645312), clock 35, endpoint 812653904 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨72073047826, 309237645312⟩, 35, [], 35⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72073047826 309237645312 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 62045 (mod 262144): B = 73191354130 (mod 309237645312), clock 35, endpoint 30565307 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨73191354130, 309237645312⟩, 35, [], 35⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73191354130 309237645312 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 63075 (mod 262144): B = 74406391570 (mod 309237645312), clock 35, endpoint 838963334 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨74406391570, 309237645312⟩, 35, [], 35⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74406391570 309237645312 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 63423 (mod 262144): B = 74816909074 (mod 309237645312), clock 35, endpoint 93732455 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨74816909074, 309237645312⟩, 35, [], 35⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74816909074 309237645312 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 63442 (mod 262144): B = 74839322386 (mod 309237645312), clock 35, endpoint 93760535 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨74839322386, 309237645312⟩, 35, [], 35⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74839322386 309237645312 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 63737 (mod 262144): B = 75187318546 (mod 309237645312), clock 35, endpoint 94196513 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨75187318546, 309237645312⟩, 35, [], 35⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75187318546 309237645312 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 63963 (mod 262144): B = 75453918994 (mod 309237645312), clock 35, endpoint 283591550 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨75453918994, 309237645312⟩, 35, [], 35⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75453918994 309237645312 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 64514 (mod 262144): B = 76103905042 (mod 309237645312), clock 35, endpoint 31781612 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨76103905042, 309237645312⟩, 35, [], 35⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76103905042 309237645312 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 65911 (mod 262144): B = 77751873298 (mod 309237645312), clock 35, endpoint 97409450 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨77751873298, 309237645312⟩, 35, [], 35⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77751873298 309237645312 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 66003 (mod 262144): B = 77860400914 (mod 309237645312), clock 35, endpoint 32515139 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨77860400914, 309237645312⟩, 35, [], 35⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77860400914 309237645312 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 66697 (mod 262144): B = 78679076626 (mod 309237645312), clock 35, endpoint 295713218 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨78679076626, 309237645312⟩, 35, [], 35⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78679076626 309237645312 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 66867 (mod 262144): B = 78879616786 (mod 309237645312), clock 35, endpoint 98822315 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨78879616786, 309237645312⟩, 35, [], 35⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78879616786 309237645312 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 67391 (mod 262144): B = 79497752338 (mod 309237645312), clock 35, endpoint 298790189 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨79497752338, 309237645312⟩, 35, [], 35⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79497752338 309237645312 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 67921 (mod 262144): B = 80122965778 (mod 309237645312), clock 35, endpoint 301140038 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨80122965778, 309237645312⟩, 35, [], 35⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80122965778 309237645312 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 68491 (mod 262144): B = 80795365138 (mod 309237645312), clock 35, endpoint 33740804 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨80795365138, 309237645312⟩, 35, [], 35⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80795365138 309237645312 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 68821 (mod 262144): B = 81184648978 (mod 309237645312), clock 35, endpoint 915391034 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨81184648978, 309237645312⟩, 35, [], 35⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81184648978 309237645312 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 69036 (mod 262144): B = 81438273298 (mod 309237645312), clock 35, endpoint 102027863 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨81438273298, 309237645312⟩, 35, [], 35⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81438273298 309237645312 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 69177 (mod 262144): B = 81604603666 (mod 309237645312), clock 35, endpoint 306708734 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨81604603666, 309237645312⟩, 35, [], 35⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81604603666 309237645312 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 69995 (mod 262144): B = 82569555730 (mod 309237645312), clock 35, endpoint 310335482 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨82569555730, 309237645312⟩, 35, [], 35⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82569555730 309237645312 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 70107 (mod 262144): B = 82701676306 (mod 309237645312), clock 35, endpoint 932496158 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨82701676306, 309237645312⟩, 35, [], 35⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82701676306 309237645312 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 70335 (mod 262144): B = 82970636050 (mod 309237645312), clock 35, endpoint 103947644 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨82970636050, 309237645312⟩, 35, [], 35⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82970636050 309237645312 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 70345 (mod 262144): B = 82982432530 (mod 309237645312), clock 35, endpoint 935661800 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨82982432530, 309237645312⟩, 35, [], 35⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82982432530 309237645312 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 70666 (mod 262144): B = 83361099538 (mod 309237645312), clock 35, endpoint 313310477 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨83361099538, 309237645312⟩, 35, [], 35⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83361099538 309237645312 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 71026 (mod 262144): B = 83785772818 (mod 309237645312), clock 35, endpoint 314906600 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨83785772818, 309237645312⟩, 35, [], 35⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83785772818 309237645312 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 71849 (mod 262144): B = 84756623122 (mod 309237645312), clock 35, endpoint 318555515 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨84756623122, 309237645312⟩, 35, [], 35⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84756623122 309237645312 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 71974 (mod 262144): B = 84904079122 (mod 309237645312), clock 35, endpoint 319109726 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨84904079122, 309237645312⟩, 35, [], 35⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84904079122 309237645312 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 72055 (mod 262144): B = 84999630610 (mod 309237645312), clock 35, endpoint 319468853 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨84999630610, 309237645312⟩, 35, [], 35⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84999630610 309237645312 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 73074 (mod 262144): B = 86201691922 (mod 309237645312), clock 35, endpoint 971960303 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨86201691922, 309237645312⟩, 35, [], 35⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86201691922 309237645312 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 73395 (mod 262144): B = 86580358930 (mod 309237645312), clock 35, endpoint 36156665 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨86580358930, 309237645312⟩, 35, [], 35⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86580358930 309237645312 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 73663 (mod 262144): B = 86896504594 (mod 309237645312), clock 35, endpoint 326598203 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨86896504594, 309237645312⟩, 35, [], 35⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86896504594 309237645312 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 73993 (mod 262144): B = 87285788434 (mod 309237645312), clock 35, endpoint 2952551837 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨87285788434, 309237645312⟩, 35, [], 35⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87285788434 309237645312 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 74065 (mod 262144): B = 87370723090 (mod 309237645312), clock 35, endpoint 985141622 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨87370723090, 309237645312⟩, 35, [], 35⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87370723090 309237645312 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 74331 (mod 262144): B = 87684509458 (mod 309237645312), clock 35, endpoint 109853300 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨87684509458, 309237645312⟩, 35, [], 35⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87684509458 309237645312 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 74883 (mod 262144): B = 88335675154 (mod 309237645312), clock 35, endpoint 110669096 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨88335675154, 309237645312⟩, 35, [], 35⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88335675154 309237645312 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 74971 (mod 262144): B = 88439484178 (mod 309237645312), clock 35, endpoint 332397452 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨88439484178, 309237645312⟩, 35, [], 35⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88439484178 309237645312 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 78345 (mod 262144): B = 92419616530 (mod 309237645312), clock 35, endpoint 1042070015 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨92419616530, 309237645312⟩, 35, [], 35⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92419616530 309237645312 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 78601 (mod 262144): B = 92721606418 (mod 309237645312), clock 35, endpoint 348491693 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨92721606418, 309237645312⟩, 35, [], 35⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92721606418 309237645312 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 79859 (mod 262144): B = 94205603602 (mod 309237645312), clock 35, endpoint 118023086 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨94205603602, 309237645312⟩, 35, [], 35⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94205603602 309237645312 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 80213 (mod 262144): B = 94623198994 (mod 309237645312), clock 35, endpoint 1066916333 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨94623198994, 309237645312⟩, 35, [], 35⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94623198994 309237645312 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 80297 (mod 262144): B = 94722289426 (mod 309237645312), clock 35, endpoint 1068033620 + 3486784401 z. -/
def route123 : Chain :=
  ⟨⟨94722289426, 309237645312⟩, 35, [], 35⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94722289426 309237645312 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 80349 (mod 262144): B = 94783631122 (mod 309237645312), clock 35, endpoint 118747253 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨94783631122, 309237645312⟩, 35, [], 35⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94783631122 309237645312 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 80361 (mod 262144): B = 94797786898 (mod 309237645312), clock 35, endpoint 356294963 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨94797786898, 309237645312⟩, 35, [], 35⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94797786898 309237645312 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 81015 (mod 262144): B = 95569276690 (mod 309237645312), clock 35, endpoint 119731529 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨95569276690, 309237645312⟩, 35, [], 35⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95569276690 309237645312 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 82515 (mod 262144): B = 97338748690 (mod 309237645312), clock 35, endpoint 40649456 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨97338748690, 309237645312⟩, 35, [], 35⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97338748690 309237645312 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 83265 (mod 262144): B = 98223484690 (mod 309237645312), clock 35, endpoint 123056786 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨98223484690, 309237645312⟩, 35, [], 35⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98223484690 309237645312 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 83979 (mod 262144): B = 99065753362 (mod 309237645312), clock 35, endpoint 1117008002 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨99065753362, 309237645312⟩, 35, [], 35⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99065753362 309237645312 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 84307 (mod 262144): B = 99452677906 (mod 309237645312), clock 35, endpoint 124596749 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨99452677906, 309237645312⟩, 35, [], 35⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99452677906 309237645312 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 84863 (mod 262144): B = 100108562194 (mod 309237645312), clock 35, endpoint 376255370 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨100108562194, 309237645312⟩, 35, [], 35⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100108562194 309237645312 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 85810 (mod 262144): B = 101225688850 (mod 309237645312), clock 35, endpoint 126818021 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨101225688850, 309237645312⟩, 35, [], 35⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101225688850 309237645312 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 86505 (mod 262144): B = 102045544210 (mod 309237645312), clock 35, endpoint 1150606397 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨102045544210, 309237645312⟩, 35, [], 35⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102045544210 309237645312 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 88617 (mod 262144): B = 104536960786 (mod 309237645312), clock 35, endpoint 130966463 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨104536960786, 309237645312⟩, 35, [], 35⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104536960786 309237645312 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 91401 (mod 262144): B = 107821100818 (mod 309237645312), clock 35, endpoint 405242741 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨107821100818, 309237645312⟩, 35, [], 35⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107821100818 309237645312 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 94749 (mod 262144): B = 111770562322 (mod 309237645312), clock 35, endpoint 140028896 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨111770562322, 309237645312⟩, 35, [], 35⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111770562322 309237645312 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 94761 (mod 262144): B = 111784718098 (mod 309237645312), clock 35, endpoint 420139892 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨111784718098, 309237645312⟩, 35, [], 35⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111784718098 309237645312 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 96081 (mod 262144): B = 113341853458 (mod 309237645312), clock 35, endpoint 141997448 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨113341853458, 309237645312⟩, 35, [], 35⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113341853458 309237645312 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 96266 (mod 262144): B = 113560088338 (mod 309237645312), clock 35, endpoint 426812573 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨113560088338, 309237645312⟩, 35, [], 35⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113560088338 309237645312 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 96747 (mod 262144): B = 114127499026 (mod 309237645312), clock 35, endpoint 142981724 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨114127499026, 309237645312⟩, 35, [], 35⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114127499026 309237645312 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 96867 (mod 262144): B = 114269056786 (mod 309237645312), clock 35, endpoint 429477212 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨114269056786, 309237645312⟩, 35, [], 35⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114269056786 309237645312 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 97746 (mod 262144): B = 115305967378 (mod 309237645312), clock 35, endpoint 144458138 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨115305967378, 309237645312⟩, 35, [], 35⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115305967378 309237645312 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 98153 (mod 262144): B = 115786084114 (mod 309237645312), clock 35, endpoint 3916610273 + 10460353203 z. -/
def route143 : Chain :=
  ⟨⟨115786084114, 309237645312⟩, 35, [], 35⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115786084114 309237645312 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 98915 (mod 262144): B = 116684975890 (mod 309237645312), clock 35, endpoint 1315672139 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨116684975890, 309237645312⟩, 35, [], 35⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116684975890 309237645312 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 99697 (mod 262144): B = 117607460626 (mod 309237645312), clock 35, endpoint 442024514 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨117607460626, 309237645312⟩, 35, [], 35⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117607460626 309237645312 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 102251 (mod 262144): B = 120620281618 (mod 309237645312), clock 35, endpoint 151116041 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨120620281618, 309237645312⟩, 35, [], 35⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120620281618 309237645312 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 104230 (mod 262144): B = 122954805010 (mod 309237645312), clock 35, endpoint 154040789 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨122954805010, 309237645312⟩, 35, [], 35⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122954805010 309237645312 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 104989 (mod 262144): B = 123850157842 (mod 309237645312), clock 35, endpoint 465487526 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨123850157842, 309237645312⟩, 35, [], 35⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123850157842 309237645312 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 105993 (mod 262144): B = 125034524434 (mod 309237645312), clock 35, endpoint 1409816807 + 3486784401 z. -/
def route149 : Chain :=
  ⟨⟨125034524434, 309237645312⟩, 35, [], 35⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125034524434 309237645312 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 106321 (mod 262144): B = 125421448978 (mod 309237645312), clock 35, endpoint 471393182 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨125421448978, 309237645312⟩, 35, [], 35⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125421448978 309237645312 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 106675 (mod 262144): B = 125839044370 (mod 309237645312), clock 35, endpoint 157654235 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨125839044370, 309237645312⟩, 35, [], 35⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125839044370 309237645312 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 107227 (mod 262144): B = 126490210066 (mod 309237645312), clock 35, endpoint 158470031 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨126490210066, 309237645312⟩, 35, [], 35⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126490210066 309237645312 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 107698 (mod 262144): B = 127045824274 (mod 309237645312), clock 35, endpoint 159166118 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨127045824274, 309237645312⟩, 35, [], 35⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127045824274 309237645312 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 107861 (mod 262144): B = 127238106898 (mod 309237645312), clock 35, endpoint 1434663125 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨127238106898, 309237645312⟩, 35, [], 35⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127238106898 309237645312 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 108521 (mod 262144): B = 128016674578 (mod 309237645312), clock 35, endpoint 160382423 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨128016674578, 309237645312⟩, 35, [], 35⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128016674578 309237645312 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 110329 (mod 262144): B = 130149478162 (mod 309237645312), clock 35, endpoint 1467490061 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨130149478162, 309237645312⟩, 35, [], 35⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130149478162 309237645312 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 111305 (mod 262144): B = 131300814610 (mod 309237645312), clock 35, endpoint 493490621 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨131300814610, 309237645312⟩, 35, [], 35⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131300814610 309237645312 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 111817 (mod 262144): B = 131904794386 (mod 309237645312), clock 35, endpoint 1487281988 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨131904794386, 309237645312⟩, 35, [], 35⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131904794386 309237645312 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 114163 (mod 262144): B = 134672248594 (mod 309237645312), clock 35, endpoint 168720689 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨134672248594, 309237645312⟩, 35, [], 35⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134672248594 309237645312 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 114610 (mod 262144): B = 135199551250 (mod 309237645312), clock 35, endpoint 169381307 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨135199551250, 309237645312⟩, 35, [], 35⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135199551250 309237645312 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 114665 (mod 262144): B = 135264431890 (mod 309237645312), clock 35, endpoint 508387772 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨135264431890, 309237645312⟩, 35, [], 35⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135264431890 309237645312 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 114773 (mod 262144): B = 135391833874 (mod 309237645312), clock 35, endpoint 508866608 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨135391833874, 309237645312⟩, 35, [], 35⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135391833874 309237645312 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 115366 (mod 262144): B = 136091365138 (mod 309237645312), clock 35, endpoint 511495778 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨136091365138, 309237645312⟩, 35, [], 35⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136091365138 309237645312 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 115633 (mod 262144): B = 136406331154 (mod 309237645312), clock 35, endpoint 170893190 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨136406331154, 309237645312⟩, 35, [], 35⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136406331154 309237645312 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 116698 (mod 262144): B = 137662656274 (mod 309237645312), clock 35, endpoint 517401434 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨137662656274, 309237645312⟩, 35, [], 35⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137662656274 309237645312 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 116799 (mod 262144): B = 137781800722 (mod 309237645312), clock 35, endpoint 517849235 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨137781800722, 309237645312⟩, 35, [], 35⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137781800722 309237645312 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 117113 (mod 262144): B = 138152210194 (mod 309237645312), clock 35, endpoint 519241409 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨138152210194, 309237645312⟩, 35, [], 35⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138152210194 309237645312 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 117770 (mod 262144): B = 138927238930 (mod 309237645312), clock 35, endpoint 522154334 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨138927238930, 309237645312⟩, 35, [], 35⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138927238930 309237645312 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 117938 (mod 262144): B = 139125419794 (mod 309237645312), clock 35, endpoint 522899192 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨139125419794, 309237645312⟩, 35, [], 35⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139125419794 309237645312 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 118131 (mod 262144): B = 139353091858 (mod 309237645312), clock 35, endpoint 523754891 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨139353091858, 309237645312⟩, 35, [], 35⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139353091858 309237645312 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 118409 (mod 262144): B = 139681034002 (mod 309237645312), clock 35, endpoint 524987453 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨139681034002, 309237645312⟩, 35, [], 35⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139681034002 309237645312 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 118778 (mod 262144): B = 140116324114 (mod 309237645312), clock 35, endpoint 526623479 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨140116324114, 309237645312⟩, 35, [], 35⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140116324114 309237645312 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 119427 (mod 262144): B = 140881915666 (mod 309237645312), clock 35, endpoint 529500935 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨140881915666, 309237645312⟩, 35, [], 35⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140881915666 309237645312 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 120169 (mod 262144): B = 141757214482 (mod 309237645312), clock 35, endpoint 532790723 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨141757214482, 309237645312⟩, 35, [], 35⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141757214482 309237645312 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 120202 (mod 262144): B = 141796142866 (mod 309237645312), clock 35, endpoint 532937033 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨141796142866, 309237645312⟩, 35, [], 35⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141796142866 309237645312 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 120637 (mod 262144): B = 142309289746 (mod 309237645312), clock 35, endpoint 534865682 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨142309289746, 309237645312⟩, 35, [], 35⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142309289746 309237645312 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 120909 (mod 262144): B = 142630154002 (mod 309237645312), clock 35, endpoint 1608214925 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨142630154002, 309237645312⟩, 35, [], 35⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142630154002 309237645312 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 121137 (mod 262144): B = 142899113746 (mod 309237645312), clock 35, endpoint 179027507 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨142899113746, 309237645312⟩, 35, [], 35⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142899113746 309237645312 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 121257 (mod 262144): B = 143040671506 (mod 309237645312), clock 35, endpoint 537614561 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨143040671506, 309237645312⟩, 35, [], 35⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143040671506 309237645312 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 121394 (mod 262144): B = 143202283282 (mod 309237645312), clock 35, endpoint 1614665927 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨143202283282, 309237645312⟩, 35, [], 35⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143202283282 309237645312 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 121769 (mod 262144): B = 143644651282 (mod 309237645312), clock 35, endpoint 1619653808 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨143644651282, 309237645312⟩, 35, [], 35⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143644651282 309237645312 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 122635 (mod 262144): B = 144666226450 (mod 309237645312), clock 35, endpoint 543724166 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨144666226450, 309237645312⟩, 35, [], 35⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144666226450 309237645312 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 124586 (mod 262144): B = 146967719698 (mod 309237645312), clock 35, endpoint 184124756 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨146967719698, 309237645312⟩, 35, [], 35⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146967719698 309237645312 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 124697 (mod 262144): B = 147098660626 (mod 309237645312), clock 35, endpoint 61429601 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨147098660626, 309237645312⟩, 35, [], 35⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147098660626 309237645312 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 126313 (mod 262144): B = 149004971794 (mod 309237645312), clock 35, endpoint 1680093677 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨149004971794, 309237645312⟩, 35, [], 35⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149004971794 309237645312 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 127213 (mod 262144): B = 150066654994 (mod 309237645312), clock 35, endpoint 564021533 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨150066654994, 309237645312⟩, 35, [], 35⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150066654994 309237645312 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 130537 (mod 262144): B = 153987804946 (mod 309237645312), clock 35, endpoint 192919691 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨153987804946, 309237645312⟩, 35, [], 35⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153987804946 309237645312 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 130673 (mod 262144): B = 154148237074 (mod 309237645312), clock 35, endpoint 579362051 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨154148237074, 309237645312⟩, 35, [], 35⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154148237074 309237645312 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 131177 (mod 262144): B = 154742779666 (mod 309237645312), clock 35, endpoint 581596625 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨154742779666, 309237645312⟩, 35, [], 35⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154742779666 309237645312 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 131671 (mod 262144): B = 155325525778 (mod 309237645312), clock 35, endpoint 64865207 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨155325525778, 309237645312⟩, 35, [], 35⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155325525778 309237645312 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 132275 (mod 262144): B = 156038033170 (mod 309237645312), clock 35, endpoint 65162756 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨156038033170, 309237645312⟩, 35, [], 35⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156038033170 309237645312 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 132565 (mod 262144): B = 156380131090 (mod 309237645312), clock 35, endpoint 1763251694 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨156380131090, 309237645312⟩, 35, [], 35⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156380131090 309237645312 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 134079 (mod 262144): B = 158166118162 (mod 309237645312), clock 35, endpoint 594463151 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨158166118162, 309237645312⟩, 35, [], 35⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158166118162 309237645312 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 134706 (mod 262144): B = 158905757458 (mod 309237645312), clock 35, endpoint 66360341 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨158905757458, 309237645312⟩, 35, [], 35⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158905757458 309237645312 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 134763 (mod 262144): B = 158972997394 (mod 309237645312), clock 35, endpoint 66388421 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨158972997394, 309237645312⟩, 35, [], 35⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158972997394 309237645312 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 135066 (mod 262144): B = 159330430738 (mod 309237645312), clock 35, endpoint 199613063 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨159330430738, 309237645312⟩, 35, [], 35⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159330430738 309237645312 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 135667 (mod 262144): B = 160039399186 (mod 309237645312), clock 35, endpoint 66833759 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨160039399186, 309237645312⟩, 35, [], 35⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160039399186 309237645312 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 136555 (mod 262144): B = 161086926610 (mod 309237645312), clock 35, endpoint 201813644 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨161086926610, 309237645312⟩, 35, [], 35⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161086926610 309237645312 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 137554 (mod 262144): B = 162265394962 (mod 309237645312), clock 35, endpoint 203290058 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨162265394962, 309237645312⟩, 35, [], 35⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162265394962 309237645312 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 137730 (mod 262144): B = 162473013010 (mod 309237645312), clock 35, endpoint 203550167 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨162473013010, 309237645312⟩, 35, [], 35⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162473013010 309237645312 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 138325 (mod 262144): B = 163174903570 (mod 309237645312), clock 35, endpoint 1839865610 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨163174903570, 309237645312⟩, 35, [], 35⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163174903570 309237645312 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 138534 (mod 262144): B = 163421450002 (mod 309237645312), clock 35, endpoint 204738392 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨163421450002, 309237645312⟩, 35, [], 35⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163421450002 309237645312 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 138546 (mod 262144): B = 163435605778 (mod 309237645312), clock 35, endpoint 614268380 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨163435605778, 309237645312⟩, 35, [], 35⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163435605778 309237645312 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 138553 (mod 262144): B = 163443863314 (mod 309237645312), clock 35, endpoint 204766472 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨163443863314, 309237645312⟩, 35, [], 35⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163443863314 309237645312 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 139571 (mod 262144): B = 164644744978 (mod 309237645312), clock 35, endpoint 206270966 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨164644744978, 309237645312⟩, 35, [], 35⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164644744978 309237645312 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 140223 (mod 262144): B = 165413875474 (mod 309237645312), clock 35, endpoint 1865110961 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨165413875474, 309237645312⟩, 35, [], 35⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165413875474 309237645312 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 140373 (mod 262144): B = 165590822674 (mod 309237645312), clock 35, endpoint 5601318338 + 10460353203 z. -/
def route207 : Chain :=
  ⟨⟨165590822674, 309237645312⟩, 35, [], 35⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165590822674 309237645312 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 140523 (mod 262144): B = 165767769874 (mod 309237645312), clock 35, endpoint 623033756 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨165767769874, 309237645312⟩, 35, [], 35⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165767769874 309237645312 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 141170 (mod 262144): B = 166531002130 (mod 309237645312), clock 35, endpoint 625902344 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨166531002130, 309237645312⟩, 35, [], 35⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166531002130 309237645312 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 141531 (mod 262144): B = 166956855058 (mod 309237645312), clock 35, endpoint 209167634 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨166956855058, 309237645312⟩, 35, [], 35⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166956855058 309237645312 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 142059 (mod 262144): B = 167579709202 (mod 309237645312), clock 35, endpoint 209947961 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨167579709202, 309237645312⟩, 35, [], 35⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167579709202 309237645312 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 142483 (mod 262144): B = 168079879954 (mod 309237645312), clock 35, endpoint 631723760 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨168079879954, 309237645312⟩, 35, [], 35⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168079879954 309237645312 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 142502 (mod 262144): B = 168102293266 (mod 309237645312), clock 35, endpoint 631808000 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨168102293266, 309237645312⟩, 35, [], 35⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168102293266 309237645312 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 143131 (mod 262144): B = 168844291858 (mod 309237645312), clock 35, endpoint 70510754 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨168844291858, 309237645312⟩, 35, [], 35⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168844291858 309237645312 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 144139 (mod 262144): B = 170033377042 (mod 309237645312), clock 35, endpoint 639065927 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨170033377042, 309237645312⟩, 35, [], 35⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170033377042 309237645312 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 144269 (mod 262144): B = 170186731282 (mod 309237645312), clock 35, endpoint 639642305 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨170186731282, 309237645312⟩, 35, [], 35⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170186731282 309237645312 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 145165 (mod 262144): B = 171243695890 (mod 309237645312), clock 35, endpoint 643614878 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨171243695890, 309237645312⟩, 35, [], 35⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171243695890 309237645312 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 145489 (mod 262144): B = 171625901842 (mod 309237645312), clock 35, endpoint 215017130 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨171625901842, 309237645312⟩, 35, [], 35⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171625901842 309237645312 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 145674 (mod 262144): B = 171844136722 (mod 309237645312), clock 35, endpoint 645871619 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨171844136722, 309237645312⟩, 35, [], 35⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171844136722 309237645312 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 146187 (mod 262144): B = 172449296146 (mod 309237645312), clock 35, endpoint 1944438284 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨172449296146, 309237645312⟩, 35, [], 35⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172449296146 309237645312 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 147035 (mod 262144): B = 173449637650 (mod 309237645312), clock 35, endpoint 217301951 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨173449637650, 309237645312⟩, 35, [], 35⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173449637650 309237645312 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 148995 (mod 262144): B = 175761747730 (mod 309237645312), clock 35, endpoint 220198619 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨175761747730, 309237645312⟩, 35, [], 35⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175761747730 309237645312 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 149611 (mod 262144): B = 176488410898 (mod 309237645312), clock 35, endpoint 663327002 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨176488410898, 309237645312⟩, 35, [], 35⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176488410898 309237645312 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 149932 (mod 262144): B = 176867077906 (mod 309237645312), clock 35, endpoint 221583404 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨176867077906, 309237645312⟩, 35, [], 35⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176867077906 309237645312 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 151125 (mod 262144): B = 178274397970 (mod 309237645312), clock 35, endpoint 2010118754 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨178274397970, 309237645312⟩, 35, [], 35⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178274397970 309237645312 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 153731 (mod 262144): B = 181348560658 (mod 309237645312), clock 35, endpoint 681593744 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨181348560658, 309237645312⟩, 35, [], 35⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181348560658 309237645312 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 154229 (mod 262144): B = 181936025362 (mod 309237645312), clock 35, endpoint 683801714 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨181936025362, 309237645312⟩, 35, [], 35⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181936025362 309237645312 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 154418 (mod 262144): B = 182158978834 (mod 309237645312), clock 35, endpoint 228213227 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨182158978834, 309237645312⟩, 35, [], 35⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182158978834 309237645312 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 155571 (mod 262144): B = 183519112978 (mod 309237645312), clock 35, endpoint 76639079 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨183519112978, 309237645312⟩, 35, [], 35⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183519112978 309237645312 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 155820 (mod 262144): B = 183812845330 (mod 309237645312), clock 35, endpoint 230285231 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨183812845330, 309237645312⟩, 35, [], 35⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183812845330 309237645312 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 158059 (mod 262144): B = 186454077202 (mod 309237645312), clock 35, endpoint 77864744 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨186454077202, 309237645312⟩, 35, [], 35⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186454077202 309237645312 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 158909 (mod 262144): B = 187456778002 (mod 309237645312), clock 35, endpoint 234850439 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨187456778002, 309237645312⟩, 35, [], 35⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187456778002 309237645312 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 159020 (mod 262144): B = 187587718930 (mod 309237645312), clock 35, endpoint 78338162 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨187587718930, 309237645312⟩, 35, [], 35⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187587718930 309237645312 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 160038 (mod 262144): B = 188788600594 (mod 309237645312), clock 35, endpoint 78839660 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨188788600594, 309237645312⟩, 35, [], 35⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188788600594 309237645312 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 161869 (mod 262144): B = 190948536082 (mod 309237645312), clock 35, endpoint 717674996 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨190948536082, 309237645312⟩, 35, [], 35⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190948536082 309237645312 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 161906 (mod 262144): B = 190992183058 (mod 309237645312), clock 35, endpoint 239279681 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨190992183058, 309237645312⟩, 35, [], 35⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190992183058 309237645312 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 162239 (mod 262144): B = 191385005842 (mod 309237645312), clock 35, endpoint 239771819 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨191385005842, 309237645312⟩, 35, [], 35⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191385005842 309237645312 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 162381 (mod 262144): B = 191552515858 (mod 309237645312), clock 35, endpoint 2159835113 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨191552515858, 309237645312⟩, 35, [], 35⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191552515858 309237645312 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 162397 (mod 262144): B = 191571390226 (mod 309237645312), clock 35, endpoint 80001776 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨191571390226, 309237645312⟩, 35, [], 35⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191571390226 309237645312 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 163035 (mod 262144): B = 192324005650 (mod 309237645312), clock 35, endpoint 80316074 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨192324005650, 309237645312⟩, 35, [], 35⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192324005650 309237645312 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 163093 (mod 262144): B = 192392425234 (mod 309237645312), clock 35, endpoint 2169305444 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨192392425234, 309237645312⟩, 35, [], 35⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192392425234 309237645312 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 163923 (mod 262144): B = 193371533074 (mod 309237645312), clock 35, endpoint 242260589 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨193371533074, 309237645312⟩, 35, [], 35⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193371533074 309237645312 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 164006 (mod 262144): B = 193469443858 (mod 309237645312), clock 35, endpoint 727149761 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨193469443858, 309237645312⟩, 35, [], 35⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193469443858 309237645312 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 164181 (mod 262144): B = 193675882258 (mod 309237645312), clock 35, endpoint 727925654 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨193675882258, 309237645312⟩, 35, [], 35⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193675882258 309237645312 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 165426 (mod 262144): B = 195144544018 (mod 309237645312), clock 35, endpoint 244481861 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨195144544018, 309237645312⟩, 35, [], 35⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195144544018 309237645312 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 165513 (mod 262144): B = 195247173394 (mod 309237645312), clock 35, endpoint 733831310 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨195247173394, 309237645312⟩, 35, [], 35⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195247173394 309237645312 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 166387 (mod 262144): B = 196278185746 (mod 309237645312), clock 35, endpoint 245902115 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨196278185746, 309237645312⟩, 35, [], 35⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196278185746 309237645312 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 166409 (mod 262144): B = 196304138002 (mod 309237645312), clock 35, endpoint 6640234949 + 10460353203 z. -/
def route248 : Chain :=
  ⟨⟨196304138002, 309237645312⟩, 35, [], 35⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196304138002 309237645312 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 166411 (mod 262144): B = 196306497298 (mod 309237645312), clock 35, endpoint 245937584 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨196306497298, 309237645312⟩, 35, [], 35⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196306497298 309237645312 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 166531 (mod 262144): B = 196448055058 (mod 309237645312), clock 35, endpoint 738344792 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨196448055058, 309237645312⟩, 35, [], 35⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196448055058 309237645312 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 167383 (mod 262144): B = 197453115154 (mod 309237645312), clock 35, endpoint 27486011 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨197453115154, 309237645312⟩, 35, [], 35⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197453115154 309237645312 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 167817 (mod 262144): B = 197965082386 (mod 309237645312), clock 35, endpoint 744046499 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨197965082386, 309237645312⟩, 35, [], 35⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197965082386 309237645312 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 168169 (mod 262144): B = 198380318482 (mod 309237645312), clock 35, endpoint 745607153 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨198380318482, 309237645312⟩, 35, [], 35⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198380318482 309237645312 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 168402 (mod 262144): B = 198655176466 (mod 309237645312), clock 35, endpoint 746640200 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨198655176466, 309237645312⟩, 35, [], 35⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198655176466 309237645312 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 169010 (mod 262144): B = 199372402450 (mod 309237645312), clock 35, endpoint 83259542 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨199372402450, 309237645312⟩, 35, [], 35⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199372402450 309237645312 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 170345 (mod 262144): B = 200947232530 (mod 309237645312), clock 35, endpoint 251751611 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨200947232530, 309237645312⟩, 35, [], 35⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200947232530 309237645312 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 170924 (mod 262144): B = 201630248722 (mod 309237645312), clock 35, endpoint 252607310 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨201630248722, 309237645312⟩, 35, [], 35⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201630248722 309237645312 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 172146 (mod 262144): B = 203071778578 (mod 309237645312), clock 35, endpoint 763239881 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨203071778578, 309237645312⟩, 35, [], 35⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203071778578 309237645312 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 172459 (mod 262144): B = 203441008402 (mod 309237645312), clock 35, endpoint 84958625 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨203441008402, 309237645312⟩, 35, [], 35⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203441008402 309237645312 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 172479 (mod 262144): B = 203464601362 (mod 309237645312), clock 35, endpoint 764716295 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨203464601362, 309237645312⟩, 35, [], 35⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203464601362 309237645312 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 173635 (mod 262144): B = 204828274450 (mod 309237645312), clock 35, endpoint 769841624 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨204828274450, 309237645312⟩, 35, [], 35⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204828274450 309237645312 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 173851 (mod 262144): B = 205083078418 (mod 309237645312), clock 35, endpoint 256933100 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨205083078418, 309237645312⟩, 35, [], 35⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205083078418 309237645312 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 173865 (mod 262144): B = 205099593490 (mod 309237645312), clock 35, endpoint 770861369 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨205099593490, 309237645312⟩, 35, [], 35⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205099593490 309237645312 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 173875 (mod 262144): B = 205111389970 (mod 309237645312), clock 35, endpoint 256968569 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨205111389970, 309237645312⟩, 35, [], 35⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205111389970 309237645312 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 173949 (mod 262144): B = 205198683922 (mod 309237645312), clock 35, endpoint 771233798 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨205198683922, 309237645312⟩, 35, [], 35⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205198683922 309237645312 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 174043 (mod 262144): B = 205309570834 (mod 309237645312), clock 35, endpoint 85738952 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨205309570834, 309237645312⟩, 35, [], 35⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205309570834 309237645312 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 175532 (mod 262144): B = 207066066706 (mod 309237645312), clock 35, endpoint 86472479 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨207066066706, 309237645312⟩, 35, [], 35⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207066066706 309237645312 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 175829 (mod 262144): B = 207416422162 (mod 309237645312), clock 35, endpoint 2338707323 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨207416422162, 309237645312⟩, 35, [], 35⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207416422162 309237645312 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 177833 (mod 262144): B = 209780436754 (mod 309237645312), clock 35, endpoint 262818065 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨209780436754, 309237645312⟩, 35, [], 35⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209780436754 309237645312 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 178354 (mod 262144): B = 210395033362 (mod 309237645312), clock 35, endpoint 790764140 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨210395033362, 309237645312⟩, 35, [], 35⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210395033362 309237645312 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 178773 (mod 262144): B = 210889305874 (mod 309237645312), clock 35, endpoint 2377865546 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨210889305874, 309237645312⟩, 35, [], 35⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210889305874 309237645312 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 179285 (mod 262144): B = 211493285650 (mod 309237645312), clock 35, endpoint 794891891 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨211493285650, 309237645312⟩, 35, [], 35⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211493285650 309237645312 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 181339 (mod 262144): B = 213916282642 (mod 309237645312), clock 35, endpoint 267999554 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨213916282642, 309237645312⟩, 35, [], 35⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213916282642 309237645312 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 181791 (mod 262144): B = 214449483538 (mod 309237645312), clock 35, endpoint 268667561 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨214449483538, 309237645312⟩, 35, [], 35⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214449483538 309237645312 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 182310 (mod 262144): B = 215061720850 (mod 309237645312), clock 35, endpoint 808303760 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨215061720850, 309237645312⟩, 35, [], 35⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215061720850 309237645312 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 183097 (mod 262144): B = 215990103826 (mod 309237645312), clock 35, endpoint 811793063 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨215990103826, 309237645312⟩, 35, [], 35⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215990103826 309237645312 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 183746 (mod 262144): B = 216755695378 (mod 309237645312), clock 35, endpoint 271556840 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨216755695378, 309237645312⟩, 35, [], 35⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216755695378 309237645312 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 184498 (mod 262144): B = 217642790674 (mod 309237645312), clock 35, endpoint 2454013928 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨217642790674, 309237645312⟩, 35, [], 35⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217642790674 309237645312 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 185011 (mod 262144): B = 218247950098 (mod 309237645312), clock 35, endpoint 273426374 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨218247950098, 309237645312⟩, 35, [], 35⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218247950098 309237645312 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 186101 (mod 262144): B = 219533766418 (mod 309237645312), clock 35, endpoint 275037275 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨219533766418, 309237645312⟩, 35, [], 35⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219533766418 309237645312 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 186434 (mod 262144): B = 219926589202 (mod 309237645312), clock 35, endpoint 275529413 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨219926589202, 309237645312⟩, 35, [], 35⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219926589202 309237645312 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 186573 (mod 262144): B = 220090560274 (mod 309237645312), clock 35, endpoint 827204519 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨220090560274, 309237645312⟩, 35, [], 35⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220090560274 309237645312 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 186610 (mod 262144): B = 220134207250 (mod 309237645312), clock 35, endpoint 275789522 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨220134207250, 309237645312⟩, 35, [], 35⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220134207250 309237645312 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 186843 (mod 262144): B = 220409065234 (mod 309237645312), clock 35, endpoint 276133871 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨220409065234, 309237645312⟩, 35, [], 35⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220409065234 309237645312 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 187442 (mod 262144): B = 221115674386 (mod 309237645312), clock 35, endpoint 277019129 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨221115674386, 309237645312⟩, 35, [], 35⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221115674386 309237645312 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 188073 (mod 262144): B = 221860032274 (mod 309237645312), clock 35, endpoint 833855033 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨221860032274, 309237645312⟩, 35, [], 35⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221860032274 309237645312 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 188779 (mod 262144): B = 222692863762 (mod 309237645312), clock 35, endpoint 278995070 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨222692863762, 309237645312⟩, 35, [], 35⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222692863762 309237645312 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 189065 (mod 262144): B = 223030243090 (mod 309237645312), clock 35, endpoint 2514759716 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨223030243090, 309237645312⟩, 35, [], 35⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223030243090 309237645312 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 189265 (mod 262144): B = 223266172690 (mod 309237645312), clock 35, endpoint 839139974 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨223266172690, 309237645312⟩, 35, [], 35⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223266172690 309237645312 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 189283 (mod 262144): B = 223287406354 (mod 309237645312), clock 35, endpoint 839219780 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨223287406354, 309237645312⟩, 35, [], 35⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223287406354 309237645312 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 190458 (mod 262144): B = 224673492754 (mod 309237645312), clock 35, endpoint 844429349 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨224673492754, 309237645312⟩, 35, [], 35⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224673492754 309237645312 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 190758 (mod 262144): B = 225027387154 (mod 309237645312), clock 35, endpoint 281919818 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨225027387154, 309237645312⟩, 35, [], 35⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225027387154 309237645312 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 190801 (mod 262144): B = 225078112018 (mod 309237645312), clock 35, endpoint 281983367 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨225078112018, 309237645312⟩, 35, [], 35⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225078112018 309237645312 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 191549 (mod 262144): B = 225960488722 (mod 309237645312), clock 35, endpoint 849266489 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨225960488722, 309237645312⟩, 35, [], 35⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225960488722 309237645312 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 192742 (mod 262144): B = 227367808786 (mod 309237645312), clock 35, endpoint 284851955 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨227367808786, 309237645312⟩, 35, [], 35⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227367808786 309237645312 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 193565 (mod 262144): B = 228338659090 (mod 309237645312), clock 35, endpoint 286068260 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨228338659090, 309237645312⟩, 35, [], 35⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228338659090 309237645312 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 193755 (mod 262144): B = 228562792210 (mod 309237645312), clock 35, endpoint 286349060 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨228562792210, 309237645312⟩, 35, [], 35⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228562792210 309237645312 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 193769 (mod 262144): B = 228579307282 (mod 309237645312), clock 35, endpoint 859109249 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨228579307282, 309237645312⟩, 35, [], 35⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228579307282 309237645312 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 195831 (mod 262144): B = 231011741458 (mod 309237645312), clock 35, endpoint 96472388 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨231011741458, 309237645312⟩, 35, [], 35⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231011741458 309237645312 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 196850 (mod 262144): B = 232213802770 (mod 309237645312), clock 35, endpoint 872769404 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨232213802770, 309237645312⟩, 35, [], 35⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232213802770 309237645312 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 197737 (mod 262144): B = 233260150546 (mod 309237645312), clock 35, endpoint 292234025 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨233260150546, 309237645312⟩, 35, [], 35⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233260150546 309237645312 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 198221 (mod 262144): B = 233831100178 (mod 309237645312), clock 35, endpoint 2636543918 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨233831100178, 309237645312⟩, 35, [], 35⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233831100178 309237645312 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 199235 (mod 262144): B = 235027263250 (mod 309237645312), clock 35, endpoint 883343720 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨235027263250, 309237645312⟩, 35, [], 35⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235027263250 309237645312 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 202242 (mod 262144): B = 238574464786 (mod 309237645312), clock 35, endpoint 298891928 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨238574464786, 309237645312⟩, 35, [], 35⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238574464786 309237645312 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 203241 (mod 262144): B = 239752933138 (mod 309237645312), clock 35, endpoint 300368342 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨239752933138, 309237645312⟩, 35, [], 35⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239752933138 309237645312 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 203443 (mod 262144): B = 239991222034 (mod 309237645312), clock 35, endpoint 902000630 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨239991222034, 309237645312⟩, 35, [], 35⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239991222034 309237645312 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 203477 (mod 262144): B = 240031330066 (mod 309237645312), clock 35, endpoint 2706454115 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨240031330066, 309237645312⟩, 35, [], 35⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240031330066 309237645312 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 204290 (mod 262144): B = 240990383890 (mod 309237645312), clock 35, endpoint 905755952 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨240990383890, 309237645312⟩, 35, [], 35⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240990383890 309237645312 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 205139 (mod 262144): B = 241991905042 (mod 309237645312), clock 35, endpoint 303173381 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨241991905042, 309237645312⟩, 35, [], 35⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241991905042 309237645312 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 205834 (mod 262144): B = 242811760402 (mod 309237645312), clock 35, endpoint 2737804637 + 3486784401 z. -/
def route310 : Chain :=
  ⟨⟨242811760402, 309237645312⟩, 35, [], 35⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242811760402 309237645312 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 206295 (mod 262144): B = 243355578130 (mod 309237645312), clock 35, endpoint 33875759 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨243355578130, 309237645312⟩, 35, [], 35⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243355578130 309237645312 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 206514 (mod 262144): B = 243613921042 (mod 309237645312), clock 35, endpoint 305205482 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨243613921042, 309237645312⟩, 35, [], 35⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243613921042 309237645312 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 208003 (mod 262144): B = 245370416914 (mod 309237645312), clock 35, endpoint 307406063 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨245370416914, 309237645312⟩, 35, [], 35⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245370416914 309237645312 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 208179 (mod 262144): B = 245578034962 (mod 309237645312), clock 35, endpoint 307666172 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨245578034962, 309237645312⟩, 35, [], 35⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245578034962 309237645312 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 209301 (mod 262144): B = 246901600018 (mod 309237645312), clock 35, endpoint 2783919296 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨246901600018, 309237645312⟩, 35, [], 35⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246901600018 309237645312 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 210667 (mod 262144): B = 248512999186 (mod 309237645312), clock 35, endpoint 311343167 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨248512999186, 309237645312⟩, 35, [], 35⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248512999186 309237645312 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 210955 (mod 262144): B = 248852737810 (mod 309237645312), clock 35, endpoint 935306399 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨248852737810, 309237645312⟩, 35, [], 35⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248852737810 309237645312 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 211647 (mod 262144): B = 249669054226 (mod 309237645312), clock 35, endpoint 312791501 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨249669054226, 309237645312⟩, 35, [], 35⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249669054226 309237645312 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 211789 (mod 262144): B = 249836564242 (mod 309237645312), clock 35, endpoint 2817012251 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨249836564242, 309237645312⟩, 35, [], 35⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249836564242 309237645312 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 212618 (mod 262144): B = 250814492434 (mod 309237645312), clock 35, endpoint 942679601 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨250814492434, 309237645312⟩, 35, [], 35⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250814492434 309237645312 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 212665 (mod 262144): B = 250869935890 (mod 309237645312), clock 35, endpoint 314295995 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨250869935890, 309237645312⟩, 35, [], 35⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250869935890 309237645312 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 212850 (mod 262144): B = 251088170770 (mod 309237645312), clock 35, endpoint 943708214 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨251088170770, 309237645312⟩, 35, [], 35⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251088170770 309237645312 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 213626 (mod 262144): B = 252003577618 (mod 309237645312), clock 35, endpoint 315716249 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨252003577618, 309237645312⟩, 35, [], 35⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252003577618 309237645312 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 214147 (mod 262144): B = 252618174226 (mod 309237645312), clock 35, endpoint 949458692 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨252618174226, 309237645312⟩, 35, [], 35⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252618174226 309237645312 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 214283 (mod 262144): B = 252778606354 (mod 309237645312), clock 35, endpoint 950061671 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨252778606354, 309237645312⟩, 35, [], 35⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252778606354 309237645312 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 214921 (mod 262144): B = 253531221778 (mod 309237645312), clock 35, endpoint 952890356 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨253531221778, 309237645312⟩, 35, [], 35⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253531221778 309237645312 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 215273 (mod 262144): B = 253946457874 (mod 309237645312), clock 35, endpoint 954451010 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨253946457874, 309237645312⟩, 35, [], 35⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253946457874 309237645312 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 215643 (mod 262144): B = 254382927634 (mod 309237645312), clock 35, endpoint 318697157 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨254382927634, 309237645312⟩, 35, [], 35⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254382927634 309237645312 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 216586 (mod 262144): B = 255495335698 (mod 309237645312), clock 35, endpoint 960272426 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨255495335698, 309237645312⟩, 35, [], 35⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255495335698 309237645312 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 216754 (mod 262144): B = 255693516562 (mod 309237645312), clock 35, endpoint 961017284 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨255693516562, 309237645312⟩, 35, [], 35⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255693516562 309237645312 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 217051 (mod 262144): B = 256043872018 (mod 309237645312), clock 35, endpoint 320778029 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨256043872018, 309237645312⟩, 35, [], 35⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256043872018 309237645312 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 217401 (mod 262144): B = 256456748818 (mod 309237645312), clock 35, endpoint 963885872 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨256456748818, 309237645312⟩, 35, [], 35⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256456748818 309237645312 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 217579 (mod 262144): B = 256666726162 (mod 309237645312), clock 35, endpoint 321558356 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨256666726162, 309237645312⟩, 35, [], 35⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256666726162 309237645312 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 217594 (mod 262144): B = 256684420882 (mod 309237645312), clock 35, endpoint 964741571 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨256684420882, 309237645312⟩, 35, [], 35⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256684420882 309237645312 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 217641 (mod 262144): B = 256739864338 (mod 309237645312), clock 35, endpoint 321649985 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨256739864338, 309237645312⟩, 35, [], 35⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256739864338 309237645312 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 218578 (mod 262144): B = 257845194514 (mod 309237645312), clock 35, endpoint 323034770 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨257845194514, 309237645312⟩, 35, [], 35⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257845194514 309237645312 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 219123 (mod 262144): B = 258488102674 (mod 309237645312), clock 35, endpoint 971520662 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨258488102674, 309237645312⟩, 35, [], 35⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258488102674 309237645312 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 219241 (mod 262144): B = 258627301138 (mod 309237645312), clock 35, endpoint 108004871 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨258627301138, 309237645312⟩, 35, [], 35⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258627301138 309237645312 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 219731 (mod 262144): B = 259205328658 (mod 309237645312), clock 35, endpoint 108246260 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨259205328658, 309237645312⟩, 35, [], 35⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259205328658 309237645312 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 220739 (mod 262144): B = 260394413842 (mod 309237645312), clock 35, endpoint 978685481 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨260394413842, 309237645312⟩, 35, [], 35⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260394413842 309237645312 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 220907 (mod 262144): B = 260592594706 (mod 309237645312), clock 35, endpoint 979430339 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨260592594706, 309237645312⟩, 35, [], 35⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260592594706 309237645312 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 222295 (mod 262144): B = 262229946130 (mod 309237645312), clock 35, endpoint 109509365 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨262229946130, 309237645312⟩, 35, [], 35⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262229946130 309237645312 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 222377 (mod 262144): B = 262326677266 (mod 309237645312), clock 35, endpoint 985947842 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨262326677266, 309237645312⟩, 35, [], 35⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262326677266 309237645312 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 222690 (mod 262144): B = 262695907090 (mod 309237645312), clock 35, endpoint 109703954 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨262695907090, 309237645312⟩, 35, [], 35⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262695907090 309237645312 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 224363 (mod 262144): B = 264669458194 (mod 309237645312), clock 35, endpoint 2984259368 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨264669458194, 309237645312⟩, 35, [], 35⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264669458194 309237645312 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 224577 (mod 262144): B = 264921902866 (mod 309237645312), clock 35, endpoint 331900643 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨264921902866, 309237645312⟩, 35, [], 35⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264921902866 309237645312 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 225869 (mod 262144): B = 266446008082 (mod 309237645312), clock 35, endpoint 3004290710 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨266446008082, 309237645312⟩, 35, [], 35⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266446008082 309237645312 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 226679 (mod 262144): B = 267401522962 (mod 309237645312), clock 35, endpoint 1005021515 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨267401522962, 309237645312⟩, 35, [], 35⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267401522962 309237645312 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 227555 (mod 262144): B = 268434894610 (mod 309237645312), clock 35, endpoint 336301805 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨268434894610, 309237645312⟩, 35, [], 35⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268434894610 309237645312 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 229170 (mod 262144): B = 270340026130 (mod 309237645312), clock 35, endpoint 1016065802 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨270340026130, 309237645312⟩, 35, [], 35⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270340026130 309237645312 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 230025 (mod 262144): B = 271348625170 (mod 309237645312), clock 35, endpoint 1019856593 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨271348625170, 309237645312⟩, 35, [], 35⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271348625170 309237645312 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 230201 (mod 262144): B = 271556243218 (mod 309237645312), clock 35, endpoint 1020636920 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨271556243218, 309237645312⟩, 35, [], 35⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271556243218 309237645312 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 230249 (mod 262144): B = 271612866322 (mod 309237645312), clock 35, endpoint 113427749 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨271612866322, 309237645312⟩, 35, [], 35⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271612866322 309237645312 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 230821 (mod 262144): B = 272287624978 (mod 309237645312), clock 35, endpoint 1023385799 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨272287624978, 309237645312⟩, 35, [], 35⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272287624978 309237645312 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 233737 (mod 262144): B = 275727478546 (mod 309237645312), clock 35, endpoint 3108943190 + 3486784401 z. -/
def route355 : Chain :=
  ⟨⟨275727478546, 309237645312⟩, 35, [], 35⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275727478546 309237645312 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 234995 (mod 262144): B = 277211475730 (mod 309237645312), clock 35, endpoint 347297321 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨277211475730, 309237645312⟩, 35, [], 35⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277211475730 309237645312 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 235093 (mod 262144): B = 277327081234 (mod 309237645312), clock 35, endpoint 1042326461 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨277327081234, 309237645312⟩, 35, [], 35⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277327081234 309237645312 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 235349 (mod 262144): B = 277629071122 (mod 309237645312), clock 35, endpoint 3130384445 + 3486784401 z. -/
def route358 : Chain :=
  ⟨⟨277629071122, 309237645312⟩, 35, [], 35⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277629071122 309237645312 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 235514 (mod 262144): B = 277823713042 (mod 309237645312), clock 35, endpoint 3132579116 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨277823713042, 309237645312⟩, 35, [], 35⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277823713042 309237645312 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 236351 (mod 262144): B = 278811078418 (mod 309237645312), clock 35, endpoint 349301342 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨278811078418, 309237645312⟩, 35, [], 35⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278811078418 309237645312 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 237305 (mod 262144): B = 279936462610 (mod 309237645312), clock 35, endpoint 1052133752 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨279936462610, 309237645312⟩, 35, [], 35⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279936462610 309237645312 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 237545 (mod 262144): B = 280219578130 (mod 309237645312), clock 35, endpoint 351065945 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨280219578130, 309237645312⟩, 35, [], 35⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280219578130 309237645312 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 237675 (mod 262144): B = 280372932370 (mod 309237645312), clock 35, endpoint 117086024 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨280372932370, 309237645312⟩, 35, [], 35⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280372932370 309237645312 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 238163 (mod 262144): B = 280948600594 (mod 309237645312), clock 35, endpoint 351979283 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨280948600594, 309237645312⟩, 35, [], 35⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280948600594 309237645312 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 238507 (mod 262144): B = 281354399506 (mod 309237645312), clock 35, endpoint 117495893 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨281354399506, 309237645312⟩, 35, [], 35⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281354399506 309237645312 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 240951 (mod 262144): B = 284237459218 (mod 309237645312), clock 35, endpoint 356099645 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨284237459218, 309237645312⟩, 35, [], 35⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284237459218 309237645312 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 241151 (mod 262144): B = 284473388818 (mod 309237645312), clock 35, endpoint 356395223 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨284473388818, 309237645312⟩, 35, [], 35⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284473388818 309237645312 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 241515 (mod 262144): B = 284902780690 (mod 309237645312), clock 35, endpoint 1070799527 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨284902780690, 309237645312⟩, 35, [], 35⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284902780690 309237645312 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 243049 (mod 262144): B = 286712360722 (mod 309237645312), clock 35, endpoint 359200262 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨286712360722, 309237645312⟩, 35, [], 35⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286712360722 309237645312 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 243491 (mod 262144): B = 287233765138 (mod 309237645312), clock 35, endpoint 1079560469 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨287233765138, 309237645312⟩, 35, [], 35⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287233765138 309237645312 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 243494 (mod 262144): B = 287237304082 (mod 309237645312), clock 35, endpoint 1079573771 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨287237304082, 309237645312⟩, 35, [], 35⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287237304082 309237645312 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 245259 (mod 262144): B = 289319382802 (mod 309237645312), clock 35, endpoint 1087399208 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨289319382802, 309237645312⟩, 35, [], 35⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289319382802 309237645312 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 246491 (mod 262144): B = 290772709138 (mod 309237645312), clock 35, endpoint 1092861497 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨290772709138, 309237645312⟩, 35, [], 35⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290772709138 309237645312 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 246591 (mod 262144): B = 290890673938 (mod 309237645312), clock 35, endpoint 1093304864 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨290890673938, 309237645312⟩, 35, [], 35⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290890673938 309237645312 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 247571 (mod 262144): B = 292046728978 (mod 309237645312), clock 35, endpoint 1097649866 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨292046728978, 309237645312⟩, 35, [], 35⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292046728978 309237645312 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 248643 (mod 262144): B = 293311311634 (mod 309237645312), clock 35, endpoint 1102402766 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨293311311634, 309237645312⟩, 35, [], 35⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293311311634 309237645312 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 249882 (mod 262144): B = 294772895506 (mod 309237645312), clock 35, endpoint 41033189 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨294772895506, 309237645312⟩, 35, [], 35⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294772895506 309237645312 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 249961 (mod 262144): B = 294866087698 (mod 309237645312), clock 35, endpoint 369415451 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨294866087698, 309237645312⟩, 35, [], 35⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294866087698 309237645312 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 252435 (mod 262144): B = 297784536850 (mod 309237645312), clock 35, endpoint 373071755 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨297784536850, 309237645312⟩, 35, [], 35⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297784536850 309237645312 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 253545 (mod 262144): B = 299093946130 (mod 309237645312), clock 35, endpoint 124904072 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨299093946130, 309237645312⟩, 35, [], 35⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299093946130 309237645312 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 253990 (mod 262144): B = 299618889490 (mod 309237645312), clock 35, endpoint 1126109630 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨299618889490, 309237645312⟩, 35, [], 35⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299618889490 309237645312 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 254595 (mod 262144): B = 300332576530 (mod 309237645312), clock 35, endpoint 3386376011 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨300332576530, 309237645312⟩, 35, [], 35⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300332576530 309237645312 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 255423 (mod 262144): B = 301309325074 (mod 309237645312), clock 35, endpoint 1132463087 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨301309325074, 309237645312⟩, 35, [], 35⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301309325074 309237645312 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 255451 (mod 262144): B = 301342355218 (mod 309237645312), clock 35, endpoint 377529077 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨301342355218, 309237645312⟩, 35, [], 35⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301342355218 309237645312 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 255922 (mod 262144): B = 301897969426 (mod 309237645312), clock 35, endpoint 378225164 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨301897969426, 309237645312⟩, 35, [], 35⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301897969426 309237645312 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 255923 (mod 262144): B = 301899149074 (mod 309237645312), clock 35, endpoint 126075548 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨301899149074, 309237645312⟩, 35, [], 35⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301899149074 309237645312 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 256573 (mod 262144): B = 302665920274 (mod 309237645312), clock 35, endpoint 3412685441 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨302665920274, 309237645312⟩, 35, [], 35⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302665920274 309237645312 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 256745 (mod 262144): B = 302868819730 (mod 309237645312), clock 35, endpoint 379441469 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨302868819730, 309237645312⟩, 35, [], 35⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302868819730 309237645312 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 256959 (mod 262144): B = 303121264402 (mod 309237645312), clock 35, endpoint 379757738 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨303121264402, 309237645312⟩, 35, [], 35⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303121264402 309237645312 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 257387 (mod 262144): B = 303626153746 (mod 309237645312), clock 35, endpoint 380390276 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨303626153746, 309237645312⟩, 35, [], 35⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303626153746 309237645312 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 257411 (mod 262144): B = 303654465298 (mod 309237645312), clock 35, endpoint 380425745 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨303654465298, 309237645312⟩, 35, [], 35⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303654465298 309237645312 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 257906 (mod 262144): B = 304238391058 (mod 309237645312), clock 35, endpoint 3430415711 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨304238391058, 309237645312⟩, 35, [], 35⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304238391058 309237645312 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 258059 (mod 262144): B = 304418877202 (mod 309237645312), clock 35, endpoint 1144150256 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨304418877202, 309237645312⟩, 35, [], 35⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304418877202 309237645312 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 259366 (mod 262144): B = 305960677138 (mod 309237645312), clock 35, endpoint 383315024 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨305960677138, 309237645312⟩, 35, [], 35⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305960677138 309237645312 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 259409 (mod 262144): B = 306011402002 (mod 309237645312), clock 35, endpoint 383378573 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨306011402002, 309237645312⟩, 35, [], 35⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306011402002 309237645312 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 259797 (mod 262144): B = 306469105426 (mod 309237645312), clock 35, endpoint 1151855984 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨306469105426, 309237645312⟩, 35, [], 35⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306469105426 309237645312 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 260195 (mod 262144): B = 306938605330 (mod 309237645312), clock 35, endpoint 1153620587 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨306938605330, 309237645312⟩, 35, [], 35⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306938605330 309237645312 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 260401 (mod 262144): B = 307181612818 (mod 309237645312), clock 35, endpoint 1154533925 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨307181612818, 309237645312⟩, 35, [], 35⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307181612818 309237645312 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 260722 (mod 262144): B = 307560279826 (mod 309237645312), clock 35, endpoint 385319045 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨307560279826, 309237645312⟩, 35, [], 35⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307560279826 309237645312 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 260777 (mod 262144): B = 307625160466 (mod 309237645312), clock 35, endpoint 10405808876 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨307625160466, 309237645312⟩, 35, [], 35⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307625160466 309237645312 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 261426 (mod 262144): B = 308390752018 (mod 309237645312), clock 35, endpoint 386359481 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨308390752018, 309237645312⟩, 35, [], 35⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308390752018 309237645312 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 261833 (mod 262144): B = 308870868754 (mod 309237645312), clock 35, endpoint 1160882948 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨308870868754, 309237645312⟩, 35, [], 35⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308870868754 309237645312 :=
  path (face J) hinv route402 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth18
