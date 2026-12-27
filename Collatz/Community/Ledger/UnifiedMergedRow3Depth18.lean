import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 18: 737 merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13,
UnifiedMergedRow3Depth14, UnifiedMergedRow3Depth15,
UnifiedMergedRow3Depth16, UnifiedMergedRow3Depth17 n-c6aa598ae9); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 1188, 2235, 2343, 3143, 3167, 3229, 3351, 3452, 4932, 4975, 5532, 5855, 6081, 6164, 6295, 6531, 6683, 6801, 7021, 8017, 8276, 8400, 8519, 8683, 9617, 9807, 9841, 10075, 10255, 10539, 11975, 12708, 13043, 13133, 13441, 14827, 15697, 16012, 16043, 17415, 17495, 17615, 17903, 18652, 18755, 19061, 19072, 19079, 19268, 19313, 19869, 19921, 20055, 21463, 21663, 21839, 22196, 22253, 22509, 23195, 23223, 23561, 24863, 25015, 25028, 25975, 26219, 26561, 26667, 26786, 26863, 26948, 27153, 27409, 27652, 27671, 27886, 28023, 28452, 29163, 29597, 30055, 30780, 30837, 30891, 31081, 31172, 32095, 32433, 32885, 33041, 33423, 33439, 34379, 34583, 34612, 34801, 35271, 35471, 35487, 35753, 36843, 37124, 37504, 37771, 38020, 38301, 38991, 38993, 39103, 39999, 40068, 40201, 41019, 41147, 41351, 41695, 42047, 42283, 43639, 44639, 44689, 44964, 45135, 45220, 45508, 46257, 46559, 46567, 48607, 49159, 49340, 49796, 50063, 50244, 50852, 51315, 51665, 51775, 51879, 52612, 52660, 52817, 53079, 53649, 53911, 54591, 55263, 55714, 55719, 55763, 56171, 56527, 56804, 56885, 57908, 58817, 58997, 59471, 59687, 59911, 59935, 60124, 60363, 60471, 60815, 61043, 61108, 61151, 61599, 61785, 62279, 62507, 63031, 63121, 63863, 64087, 64095, 64720, 64785, 64839, 65163, 65579, 65876, 66471, 66923, 67151, 67307, 68079, 68668, 68683, 69268, 70343, 70628, 71809, 71843, 72731, 73359, 73367, 73495, 73540, 73585, 74363, 74725, 75348, 75529, 75627, 75828, 77123, 77764, 78015, 79644, 80035, 80219, 80512, 80624, 81159, 81673, 81796, 82165, 82279, 82596, 82812, 83152, 83159, 83188, 83435, 83652, 83775, 85479, 86027, 86479, 86703, 86941, 87115, 87191, 87275, 87383, 87940, 88320, 88747, 89303, 89919, 91060, 91396, 91527, 91868, 92145, 92587, 92695, 95471, 95932, 96779, 96897, 97231, 97615, 97844, 97863, 97920, 98087, 98193, 98363, 98971, 99081, 99271, 100171, 100547, 100651, 100765, 101197, 101869, 102276, 102311, 103339, 103455, 103552, 103632, 104004, 104231, 104255, 105935, 106129, 106659, 106967, 107175, 108348, 108866, 108871, 108881, 109223, 109323, 109557, 109599, 109709, 109956, 110033, 110516, 110619, 111127, 111473, 111935, 112452, 112587, 112791, 113417, 113637, 113743, 113851, 114132, 115329, 115879, 116343, 117583, 117591, 118027, 118491, 118495, 119147, 119989, 120183, 120227, 121383, 121439, 121488, 121724, 121767, 122215, 122347, 123153, 123537, 123652, 123831, 123935, 124045, 124061, 124098, 125617, 125865, 126069, 126815, 128219, 128395, 128671, 129051, 129284, 129579, 129620, 130244, 130403, 130479, 130711, 130715, 130923, 130935, 131873, 132167, 132177, 132619, 132971, 133252, 134539, 134898, 135231, 135809, 135888, 136017, 136029, 137495, 138038, 138737, 139179, 139815, 140964, 142123, 142404, 142524, 142619, 142805, 142871, 144043, 144159, 145673, 145847, 146091, 146287, 146444, 147476, 147543, 147713, 147793, 147847, 148284, 148335, 148461, 148689, 149265, 149289, 149365, 149455, 149564, 149988, 150236, 150307, 150668, 150719, 150957, 151153, 151767, 151967, 152075, 152523, 152655, 152747, 153332, 153431, 153540, 154255, 155196, 155409, 155444, 155911, 156191, 156301, 156503, 156548, 156895, 156955, 157419, 157608, 158012, 158527, 158635, 158703, 159083, 160009, 160221, 160791, 161119, 161231, 161579, 161781, 161809, 161860, 161876, 162375, 163039, 163279, 164529, 164847, 164916, 165812, 165820, 166716, 167076, 167508, 167860, 168065, 168964, 168969, 170123, 170967, 171089, 171195, 171476, 171639, 171785, 172059, 172707, 172927, 173220, 173343, 173379, 173508, 173591, 173660, 173687, 173964, 175199, 175328, 175505, 175691, 175703, 176784, 177588, 177739, 178871, 179111, 179487, 179620, 179671, 180239, 180404, 180703, 180871, 181436, 181649, 183511, 184592, 185329, 185431, 186223, 187012, 187263, 187479, 187655, 187727, 188559, 188900, 188991, 189083, 189249, 189391, 189467, 189991, 190643, 190879, 191089, 191327, 191361, 191604, 191879, 192260, 192263, 192327, 192331, 192369, 192779, 193473, 193664, 193698, 193792, 193823, 194263, 194428, 194563, 195195, 195460, 195551, 196085, 197439, 198001, 198197, 198215, 198439, 198978, 199191, 199805, 200247, 200388, 200431, 200817, 200939, 201287, 201332, 201503, 201589, 201617, 201717, 201890, 202897, 203083, 203757, 204732, 204775, 205043, 205697, 206289, 206807, 206943, 206988, 206991, 207083, 207188, 207193, 207683, 208063, 208128, 208625, 209191, 209419, 209521, 209588, 210180, 210951, 212871, 215175, 215356, 215627, 215732, 215979, 216013, 216769, 216917, 217095, 217156, 217511, 217787, 218129, 218229, 218679, 218923, 219015, 219188, 219204, 219409, 219933, 220047, 220487, 220497, 220503, 220831, 221323, 221419, 222639, 223655, 224241, 224299, 224523, 225412, 225420, 225655, 225879, 226155, 226263, 227167, 227271, 227391, 227739, 228391, 228407, 228514, 228747, 228932, 228981, 229180, 229555, 229661, 230068, 230215, 230239, 230455, 230484, 231247, 231307, 231583, 231748, 231967, 232196, 232263, 232463, 233391, 233959, 234247, 234967, 235893, 235940, 236561, 236963, 237015, 237220, 237233, 237391, 237685, 237748, 238652, 240103, 240287, 241288, 241319, 241525, 241643, 242077, 242375, 242443, 243305, 243328, 243652, 243793, 243841, 244304, 244868, 245031, 245197, 245521, 245900, 246492, 246847, 247537, 247720, 247819, 248095, 248404, 248752, 249155, 249199, 249451, 249681, 249739, 249793, 251444, 251631, 251727, 251772, 251935, 252100, 252258, 252679, 253407, 253675, 253728, 253963, 254032, 254140, 254372, 254379, 254439, 254655, 254774, 255825, 256167, 256463, 257041, 257076, 257247, 258161, 258299, 258503, 258603, 258699, 259055, 259767, 260523, 260932, 261044, 261604, 261615, 262119 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 737/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (excluded largest
subclasses: none). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1188 (mod 262144): B = 5478418 (mod 1207959552), clock 27, endpoint 195230 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨5478418, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5478418 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2235 (mod 262144): B = 10302994 (mod 1207959552), clock 27, endpoint 367157 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨10302994, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10302994 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2343 (mod 262144): B = 10800658 (mod 1207959552), clock 27, endpoint 1154675 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨10800658, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10800658 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3143 (mod 262144): B = 14487058 (mod 1207959552), clock 27, endpoint 516260 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨14487058, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14487058 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3167 (mod 262144): B = 14597650 (mod 1207959552), clock 27, endpoint 520202 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨14597650, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14597650 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3229 (mod 262144): B = 14883346 (mod 1207959552), clock 27, endpoint 1591145 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨14883346, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14883346 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3351 (mod 262144): B = 15445522 (mod 1207959552), clock 27, endpoint 44583635 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨15445522, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15445522 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3452 (mod 262144): B = 15910930 (mod 1207959552), clock 27, endpoint 1701002 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨15910930, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15910930 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4932 (mod 262144): B = 22730770 (mod 1207959552), clock 27, endpoint 270011 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨22730770, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22730770 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4975 (mod 262144): B = 22928914 (mod 1207959552), clock 27, endpoint 2451278 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨22928914, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22928914 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5532 (mod 262144): B = 25495570 (mod 1207959552), clock 27, endpoint 908558 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨25495570, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25495570 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5855 (mod 262144): B = 26983954 (mod 1207959552), clock 27, endpoint 961598 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨26983954, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26983954 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6081 (mod 262144): B = 28025362 (mod 1207959552), clock 27, endpoint 2996129 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨28025362, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28025362 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6164 (mod 262144): B = 28407826 (mod 1207959552), clock 27, endpoint 3037016 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨28407826, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28407826 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6295 (mod 262144): B = 29011474 (mod 1207959552), clock 27, endpoint 9304652 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨29011474, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29011474 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6531 (mod 262144): B = 30098962 (mod 1207959552), clock 27, endpoint 1072604 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨30098962, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30098962 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6683 (mod 262144): B = 30799378 (mod 1207959552), clock 27, endpoint 121952 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨30799378, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30799378 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6801 (mod 262144): B = 31343122 (mod 1207959552), clock 27, endpoint 372314 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨31343122, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31343122 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7021 (mod 262144): B = 32356882 (mod 1207959552), clock 27, endpoint 384356 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨32356882, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32356882 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8017 (mod 262144): B = 36946450 (mod 1207959552), clock 27, endpoint 1316621 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨36946450, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36946450 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8276 (mod 262144): B = 38139922 (mod 1207959552), clock 27, endpoint 4077452 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨38139922, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38139922 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8400 (mod 262144): B = 38711314 (mod 1207959552), clock 27, endpoint 1379513 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨38711314, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38711314 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8519 (mod 262144): B = 39259666 (mod 1207959552), clock 27, endpoint 4197161 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨39259666, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39259666 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8683 (mod 262144): B = 40015378 (mod 1207959552), clock 27, endpoint 4277954 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨40015378, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40015378 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 9617 (mod 262144): B = 44319250 (mod 1207959552), clock 27, endpoint 1579358 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨44319250, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44319250 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 9807 (mod 262144): B = 45194770 (mod 1207959552), clock 27, endpoint 4831670 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨45194770, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45194770 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9841 (mod 262144): B = 45351442 (mod 1207959552), clock 27, endpoint 4848419 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨45351442, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45351442 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 10075 (mod 262144): B = 46429714 (mod 1207959552), clock 27, endpoint 551522 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨46429714, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46429714 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 10255 (mod 262144): B = 47259154 (mod 1207959552), clock 27, endpoint 5052368 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨47259154, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47259154 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10539 (mod 262144): B = 48567826 (mod 1207959552), clock 27, endpoint 576920 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨48567826, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48567826 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 11975 (mod 262144): B = 55184914 (mod 1207959552), clock 27, endpoint 1966565 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨55184914, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55184914 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 12708 (mod 262144): B = 58562578 (mod 1207959552), clock 27, endpoint 2086931 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨58562578, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58562578 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 13043 (mod 262144): B = 60106258 (mod 1207959552), clock 27, endpoint 713981 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨60106258, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60106258 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 13133 (mod 262144): B = 60520978 (mod 1207959552), clock 27, endpoint 239636 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨60520978, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60520978 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 13441 (mod 262144): B = 61940242 (mod 1207959552), clock 27, endpoint 2207297 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨61940242, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61940242 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 14827 (mod 262144): B = 68326930 (mod 1207959552), clock 27, endpoint 811631 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨68326930, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68326930 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 15697 (mod 262144): B = 72335890 (mod 1207959552), clock 27, endpoint 2577755 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨72335890, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72335890 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 16012 (mod 262144): B = 73787410 (mod 1207959552), clock 27, endpoint 876494 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨73787410, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73787410 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 16043 (mod 262144): B = 73930258 (mod 1207959552), clock 27, endpoint 2634572 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨73930258, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73930258 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 17415 (mod 262144): B = 80252434 (mod 1207959552), clock 27, endpoint 8579603 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨80252434, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80252434 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 17495 (mod 262144): B = 80621074 (mod 1207959552), clock 27, endpoint 8619014 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨80621074, 1207959552⟩, 27, [], 27⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80621074 1207959552 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 17615 (mod 262144): B = 81174034 (mod 1207959552), clock 27, endpoint 2892710 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨81174034, 1207959552⟩, 27, [], 27⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81174034 1207959552 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 17903 (mod 262144): B = 82501138 (mod 1207959552), clock 27, endpoint 26460020 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨82501138, 1207959552⟩, 27, [], 27⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82501138 1207959552 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 18652 (mod 262144): B = 85952530 (mod 1207959552), clock 27, endpoint 3062996 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨85952530, 1207959552⟩, 27, [], 27⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85952530 1207959552 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 18755 (mod 262144): B = 86427154 (mod 1207959552), clock 27, endpoint 3079910 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨86427154, 1207959552⟩, 27, [], 27⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86427154 1207959552 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 19061 (mod 262144): B = 87837202 (mod 1207959552), clock 27, endpoint 9390473 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨87837202, 1207959552⟩, 27, [], 27⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87837202 1207959552 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 19072 (mod 262144): B = 87887890 (mod 1207959552), clock 27, endpoint 3131966 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨87887890, 1207959552⟩, 27, [], 27⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87887890 1207959552 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 19079 (mod 262144): B = 87920146 (mod 1207959552), clock 27, endpoint 9399341 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨87920146, 1207959552⟩, 27, [], 27⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87920146 1207959552 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 19268 (mod 262144): B = 88791058 (mod 1207959552), clock 27, endpoint 3164150 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨88791058, 1207959552⟩, 27, [], 27⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88791058 1207959552 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 19313 (mod 262144): B = 88998418 (mod 1207959552), clock 27, endpoint 3171539 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨88998418, 1207959552⟩, 27, [], 27⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88998418 1207959552 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 19869 (mod 262144): B = 91560466 (mod 1207959552), clock 27, endpoint 9788519 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨91560466, 1207959552⟩, 27, [], 27⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91560466 1207959552 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 19921 (mod 262144): B = 91800082 (mod 1207959552), clock 27, endpoint 1090460 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨91800082, 1207959552⟩, 27, [], 27⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91800082 1207959552 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 20055 (mod 262144): B = 92417554 (mod 1207959552), clock 27, endpoint 9880148 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨92417554, 1207959552⟩, 27, [], 27⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92417554 1207959552 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 21463 (mod 262144): B = 98905618 (mod 1207959552), clock 27, endpoint 3524591 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨98905618, 1207959552⟩, 27, [], 27⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98905618 1207959552 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 21663 (mod 262144): B = 99827218 (mod 1207959552), clock 27, endpoint 10672298 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨99827218, 1207959552⟩, 27, [], 27⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99827218 1207959552 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 21839 (mod 262144): B = 100638226 (mod 1207959552), clock 27, endpoint 1195445 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨100638226, 1207959552⟩, 27, [], 27⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100638226 1207959552 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 22196 (mod 262144): B = 102283282 (mod 1207959552), clock 27, endpoint 3644957 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨102283282, 1207959552⟩, 27, [], 27⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102283282 1207959552 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 22253 (mod 262144): B = 102545938 (mod 1207959552), clock 27, endpoint 3654317 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨102545938, 1207959552⟩, 27, [], 27⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102545938 1207959552 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 22509 (mod 262144): B = 103725586 (mod 1207959552), clock 27, endpoint 11089064 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨103725586, 1207959552⟩, 27, [], 27⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103725586 1207959552 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 23195 (mod 262144): B = 106886674 (mod 1207959552), clock 27, endpoint 1269668 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨106886674, 1207959552⟩, 27, [], 27⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106886674 1207959552 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 23223 (mod 262144): B = 107015698 (mod 1207959552), clock 27, endpoint 11440802 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨107015698, 1207959552⟩, 27, [], 27⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107015698 1207959552 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 23561 (mod 262144): B = 108573202 (mod 1207959552), clock 27, endpoint 1289702 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨108573202, 1207959552⟩, 27, [], 27⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108573202 1207959552 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 24863 (mod 262144): B = 114572818 (mod 1207959552), clock 27, endpoint 4082906 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨114572818, 1207959552⟩, 27, [], 27⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114572818 1207959552 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 25015 (mod 262144): B = 115273234 (mod 1207959552), clock 27, endpoint 36970787 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨115273234, 1207959552⟩, 27, [], 27⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115273234 1207959552 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 25028 (mod 262144): B = 115333138 (mod 1207959552), clock 27, endpoint 12330002 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨115333138, 1207959552⟩, 27, [], 27⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115333138 1207959552 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 25975 (mod 262144): B = 119696914 (mod 1207959552), clock 27, endpoint 38389565 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨119696914, 1207959552⟩, 27, [], 27⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119696914 1207959552 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 26219 (mod 262144): B = 120821266 (mod 1207959552), clock 27, endpoint 4305575 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨120821266, 1207959552⟩, 27, [], 27⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120821266 1207959552 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 26561 (mod 262144): B = 122397202 (mod 1207959552), clock 27, endpoint 4361735 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨122397202, 1207959552⟩, 27, [], 27⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122397202 1207959552 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 26667 (mod 262144): B = 122885650 (mod 1207959552), clock 27, endpoint 4379141 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨122885650, 1207959552⟩, 27, [], 27⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122885650 1207959552 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 26786 (mod 262144): B = 123434002 (mod 1207959552), clock 27, endpoint 1466228 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨123434002, 1207959552⟩, 27, [], 27⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123434002 1207959552 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 26863 (mod 262144): B = 123788818 (mod 1207959552), clock 27, endpoint 13233977 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨123788818, 1207959552⟩, 27, [], 27⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123788818 1207959552 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 26948 (mod 262144): B = 124180498 (mod 1207959552), clock 27, endpoint 4425284 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨124180498, 1207959552⟩, 27, [], 27⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124180498 1207959552 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 27153 (mod 262144): B = 125125138 (mod 1207959552), clock 27, endpoint 1486316 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨125125138, 1207959552⟩, 27, [], 27⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125125138 1207959552 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 27409 (mod 262144): B = 126304786 (mod 1207959552), clock 27, endpoint 1500329 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨126304786, 1207959552⟩, 27, [], 27⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126304786 1207959552 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 27652 (mod 262144): B = 127424530 (mod 1207959552), clock 27, endpoint 13622663 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨127424530, 1207959552⟩, 27, [], 27⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127424530 1207959552 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 27671 (mod 262144): B = 127512082 (mod 1207959552), clock 27, endpoint 13632023 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨127512082, 1207959552⟩, 27, [], 27⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127512082 1207959552 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 27886 (mod 262144): B = 128502802 (mod 1207959552), clock 27, endpoint 1526438 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨128502802, 1207959552⟩, 27, [], 27⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128502802 1207959552 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 28023 (mod 262144): B = 129134098 (mod 1207959552), clock 27, endpoint 4601810 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨129134098, 1207959552⟩, 27, [], 27⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129134098 1207959552 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 28452 (mod 262144): B = 131110930 (mod 1207959552), clock 27, endpoint 519140 + 4782969 z. -/
def route78 : Chain :=
  ⟨⟨131110930, 1207959552⟩, 27, [], 27⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131110930 1207959552 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 29163 (mod 262144): B = 134387218 (mod 1207959552), clock 27, endpoint 4789010 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨134387218, 1207959552⟩, 27, [], 27⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134387218 1207959552 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 29597 (mod 262144): B = 136387090 (mod 1207959552), clock 27, endpoint 14580830 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨136387090, 1207959552⟩, 27, [], 27⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136387090 1207959552 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 30055 (mod 262144): B = 138497554 (mod 1207959552), clock 27, endpoint 4935485 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨138497554, 1207959552⟩, 27, [], 27⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138497554 1207959552 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 30780 (mod 262144): B = 141838354 (mod 1207959552), clock 27, endpoint 45490835 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨141838354, 1207959552⟩, 27, [], 27⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141838354 1207959552 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 30837 (mod 262144): B = 142101010 (mod 1207959552), clock 27, endpoint 45575075 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨142101010, 1207959552⟩, 27, [], 27⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142101010 1207959552 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 30891 (mod 262144): B = 142349842 (mod 1207959552), clock 27, endpoint 1690922 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨142349842, 1207959552⟩, 27, [], 27⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142349842 1207959552 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 31081 (mod 262144): B = 143225362 (mod 1207959552), clock 27, endpoint 5103965 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨143225362, 1207959552⟩, 27, [], 27⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143225362 1207959552 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 31172 (mod 262144): B = 143644690 (mod 1207959552), clock 27, endpoint 1706303 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨143644690, 1207959552⟩, 27, [], 27⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143644690 1207959552 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 32095 (mod 262144): B = 147897874 (mod 1207959552), clock 27, endpoint 5270474 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨147897874, 1207959552⟩, 27, [], 27⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147897874 1207959552 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 32433 (mod 262144): B = 149455378 (mod 1207959552), clock 27, endpoint 5325977 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨149455378, 1207959552⟩, 27, [], 27⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149455378 1207959552 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 32885 (mod 262144): B = 151538194 (mod 1207959552), clock 27, endpoint 5400200 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨151538194, 1207959552⟩, 27, [], 27⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151538194 1207959552 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 33041 (mod 262144): B = 152257042 (mod 1207959552), clock 27, endpoint 1808606 + 14348907 z. -/
def route90 : Chain :=
  ⟨⟨152257042, 1207959552⟩, 27, [], 27⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152257042 1207959552 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 33423 (mod 262144): B = 154017298 (mod 1207959552), clock 27, endpoint 16465634 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨154017298, 1207959552⟩, 27, [], 27⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154017298 1207959552 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 33439 (mod 262144): B = 154091026 (mod 1207959552), clock 27, endpoint 49420550 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨154091026, 1207959552⟩, 27, [], 27⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154091026 1207959552 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 34379 (mod 262144): B = 158422546 (mod 1207959552), clock 27, endpoint 16936589 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨158422546, 1207959552⟩, 27, [], 27⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158422546 1207959552 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 34583 (mod 262144): B = 159362578 (mod 1207959552), clock 27, endpoint 5679029 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨159362578, 1207959552⟩, 27, [], 27⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159362578 1207959552 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 34612 (mod 262144): B = 159496210 (mod 1207959552), clock 27, endpoint 17051372 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨159496210, 1207959552⟩, 27, [], 27⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159496210 1207959552 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 34801 (mod 262144): B = 160367122 (mod 1207959552), clock 27, endpoint 17144480 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨160367122, 1207959552⟩, 27, [], 27⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160367122 1207959552 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 35271 (mod 262144): B = 162532882 (mod 1207959552), clock 27, endpoint 5792006 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨162532882, 1207959552⟩, 27, [], 27⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162532882 1207959552 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 35471 (mod 262144): B = 163454482 (mod 1207959552), clock 27, endpoint 52423625 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨163454482, 1207959552⟩, 27, [], 27⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163454482 1207959552 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 35487 (mod 262144): B = 163528210 (mod 1207959552), clock 27, endpoint 5827475 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨163528210, 1207959552⟩, 27, [], 27⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163528210 1207959552 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 35753 (mod 262144): B = 164753938 (mod 1207959552), clock 27, endpoint 1957052 + 14348907 z. -/
def route100 : Chain :=
  ⟨⟨164753938, 1207959552⟩, 27, [], 27⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164753938 1207959552 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 36843 (mod 262144): B = 169776658 (mod 1207959552), clock 27, endpoint 6050144 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨169776658, 1207959552⟩, 27, [], 27⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169776658 1207959552 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 37124 (mod 262144): B = 171071506 (mod 1207959552), clock 27, endpoint 6096287 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨171071506, 1207959552⟩, 27, [], 27⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171071506 1207959552 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 37504 (mod 262144): B = 172822546 (mod 1207959552), clock 27, endpoint 684299 + 4782969 z. -/
def route103 : Chain :=
  ⟨⟨172822546, 1207959552⟩, 27, [], 27⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172822546 1207959552 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 37771 (mod 262144): B = 174052882 (mod 1207959552), clock 27, endpoint 18607592 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨174052882, 1207959552⟩, 27, [], 27⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174052882 1207959552 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 38020 (mod 262144): B = 175200274 (mod 1207959552), clock 27, endpoint 56190773 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨175200274, 1207959552⟩, 27, [], 27⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175200274 1207959552 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 38301 (mod 262144): B = 176495122 (mod 1207959552), clock 27, endpoint 56606060 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨176495122, 1207959552⟩, 27, [], 27⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176495122 1207959552 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 38991 (mod 262144): B = 179674642 (mod 1207959552), clock 27, endpoint 19208603 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨179674642, 1207959552⟩, 27, [], 27⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179674642 1207959552 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 38993 (mod 262144): B = 179683858 (mod 1207959552), clock 27, endpoint 6403196 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨179683858, 1207959552⟩, 27, [], 27⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179683858 1207959552 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 39103 (mod 262144): B = 180190738 (mod 1207959552), clock 27, endpoint 6421259 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨180190738, 1207959552⟩, 27, [], 27⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180190738 1207959552 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 39999 (mod 262144): B = 184319506 (mod 1207959552), clock 27, endpoint 59115521 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨184319506, 1207959552⟩, 27, [], 27⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184319506 1207959552 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 40068 (mod 262144): B = 184637458 (mod 1207959552), clock 27, endpoint 6579722 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨184637458, 1207959552⟩, 27, [], 27⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184637458 1207959552 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 40201 (mod 262144): B = 185250322 (mod 1207959552), clock 27, endpoint 6601562 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨185250322, 1207959552⟩, 27, [], 27⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185250322 1207959552 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 41019 (mod 262144): B = 189019666 (mod 1207959552), clock 27, endpoint 20207657 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨189019666, 1207959552⟩, 27, [], 27⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189019666 1207959552 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 41147 (mod 262144): B = 189609490 (mod 1207959552), clock 27, endpoint 6756905 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨189609490, 1207959552⟩, 27, [], 27⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189609490 1207959552 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 41351 (mod 262144): B = 190549522 (mod 1207959552), clock 27, endpoint 61113629 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨190549522, 1207959552⟩, 27, [], 27⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190549522 1207959552 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 41695 (mod 262144): B = 192134674 (mod 1207959552), clock 27, endpoint 20540675 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨192134674, 1207959552⟩, 27, [], 27⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192134674 1207959552 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 42047 (mod 262144): B = 193756690 (mod 1207959552), clock 27, endpoint 6904694 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨193756690, 1207959552⟩, 27, [], 27⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193756690 1207959552 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 42283 (mod 262144): B = 194844178 (mod 1207959552), clock 27, endpoint 6943448 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨194844178, 1207959552⟩, 27, [], 27⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194844178 1207959552 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 43639 (mod 262144): B = 201092626 (mod 1207959552), clock 27, endpoint 7166117 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨201092626, 1207959552⟩, 27, [], 27⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201092626 1207959552 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 44639 (mod 262144): B = 205700626 (mod 1207959552), clock 27, endpoint 21990980 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨205700626, 1207959552⟩, 27, [], 27⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205700626 1207959552 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 44689 (mod 262144): B = 205931026 (mod 1207959552), clock 27, endpoint 7338539 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨205931026, 1207959552⟩, 27, [], 27⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205931026 1207959552 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 44964 (mod 262144): B = 207198226 (mod 1207959552), clock 27, endpoint 2461232 + 14348907 z. -/
def route122 : Chain :=
  ⟨⟨207198226, 1207959552⟩, 27, [], 27⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207198226 1207959552 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 45135 (mod 262144): B = 207986194 (mod 1207959552), clock 27, endpoint 2470592 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨207986194, 1207959552⟩, 27, [], 27⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207986194 1207959552 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 45220 (mod 262144): B = 208377874 (mod 1207959552), clock 27, endpoint 2475245 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨208377874, 1207959552⟩, 27, [], 27⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208377874 1207959552 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 45508 (mod 262144): B = 209704978 (mod 1207959552), clock 27, endpoint 7473026 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨209704978, 1207959552⟩, 27, [], 27⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209704978 1207959552 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 46257 (mod 262144): B = 213156370 (mod 1207959552), clock 27, endpoint 22788056 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨213156370, 1207959552⟩, 27, [], 27⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213156370 1207959552 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 46559 (mod 262144): B = 214547986 (mod 1207959552), clock 27, endpoint 68810492 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨214547986, 1207959552⟩, 27, [], 27⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214547986 1207959552 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 46567 (mod 262144): B = 214584850 (mod 1207959552), clock 27, endpoint 7646924 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨214584850, 1207959552⟩, 27, [], 27⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214584850 1207959552 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 48607 (mod 262144): B = 223985170 (mod 1207959552), clock 27, endpoint 7981913 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨223985170, 1207959552⟩, 27, [], 27⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223985170 1207959552 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 49159 (mod 262144): B = 226528786 (mod 1207959552), clock 27, endpoint 24217670 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨226528786, 1207959552⟩, 27, [], 27⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226528786 1207959552 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 49340 (mod 262144): B = 227362834 (mod 1207959552), clock 27, endpoint 8102279 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨227362834, 1207959552⟩, 27, [], 27⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227362834 1207959552 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 49796 (mod 262144): B = 229464082 (mod 1207959552), clock 27, endpoint 8177159 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨229464082, 1207959552⟩, 27, [], 27⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229464082 1207959552 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 50063 (mod 262144): B = 230694418 (mod 1207959552), clock 27, endpoint 24663008 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨230694418, 1207959552⟩, 27, [], 27⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230694418 1207959552 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 50244 (mod 262144): B = 231528466 (mod 1207959552), clock 27, endpoint 8250725 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨231528466, 1207959552⟩, 27, [], 27⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231528466 1207959552 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 50852 (mod 262144): B = 234330130 (mod 1207959552), clock 27, endpoint 2783522 + 14348907 z. -/
def route135 : Chain :=
  ⟨⟨234330130, 1207959552⟩, 27, [], 27⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234330130 1207959552 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 51315 (mod 262144): B = 236463634 (mod 1207959552), clock 27, endpoint 8426594 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨236463634, 1207959552⟩, 27, [], 27⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236463634 1207959552 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 51665 (mod 262144): B = 238076434 (mod 1207959552), clock 27, endpoint 8484068 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨238076434, 1207959552⟩, 27, [], 27⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238076434 1207959552 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 51775 (mod 262144): B = 238583314 (mod 1207959552), clock 27, endpoint 8502131 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨238583314, 1207959552⟩, 27, [], 27⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238583314 1207959552 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 51879 (mod 262144): B = 239062546 (mod 1207959552), clock 27, endpoint 25557626 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨239062546, 1207959552⟩, 27, [], 27⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239062546 1207959552 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 52612 (mod 262144): B = 242440210 (mod 1207959552), clock 27, endpoint 25918724 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨242440210, 1207959552⟩, 27, [], 27⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242440210 1207959552 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 52660 (mod 262144): B = 242661394 (mod 1207959552), clock 27, endpoint 2882486 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨242661394, 1207959552⟩, 27, [], 27⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242661394 1207959552 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 52817 (mod 262144): B = 243384850 (mod 1207959552), clock 27, endpoint 26019713 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨243384850, 1207959552⟩, 27, [], 27⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243384850 1207959552 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 53079 (mod 262144): B = 244592146 (mod 1207959552), clock 27, endpoint 26148782 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨244592146, 1207959552⟩, 27, [], 27⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244592146 1207959552 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 53649 (mod 262144): B = 247218706 (mod 1207959552), clock 27, endpoint 2936621 + 14348907 z. -/
def route144 : Chain :=
  ⟨⟨247218706, 1207959552⟩, 27, [], 27⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247218706 1207959552 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 53911 (mod 262144): B = 248426002 (mod 1207959552), clock 27, endpoint 26558651 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨248426002, 1207959552⟩, 27, [], 27⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248426002 1207959552 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 54591 (mod 262144): B = 251559442 (mod 1207959552), clock 27, endpoint 26893640 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨251559442, 1207959552⟩, 27, [], 27⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251559442 1207959552 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 55263 (mod 262144): B = 254656018 (mod 1207959552), clock 27, endpoint 245022185 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨254656018, 1207959552⟩, 27, [], 27⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254656018 1207959552 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 55714 (mod 262144): B = 256734226 (mod 1207959552), clock 27, endpoint 3049652 + 14348907 z. -/
def route148 : Chain :=
  ⟨⟨256734226, 1207959552⟩, 27, [], 27⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256734226 1207959552 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 55719 (mod 262144): B = 256757266 (mod 1207959552), clock 27, endpoint 27449327 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨256757266, 1207959552⟩, 27, [], 27⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256757266 1207959552 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 55763 (mod 262144): B = 256960018 (mod 1207959552), clock 27, endpoint 3052334 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨256960018, 1207959552⟩, 27, [], 27⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256960018 1207959552 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 56171 (mod 262144): B = 258840082 (mod 1207959552), clock 27, endpoint 27671996 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨258840082, 1207959552⟩, 27, [], 27⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258840082 1207959552 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 56527 (mod 262144): B = 260480530 (mod 1207959552), clock 27, endpoint 9282458 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨260480530, 1207959552⟩, 27, [], 27⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260480530 1207959552 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 56804 (mod 262144): B = 261756946 (mod 1207959552), clock 27, endpoint 9327944 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨261756946, 1207959552⟩, 27, [], 27⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261756946 1207959552 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 56885 (mod 262144): B = 262130194 (mod 1207959552), clock 27, endpoint 28023734 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨262130194, 1207959552⟩, 27, [], 27⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262130194 1207959552 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 57908 (mod 262144): B = 266844178 (mod 1207959552), clock 27, endpoint 28527695 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨266844178, 1207959552⟩, 27, [], 27⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266844178 1207959552 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 58817 (mod 262144): B = 271032850 (mod 1207959552), clock 27, endpoint 3219500 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨271032850, 1207959552⟩, 27, [], 27⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271032850 1207959552 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 58997 (mod 262144): B = 271862290 (mod 1207959552), clock 27, endpoint 29064170 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨271862290, 1207959552⟩, 27, [], 27⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271862290 1207959552 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 59471 (mod 262144): B = 274046482 (mod 1207959552), clock 27, endpoint 9765893 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨274046482, 1207959552⟩, 27, [], 27⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274046482 1207959552 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 59687 (mod 262144): B = 275041810 (mod 1207959552), clock 27, endpoint 9801362 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨275041810, 1207959552⟩, 27, [], 27⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275041810 1207959552 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 59911 (mod 262144): B = 276074002 (mod 1207959552), clock 27, endpoint 9838145 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨276074002, 1207959552⟩, 27, [], 27⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276074002 1207959552 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 59935 (mod 262144): B = 276184594 (mod 1207959552), clock 27, endpoint 9842087 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨276184594, 1207959552⟩, 27, [], 27⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276184594 1207959552 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 60124 (mod 262144): B = 277055506 (mod 1207959552), clock 27, endpoint 3291041 + 14348907 z. -/
def route162 : Chain :=
  ⟨⟨277055506, 1207959552⟩, 27, [], 27⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277055506 1207959552 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 60363 (mod 262144): B = 278156818 (mod 1207959552), clock 27, endpoint 9912368 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨278156818, 1207959552⟩, 27, [], 27⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278156818 1207959552 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 60471 (mod 262144): B = 278654482 (mod 1207959552), clock 27, endpoint 29790308 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨278654482, 1207959552⟩, 27, [], 27⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278654482 1207959552 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 60815 (mod 262144): B = 280239634 (mod 1207959552), clock 27, endpoint 9986591 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨280239634, 1207959552⟩, 27, [], 27⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280239634 1207959552 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 61043 (mod 262144): B = 281290258 (mod 1207959552), clock 27, endpoint 10024031 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨281290258, 1207959552⟩, 27, [], 27⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281290258 1207959552 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 61108 (mod 262144): B = 281589778 (mod 1207959552), clock 27, endpoint 10034705 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨281589778, 1207959552⟩, 27, [], 27⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281589778 1207959552 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 61151 (mod 262144): B = 281787922 (mod 1207959552), clock 27, endpoint 30125297 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨281787922, 1207959552⟩, 27, [], 27⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281787922 1207959552 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 61599 (mod 262144): B = 283852306 (mod 1207959552), clock 27, endpoint 30345995 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨283852306, 1207959552⟩, 27, [], 27⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283852306 1207959552 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 61785 (mod 262144): B = 284709394 (mod 1207959552), clock 27, endpoint 3381959 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨284709394, 1207959552⟩, 27, [], 27⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284709394 1207959552 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 62279 (mod 262144): B = 286985746 (mod 1207959552), clock 27, endpoint 30680984 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨286985746, 1207959552⟩, 27, [], 27⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286985746 1207959552 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 62507 (mod 262144): B = 288036370 (mod 1207959552), clock 27, endpoint 30793304 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨288036370, 1207959552⟩, 27, [], 27⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288036370 1207959552 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 63031 (mod 262144): B = 290450962 (mod 1207959552), clock 27, endpoint 31051442 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨290450962, 1207959552⟩, 27, [], 27⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290450962 1207959552 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 63121 (mod 262144): B = 290865682 (mod 1207959552), clock 27, endpoint 1151696 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨290865682, 1207959552⟩, 27, [], 27⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290865682 1207959552 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 63863 (mod 262144): B = 294284818 (mod 1207959552), clock 27, endpoint 31461311 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨294284818, 1207959552⟩, 27, [], 27⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294284818 1207959552 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 64087 (mod 262144): B = 295317010 (mod 1207959552), clock 27, endpoint 31571660 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨295317010, 1207959552⟩, 27, [], 27⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295317010 1207959552 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 64095 (mod 262144): B = 295353874 (mod 1207959552), clock 27, endpoint 31575602 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨295353874, 1207959552⟩, 27, [], 27⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295353874 1207959552 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 64720 (mod 262144): B = 298233874 (mod 1207959552), clock 27, endpoint 10627832 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨298233874, 1207959552⟩, 27, [], 27⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298233874 1207959552 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 64785 (mod 262144): B = 298533394 (mod 1207959552), clock 27, endpoint 10638506 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨298533394, 1207959552⟩, 27, [], 27⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298533394 1207959552 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 64839 (mod 262144): B = 298782226 (mod 1207959552), clock 27, endpoint 31942118 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨298782226, 1207959552⟩, 27, [], 27⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298782226 1207959552 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 65163 (mod 262144): B = 300275218 (mod 1207959552), clock 27, endpoint 32101730 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨300275218, 1207959552⟩, 27, [], 27⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300275218 1207959552 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 65579 (mod 262144): B = 302192146 (mod 1207959552), clock 27, endpoint 10768889 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨302192146, 1207959552⟩, 27, [], 27⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302192146 1207959552 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 65876 (mod 262144): B = 303560722 (mod 1207959552), clock 27, endpoint 32452976 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨303560722, 1207959552⟩, 27, [], 27⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303560722 1207959552 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 66471 (mod 262144): B = 306302482 (mod 1207959552), clock 27, endpoint 10915364 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨306302482, 1207959552⟩, 27, [], 27⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306302482 1207959552 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 66923 (mod 262144): B = 308385298 (mod 1207959552), clock 27, endpoint 10989587 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨308385298, 1207959552⟩, 27, [], 27⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308385298 1207959552 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 67151 (mod 262144): B = 309435922 (mod 1207959552), clock 27, endpoint 11027027 + 43046721 z. -/
def route186 : Chain :=
  ⟨⟨309435922, 1207959552⟩, 27, [], 27⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309435922 1207959552 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 67307 (mod 262144): B = 310154770 (mod 1207959552), clock 27, endpoint 3684215 + 14348907 z. -/
def route187 : Chain :=
  ⟨⟨310154770, 1207959552⟩, 27, [], 27⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310154770 1207959552 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 68079 (mod 262144): B = 313712146 (mod 1207959552), clock 27, endpoint 33538241 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨313712146, 1207959552⟩, 27, [], 27⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313712146 1207959552 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 68668 (mod 262144): B = 316426258 (mod 1207959552), clock 27, endpoint 33828401 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨316426258, 1207959552⟩, 27, [], 27⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316426258 1207959552 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 68683 (mod 262144): B = 316495378 (mod 1207959552), clock 27, endpoint 33835790 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨316495378, 1207959552⟩, 27, [], 27⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316495378 1207959552 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 69268 (mod 262144): B = 319191058 (mod 1207959552), clock 27, endpoint 34123979 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨319191058, 1207959552⟩, 27, [], 27⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319191058 1207959552 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 70343 (mod 262144): B = 324144658 (mod 1207959552), clock 27, endpoint 11551187 + 43046721 z. -/
def route192 : Chain :=
  ⟨⟨324144658, 1207959552⟩, 27, [], 27⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324144658 1207959552 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 70628 (mod 262144): B = 325457938 (mod 1207959552), clock 27, endpoint 34793957 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨325457938, 1207959552⟩, 27, [], 27⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325457938 1207959552 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 71809 (mod 262144): B = 330899986 (mod 1207959552), clock 27, endpoint 11791919 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨330899986, 1207959552⟩, 27, [], 27⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330899986 1207959552 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 71843 (mod 262144): B = 331056658 (mod 1207959552), clock 27, endpoint 1310834 + 4782969 z. -/
def route195 : Chain :=
  ⟨⟨331056658, 1207959552⟩, 27, [], 27⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331056658 1207959552 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 72731 (mod 262144): B = 335148562 (mod 1207959552), clock 27, endpoint 3981107 + 14348907 z. -/
def route196 : Chain :=
  ⟨⟨335148562, 1207959552⟩, 27, [], 27⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335148562 1207959552 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 73359 (mod 262144): B = 338042386 (mod 1207959552), clock 27, endpoint 36139331 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨338042386, 1207959552⟩, 27, [], 27⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338042386 1207959552 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 73367 (mod 262144): B = 338079250 (mod 1207959552), clock 27, endpoint 36143273 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨338079250, 1207959552⟩, 27, [], 27⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338079250 1207959552 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 73495 (mod 262144): B = 338669074 (mod 1207959552), clock 27, endpoint 12068777 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨338669074, 1207959552⟩, 27, [], 27⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338669074 1207959552 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 73540 (mod 262144): B = 338876434 (mod 1207959552), clock 27, endpoint 12076166 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨338876434, 1207959552⟩, 27, [], 27⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338876434 1207959552 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 73585 (mod 262144): B = 339083794 (mod 1207959552), clock 27, endpoint 108751997 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨339083794, 1207959552⟩, 27, [], 27⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339083794 1207959552 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 74363 (mod 262144): B = 342668818 (mod 1207959552), clock 27, endpoint 36633932 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨342668818, 1207959552⟩, 27, [], 27⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342668818 1207959552 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 74725 (mod 262144): B = 344336914 (mod 1207959552), clock 27, endpoint 12270755 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨344336914, 1207959552⟩, 27, [], 27⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344336914 1207959552 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 75348 (mod 262144): B = 347207698 (mod 1207959552), clock 27, endpoint 12373058 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨347207698, 1207959552⟩, 27, [], 27⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347207698 1207959552 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 75529 (mod 262144): B = 348041746 (mod 1207959552), clock 27, endpoint 37208342 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨348041746, 1207959552⟩, 27, [], 27⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348041746 1207959552 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 75627 (mod 262144): B = 348493330 (mod 1207959552), clock 27, endpoint 37256618 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨348493330, 1207959552⟩, 27, [], 27⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348493330 1207959552 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 75828 (mod 262144): B = 349419538 (mod 1207959552), clock 27, endpoint 37355636 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨349419538, 1207959552⟩, 27, [], 27⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349419538 1207959552 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 77123 (mod 262144): B = 355386898 (mod 1207959552), clock 27, endpoint 12664532 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨355386898, 1207959552⟩, 27, [], 27⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355386898 1207959552 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 77764 (mod 262144): B = 358340626 (mod 1207959552), clock 27, endpoint 4256597 + 14348907 z. -/
def route209 : Chain :=
  ⟨⟨358340626, 1207959552⟩, 27, [], 27⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358340626 1207959552 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 78015 (mod 262144): B = 359497234 (mod 1207959552), clock 27, endpoint 12811007 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨359497234, 1207959552⟩, 27, [], 27⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359497234 1207959552 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 79644 (mod 262144): B = 367003666 (mod 1207959552), clock 27, endpoint 13078505 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨367003666, 1207959552⟩, 27, [], 27⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367003666 1207959552 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 80035 (mod 262144): B = 368805394 (mod 1207959552), clock 27, endpoint 4380905 + 14348907 z. -/
def route212 : Chain :=
  ⟨⟨368805394, 1207959552⟩, 27, [], 27⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368805394 1207959552 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 80219 (mod 262144): B = 369653266 (mod 1207959552), clock 27, endpoint 4390976 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨369653266, 1207959552⟩, 27, [], 27⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369653266 1207959552 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 80512 (mod 262144): B = 371003410 (mod 1207959552), clock 27, endpoint 4407014 + 14348907 z. -/
def route214 : Chain :=
  ⟨⟨371003410, 1207959552⟩, 27, [], 27⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371003410 1207959552 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 80624 (mod 262144): B = 371519506 (mod 1207959552), clock 27, endpoint 13239431 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨371519506, 1207959552⟩, 27, [], 27⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371519506 1207959552 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 81159 (mod 262144): B = 373984786 (mod 1207959552), clock 27, endpoint 119945549 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨373984786, 1207959552⟩, 27, [], 27⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373984786 1207959552 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 81673 (mod 262144): B = 376353298 (mod 1207959552), clock 27, endpoint 4470563 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨376353298, 1207959552⟩, 27, [], 27⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376353298 1207959552 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 81796 (mod 262144): B = 376920082 (mod 1207959552), clock 27, endpoint 40295657 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨376920082, 1207959552⟩, 27, [], 27⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376920082 1207959552 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 82165 (mod 262144): B = 378620434 (mod 1207959552), clock 27, endpoint 40477436 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨378620434, 1207959552⟩, 27, [], 27⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378620434 1207959552 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 82279 (mod 262144): B = 379145746 (mod 1207959552), clock 27, endpoint 40533596 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨379145746, 1207959552⟩, 27, [], 27⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379145746 1207959552 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 82596 (mod 262144): B = 380606482 (mod 1207959552), clock 27, endpoint 13563254 + 43046721 z. -/
def route221 : Chain :=
  ⟨⟨380606482, 1207959552⟩, 27, [], 27⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380606482 1207959552 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 82812 (mod 262144): B = 381601810 (mod 1207959552), clock 27, endpoint 13598723 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨381601810, 1207959552⟩, 27, [], 27⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381601810 1207959552 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 83152 (mod 262144): B = 383168530 (mod 1207959552), clock 27, endpoint 40963664 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨383168530, 1207959552⟩, 27, [], 27⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383168530 1207959552 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 83159 (mod 262144): B = 383200786 (mod 1207959552), clock 27, endpoint 40967111 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨383200786, 1207959552⟩, 27, [], 27⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383200786 1207959552 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 83188 (mod 262144): B = 383334418 (mod 1207959552), clock 27, endpoint 4553489 + 14348907 z. -/
def route225 : Chain :=
  ⟨⟨383334418, 1207959552⟩, 27, [], 27⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383334418 1207959552 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 83435 (mod 262144): B = 384472594 (mod 1207959552), clock 27, endpoint 13701026 + 43046721 z. -/
def route226 : Chain :=
  ⟨⟨384472594, 1207959552⟩, 27, [], 27⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384472594 1207959552 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 83652 (mod 262144): B = 385472530 (mod 1207959552), clock 27, endpoint 4578887 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨385472530, 1207959552⟩, 27, [], 27⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385472530 1207959552 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 83775 (mod 262144): B = 386039314 (mod 1207959552), clock 27, endpoint 41270573 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨386039314, 1207959552⟩, 27, [], 27⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386039314 1207959552 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 85479 (mod 262144): B = 393891346 (mod 1207959552), clock 27, endpoint 14036672 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨393891346, 1207959552⟩, 27, [], 27⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393891346 1207959552 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 86027 (mod 262144): B = 396416530 (mod 1207959552), clock 27, endpoint 42379976 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨396416530, 1207959552⟩, 27, [], 27⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396416530 1207959552 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 86479 (mod 262144): B = 398499346 (mod 1207959552), clock 27, endpoint 42602645 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨398499346, 1207959552⟩, 27, [], 27⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398499346 1207959552 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 86703 (mod 262144): B = 399531538 (mod 1207959552), clock 27, endpoint 42712994 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨399531538, 1207959552⟩, 27, [], 27⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399531538 1207959552 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 86941 (mod 262144): B = 400628242 (mod 1207959552), clock 27, endpoint 14276747 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨400628242, 1207959552⟩, 27, [], 27⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400628242 1207959552 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 87115 (mod 262144): B = 401430034 (mod 1207959552), clock 27, endpoint 128747873 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨401430034, 1207959552⟩, 27, [], 27⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401430034 1207959552 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 87191 (mod 262144): B = 401780242 (mod 1207959552), clock 27, endpoint 128860193 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨401780242, 1207959552⟩, 27, [], 27⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401780242 1207959552 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 87275 (mod 262144): B = 402167314 (mod 1207959552), clock 27, endpoint 128984339 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨402167314, 1207959552⟩, 27, [], 27⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402167314 1207959552 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 87383 (mod 262144): B = 402664978 (mod 1207959552), clock 27, endpoint 43047983 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨402664978, 1207959552⟩, 27, [], 27⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402664978 1207959552 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 87940 (mod 262144): B = 405231634 (mod 1207959552), clock 27, endpoint 4813598 + 14348907 z. -/
def route238 : Chain :=
  ⟨⟨405231634, 1207959552⟩, 27, [], 27⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405231634 1207959552 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 88320 (mod 262144): B = 406982674 (mod 1207959552), clock 27, endpoint 14503193 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨406982674, 1207959552⟩, 27, [], 27⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406982674 1207959552 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 88747 (mod 262144): B = 408950290 (mod 1207959552), clock 27, endpoint 43719932 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨408950290, 1207959552⟩, 27, [], 27⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408950290 1207959552 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 89303 (mod 262144): B = 411512338 (mod 1207959552), clock 27, endpoint 131981501 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨411512338, 1207959552⟩, 27, [], 27⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411512338 1207959552 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 89919 (mod 262144): B = 414350866 (mod 1207959552), clock 27, endpoint 4921922 + 14348907 z. -/
def route242 : Chain :=
  ⟨⟨414350866, 1207959552⟩, 27, [], 27⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414350866 1207959552 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 91060 (mod 262144): B = 419608594 (mod 1207959552), clock 27, endpoint 44859386 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨419608594, 1207959552⟩, 27, [], 27⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419608594 1207959552 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 91396 (mod 262144): B = 421156882 (mod 1207959552), clock 27, endpoint 135074729 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨421156882, 1207959552⟩, 27, [], 27⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421156882 1207959552 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 91527 (mod 262144): B = 421760530 (mod 1207959552), clock 27, endpoint 45089444 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨421760530, 1207959552⟩, 27, [], 27⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421760530 1207959552 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 91868 (mod 262144): B = 423331858 (mod 1207959552), clock 27, endpoint 15085811 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨423331858, 1207959552⟩, 27, [], 27⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423331858 1207959552 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 92145 (mod 262144): B = 424608274 (mod 1207959552), clock 27, endpoint 15131297 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨424608274, 1207959552⟩, 27, [], 27⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424608274 1207959552 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 92587 (mod 262144): B = 426645010 (mod 1207959552), clock 27, endpoint 45611633 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨426645010, 1207959552⟩, 27, [], 27⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426645010 1207959552 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 92695 (mod 262144): B = 427142674 (mod 1207959552), clock 27, endpoint 136994510 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨427142674, 1207959552⟩, 27, [], 27⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427142674 1207959552 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 95471 (mod 262144): B = 439934482 (mod 1207959552), clock 27, endpoint 47032379 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨439934482, 1207959552⟩, 27, [], 27⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439934482 1207959552 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 95932 (mod 262144): B = 442058770 (mod 1207959552), clock 27, endpoint 15753161 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨442058770, 1207959552⟩, 27, [], 27⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442058770 1207959552 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 96779 (mod 262144): B = 445961746 (mod 1207959552), clock 27, endpoint 15892247 + 43046721 z. -/
def route252 : Chain :=
  ⟨⟨445961746, 1207959552⟩, 27, [], 27⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445961746 1207959552 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 96897 (mod 262144): B = 446505490 (mod 1207959552), clock 27, endpoint 15911624 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨446505490, 1207959552⟩, 27, [], 27⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446505490 1207959552 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 97231 (mod 262144): B = 448044562 (mod 1207959552), clock 27, endpoint 15966470 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨448044562, 1207959552⟩, 27, [], 27⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448044562 1207959552 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 97615 (mod 262144): B = 449814034 (mod 1207959552), clock 27, endpoint 5343176 + 14348907 z. -/
def route255 : Chain :=
  ⟨⟨449814034, 1207959552⟩, 27, [], 27⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449814034 1207959552 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 97844 (mod 262144): B = 450869266 (mod 1207959552), clock 27, endpoint 48201392 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨450869266, 1207959552⟩, 27, [], 27⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450869266 1207959552 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 97863 (mod 262144): B = 450956818 (mod 1207959552), clock 27, endpoint 48210752 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨450956818, 1207959552⟩, 27, [], 27⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450956818 1207959552 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 97920 (mod 262144): B = 451219474 (mod 1207959552), clock 27, endpoint 5359871 + 14348907 z. -/
def route258 : Chain :=
  ⟨⟨451219474, 1207959552⟩, 27, [], 27⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451219474 1207959552 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 98087 (mod 262144): B = 451989010 (mod 1207959552), clock 27, endpoint 48321101 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨451989010, 1207959552⟩, 27, [], 27⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451989010 1207959552 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 98193 (mod 262144): B = 452477458 (mod 1207959552), clock 27, endpoint 1791605 + 4782969 z. -/
def route260 : Chain :=
  ⟨⟨452477458, 1207959552⟩, 27, [], 27⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452477458 1207959552 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 98363 (mod 262144): B = 453260818 (mod 1207959552), clock 27, endpoint 16152356 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨453260818, 1207959552⟩, 27, [], 27⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453260818 1207959552 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 98971 (mod 262144): B = 456062482 (mod 1207959552), clock 27, endpoint 5417399 + 14348907 z. -/
def route262 : Chain :=
  ⟨⟨456062482, 1207959552⟩, 27, [], 27⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456062482 1207959552 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 99081 (mod 262144): B = 456569362 (mod 1207959552), clock 27, endpoint 5423420 + 14348907 z. -/
def route263 : Chain :=
  ⟨⟨456569362, 1207959552⟩, 27, [], 27⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456569362 1207959552 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 99271 (mod 262144): B = 457444882 (mod 1207959552), clock 27, endpoint 16301459 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨457444882, 1207959552⟩, 27, [], 27⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457444882 1207959552 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 100171 (mod 262144): B = 461592082 (mod 1207959552), clock 27, endpoint 16449248 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨461592082, 1207959552⟩, 27, [], 27⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461592082 1207959552 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 100547 (mod 262144): B = 463324690 (mod 1207959552), clock 27, endpoint 5503664 + 14348907 z. -/
def route266 : Chain :=
  ⟨⟨463324690, 1207959552⟩, 27, [], 27⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463324690 1207959552 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 100651 (mod 262144): B = 463803922 (mod 1207959552), clock 27, endpoint 16528070 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨463803922, 1207959552⟩, 27, [], 27⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463803922 1207959552 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 100765 (mod 262144): B = 464329234 (mod 1207959552), clock 27, endpoint 49640366 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨464329234, 1207959552⟩, 27, [], 27⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464329234 1207959552 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 101197 (mod 262144): B = 466319890 (mod 1207959552), clock 27, endpoint 1846415 + 4782969 z. -/
def route269 : Chain :=
  ⟨⟨466319890, 1207959552⟩, 27, [], 27⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466319890 1207959552 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 101869 (mod 262144): B = 469416466 (mod 1207959552), clock 27, endpoint 16728077 + 43046721 z. -/
def route270 : Chain :=
  ⟨⟨469416466, 1207959552⟩, 27, [], 27⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469416466 1207959552 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 102276 (mod 262144): B = 471291922 (mod 1207959552), clock 27, endpoint 16794911 + 43046721 z. -/
def route271 : Chain :=
  ⟨⟨471291922, 1207959552⟩, 27, [], 27⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471291922 1207959552 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 102311 (mod 262144): B = 471453202 (mod 1207959552), clock 27, endpoint 50401973 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨471453202, 1207959552⟩, 27, [], 27⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471453202 1207959552 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 103339 (mod 262144): B = 476190226 (mod 1207959552), clock 27, endpoint 16969466 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨476190226, 1207959552⟩, 27, [], 27⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476190226 1207959552 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 103455 (mod 262144): B = 476724754 (mod 1207959552), clock 27, endpoint 50965544 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨476724754, 1207959552⟩, 27, [], 27⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476724754 1207959552 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 103552 (mod 262144): B = 477171730 (mod 1207959552), clock 27, endpoint 5668148 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨477171730, 1207959552⟩, 27, [], 27⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477171730 1207959552 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 103632 (mod 262144): B = 477540370 (mod 1207959552), clock 27, endpoint 17017580 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨477540370, 1207959552⟩, 27, [], 27⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477540370 1207959552 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 104004 (mod 262144): B = 479254546 (mod 1207959552), clock 27, endpoint 5692889 + 14348907 z. -/
def route277 : Chain :=
  ⟨⟨479254546, 1207959552⟩, 27, [], 27⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479254546 1207959552 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 104231 (mod 262144): B = 480300562 (mod 1207959552), clock 27, endpoint 154043471 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨480300562, 1207959552⟩, 27, [], 27⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480300562 1207959552 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 104255 (mod 262144): B = 480411154 (mod 1207959552), clock 27, endpoint 17119883 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨480411154, 1207959552⟩, 27, [], 27⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480411154 1207959552 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 105935 (mod 262144): B = 488152594 (mod 1207959552), clock 27, endpoint 52187267 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨488152594, 1207959552⟩, 27, [], 27⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488152594 1207959552 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 106129 (mod 262144): B = 489046546 (mod 1207959552), clock 27, endpoint 5809205 + 14348907 z. -/
def route281 : Chain :=
  ⟨⟨489046546, 1207959552⟩, 27, [], 27⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489046546 1207959552 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 106659 (mod 262144): B = 491488786 (mod 1207959552), clock 27, endpoint 1946072 + 4782969 z. -/
def route282 : Chain :=
  ⟨⟨491488786, 1207959552⟩, 27, [], 27⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491488786 1207959552 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 106967 (mod 262144): B = 492908050 (mod 1207959552), clock 27, endpoint 17565221 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨492908050, 1207959552⟩, 27, [], 27⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492908050 1207959552 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 107175 (mod 262144): B = 493866514 (mod 1207959552), clock 27, endpoint 158394386 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨493866514, 1207959552⟩, 27, [], 27⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493866514 1207959552 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 108348 (mod 262144): B = 499271698 (mod 1207959552), clock 27, endpoint 53375984 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨499271698, 1207959552⟩, 27, [], 27⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499271698 1207959552 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 108866 (mod 262144): B = 501658642 (mod 1207959552), clock 27, endpoint 5959019 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨501658642, 1207959552⟩, 27, [], 27⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501658642 1207959552 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 108871 (mod 262144): B = 501681682 (mod 1207959552), clock 27, endpoint 53633630 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨501681682, 1207959552⟩, 27, [], 27⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501681682 1207959552 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 108881 (mod 262144): B = 501727762 (mod 1207959552), clock 27, endpoint 17879519 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨501727762, 1207959552⟩, 27, [], 27⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501727762 1207959552 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 109223 (mod 262144): B = 503303698 (mod 1207959552), clock 27, endpoint 17935679 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨503303698, 1207959552⟩, 27, [], 27⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503303698 1207959552 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 109323 (mod 262144): B = 503764498 (mod 1207959552), clock 27, endpoint 53856299 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨503764498, 1207959552⟩, 27, [], 27⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503764498 1207959552 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 109557 (mod 262144): B = 504842770 (mod 1207959552), clock 27, endpoint 17990525 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨504842770, 1207959552⟩, 27, [], 27⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504842770 1207959552 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 109599 (mod 262144): B = 505036306 (mod 1207959552), clock 27, endpoint 5999141 + 14348907 z. -/
def route292 : Chain :=
  ⟨⟨505036306, 1207959552⟩, 27, [], 27⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505036306 1207959552 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 109709 (mod 262144): B = 505543186 (mod 1207959552), clock 27, endpoint 6005162 + 14348907 z. -/
def route293 : Chain :=
  ⟨⟨505543186, 1207959552⟩, 27, [], 27⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505543186 1207959552 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 109956 (mod 262144): B = 506681362 (mod 1207959552), clock 27, endpoint 18056045 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨506681362, 1207959552⟩, 27, [], 27⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506681362 1207959552 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 110033 (mod 262144): B = 507036178 (mod 1207959552), clock 27, endpoint 18068690 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨507036178, 1207959552⟩, 27, [], 27⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507036178 1207959552 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 110516 (mod 262144): B = 509261842 (mod 1207959552), clock 27, endpoint 54444008 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨509261842, 1207959552⟩, 27, [], 27⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509261842 1207959552 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 110619 (mod 262144): B = 509736466 (mod 1207959552), clock 27, endpoint 18164918 + 43046721 z. -/
def route297 : Chain :=
  ⟨⟨509736466, 1207959552⟩, 27, [], 27⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509736466 1207959552 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 111127 (mod 262144): B = 512077330 (mod 1207959552), clock 27, endpoint 492705038 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨512077330, 1207959552⟩, 27, [], 27⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512077330 1207959552 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 111473 (mod 262144): B = 513671698 (mod 1207959552), clock 27, endpoint 54915455 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨513671698, 1207959552⟩, 27, [], 27⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513671698 1207959552 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 111935 (mod 262144): B = 515800594 (mod 1207959552), clock 27, endpoint 18381017 + 43046721 z. -/
def route300 : Chain :=
  ⟨⟨515800594, 1207959552⟩, 27, [], 27⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515800594 1207959552 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 112452 (mod 262144): B = 518182930 (mod 1207959552), clock 27, endpoint 18465914 + 43046721 z. -/
def route301 : Chain :=
  ⟨⟨518182930, 1207959552⟩, 27, [], 27⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518182930 1207959552 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 112587 (mod 262144): B = 518805010 (mod 1207959552), clock 27, endpoint 55464245 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨518805010, 1207959552⟩, 27, [], 27⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518805010 1207959552 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 112791 (mod 262144): B = 519745042 (mod 1207959552), clock 27, endpoint 55564742 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨519745042, 1207959552⟩, 27, [], 27⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519745042 1207959552 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 113417 (mod 262144): B = 522629650 (mod 1207959552), clock 27, endpoint 18624377 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨522629650, 1207959552⟩, 27, [], 27⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522629650 1207959552 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 113637 (mod 262144): B = 523643410 (mod 1207959552), clock 27, endpoint 18660503 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨523643410, 1207959552⟩, 27, [], 27⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523643410 1207959552 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 113743 (mod 262144): B = 524131858 (mod 1207959552), clock 27, endpoint 18677909 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨524131858, 1207959552⟩, 27, [], 27⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524131858 1207959552 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 113851 (mod 262144): B = 524629522 (mod 1207959552), clock 27, endpoint 56086931 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨524629522, 1207959552⟩, 27, [], 27⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524629522 1207959552 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 114132 (mod 262144): B = 525924370 (mod 1207959552), clock 27, endpoint 56225360 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨525924370, 1207959552⟩, 27, [], 27⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525924370 1207959552 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 115329 (mod 262144): B = 531440146 (mod 1207959552), clock 27, endpoint 56815040 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨531440146, 1207959552⟩, 27, [], 27⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531440146 1207959552 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 115879 (mod 262144): B = 533974546 (mod 1207959552), clock 27, endpoint 513773867 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨533974546, 1207959552⟩, 27, [], 27⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533974546 1207959552 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 116343 (mod 262144): B = 536112658 (mod 1207959552), clock 27, endpoint 57314567 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨536112658, 1207959552⟩, 27, [], 27⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536112658 1207959552 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 117583 (mod 262144): B = 541826578 (mod 1207959552), clock 27, endpoint 173776286 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨541826578, 1207959552⟩, 27, [], 27⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541826578 1207959552 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 117591 (mod 262144): B = 541863442 (mod 1207959552), clock 27, endpoint 19309790 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨541863442, 1207959552⟩, 27, [], 27⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541863442 1207959552 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 118027 (mod 262144): B = 543872530 (mod 1207959552), clock 27, endpoint 174432467 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨543872530, 1207959552⟩, 27, [], 27⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543872530 1207959552 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 118491 (mod 262144): B = 546010642 (mod 1207959552), clock 27, endpoint 19457579 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨546010642, 1207959552⟩, 27, [], 27⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546010642 1207959552 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 118495 (mod 262144): B = 546029074 (mod 1207959552), clock 27, endpoint 19458236 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨546029074, 1207959552⟩, 27, [], 27⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546029074 1207959552 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 119147 (mod 262144): B = 549033490 (mod 1207959552), clock 27, endpoint 58695902 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨549033490, 1207959552⟩, 27, [], 27⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549033490 1207959552 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 119989 (mod 262144): B = 552913426 (mod 1207959552), clock 27, endpoint 59110697 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨552913426, 1207959552⟩, 27, [], 27⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552913426 1207959552 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 120183 (mod 262144): B = 553807378 (mod 1207959552), clock 27, endpoint 59206268 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨553807378, 1207959552⟩, 27, [], 27⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553807378 1207959552 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 120227 (mod 262144): B = 554010130 (mod 1207959552), clock 27, endpoint 6580883 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨554010130, 1207959552⟩, 27, [], 27⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554010130 1207959552 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 121383 (mod 262144): B = 559336978 (mod 1207959552), clock 27, endpoint 59797424 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨559336978, 1207959552⟩, 27, [], 27⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559336978 1207959552 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 121439 (mod 262144): B = 559595026 (mod 1207959552), clock 27, endpoint 19941671 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨559595026, 1207959552⟩, 27, [], 27⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559595026 1207959552 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 121488 (mod 262144): B = 559820818 (mod 1207959552), clock 27, endpoint 19949717 + 43046721 z. -/
def route323 : Chain :=
  ⟨⟨559820818, 1207959552⟩, 27, [], 27⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559820818 1207959552 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 121724 (mod 262144): B = 560908306 (mod 1207959552), clock 27, endpoint 19988471 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨560908306, 1207959552⟩, 27, [], 27⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560908306 1207959552 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 121767 (mod 262144): B = 561106450 (mod 1207959552), clock 27, endpoint 59986595 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨561106450, 1207959552⟩, 27, [], 27⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561106450 1207959552 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 122215 (mod 262144): B = 563170834 (mod 1207959552), clock 27, endpoint 60207293 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨563170834, 1207959552⟩, 27, [], 27⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563170834 1207959552 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 122347 (mod 262144): B = 563779090 (mod 1207959552), clock 27, endpoint 20090774 + 43046721 z. -/
def route327 : Chain :=
  ⟨⟨563779090, 1207959552⟩, 27, [], 27⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563779090 1207959552 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 123153 (mod 262144): B = 567493138 (mod 1207959552), clock 27, endpoint 20223128 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨567493138, 1207959552⟩, 27, [], 27⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567493138 1207959552 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 123537 (mod 262144): B = 569262610 (mod 1207959552), clock 27, endpoint 6762062 + 14348907 z. -/
def route329 : Chain :=
  ⟨⟨569262610, 1207959552⟩, 27, [], 27⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569262610 1207959552 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 123652 (mod 262144): B = 569792530 (mod 1207959552), clock 27, endpoint 60915203 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨569792530, 1207959552⟩, 27, [], 27⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569792530 1207959552 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 123831 (mod 262144): B = 570617362 (mod 1207959552), clock 27, endpoint 183010151 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨570617362, 1207959552⟩, 27, [], 27⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570617362 1207959552 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 123935 (mod 262144): B = 571096594 (mod 1207959552), clock 27, endpoint 20351540 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨571096594, 1207959552⟩, 27, [], 27⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571096594 1207959552 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 124045 (mod 262144): B = 571603474 (mod 1207959552), clock 27, endpoint 20369603 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨571603474, 1207959552⟩, 27, [], 27⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571603474 1207959552 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 124061 (mod 262144): B = 571677202 (mod 1207959552), clock 27, endpoint 61116689 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨571677202, 1207959552⟩, 27, [], 27⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571677202 1207959552 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 124098 (mod 262144): B = 571847698 (mod 1207959552), clock 27, endpoint 20378306 + 43046721 z. -/
def route335 : Chain :=
  ⟨⟨571847698, 1207959552⟩, 27, [], 27⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571847698 1207959552 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 125617 (mod 262144): B = 578847250 (mod 1207959552), clock 27, endpoint 20627741 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨578847250, 1207959552⟩, 27, [], 27⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578847250 1207959552 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 125865 (mod 262144): B = 579990034 (mod 1207959552), clock 27, endpoint 20668466 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨579990034, 1207959552⟩, 27, [], 27⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579990034 1207959552 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 126069 (mod 262144): B = 580930066 (mod 1207959552), clock 27, endpoint 20701964 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨580930066, 1207959552⟩, 27, [], 27⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580930066 1207959552 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 126815 (mod 262144): B = 584367634 (mod 1207959552), clock 27, endpoint 62473394 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨584367634, 1207959552⟩, 27, [], 27⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584367634 1207959552 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 128219 (mod 262144): B = 590837266 (mod 1207959552), clock 27, endpoint 21055016 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨590837266, 1207959552⟩, 27, [], 27⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590837266 1207959552 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 128395 (mod 262144): B = 591648274 (mod 1207959552), clock 27, endpoint 63251750 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨591648274, 1207959552⟩, 27, [], 27⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591648274 1207959552 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 128671 (mod 262144): B = 592920082 (mod 1207959552), clock 27, endpoint 21129239 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨592920082, 1207959552⟩, 27, [], 27⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592920082 1207959552 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 129051 (mod 262144): B = 594671122 (mod 1207959552), clock 27, endpoint 2354627 + 4782969 z. -/
def route343 : Chain :=
  ⟨⟨594671122, 1207959552⟩, 27, [], 27⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594671122 1207959552 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 129284 (mod 262144): B = 595744786 (mod 1207959552), clock 27, endpoint 63689699 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨595744786, 1207959552⟩, 27, [], 27⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595744786 1207959552 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 129579 (mod 262144): B = 597104146 (mod 1207959552), clock 27, endpoint 21278342 + 43046721 z. -/
def route345 : Chain :=
  ⟨⟨597104146, 1207959552⟩, 27, [], 27⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597104146 1207959552 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 129620 (mod 262144): B = 597293074 (mod 1207959552), clock 27, endpoint 191565668 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨597293074, 1207959552⟩, 27, [], 27⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597293074 1207959552 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 130244 (mod 262144): B = 600168466 (mod 1207959552), clock 27, endpoint 7129181 + 14348907 z. -/
def route347 : Chain :=
  ⟨⟨600168466, 1207959552⟩, 27, [], 27⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600168466 1207959552 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 130403 (mod 262144): B = 600901138 (mod 1207959552), clock 27, endpoint 7137884 + 14348907 z. -/
def route348 : Chain :=
  ⟨⟨600901138, 1207959552⟩, 27, [], 27⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600901138 1207959552 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 130479 (mod 262144): B = 601251346 (mod 1207959552), clock 27, endpoint 21426131 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨601251346, 1207959552⟩, 27, [], 27⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601251346 1207959552 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 130711 (mod 262144): B = 602320402 (mod 1207959552), clock 27, endpoint 21464228 + 43046721 z. -/
def route350 : Chain :=
  ⟨⟨602320402, 1207959552⟩, 27, [], 27⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602320402 1207959552 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 130715 (mod 262144): B = 602338834 (mod 1207959552), clock 27, endpoint 21464885 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨602338834, 1207959552⟩, 27, [], 27⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602338834 1207959552 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 130923 (mod 262144): B = 603297298 (mod 1207959552), clock 27, endpoint 193491362 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨603297298, 1207959552⟩, 27, [], 27⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603297298 1207959552 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 130935 (mod 262144): B = 603352594 (mod 1207959552), clock 27, endpoint 21501011 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨603352594, 1207959552⟩, 27, [], 27⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603352594 1207959552 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 131873 (mod 262144): B = 607674898 (mod 1207959552), clock 27, endpoint 2406116 + 4782969 z. -/
def route354 : Chain :=
  ⟨⟨607674898, 1207959552⟩, 27, [], 27⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607674898 1207959552 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 132167 (mod 262144): B = 609029650 (mod 1207959552), clock 27, endpoint 65109953 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨609029650, 1207959552⟩, 27, [], 27⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609029650 1207959552 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 132177 (mod 262144): B = 609075730 (mod 1207959552), clock 27, endpoint 21704960 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨609075730, 1207959552⟩, 27, [], 27⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609075730 1207959552 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 132619 (mod 262144): B = 611112466 (mod 1207959552), clock 27, endpoint 65332622 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨611112466, 1207959552⟩, 27, [], 27⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611112466 1207959552 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 132971 (mod 262144): B = 612734482 (mod 1207959552), clock 27, endpoint 21835343 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨612734482, 1207959552⟩, 27, [], 27⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612734482 1207959552 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 133252 (mod 262144): B = 614029330 (mod 1207959552), clock 27, endpoint 21881486 + 43046721 z. -/
def route359 : Chain :=
  ⟨⟨614029330, 1207959552⟩, 27, [], 27⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614029330 1207959552 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 134539 (mod 262144): B = 619959826 (mod 1207959552), clock 27, endpoint 198835418 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨619959826, 1207959552⟩, 27, [], 27⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619959826 1207959552 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 134898 (mod 262144): B = 621614098 (mod 1207959552), clock 27, endpoint 7383926 + 14348907 z. -/
def route361 : Chain :=
  ⟨⟨621614098, 1207959552⟩, 27, [], 27⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621614098 1207959552 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 135231 (mod 262144): B = 623148562 (mod 1207959552), clock 27, endpoint 22206458 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨623148562, 1207959552⟩, 27, [], 27⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623148562 1207959552 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 135809 (mod 262144): B = 625811986 (mod 1207959552), clock 27, endpoint 22301372 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨625811986, 1207959552⟩, 27, [], 27⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625811986 1207959552 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 135888 (mod 262144): B = 626176018 (mod 1207959552), clock 27, endpoint 7438115 + 14348907 z. -/
def route364 : Chain :=
  ⟨⟨626176018, 1207959552⟩, 27, [], 27⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626176018 1207959552 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 136017 (mod 262144): B = 626770450 (mod 1207959552), clock 27, endpoint 201019745 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨626770450, 1207959552⟩, 27, [], 27⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626770450 1207959552 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 136029 (mod 262144): B = 626825746 (mod 1207959552), clock 27, endpoint 22337498 + 43046721 z. -/
def route366 : Chain :=
  ⟨⟨626825746, 1207959552⟩, 27, [], 27⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626825746 1207959552 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 137495 (mod 262144): B = 633581074 (mod 1207959552), clock 27, endpoint 22578230 + 43046721 z. -/
def route367 : Chain :=
  ⟨⟨633581074, 1207959552⟩, 27, [], 27⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633581074 1207959552 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 138038 (mod 262144): B = 636083218 (mod 1207959552), clock 27, endpoint 7555799 + 14348907 z. -/
def route368 : Chain :=
  ⟨⟨636083218, 1207959552⟩, 27, [], 27⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636083218 1207959552 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 138737 (mod 262144): B = 639304210 (mod 1207959552), clock 27, endpoint 22782179 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨639304210, 1207959552⟩, 27, [], 27⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639304210 1207959552 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 139179 (mod 262144): B = 641340946 (mod 1207959552), clock 27, endpoint 68564279 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨641340946, 1207959552⟩, 27, [], 27⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641340946 1207959552 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 139815 (mod 262144): B = 644271634 (mod 1207959552), clock 27, endpoint 206632775 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨644271634, 1207959552⟩, 27, [], 27⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644271634 1207959552 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 140964 (mod 262144): B = 649566226 (mod 1207959552), clock 27, endpoint 23147876 + 43046721 z. -/
def route372 : Chain :=
  ⟨⟨649566226, 1207959552⟩, 27, [], 27⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649566226 1207959552 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 142123 (mod 262144): B = 654906898 (mod 1207959552), clock 27, endpoint 70014584 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨654906898, 1207959552⟩, 27, [], 27⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654906898 1207959552 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 142404 (mod 262144): B = 656201746 (mod 1207959552), clock 27, endpoint 70153013 + 129140163 z. -/
def route374 : Chain :=
  ⟨⟨656201746, 1207959552⟩, 27, [], 27⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656201746 1207959552 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 142524 (mod 262144): B = 656754706 (mod 1207959552), clock 27, endpoint 23404043 + 43046721 z. -/
def route375 : Chain :=
  ⟨⟨656754706, 1207959552⟩, 27, [], 27⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656754706 1207959552 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 142619 (mod 262144): B = 657192466 (mod 1207959552), clock 27, endpoint 7806548 + 14348907 z. -/
def route376 : Chain :=
  ⟨⟨657192466, 1207959552⟩, 27, [], 27⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657192466 1207959552 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 142805 (mod 262144): B = 658049554 (mod 1207959552), clock 27, endpoint 23450186 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨658049554, 1207959552⟩, 27, [], 27⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658049554 1207959552 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 142871 (mod 262144): B = 658353682 (mod 1207959552), clock 27, endpoint 70383071 + 129140163 z. -/
def route378 : Chain :=
  ⟨⟨658353682, 1207959552⟩, 27, [], 27⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658353682 1207959552 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 144043 (mod 262144): B = 663754258 (mod 1207959552), clock 27, endpoint 212881304 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨663754258, 1207959552⟩, 27, [], 27⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663754258 1207959552 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 144159 (mod 262144): B = 664288786 (mod 1207959552), clock 27, endpoint 71017580 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨664288786, 1207959552⟩, 27, [], 27⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664288786 1207959552 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 145673 (mod 262144): B = 671265298 (mod 1207959552), clock 27, endpoint 7973714 + 14348907 z. -/
def route381 : Chain :=
  ⟨⟨671265298, 1207959552⟩, 27, [], 27⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671265298 1207959552 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 145847 (mod 262144): B = 672067090 (mod 1207959552), clock 27, endpoint 215547419 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨672067090, 1207959552⟩, 27, [], 27⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672067090 1207959552 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 146091 (mod 262144): B = 673191442 (mod 1207959552), clock 27, endpoint 23989781 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨673191442, 1207959552⟩, 27, [], 27⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673191442 1207959552 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 146287 (mod 262144): B = 674094610 (mod 1207959552), clock 27, endpoint 72065897 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨674094610, 1207959552⟩, 27, [], 27⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674094610 1207959552 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 146444 (mod 262144): B = 674818066 (mod 1207959552), clock 27, endpoint 24047747 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨674818066, 1207959552⟩, 27, [], 27⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674818066 1207959552 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 147476 (mod 262144): B = 679573522 (mod 1207959552), clock 27, endpoint 72651635 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨679573522, 1207959552⟩, 27, [], 27⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679573522 1207959552 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 147543 (mod 262144): B = 679882258 (mod 1207959552), clock 27, endpoint 654161771 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨679882258, 1207959552⟩, 27, [], 27⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679882258 1207959552 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 147713 (mod 262144): B = 680665618 (mod 1207959552), clock 27, endpoint 8085377 + 14348907 z. -/
def route388 : Chain :=
  ⟨⟨680665618, 1207959552⟩, 27, [], 27⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680665618 1207959552 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 147793 (mod 262144): B = 681034258 (mod 1207959552), clock 27, endpoint 24269267 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨681034258, 1207959552⟩, 27, [], 27⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681034258 1207959552 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 147847 (mod 262144): B = 681283090 (mod 1207959552), clock 27, endpoint 72834401 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨681283090, 1207959552⟩, 27, [], 27⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681283090 1207959552 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 148284 (mod 262144): B = 683296786 (mod 1207959552), clock 27, endpoint 73049681 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨683296786, 1207959552⟩, 27, [], 27⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683296786 1207959552 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 148335 (mod 262144): B = 683531794 (mod 1207959552), clock 27, endpoint 219224414 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨683531794, 1207959552⟩, 27, [], 27⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683531794 1207959552 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 148461 (mod 262144): B = 684112402 (mod 1207959552), clock 27, endpoint 24378959 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨684112402, 1207959552⟩, 27, [], 27⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684112402 1207959552 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 148689 (mod 262144): B = 685163026 (mod 1207959552), clock 27, endpoint 24416399 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨685163026, 1207959552⟩, 27, [], 27⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685163026 1207959552 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 149265 (mod 262144): B = 687817234 (mod 1207959552), clock 27, endpoint 73532954 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨687817234, 1207959552⟩, 27, [], 27⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687817234 1207959552 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 149289 (mod 262144): B = 687927826 (mod 1207959552), clock 27, endpoint 8171642 + 14348907 z. -/
def route396 : Chain :=
  ⟨⟨687927826, 1207959552⟩, 27, [], 27⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687927826 1207959552 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 149365 (mod 262144): B = 688278034 (mod 1207959552), clock 27, endpoint 24527405 + 43046721 z. -/
def route397 : Chain :=
  ⟨⟨688278034, 1207959552⟩, 27, [], 27⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688278034 1207959552 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 149455 (mod 262144): B = 688692754 (mod 1207959552), clock 27, endpoint 73626551 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨688692754, 1207959552⟩, 27, [], 27⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688692754 1207959552 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 149564 (mod 262144): B = 689195026 (mod 1207959552), clock 27, endpoint 73680248 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨689195026, 1207959552⟩, 27, [], 27⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689195026 1207959552 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 149988 (mod 262144): B = 691148818 (mod 1207959552), clock 27, endpoint 24629708 + 43046721 z. -/
def route400 : Chain :=
  ⟨⟨691148818, 1207959552⟩, 27, [], 27⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691148818 1207959552 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 150236 (mod 262144): B = 692291602 (mod 1207959552), clock 27, endpoint 24670433 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨692291602, 1207959552⟩, 27, [], 27⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692291602 1207959552 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 150307 (mod 262144): B = 692618770 (mod 1207959552), clock 27, endpoint 2742455 + 4782969 z. -/
def route402 : Chain :=
  ⟨⟨692618770, 1207959552⟩, 27, [], 27⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692618770 1207959552 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 150668 (mod 262144): B = 694282258 (mod 1207959552), clock 27, endpoint 24741371 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨694282258, 1207959552⟩, 27, [], 27⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694282258 1207959552 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 150719 (mod 262144): B = 694517266 (mod 1207959552), clock 27, endpoint 74249237 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨694517266, 1207959552⟩, 27, [], 27⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694517266 1207959552 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 150957 (mod 262144): B = 695613970 (mod 1207959552), clock 27, endpoint 24788828 + 43046721 z. -/
def route405 : Chain :=
  ⟨⟨695613970, 1207959552⟩, 27, [], 27⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695613970 1207959552 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 151153 (mod 262144): B = 696517138 (mod 1207959552), clock 27, endpoint 74463038 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨696517138, 1207959552⟩, 27, [], 27⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696517138 1207959552 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 151767 (mod 262144): B = 699346450 (mod 1207959552), clock 27, endpoint 74765513 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨699346450, 1207959552⟩, 27, [], 27⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699346450 1207959552 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 151967 (mod 262144): B = 700268050 (mod 1207959552), clock 27, endpoint 24954680 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨700268050, 1207959552⟩, 27, [], 27⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700268050 1207959552 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 152075 (mod 262144): B = 700765714 (mod 1207959552), clock 27, endpoint 74917244 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨700765714, 1207959552⟩, 27, [], 27⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700765714 1207959552 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 152523 (mod 262144): B = 702830098 (mod 1207959552), clock 27, endpoint 75137942 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨702830098, 1207959552⟩, 27, [], 27⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702830098 1207959552 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 152655 (mod 262144): B = 703438354 (mod 1207959552), clock 27, endpoint 25067657 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨703438354, 1207959552⟩, 27, [], 27⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703438354 1207959552 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 152747 (mod 262144): B = 703862290 (mod 1207959552), clock 27, endpoint 677234621 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨703862290, 1207959552⟩, 27, [], 27⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703862290 1207959552 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 153332 (mod 262144): B = 706557970 (mod 1207959552), clock 27, endpoint 8392943 + 14348907 z. -/
def route413 : Chain :=
  ⟨⟨706557970, 1207959552⟩, 27, [], 27⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706557970 1207959552 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 153431 (mod 262144): B = 707014162 (mod 1207959552), clock 27, endpoint 75585251 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨707014162, 1207959552⟩, 27, [], 27⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707014162 1207959552 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 153540 (mod 262144): B = 707516434 (mod 1207959552), clock 27, endpoint 8404328 + 14348907 z. -/
def route415 : Chain :=
  ⟨⟨707516434, 1207959552⟩, 27, [], 27⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707516434 1207959552 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 154255 (mod 262144): B = 710811154 (mod 1207959552), clock 27, endpoint 75991178 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨710811154, 1207959552⟩, 27, [], 27⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710811154 1207959552 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 155196 (mod 262144): B = 715147282 (mod 1207959552), clock 27, endpoint 25484915 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨715147282, 1207959552⟩, 27, [], 27⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715147282 1207959552 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 155409 (mod 262144): B = 716128786 (mod 1207959552), clock 27, endpoint 8506631 + 14348907 z. -/
def route418 : Chain :=
  ⟨⟨716128786, 1207959552⟩, 27, [], 27⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716128786 1207959552 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 155444 (mod 262144): B = 716290066 (mod 1207959552), clock 27, endpoint 76576916 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨716290066, 1207959552⟩, 27, [], 27⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716290066 1207959552 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 155911 (mod 262144): B = 718442002 (mod 1207959552), clock 27, endpoint 691262768 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨718442002, 1207959552⟩, 27, [], 27⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718442002 1207959552 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 156191 (mod 262144): B = 719732242 (mod 1207959552), clock 27, endpoint 8549435 + 14348907 z. -/
def route421 : Chain :=
  ⟨⟨719732242, 1207959552⟩, 27, [], 27⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719732242 1207959552 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 156301 (mod 262144): B = 720239122 (mod 1207959552), clock 27, endpoint 8555456 + 14348907 z. -/
def route422 : Chain :=
  ⟨⟨720239122, 1207959552⟩, 27, [], 27⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720239122 1207959552 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 156503 (mod 262144): B = 721169938 (mod 1207959552), clock 27, endpoint 25699538 + 43046721 z. -/
def route423 : Chain :=
  ⟨⟨721169938, 1207959552⟩, 27, [], 27⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721169938 1207959552 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 156548 (mod 262144): B = 721377298 (mod 1207959552), clock 27, endpoint 25706927 + 43046721 z. -/
def route424 : Chain :=
  ⟨⟨721377298, 1207959552⟩, 27, [], 27⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721377298 1207959552 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 156895 (mod 262144): B = 722976274 (mod 1207959552), clock 27, endpoint 77291723 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨722976274, 1207959552⟩, 27, [], 27⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722976274 1207959552 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 156955 (mod 262144): B = 723252754 (mod 1207959552), clock 27, endpoint 25773761 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨723252754, 1207959552⟩, 27, [], 27⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723252754 1207959552 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 157419 (mod 262144): B = 725390866 (mod 1207959552), clock 27, endpoint 25849955 + 43046721 z. -/
def route427 : Chain :=
  ⟨⟨725390866, 1207959552⟩, 27, [], 27⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725390866 1207959552 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 157608 (mod 262144): B = 726261778 (mod 1207959552), clock 27, endpoint 8626997 + 14348907 z. -/
def route428 : Chain :=
  ⟨⟨726261778, 1207959552⟩, 27, [], 27⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726261778 1207959552 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 158012 (mod 262144): B = 728123410 (mod 1207959552), clock 27, endpoint 77841992 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨728123410, 1207959552⟩, 27, [], 27⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728123410 1207959552 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 158527 (mod 262144): B = 730496530 (mod 1207959552), clock 27, endpoint 26031899 + 43046721 z. -/
def route430 : Chain :=
  ⟨⟨730496530, 1207959552⟩, 27, [], 27⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730496530 1207959552 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 158635 (mod 262144): B = 730994194 (mod 1207959552), clock 27, endpoint 78148901 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨730994194, 1207959552⟩, 27, [], 27⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730994194 1207959552 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 158703 (mod 262144): B = 731307538 (mod 1207959552), clock 27, endpoint 78182399 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨731307538, 1207959552⟩, 27, [], 27⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731307538 1207959552 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 159083 (mod 262144): B = 733058578 (mod 1207959552), clock 27, endpoint 78369599 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨733058578, 1207959552⟩, 27, [], 27⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733058578 1207959552 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 160009 (mod 262144): B = 737325586 (mod 1207959552), clock 27, endpoint 26275259 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨737325586, 1207959552⟩, 27, [], 27⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737325586 1207959552 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 160221 (mod 262144): B = 738302482 (mod 1207959552), clock 27, endpoint 26310071 + 43046721 z. -/
def route435 : Chain :=
  ⟨⟨738302482, 1207959552⟩, 27, [], 27⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738302482 1207959552 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 160791 (mod 262144): B = 740929042 (mod 1207959552), clock 27, endpoint 26403671 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨740929042, 1207959552⟩, 27, [], 27⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740929042 1207959552 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 161119 (mod 262144): B = 742440466 (mod 1207959552), clock 27, endpoint 79372595 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨742440466, 1207959552⟩, 27, [], 27⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742440466 1207959552 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 161231 (mod 262144): B = 742956562 (mod 1207959552), clock 27, endpoint 238283309 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨742956562, 1207959552⟩, 27, [], 27⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742956562 1207959552 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 161579 (mod 262144): B = 744560146 (mod 1207959552), clock 27, endpoint 79599206 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨744560146, 1207959552⟩, 27, [], 27⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744560146 1207959552 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 161781 (mod 262144): B = 745490962 (mod 1207959552), clock 27, endpoint 79698716 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨745490962, 1207959552⟩, 27, [], 27⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745490962 1207959552 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 161809 (mod 262144): B = 745619986 (mod 1207959552), clock 27, endpoint 26570837 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨745619986, 1207959552⟩, 27, [], 27⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745619986 1207959552 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 161860 (mod 262144): B = 745854994 (mod 1207959552), clock 27, endpoint 79737635 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨745854994, 1207959552⟩, 27, [], 27⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745854994 1207959552 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 161876 (mod 262144): B = 745928722 (mod 1207959552), clock 27, endpoint 79745516 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨745928722, 1207959552⟩, 27, [], 27⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745928722 1207959552 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 162375 (mod 262144): B = 748228114 (mod 1207959552), clock 27, endpoint 26663780 + 43046721 z. -/
def route444 : Chain :=
  ⟨⟨748228114, 1207959552⟩, 27, [], 27⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748228114 1207959552 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 163039 (mod 262144): B = 751287826 (mod 1207959552), clock 27, endpoint 240955337 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨751287826, 1207959552⟩, 27, [], 27⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751287826 1207959552 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 163279 (mod 262144): B = 752393746 (mod 1207959552), clock 27, endpoint 26812226 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨752393746, 1207959552⟩, 27, [], 27⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752393746 1207959552 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 164529 (mod 262144): B = 758153746 (mod 1207959552), clock 27, endpoint 27017489 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨758153746, 1207959552⟩, 27, [], 27⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758153746 1207959552 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 164847 (mod 262144): B = 759619090 (mod 1207959552), clock 27, endpoint 243627365 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨759619090, 1207959552⟩, 27, [], 27⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759619090 1207959552 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 164916 (mod 262144): B = 759937042 (mod 1207959552), clock 27, endpoint 27081038 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨759937042, 1207959552⟩, 27, [], 27⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759937042 1207959552 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 165812 (mod 262144): B = 764065810 (mod 1207959552), clock 27, endpoint 245053532 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨764065810, 1207959552⟩, 27, [], 27⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764065810 1207959552 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 165820 (mod 262144): B = 764102674 (mod 1207959552), clock 27, endpoint 27229484 + 43046721 z. -/
def route451 : Chain :=
  ⟨⟨764102674, 1207959552⟩, 27, [], 27⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764102674 1207959552 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 166716 (mod 262144): B = 768231442 (mod 1207959552), clock 27, endpoint 246389546 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨768231442, 1207959552⟩, 27, [], 27⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768231442 1207959552 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 167076 (mod 262144): B = 769890322 (mod 1207959552), clock 27, endpoint 82307198 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨769890322, 1207959552⟩, 27, [], 27⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769890322 1207959552 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 167508 (mod 262144): B = 771880978 (mod 1207959552), clock 27, endpoint 82520012 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨771880978, 1207959552⟩, 27, [], 27⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771880978 1207959552 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 167860 (mod 262144): B = 773502994 (mod 1207959552), clock 27, endpoint 27564473 + 43046721 z. -/
def route455 : Chain :=
  ⟨⟨773502994, 1207959552⟩, 27, [], 27⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773502994 1207959552 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 168065 (mod 262144): B = 774447634 (mod 1207959552), clock 27, endpoint 9199379 + 14348907 z. -/
def route456 : Chain :=
  ⟨⟨774447634, 1207959552⟩, 27, [], 27⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774447634 1207959552 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 168964 (mod 262144): B = 778590226 (mod 1207959552), clock 27, endpoint 83237282 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨778590226, 1207959552⟩, 27, [], 27⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778590226 1207959552 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 168969 (mod 262144): B = 778613266 (mod 1207959552), clock 27, endpoint 9248861 + 14348907 z. -/
def route458 : Chain :=
  ⟨⟨778613266, 1207959552⟩, 27, [], 27⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778613266 1207959552 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 170123 (mod 262144): B = 783930898 (mod 1207959552), clock 27, endpoint 251424722 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨783930898, 1207959552⟩, 27, [], 27⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783930898 1207959552 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 170967 (mod 262144): B = 787820050 (mod 1207959552), clock 27, endpoint 28074674 + 43046721 z. -/
def route460 : Chain :=
  ⟨⟨787820050, 1207959552⟩, 27, [], 27⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787820050 1207959552 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 171089 (mod 262144): B = 788382226 (mod 1207959552), clock 27, endpoint 28094708 + 43046721 z. -/
def route461 : Chain :=
  ⟨⟨788382226, 1207959552⟩, 27, [], 27⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788382226 1207959552 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 171195 (mod 262144): B = 788870674 (mod 1207959552), clock 27, endpoint 28112114 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨788870674, 1207959552⟩, 27, [], 27⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788870674 1207959552 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 171476 (mod 262144): B = 790165522 (mod 1207959552), clock 27, endpoint 28158257 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨790165522, 1207959552⟩, 27, [], 27⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790165522 1207959552 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 171639 (mod 262144): B = 790916626 (mod 1207959552), clock 27, endpoint 253665209 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨790916626, 1207959552⟩, 27, [], 27⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790916626 1207959552 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 171785 (mod 262144): B = 791589394 (mod 1207959552), clock 27, endpoint 28208999 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨791589394, 1207959552⟩, 27, [], 27⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791589394 1207959552 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 172059 (mod 262144): B = 792851986 (mod 1207959552), clock 27, endpoint 9417998 + 14348907 z. -/
def route466 : Chain :=
  ⟨⟨792851986, 1207959552⟩, 27, [], 27⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792851986 1207959552 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 172707 (mod 262144): B = 795837970 (mod 1207959552), clock 27, endpoint 9453467 + 14348907 z. -/
def route467 : Chain :=
  ⟨⟨795837970, 1207959552⟩, 27, [], 27⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795837970 1207959552 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 172927 (mod 262144): B = 796851730 (mod 1207959552), clock 27, endpoint 9465509 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨796851730, 1207959552⟩, 27, [], 27⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796851730 1207959552 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 173220 (mod 262144): B = 798201874 (mod 1207959552), clock 27, endpoint 9481547 + 14348907 z. -/
def route469 : Chain :=
  ⟨⟨798201874, 1207959552⟩, 27, [], 27⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798201874 1207959552 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 173343 (mod 262144): B = 798768658 (mod 1207959552), clock 27, endpoint 85394513 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨798768658, 1207959552⟩, 27, [], 27⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798768658 1207959552 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 173379 (mod 262144): B = 798934546 (mod 1207959552), clock 27, endpoint 9490250 + 14348907 z. -/
def route471 : Chain :=
  ⟨⟨798934546, 1207959552⟩, 27, [], 27⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798934546 1207959552 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 173508 (mod 262144): B = 799528978 (mod 1207959552), clock 27, endpoint 256427390 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨799528978, 1207959552⟩, 27, [], 27⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799528978 1207959552 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 173591 (mod 262144): B = 799911442 (mod 1207959552), clock 27, endpoint 256550051 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨799911442, 1207959552⟩, 27, [], 27⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799911442 1207959552 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 173660 (mod 262144): B = 800229394 (mod 1207959552), clock 27, endpoint 9505631 + 14348907 z. -/
def route474 : Chain :=
  ⟨⟨800229394, 1207959552⟩, 27, [], 27⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800229394 1207959552 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 173687 (mod 262144): B = 800353810 (mod 1207959552), clock 27, endpoint 28521326 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨800353810, 1207959552⟩, 27, [], 27⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800353810 1207959552 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 173964 (mod 262144): B = 801630226 (mod 1207959552), clock 27, endpoint 28566812 + 43046721 z. -/
def route476 : Chain :=
  ⟨⟨801630226, 1207959552⟩, 27, [], 27⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801630226 1207959552 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 175199 (mod 262144): B = 807321106 (mod 1207959552), clock 27, endpoint 9589871 + 14348907 z. -/
def route477 : Chain :=
  ⟨⟨807321106, 1207959552⟩, 27, [], 27⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807321106 1207959552 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 175328 (mod 262144): B = 807915538 (mod 1207959552), clock 27, endpoint 28790795 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨807915538, 1207959552⟩, 27, [], 27⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807915538 1207959552 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 175505 (mod 262144): B = 808731154 (mod 1207959552), clock 27, endpoint 86459582 + 129140163 z. -/
def route479 : Chain :=
  ⟨⟨808731154, 1207959552⟩, 27, [], 27⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808731154 1207959552 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 175691 (mod 262144): B = 809588242 (mod 1207959552), clock 27, endpoint 86551208 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨809588242, 1207959552⟩, 27, [], 27⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809588242 1207959552 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 175703 (mod 262144): B = 809643538 (mod 1207959552), clock 27, endpoint 259671359 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨809643538, 1207959552⟩, 27, [], 27⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809643538 1207959552 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 176784 (mod 262144): B = 814624786 (mod 1207959552), clock 27, endpoint 87089654 + 129140163 z. -/
def route482 : Chain :=
  ⟨⟨814624786, 1207959552⟩, 27, [], 27⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814624786 1207959552 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 177588 (mod 262144): B = 818329618 (mod 1207959552), clock 27, endpoint 29161910 + 43046721 z. -/
def route483 : Chain :=
  ⟨⟨818329618, 1207959552⟩, 27, [], 27⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818329618 1207959552 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 177739 (mod 262144): B = 819025426 (mod 1207959552), clock 27, endpoint 262680347 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨819025426, 1207959552⟩, 27, [], 27⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819025426 1207959552 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 178871 (mod 262144): B = 824241682 (mod 1207959552), clock 27, endpoint 264353321 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨824241682, 1207959552⟩, 27, [], 27⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824241682 1207959552 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 179111 (mod 262144): B = 825347602 (mod 1207959552), clock 27, endpoint 29412002 + 43046721 z. -/
def route486 : Chain :=
  ⟨⟨825347602, 1207959552⟩, 27, [], 27⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825347602 1207959552 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 179487 (mod 262144): B = 827080210 (mod 1207959552), clock 27, endpoint 9824582 + 14348907 z. -/
def route487 : Chain :=
  ⟨⟨827080210, 1207959552⟩, 27, [], 27⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827080210 1207959552 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 179620 (mod 262144): B = 827693074 (mod 1207959552), clock 27, endpoint 29495585 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨827693074, 1207959552⟩, 27, [], 27⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827693074 1207959552 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 179671 (mod 262144): B = 827928082 (mod 1207959552), clock 27, endpoint 88511879 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨827928082, 1207959552⟩, 27, [], 27⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827928082 1207959552 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 180239 (mod 262144): B = 830545426 (mod 1207959552), clock 27, endpoint 29597231 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨830545426, 1207959552⟩, 27, [], 27⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830545426 1207959552 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 180404 (mod 262144): B = 831305746 (mod 1207959552), clock 27, endpoint 88872977 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨831305746, 1207959552⟩, 27, [], 27⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831305746 1207959552 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 180703 (mod 262144): B = 832683538 (mod 1207959552), clock 27, endpoint 29673425 + 43046721 z. -/
def route492 : Chain :=
  ⟨⟨832683538, 1207959552⟩, 27, [], 27⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 832683538 1207959552 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 180871 (mod 262144): B = 833457682 (mod 1207959552), clock 27, endpoint 89103035 + 129140163 z. -/
def route493 : Chain :=
  ⟨⟨833457682, 1207959552⟩, 27, [], 27⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833457682 1207959552 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 181436 (mod 262144): B = 836061202 (mod 1207959552), clock 27, endpoint 29793791 + 43046721 z. -/
def route494 : Chain :=
  ⟨⟨836061202, 1207959552⟩, 27, [], 27⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836061202 1207959552 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 181649 (mod 262144): B = 837042706 (mod 1207959552), clock 27, endpoint 9942923 + 14348907 z. -/
def route495 : Chain :=
  ⟨⟨837042706, 1207959552⟩, 27, [], 27⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837042706 1207959552 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 183511 (mod 262144): B = 845622802 (mod 1207959552), clock 27, endpoint 90403580 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨845622802, 1207959552⟩, 27, [], 27⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845622802 1207959552 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 184592 (mod 262144): B = 850604050 (mod 1207959552), clock 27, endpoint 30312038 + 43046721 z. -/
def route497 : Chain :=
  ⟨⟨850604050, 1207959552⟩, 27, [], 27⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850604050 1207959552 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 185329 (mod 262144): B = 854000146 (mod 1207959552), clock 27, endpoint 30433061 + 43046721 z. -/
def route498 : Chain :=
  ⟨⟨854000146, 1207959552⟩, 27, [], 27⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854000146 1207959552 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 185431 (mod 262144): B = 854470162 (mod 1207959552), clock 27, endpoint 274048292 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨854470162, 1207959552⟩, 27, [], 27⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854470162 1207959552 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 186223 (mod 262144): B = 858119698 (mod 1207959552), clock 27, endpoint 91739594 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨858119698, 1207959552⟩, 27, [], 27⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858119698 1207959552 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 187012 (mod 262144): B = 861755410 (mod 1207959552), clock 27, endpoint 10236476 + 14348907 z. -/
def route501 : Chain :=
  ⟨⟨861755410, 1207959552⟩, 27, [], 27⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861755410 1207959552 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 187263 (mod 262144): B = 862912018 (mod 1207959552), clock 27, endpoint 30750644 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨862912018, 1207959552⟩, 27, [], 27⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862912018 1207959552 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 187479 (mod 262144): B = 863907346 (mod 1207959552), clock 27, endpoint 30786113 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨863907346, 1207959552⟩, 27, [], 27⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863907346 1207959552 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 187655 (mod 262144): B = 864718354 (mod 1207959552), clock 27, endpoint 92445041 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨864718354, 1207959552⟩, 27, [], 27⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864718354 1207959552 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 187727 (mod 262144): B = 865050130 (mod 1207959552), clock 27, endpoint 30826838 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨865050130, 1207959552⟩, 27, [], 27⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 865050130 1207959552 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 188559 (mod 262144): B = 868883986 (mod 1207959552), clock 27, endpoint 92890379 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨868883986, 1207959552⟩, 27, [], 27⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868883986 1207959552 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 188900 (mod 262144): B = 870455314 (mod 1207959552), clock 27, endpoint 31019456 + 43046721 z. -/
def route507 : Chain :=
  ⟨⟨870455314, 1207959552⟩, 27, [], 27⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870455314 1207959552 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 188991 (mod 262144): B = 870874642 (mod 1207959552), clock 27, endpoint 10344800 + 14348907 z. -/
def route508 : Chain :=
  ⟨⟨870874642, 1207959552⟩, 27, [], 27⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870874642 1207959552 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 189083 (mod 262144): B = 871298578 (mod 1207959552), clock 27, endpoint 31049507 + 43046721 z. -/
def route509 : Chain :=
  ⟨⟨871298578, 1207959552⟩, 27, [], 27⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871298578 1207959552 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 189249 (mod 262144): B = 872063506 (mod 1207959552), clock 27, endpoint 31076765 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨872063506, 1207959552⟩, 27, [], 27⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872063506 1207959552 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 189391 (mod 262144): B = 872717842 (mod 1207959552), clock 27, endpoint 93300248 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨872717842, 1207959552⟩, 27, [], 27⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872717842 1207959552 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 189467 (mod 262144): B = 873068050 (mod 1207959552), clock 27, endpoint 10370855 + 14348907 z. -/
def route512 : Chain :=
  ⟨⟨873068050, 1207959552⟩, 27, [], 27⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873068050 1207959552 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 189991 (mod 262144): B = 875482642 (mod 1207959552), clock 27, endpoint 93595826 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨875482642, 1207959552⟩, 27, [], 27⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875482642 1207959552 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 190643 (mod 262144): B = 878487058 (mod 1207959552), clock 27, endpoint 31305674 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨878487058, 1207959552⟩, 27, [], 27⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878487058 1207959552 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 190879 (mod 262144): B = 879574546 (mod 1207959552), clock 27, endpoint 31344428 + 43046721 z. -/
def route515 : Chain :=
  ⟨⟨879574546, 1207959552⟩, 27, [], 27⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879574546 1207959552 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 191089 (mod 262144): B = 880542226 (mod 1207959552), clock 27, endpoint 94136735 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨880542226, 1207959552⟩, 27, [], 27⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880542226 1207959552 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 191327 (mod 262144): B = 881638930 (mod 1207959552), clock 27, endpoint 31417994 + 43046721 z. -/
def route517 : Chain :=
  ⟨⟨881638930, 1207959552⟩, 27, [], 27⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881638930 1207959552 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 191361 (mod 262144): B = 881795602 (mod 1207959552), clock 27, endpoint 10474526 + 14348907 z. -/
def route518 : Chain :=
  ⟨⟨881795602, 1207959552⟩, 27, [], 27⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881795602 1207959552 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 191604 (mod 262144): B = 882915346 (mod 1207959552), clock 27, endpoint 31463480 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨882915346, 1207959552⟩, 27, [], 27⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882915346 1207959552 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 191879 (mod 262144): B = 884182546 (mod 1207959552), clock 27, endpoint 94525913 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨884182546, 1207959552⟩, 27, [], 27⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884182546 1207959552 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 192260 (mod 262144): B = 885938194 (mod 1207959552), clock 27, endpoint 94713605 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨885938194, 1207959552⟩, 27, [], 27⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885938194 1207959552 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 192263 (mod 262144): B = 885952018 (mod 1207959552), clock 27, endpoint 284145248 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨885952018, 1207959552⟩, 27, [], 27⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885952018 1207959552 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 192327 (mod 262144): B = 886246930 (mod 1207959552), clock 27, endpoint 852719501 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨886246930, 1207959552⟩, 27, [], 27⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886246930 1207959552 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 192331 (mod 262144): B = 886265362 (mod 1207959552), clock 27, endpoint 94748582 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨886265362, 1207959552⟩, 27, [], 27⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886265362 1207959552 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 192369 (mod 262144): B = 886440466 (mod 1207959552), clock 27, endpoint 94767302 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨886440466, 1207959552⟩, 27, [], 27⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886440466 1207959552 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 192779 (mod 262144): B = 888329746 (mod 1207959552), clock 27, endpoint 854723522 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨888329746, 1207959552⟩, 27, [], 27⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888329746 1207959552 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 193473 (mod 262144): B = 891527698 (mod 1207959552), clock 27, endpoint 31770389 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨891527698, 1207959552⟩, 27, [], 27⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891527698 1207959552 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 193664 (mod 262144): B = 892407826 (mod 1207959552), clock 27, endpoint 31801754 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨892407826, 1207959552⟩, 27, [], 27⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892407826 1207959552 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 193698 (mod 262144): B = 892564498 (mod 1207959552), clock 27, endpoint 3534149 + 4782969 z. -/
def route529 : Chain :=
  ⟨⟨892564498, 1207959552⟩, 27, [], 27⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892564498 1207959552 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 193792 (mod 262144): B = 892997650 (mod 1207959552), clock 27, endpoint 10607591 + 14348907 z. -/
def route530 : Chain :=
  ⟨⟨892997650, 1207959552⟩, 27, [], 27⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892997650 1207959552 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 193823 (mod 262144): B = 893140498 (mod 1207959552), clock 27, endpoint 31827863 + 43046721 z. -/
def route531 : Chain :=
  ⟨⟨893140498, 1207959552⟩, 27, [], 27⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893140498 1207959552 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 194263 (mod 262144): B = 895168018 (mod 1207959552), clock 27, endpoint 31900115 + 43046721 z. -/
def route532 : Chain :=
  ⟨⟨895168018, 1207959552⟩, 27, [], 27⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895168018 1207959552 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 194428 (mod 262144): B = 895928338 (mod 1207959552), clock 27, endpoint 95781629 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨895928338, 1207959552⟩, 27, [], 27⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895928338 1207959552 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 194563 (mod 262144): B = 896550418 (mod 1207959552), clock 27, endpoint 31949378 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨896550418, 1207959552⟩, 27, [], 27⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896550418 1207959552 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 195195 (mod 262144): B = 899462674 (mod 1207959552), clock 27, endpoint 96159476 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨899462674, 1207959552⟩, 27, [], 27⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899462674 1207959552 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 195460 (mod 262144): B = 900683794 (mod 1207959552), clock 27, endpoint 32096675 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨900683794, 1207959552⟩, 27, [], 27⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900683794 1207959552 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 195551 (mod 262144): B = 901103122 (mod 1207959552), clock 27, endpoint 10703873 + 14348907 z. -/
def route537 : Chain :=
  ⟨⟨901103122, 1207959552⟩, 27, [], 27⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901103122 1207959552 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 196085 (mod 262144): B = 903563794 (mod 1207959552), clock 27, endpoint 96597917 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨903563794, 1207959552⟩, 27, [], 27⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903563794 1207959552 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 197439 (mod 262144): B = 909803026 (mod 1207959552), clock 27, endpoint 32421647 + 43046721 z. -/
def route539 : Chain :=
  ⟨⟨909803026, 1207959552⟩, 27, [], 27⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909803026 1207959552 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 198001 (mod 262144): B = 912392722 (mod 1207959552), clock 27, endpoint 32513933 + 43046721 z. -/
def route540 : Chain :=
  ⟨⟨912392722, 1207959552⟩, 27, [], 27⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912392722 1207959552 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 198197 (mod 262144): B = 913295890 (mod 1207959552), clock 27, endpoint 97638353 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨913295890, 1207959552⟩, 27, [], 27⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913295890 1207959552 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 198215 (mod 262144): B = 913378834 (mod 1207959552), clock 27, endpoint 97647221 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨913378834, 1207959552⟩, 27, [], 27⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913378834 1207959552 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 198439 (mod 262144): B = 914411026 (mod 1207959552), clock 27, endpoint 97757570 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨914411026, 1207959552⟩, 27, [], 27⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914411026 1207959552 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 198978 (mod 262144): B = 916894738 (mod 1207959552), clock 27, endpoint 32674367 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨916894738, 1207959552⟩, 27, [], 27⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916894738 1207959552 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 199191 (mod 262144): B = 917876242 (mod 1207959552), clock 27, endpoint 98128028 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨917876242, 1207959552⟩, 27, [], 27⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917876242 1207959552 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 199805 (mod 262144): B = 920705554 (mod 1207959552), clock 27, endpoint 32810168 + 43046721 z. -/
def route546 : Chain :=
  ⟨⟨920705554, 1207959552⟩, 27, [], 27⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920705554 1207959552 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 200247 (mod 262144): B = 922742290 (mod 1207959552), clock 27, endpoint 98648246 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨922742290, 1207959552⟩, 27, [], 27⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922742290 1207959552 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 200388 (mod 262144): B = 923392018 (mod 1207959552), clock 27, endpoint 10968635 + 14348907 z. -/
def route548 : Chain :=
  ⟨⟨923392018, 1207959552⟩, 27, [], 27⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923392018 1207959552 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 200431 (mod 262144): B = 923590162 (mod 1207959552), clock 27, endpoint 296216669 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨923590162, 1207959552⟩, 27, [], 27⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923590162 1207959552 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 200817 (mod 262144): B = 925368850 (mod 1207959552), clock 27, endpoint 98929046 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨925368850, 1207959552⟩, 27, [], 27⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925368850 1207959552 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 200939 (mod 262144): B = 925931026 (mod 1207959552), clock 27, endpoint 98989148 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨925931026, 1207959552⟩, 27, [], 27⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925931026 1207959552 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 201287 (mod 262144): B = 927534610 (mod 1207959552), clock 27, endpoint 33053528 + 43046721 z. -/
def route552 : Chain :=
  ⟨⟨927534610, 1207959552⟩, 27, [], 27⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927534610 1207959552 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 201332 (mod 262144): B = 927741970 (mod 1207959552), clock 27, endpoint 33060917 + 43046721 z. -/
def route553 : Chain :=
  ⟨⟨927741970, 1207959552⟩, 27, [], 27⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927741970 1207959552 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 201503 (mod 262144): B = 928529938 (mod 1207959552), clock 27, endpoint 33088997 + 43046721 z. -/
def route554 : Chain :=
  ⟨⟨928529938, 1207959552⟩, 27, [], 27⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928529938 1207959552 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 201589 (mod 262144): B = 928926226 (mod 1207959552), clock 27, endpoint 99309356 + 129140163 z. -/
def route555 : Chain :=
  ⟨⟨928926226, 1207959552⟩, 27, [], 27⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928926226 1207959552 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 201617 (mod 262144): B = 929055250 (mod 1207959552), clock 27, endpoint 297969455 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨929055250, 1207959552⟩, 27, [], 27⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929055250 1207959552 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 201717 (mod 262144): B = 929516050 (mod 1207959552), clock 27, endpoint 99372413 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨929516050, 1207959552⟩, 27, [], 27⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929516050 1207959552 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 201890 (mod 262144): B = 930313234 (mod 1207959552), clock 27, endpoint 11050850 + 14348907 z. -/
def route558 : Chain :=
  ⟨⟨930313234, 1207959552⟩, 27, [], 27⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930313234 1207959552 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 202897 (mod 262144): B = 934953490 (mod 1207959552), clock 27, endpoint 3701990 + 4782969 z. -/
def route559 : Chain :=
  ⟨⟨934953490, 1207959552⟩, 27, [], 27⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934953490 1207959552 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 203083 (mod 262144): B = 935810578 (mod 1207959552), clock 27, endpoint 33348449 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨935810578, 1207959552⟩, 27, [], 27⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935810578 1207959552 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 203757 (mod 262144): B = 938916370 (mod 1207959552), clock 27, endpoint 100377380 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨938916370, 1207959552⟩, 27, [], 27⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938916370 1207959552 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 204732 (mod 262144): B = 943409170 (mod 1207959552), clock 27, endpoint 33619232 + 43046721 z. -/
def route562 : Chain :=
  ⟨⟨943409170, 1207959552⟩, 27, [], 27⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943409170 1207959552 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 204775 (mod 262144): B = 943607314 (mod 1207959552), clock 27, endpoint 100878878 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨943607314, 1207959552⟩, 27, [], 27⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943607314 1207959552 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 205043 (mod 262144): B = 944842258 (mod 1207959552), clock 27, endpoint 11223434 + 14348907 z. -/
def route564 : Chain :=
  ⟨⟨944842258, 1207959552⟩, 27, [], 27⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944842258 1207959552 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 205697 (mod 262144): B = 947855890 (mod 1207959552), clock 27, endpoint 33777695 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨947855890, 1207959552⟩, 27, [], 27⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947855890 1207959552 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 206289 (mod 262144): B = 950583826 (mod 1207959552), clock 27, endpoint 11291636 + 14348907 z. -/
def route566 : Chain :=
  ⟨⟨950583826, 1207959552⟩, 27, [], 27⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950583826 1207959552 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 206807 (mod 262144): B = 952970770 (mod 1207959552), clock 27, endpoint 101879903 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨952970770, 1207959552⟩, 27, [], 27⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952970770 1207959552 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 206943 (mod 262144): B = 953597458 (mod 1207959552), clock 27, endpoint 33982301 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨953597458, 1207959552⟩, 27, [], 27⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953597458 1207959552 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 206988 (mod 262144): B = 953804818 (mod 1207959552), clock 27, endpoint 33989690 + 43046721 z. -/
def route569 : Chain :=
  ⟨⟨953804818, 1207959552⟩, 27, [], 27⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953804818 1207959552 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 206991 (mod 262144): B = 953818642 (mod 1207959552), clock 27, endpoint 305911640 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨953818642, 1207959552⟩, 27, [], 27⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953818642 1207959552 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 207083 (mod 262144): B = 954242578 (mod 1207959552), clock 27, endpoint 11335097 + 14348907 z. -/
def route571 : Chain :=
  ⟨⟨954242578, 1207959552⟩, 27, [], 27⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954242578 1207959552 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 207188 (mod 262144): B = 954726418 (mod 1207959552), clock 27, endpoint 102067595 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨954726418, 1207959552⟩, 27, [], 27⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954726418 1207959552 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 207193 (mod 262144): B = 954749458 (mod 1207959552), clock 27, endpoint 11341118 + 14348907 z. -/
def route573 : Chain :=
  ⟨⟨954749458, 1207959552⟩, 27, [], 27⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954749458 1207959552 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 207683 (mod 262144): B = 957007378 (mod 1207959552), clock 27, endpoint 34103816 + 43046721 z. -/
def route574 : Chain :=
  ⟨⟨957007378, 1207959552⟩, 27, [], 27⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957007378 1207959552 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 208063 (mod 262144): B = 958758418 (mod 1207959552), clock 27, endpoint 34166216 + 43046721 z. -/
def route575 : Chain :=
  ⟨⟨958758418, 1207959552⟩, 27, [], 27⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958758418 1207959552 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 208128 (mod 262144): B = 959057938 (mod 1207959552), clock 27, endpoint 34176890 + 43046721 z. -/
def route576 : Chain :=
  ⟨⟨959057938, 1207959552⟩, 27, [], 27⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959057938 1207959552 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 208625 (mod 262144): B = 961348114 (mod 1207959552), clock 27, endpoint 34258502 + 43046721 z. -/
def route577 : Chain :=
  ⟨⟨961348114, 1207959552⟩, 27, [], 27⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961348114 1207959552 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 209191 (mod 262144): B = 963956242 (mod 1207959552), clock 27, endpoint 34351445 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨963956242, 1207959552⟩, 27, [], 27⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963956242 1207959552 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 209419 (mod 262144): B = 965006866 (mod 1207959552), clock 27, endpoint 34388885 + 43046721 z. -/
def route579 : Chain :=
  ⟨⟨965006866, 1207959552⟩, 27, [], 27⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965006866 1207959552 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 209521 (mod 262144): B = 965476882 (mod 1207959552), clock 27, endpoint 309650708 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨965476882, 1207959552⟩, 27, [], 27⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965476882 1207959552 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 209588 (mod 262144): B = 965785618 (mod 1207959552), clock 27, endpoint 103249910 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨965785618, 1207959552⟩, 27, [], 27⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965785618 1207959552 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 210180 (mod 262144): B = 968513554 (mod 1207959552), clock 27, endpoint 103541546 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨968513554, 1207959552⟩, 27, [], 27⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968513554 1207959552 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 210951 (mod 262144): B = 972066322 (mod 1207959552), clock 27, endpoint 103921364 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨972066322, 1207959552⟩, 27, [], 27⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972066322 1207959552 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 212871 (mod 262144): B = 980913682 (mod 1207959552), clock 27, endpoint 314601644 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨980913682, 1207959552⟩, 27, [], 27⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980913682 1207959552 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 215175 (mod 262144): B = 991530514 (mod 1207959552), clock 27, endpoint 106002236 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨991530514, 1207959552⟩, 27, [], 27⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991530514 1207959552 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 215356 (mod 262144): B = 992364562 (mod 1207959552), clock 27, endpoint 35363801 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨992364562, 1207959552⟩, 27, [], 27⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992364562 1207959552 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 215627 (mod 262144): B = 993613330 (mod 1207959552), clock 27, endpoint 106224905 + 129140163 z. -/
def route587 : Chain :=
  ⟨⟨993613330, 1207959552⟩, 27, [], 27⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993613330 1207959552 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 215732 (mod 262144): B = 994097170 (mod 1207959552), clock 27, endpoint 11808515 + 14348907 z. -/
def route588 : Chain :=
  ⟨⟨994097170, 1207959552⟩, 27, [], 27⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994097170 1207959552 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 215979 (mod 262144): B = 995235346 (mod 1207959552), clock 27, endpoint 35466104 + 43046721 z. -/
def route589 : Chain :=
  ⟨⟨995235346, 1207959552⟩, 27, [], 27⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995235346 1207959552 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 216013 (mod 262144): B = 995392018 (mod 1207959552), clock 27, endpoint 11823896 + 14348907 z. -/
def route590 : Chain :=
  ⟨⟨995392018, 1207959552⟩, 27, [], 27⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995392018 1207959552 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 216769 (mod 262144): B = 998875666 (mod 1207959552), clock 27, endpoint 35595830 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨998875666, 1207959552⟩, 27, [], 27⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998875666 1207959552 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 216917 (mod 262144): B = 999557650 (mod 1207959552), clock 27, endpoint 11873378 + 14348907 z. -/
def route592 : Chain :=
  ⟨⟨999557650, 1207959552⟩, 27, [], 27⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999557650 1207959552 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 217095 (mod 262144): B = 1000377874 (mod 1207959552), clock 27, endpoint 320844260 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨1000377874, 1207959552⟩, 27, [], 27⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000377874 1207959552 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 217156 (mod 262144): B = 1000658962 (mod 1207959552), clock 27, endpoint 320934413 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨1000658962, 1207959552⟩, 27, [], 27⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000658962 1207959552 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 217511 (mod 262144): B = 1002294802 (mod 1207959552), clock 27, endpoint 107153021 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨1002294802, 1207959552⟩, 27, [], 27⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002294802 1207959552 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 217787 (mod 262144): B = 1003566610 (mod 1207959552), clock 27, endpoint 35762996 + 43046721 z. -/
def route596 : Chain :=
  ⟨⟨1003566610, 1207959552⟩, 27, [], 27⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003566610 1207959552 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 218129 (mod 262144): B = 1005142546 (mod 1207959552), clock 27, endpoint 35819156 + 43046721 z. -/
def route597 : Chain :=
  ⟨⟨1005142546, 1207959552⟩, 27, [], 27⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005142546 1207959552 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 218229 (mod 262144): B = 1005603346 (mod 1207959552), clock 27, endpoint 107506730 + 129140163 z. -/
def route598 : Chain :=
  ⟨⟨1005603346, 1207959552⟩, 27, [], 27⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005603346 1207959552 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 218679 (mod 262144): B = 1007676946 (mod 1207959552), clock 27, endpoint 323185241 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨1007676946, 1207959552⟩, 27, [], 27⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007676946 1207959552 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 218923 (mod 262144): B = 1008801298 (mod 1207959552), clock 27, endpoint 35949539 + 43046721 z. -/
def route600 : Chain :=
  ⟨⟨1008801298, 1207959552⟩, 27, [], 27⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008801298 1207959552 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 219015 (mod 262144): B = 1009225234 (mod 1207959552), clock 27, endpoint 971045435 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨1009225234, 1207959552⟩, 27, [], 27⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009225234 1207959552 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 219188 (mod 262144): B = 1010022418 (mod 1207959552), clock 27, endpoint 323937488 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨1010022418, 1207959552⟩, 27, [], 27⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010022418 1207959552 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 219204 (mod 262144): B = 1010096146 (mod 1207959552), clock 27, endpoint 35995682 + 43046721 z. -/
def route603 : Chain :=
  ⟨⟨1010096146, 1207959552⟩, 27, [], 27⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010096146 1207959552 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 219409 (mod 262144): B = 1011040786 (mod 1207959552), clock 27, endpoint 12009782 + 14348907 z. -/
def route604 : Chain :=
  ⟨⟨1011040786, 1207959552⟩, 27, [], 27⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011040786 1207959552 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 219933 (mod 262144): B = 1013455378 (mod 1207959552), clock 27, endpoint 36115391 + 43046721 z. -/
def route605 : Chain :=
  ⟨⟨1013455378, 1207959552⟩, 27, [], 27⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013455378 1207959552 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 220047 (mod 262144): B = 1013980690 (mod 1207959552), clock 27, endpoint 36134111 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨1013980690, 1207959552⟩, 27, [], 27⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013980690 1207959552 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 220487 (mod 262144): B = 1016008210 (mod 1207959552), clock 27, endpoint 325857269 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨1016008210, 1207959552⟩, 27, [], 27⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016008210 1207959552 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 220497 (mod 262144): B = 1016054290 (mod 1207959552), clock 27, endpoint 108624017 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨1016054290, 1207959552⟩, 27, [], 27⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016054290 1207959552 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 220503 (mod 262144): B = 1016081938 (mod 1207959552), clock 27, endpoint 36208991 + 43046721 z. -/
def route609 : Chain :=
  ⟨⟨1016081938, 1207959552⟩, 27, [], 27⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016081938 1207959552 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 220831 (mod 262144): B = 1017593362 (mod 1207959552), clock 27, endpoint 108788555 + 129140163 z. -/
def route610 : Chain :=
  ⟨⟨1017593362, 1207959552⟩, 27, [], 27⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017593362 1207959552 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 221323 (mod 262144): B = 1019860498 (mod 1207959552), clock 27, endpoint 327092786 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨1019860498, 1207959552⟩, 27, [], 27⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019860498 1207959552 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 221419 (mod 262144): B = 1020302866 (mod 1207959552), clock 27, endpoint 36359408 + 43046721 z. -/
def route612 : Chain :=
  ⟨⟨1020302866, 1207959552⟩, 27, [], 27⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020302866 1207959552 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 222639 (mod 262144): B = 1025924626 (mod 1207959552), clock 27, endpoint 109679231 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨1025924626, 1207959552⟩, 27, [], 27⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025924626 1207959552 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 223655 (mod 262144): B = 1030606354 (mod 1207959552), clock 27, endpoint 330539231 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨1030606354, 1207959552⟩, 27, [], 27⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030606354 1207959552 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 224241 (mod 262144): B = 1033306642 (mod 1207959552), clock 27, endpoint 36822809 + 43046721 z. -/
def route615 : Chain :=
  ⟨⟨1033306642, 1207959552⟩, 27, [], 27⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033306642 1207959552 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 224299 (mod 262144): B = 1033573906 (mod 1207959552), clock 27, endpoint 110496998 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨1033573906, 1207959552⟩, 27, [], 27⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033573906 1207959552 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 224523 (mod 262144): B = 1034606098 (mod 1207959552), clock 27, endpoint 110607347 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨1034606098, 1207959552⟩, 27, [], 27⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034606098 1207959552 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 225412 (mod 262144): B = 1038702610 (mod 1207959552), clock 27, endpoint 111045296 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨1038702610, 1207959552⟩, 27, [], 27⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038702610 1207959552 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 225420 (mod 262144): B = 1038739474 (mod 1207959552), clock 27, endpoint 111049238 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨1038739474, 1207959552⟩, 27, [], 27⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038739474 1207959552 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 225655 (mod 262144): B = 1039822354 (mod 1207959552), clock 27, endpoint 111165005 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨1039822354, 1207959552⟩, 27, [], 27⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039822354 1207959552 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 225879 (mod 262144): B = 1040854546 (mod 1207959552), clock 27, endpoint 111275354 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨1040854546, 1207959552⟩, 27, [], 27⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040854546 1207959552 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 226155 (mod 262144): B = 1042126354 (mod 1207959552), clock 27, endpoint 37137107 + 43046721 z. -/
def route622 : Chain :=
  ⟨⟨1042126354, 1207959552⟩, 27, [], 27⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042126354 1207959552 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 226263 (mod 262144): B = 1042624018 (mod 1207959552), clock 27, endpoint 111464525 + 129140163 z. -/
def route623 : Chain :=
  ⟨⟨1042624018, 1207959552⟩, 27, [], 27⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042624018 1207959552 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 227167 (mod 262144): B = 1046789650 (mod 1207959552), clock 27, endpoint 111909863 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨1046789650, 1207959552⟩, 27, [], 27⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046789650 1207959552 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 227271 (mod 262144): B = 1047268882 (mod 1207959552), clock 27, endpoint 3022949585 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨1047268882, 1207959552⟩, 27, [], 27⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047268882 1207959552 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 227391 (mod 262144): B = 1047821842 (mod 1207959552), clock 27, endpoint 112020212 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨1047821842, 1207959552⟩, 27, [], 27⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047821842 1207959552 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 227739 (mod 262144): B = 1049425426 (mod 1207959552), clock 27, endpoint 37397216 + 43046721 z. -/
def route627 : Chain :=
  ⟨⟨1049425426, 1207959552⟩, 27, [], 27⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049425426 1207959552 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 228391 (mod 262144): B = 1052429842 (mod 1207959552), clock 27, endpoint 112512842 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨1052429842, 1207959552⟩, 27, [], 27⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052429842 1207959552 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 228407 (mod 262144): B = 1052503570 (mod 1207959552), clock 27, endpoint 337562174 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨1052503570, 1207959552⟩, 27, [], 27⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052503570 1207959552 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 228514 (mod 262144): B = 1052996626 (mod 1207959552), clock 27, endpoint 4169387 + 4782969 z. -/
def route630 : Chain :=
  ⟨⟨1052996626, 1207959552⟩, 27, [], 27⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052996626 1207959552 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 228747 (mod 262144): B = 1054070290 (mod 1207959552), clock 27, endpoint 112688219 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨1054070290, 1207959552⟩, 27, [], 27⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054070290 1207959552 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 228932 (mod 262144): B = 1054922770 (mod 1207959552), clock 27, endpoint 37593119 + 43046721 z. -/
def route632 : Chain :=
  ⟨⟨1054922770, 1207959552⟩, 27, [], 27⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054922770 1207959552 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 228981 (mod 262144): B = 1055148562 (mod 1207959552), clock 27, endpoint 37601165 + 43046721 z. -/
def route633 : Chain :=
  ⟨⟨1055148562, 1207959552⟩, 27, [], 27⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055148562 1207959552 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 229180 (mod 262144): B = 1056065554 (mod 1207959552), clock 27, endpoint 112901528 + 129140163 z. -/
def route634 : Chain :=
  ⟨⟨1056065554, 1207959552⟩, 27, [], 27⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056065554 1207959552 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 229555 (mod 262144): B = 1057793554 (mod 1207959552), clock 27, endpoint 37695422 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨1057793554, 1207959552⟩, 27, [], 27⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057793554 1207959552 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 229661 (mod 262144): B = 1058282002 (mod 1207959552), clock 27, endpoint 37712828 + 43046721 z. -/
def route636 : Chain :=
  ⟨⟨1058282002, 1207959552⟩, 27, [], 27⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1058282002 1207959552 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 230068 (mod 262144): B = 1060157458 (mod 1207959552), clock 27, endpoint 37779662 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨1060157458, 1207959552⟩, 27, [], 27⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060157458 1207959552 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 230215 (mod 262144): B = 1060834834 (mod 1207959552), clock 27, endpoint 340234202 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨1060834834, 1207959552⟩, 27, [], 27⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060834834 1207959552 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 230239 (mod 262144): B = 1060945426 (mod 1207959552), clock 27, endpoint 37807742 + 43046721 z. -/
def route639 : Chain :=
  ⟨⟨1060945426, 1207959552⟩, 27, [], 27⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060945426 1207959552 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 230455 (mod 262144): B = 1061940754 (mod 1207959552), clock 27, endpoint 37843211 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨1061940754, 1207959552⟩, 27, [], 27⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061940754 1207959552 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 230484 (mod 262144): B = 1062074386 (mod 1207959552), clock 27, endpoint 113543918 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨1062074386, 1207959552⟩, 27, [], 27⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062074386 1207959552 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 231247 (mod 262144): B = 1065590290 (mod 1207959552), clock 27, endpoint 113919797 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨1065590290, 1207959552⟩, 27, [], 27⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065590290 1207959552 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 231307 (mod 262144): B = 1065866770 (mod 1207959552), clock 27, endpoint 113949353 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨1065866770, 1207959552⟩, 27, [], 27⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065866770 1207959552 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 231583 (mod 262144): B = 1067138578 (mod 1207959552), clock 27, endpoint 38028440 + 43046721 z. -/
def route644 : Chain :=
  ⟨⟨1067138578, 1207959552⟩, 27, [], 27⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067138578 1207959552 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 231748 (mod 262144): B = 1067898898 (mod 1207959552), clock 27, endpoint 114166604 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨1067898898, 1207959552⟩, 27, [], 27⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067898898 1207959552 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 231967 (mod 262144): B = 1068908050 (mod 1207959552), clock 27, endpoint 12697166 + 14348907 z. -/
def route646 : Chain :=
  ⟨⟨1068908050, 1207959552⟩, 27, [], 27⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068908050 1207959552 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 232196 (mod 262144): B = 1069963282 (mod 1207959552), clock 27, endpoint 114387302 + 129140163 z. -/
def route647 : Chain :=
  ⟨⟨1069963282, 1207959552⟩, 27, [], 27⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069963282 1207959552 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 232263 (mod 262144): B = 1070272018 (mod 1207959552), clock 27, endpoint 38140103 + 43046721 z. -/
def route648 : Chain :=
  ⟨⟨1070272018, 1207959552⟩, 27, [], 27⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070272018 1207959552 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 232463 (mod 262144): B = 1071193618 (mod 1207959552), clock 27, endpoint 114518834 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨1071193618, 1207959552⟩, 27, [], 27⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071193618 1207959552 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 233391 (mod 262144): B = 1075469842 (mod 1207959552), clock 27, endpoint 38325332 + 43046721 z. -/
def route650 : Chain :=
  ⟨⟨1075469842, 1207959552⟩, 27, [], 27⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075469842 1207959552 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 233959 (mod 262144): B = 1078087186 (mod 1207959552), clock 27, endpoint 115255811 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨1078087186, 1207959552⟩, 27, [], 27⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078087186 1207959552 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 234247 (mod 262144): B = 1079414290 (mod 1207959552), clock 27, endpoint 115397687 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨1079414290, 1207959552⟩, 27, [], 27⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079414290 1207959552 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 234967 (mod 262144): B = 1082732050 (mod 1207959552), clock 27, endpoint 347257145 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨1082732050, 1207959552⟩, 27, [], 27⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082732050 1207959552 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 235893 (mod 262144): B = 1086999058 (mod 1207959552), clock 27, endpoint 116208557 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨1086999058, 1207959552⟩, 27, [], 27⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086999058 1207959552 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 235940 (mod 262144): B = 1087215634 (mod 1207959552), clock 27, endpoint 38743904 + 43046721 z. -/
def route655 : Chain :=
  ⟨⟨1087215634, 1207959552⟩, 27, [], 27⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087215634 1207959552 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 236561 (mod 262144): B = 1090077202 (mod 1207959552), clock 27, endpoint 116537636 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨1090077202, 1207959552⟩, 27, [], 27⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090077202 1207959552 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 236963 (mod 262144): B = 1091929618 (mod 1207959552), clock 27, endpoint 12970631 + 14348907 z. -/
def route657 : Chain :=
  ⟨⟨1091929618, 1207959552⟩, 27, [], 27⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091929618 1207959552 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 237015 (mod 262144): B = 1092169234 (mod 1207959552), clock 27, endpoint 38920430 + 43046721 z. -/
def route658 : Chain :=
  ⟨⟨1092169234, 1207959552⟩, 27, [], 27⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092169234 1207959552 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 237220 (mod 262144): B = 1093113874 (mod 1207959552), clock 27, endpoint 12984698 + 14348907 z. -/
def route659 : Chain :=
  ⟨⟨1093113874, 1207959552⟩, 27, [], 27⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093113874 1207959552 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 237233 (mod 262144): B = 1093173778 (mod 1207959552), clock 27, endpoint 116868683 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨1093173778, 1207959552⟩, 27, [], 27⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093173778 1207959552 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 237391 (mod 262144): B = 1093901842 (mod 1207959552), clock 27, endpoint 12994058 + 14348907 z. -/
def route661 : Chain :=
  ⟨⟨1093901842, 1207959552⟩, 27, [], 27⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093901842 1207959552 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 237685 (mod 262144): B = 1095256594 (mod 1207959552), clock 27, endpoint 117091352 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨1095256594, 1207959552⟩, 27, [], 27⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095256594 1207959552 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 237748 (mod 262144): B = 1095546898 (mod 1207959552), clock 27, endpoint 39040796 + 43046721 z. -/
def route663 : Chain :=
  ⟨⟨1095546898, 1207959552⟩, 27, [], 27⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095546898 1207959552 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 238652 (mod 262144): B = 1099712530 (mod 1207959552), clock 27, endpoint 39189242 + 43046721 z. -/
def route664 : Chain :=
  ⟨⟨1099712530, 1207959552⟩, 27, [], 27⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099712530 1207959552 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 240103 (mod 262144): B = 1106398738 (mod 1207959552), clock 27, endpoint 13142504 + 14348907 z. -/
def route665 : Chain :=
  ⟨⟨1106398738, 1207959552⟩, 27, [], 27⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106398738 1207959552 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 240287 (mod 262144): B = 1107246610 (mod 1207959552), clock 27, endpoint 118373177 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨1107246610, 1207959552⟩, 27, [], 27⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107246610 1207959552 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 241288 (mod 262144): B = 1111859218 (mod 1207959552), clock 27, endpoint 13207367 + 14348907 z. -/
def route667 : Chain :=
  ⟨⟨1111859218, 1207959552⟩, 27, [], 27⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111859218 1207959552 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 241319 (mod 262144): B = 1112002066 (mod 1207959552), clock 27, endpoint 39627191 + 43046721 z. -/
def route668 : Chain :=
  ⟨⟨1112002066, 1207959552⟩, 27, [], 27⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112002066 1207959552 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 241525 (mod 262144): B = 1112951314 (mod 1207959552), clock 27, endpoint 118983053 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨1112951314, 1207959552⟩, 27, [], 27⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112951314 1207959552 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 241643 (mod 262144): B = 1113495058 (mod 1207959552), clock 27, endpoint 119041184 + 129140163 z. -/
def route670 : Chain :=
  ⟨⟨1113495058, 1207959552⟩, 27, [], 27⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113495058 1207959552 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 242077 (mod 262144): B = 1115494930 (mod 1207959552), clock 27, endpoint 119254985 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨1115494930, 1207959552⟩, 27, [], 27⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115494930 1207959552 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 242375 (mod 262144): B = 1116868114 (mod 1207959552), clock 27, endpoint 13266866 + 14348907 z. -/
def route672 : Chain :=
  ⟨⟨1116868114, 1207959552⟩, 27, [], 27⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116868114 1207959552 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 242443 (mod 262144): B = 1117181458 (mod 1207959552), clock 27, endpoint 39811763 + 43046721 z. -/
def route673 : Chain :=
  ⟨⟨1117181458, 1207959552⟩, 27, [], 27⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117181458 1207959552 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 243305 (mod 262144): B = 1121153554 (mod 1207959552), clock 27, endpoint 39953312 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨1121153554, 1207959552⟩, 27, [], 27⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121153554 1207959552 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 243328 (mod 262144): B = 1121259538 (mod 1207959552), clock 27, endpoint 13319030 + 14348907 z. -/
def route675 : Chain :=
  ⟨⟨1121259538, 1207959552⟩, 27, [], 27⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121259538 1207959552 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 243652 (mod 262144): B = 1122752530 (mod 1207959552), clock 27, endpoint 40010294 + 43046721 z. -/
def route676 : Chain :=
  ⟨⟨1122752530, 1207959552⟩, 27, [], 27⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122752530 1207959552 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 243793 (mod 262144): B = 1123402258 (mod 1207959552), clock 27, endpoint 120100340 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨1123402258, 1207959552⟩, 27, [], 27⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123402258 1207959552 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 243841 (mod 262144): B = 1123623442 (mod 1207959552), clock 27, endpoint 13347110 + 14348907 z. -/
def route678 : Chain :=
  ⟨⟨1123623442, 1207959552⟩, 27, [], 27⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123623442 1207959552 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 244304 (mod 262144): B = 1125756946 (mod 1207959552), clock 27, endpoint 40117358 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨1125756946, 1207959552⟩, 27, [], 27⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125756946 1207959552 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 244868 (mod 262144): B = 1128355858 (mod 1207959552), clock 27, endpoint 120629918 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨1128355858, 1207959552⟩, 27, [], 27⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128355858 1207959552 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 245031 (mod 262144): B = 1129106962 (mod 1207959552), clock 27, endpoint 120710216 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨1129106962, 1207959552⟩, 27, [], 27⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129106962 1207959552 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 245197 (mod 262144): B = 1129871890 (mod 1207959552), clock 27, endpoint 13421333 + 14348907 z. -/
def route682 : Chain :=
  ⟨⟨1129871890, 1207959552⟩, 27, [], 27⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129871890 1207959552 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 245521 (mod 262144): B = 1131364882 (mod 1207959552), clock 27, endpoint 40317203 + 43046721 z. -/
def route683 : Chain :=
  ⟨⟨1131364882, 1207959552⟩, 27, [], 27⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131364882 1207959552 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 245900 (mod 262144): B = 1133111314 (mod 1207959552), clock 27, endpoint 40379438 + 43046721 z. -/
def route684 : Chain :=
  ⟨⟨1133111314, 1207959552⟩, 27, [], 27⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133111314 1207959552 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 246492 (mod 262144): B = 1135839250 (mod 1207959552), clock 27, endpoint 13492217 + 14348907 z. -/
def route685 : Chain :=
  ⟨⟨1135839250, 1207959552⟩, 27, [], 27⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135839250 1207959552 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 246847 (mod 262144): B = 1137475090 (mod 1207959552), clock 27, endpoint 121604834 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨1137475090, 1207959552⟩, 27, [], 27⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137475090 1207959552 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 247537 (mod 262144): B = 1140654610 (mod 1207959552), clock 27, endpoint 40648250 + 43046721 z. -/
def route687 : Chain :=
  ⟨⟨1140654610, 1207959552⟩, 27, [], 27⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140654610 1207959552 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 247720 (mod 262144): B = 1141497874 (mod 1207959552), clock 27, endpoint 40678301 + 43046721 z. -/
def route688 : Chain :=
  ⟨⟨1141497874, 1207959552⟩, 27, [], 27⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141497874 1207959552 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 247819 (mod 262144): B = 1141954066 (mod 1207959552), clock 27, endpoint 122083670 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨1141954066, 1207959552⟩, 27, [], 27⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141954066 1207959552 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 248095 (mod 262144): B = 1143225874 (mod 1207959552), clock 27, endpoint 40739879 + 43046721 z. -/
def route690 : Chain :=
  ⟨⟨1143225874, 1207959552⟩, 27, [], 27⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143225874 1207959552 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 248404 (mod 262144): B = 1144649746 (mod 1207959552), clock 27, endpoint 122371859 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨1144649746, 1207959552⟩, 27, [], 27⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144649746 1207959552 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 248752 (mod 262144): B = 1146253330 (mod 1207959552), clock 27, endpoint 13615922 + 14348907 z. -/
def route692 : Chain :=
  ⟨⟨1146253330, 1207959552⟩, 27, [], 27⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146253330 1207959552 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 249155 (mod 262144): B = 1148110354 (mod 1207959552), clock 27, endpoint 13637981 + 14348907 z. -/
def route693 : Chain :=
  ⟨⟨1148110354, 1207959552⟩, 27, [], 27⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148110354 1207959552 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 249199 (mod 262144): B = 1148313106 (mod 1207959552), clock 27, endpoint 122763500 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨1148313106, 1207959552⟩, 27, [], 27⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148313106 1207959552 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 249451 (mod 262144): B = 1149474322 (mod 1207959552), clock 27, endpoint 40962548 + 43046721 z. -/
def route695 : Chain :=
  ⟨⟨1149474322, 1207959552⟩, 27, [], 27⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149474322 1207959552 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 249681 (mod 262144): B = 1150534162 (mod 1207959552), clock 27, endpoint 123000950 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨1150534162, 1207959552⟩, 27, [], 27⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150534162 1207959552 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 249739 (mod 262144): B = 1150801426 (mod 1207959552), clock 27, endpoint 369088562 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨1150801426, 1207959552⟩, 27, [], 27⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150801426 1207959552 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 249793 (mod 262144): B = 1151050258 (mod 1207959552), clock 27, endpoint 41018708 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨1151050258, 1207959552⟩, 27, [], 27⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151050258 1207959552 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 251444 (mod 262144): B = 1158658066 (mod 1207959552), clock 27, endpoint 123869456 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨1158658066, 1207959552⟩, 27, [], 27⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158658066 1207959552 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 251631 (mod 262144): B = 1159519762 (mod 1207959552), clock 27, endpoint 371884733 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨1159519762, 1207959552⟩, 27, [], 27⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159519762 1207959552 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 251727 (mod 262144): B = 1159962130 (mod 1207959552), clock 27, endpoint 41336291 + 43046721 z. -/
def route701 : Chain :=
  ⟨⟨1159962130, 1207959552⟩, 27, [], 27⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159962130 1207959552 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 251772 (mod 262144): B = 1160169490 (mod 1207959552), clock 27, endpoint 41343680 + 43046721 z. -/
def route702 : Chain :=
  ⟨⟨1160169490, 1207959552⟩, 27, [], 27⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160169490 1207959552 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 251935 (mod 262144): B = 1160920594 (mod 1207959552), clock 27, endpoint 372334016 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1160920594, 1207959552⟩, 27, [], 27⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160920594 1207959552 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 252100 (mod 262144): B = 1161680914 (mod 1207959552), clock 27, endpoint 1117733600 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨1161680914, 1207959552⟩, 27, [], 27⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161680914 1207959552 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 252258 (mod 262144): B = 1162408978 (mod 1207959552), clock 27, endpoint 13807829 + 14348907 z. -/
def route705 : Chain :=
  ⟨⟨1162408978, 1207959552⟩, 27, [], 27⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162408978 1207959552 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 252679 (mod 262144): B = 1164348946 (mod 1207959552), clock 27, endpoint 373433564 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨1164348946, 1207959552⟩, 27, [], 27⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164348946 1207959552 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 253407 (mod 262144): B = 1167703570 (mod 1207959552), clock 27, endpoint 124836491 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1167703570, 1207959552⟩, 27, [], 27⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167703570 1207959552 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 253675 (mod 262144): B = 1168938514 (mod 1207959552), clock 27, endpoint 13885391 + 14348907 z. -/
def route708 : Chain :=
  ⟨⟨1168938514, 1207959552⟩, 27, [], 27⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1168938514 1207959552 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 253728 (mod 262144): B = 1169182738 (mod 1207959552), clock 27, endpoint 4629431 + 4782969 z. -/
def route709 : Chain :=
  ⟨⟨1169182738, 1207959552⟩, 27, [], 27⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169182738 1207959552 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 253963 (mod 262144): B = 1170265618 (mod 1207959552), clock 27, endpoint 375331178 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨1170265618, 1207959552⟩, 27, [], 27⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170265618 1207959552 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 254032 (mod 262144): B = 1170583570 (mod 1207959552), clock 27, endpoint 41714795 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨1170583570, 1207959552⟩, 27, [], 27⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170583570 1207959552 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 254140 (mod 262144): B = 1171081234 (mod 1207959552), clock 27, endpoint 125197589 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨1171081234, 1207959552⟩, 27, [], 27⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171081234 1207959552 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 254372 (mod 262144): B = 1172150290 (mod 1207959552), clock 27, endpoint 125311880 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨1172150290, 1207959552⟩, 27, [], 27⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172150290 1207959552 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 254379 (mod 262144): B = 1172182546 (mod 1207959552), clock 27, endpoint 125315327 + 129140163 z. -/
def route714 : Chain :=
  ⟨⟨1172182546, 1207959552⟩, 27, [], 27⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172182546 1207959552 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 254439 (mod 262144): B = 1172459026 (mod 1207959552), clock 27, endpoint 41781629 + 43046721 z. -/
def route715 : Chain :=
  ⟨⟨1172459026, 1207959552⟩, 27, [], 27⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172459026 1207959552 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 254655 (mod 262144): B = 1173454354 (mod 1207959552), clock 27, endpoint 41817098 + 43046721 z. -/
def route716 : Chain :=
  ⟨⟨1173454354, 1207959552⟩, 27, [], 27⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173454354 1207959552 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 254774 (mod 262144): B = 1174002706 (mod 1207959552), clock 27, endpoint 13945547 + 14348907 z. -/
def route717 : Chain :=
  ⟨⟨1174002706, 1207959552⟩, 27, [], 27⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174002706 1207959552 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 255825 (mod 262144): B = 1178845714 (mod 1207959552), clock 27, endpoint 14003075 + 14348907 z. -/
def route718 : Chain :=
  ⟨⟨1178845714, 1207959552⟩, 27, [], 27⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178845714 1207959552 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 256167 (mod 262144): B = 1180421650 (mod 1207959552), clock 27, endpoint 14021795 + 14348907 z. -/
def route719 : Chain :=
  ⟨⟨1180421650, 1207959552⟩, 27, [], 27⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180421650 1207959552 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 256463 (mod 262144): B = 1181785618 (mod 1207959552), clock 27, endpoint 42113990 + 43046721 z. -/
def route720 : Chain :=
  ⟨⟨1181785618, 1207959552⟩, 27, [], 27⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181785618 1207959552 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 257041 (mod 262144): B = 1184449042 (mod 1207959552), clock 27, endpoint 42208904 + 43046721 z. -/
def route721 : Chain :=
  ⟨⟨1184449042, 1207959552⟩, 27, [], 27⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184449042 1207959552 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 257076 (mod 262144): B = 1184610322 (mod 1207959552), clock 27, endpoint 126643952 + 129140163 z. -/
def route722 : Chain :=
  ⟨⟨1184610322, 1207959552⟩, 27, [], 27⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184610322 1207959552 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 257247 (mod 262144): B = 1185398290 (mod 1207959552), clock 27, endpoint 126728192 + 129140163 z. -/
def route723 : Chain :=
  ⟨⟨1185398290, 1207959552⟩, 27, [], 27⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185398290 1207959552 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 258161 (mod 262144): B = 1189610002 (mod 1207959552), clock 27, endpoint 42392819 + 43046721 z. -/
def route724 : Chain :=
  ⟨⟨1189610002, 1207959552⟩, 27, [], 27⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189610002 1207959552 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 258299 (mod 262144): B = 1190245906 (mod 1207959552), clock 27, endpoint 127246439 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨1190245906, 1207959552⟩, 27, [], 27⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190245906 1207959552 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 258503 (mod 262144): B = 1191185938 (mod 1207959552), clock 27, endpoint 42448979 + 43046721 z. -/
def route726 : Chain :=
  ⟨⟨1191185938, 1207959552⟩, 27, [], 27⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191185938 1207959552 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 258603 (mod 262144): B = 1191646738 (mod 1207959552), clock 27, endpoint 127396199 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨1191646738, 1207959552⟩, 27, [], 27⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191646738 1207959552 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 258699 (mod 262144): B = 1192089106 (mod 1207959552), clock 27, endpoint 127443491 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨1192089106, 1207959552⟩, 27, [], 27⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192089106 1207959552 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 259055 (mod 262144): B = 1193729554 (mod 1207959552), clock 27, endpoint 127618868 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨1193729554, 1207959552⟩, 27, [], 27⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193729554 1207959552 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 259767 (mod 262144): B = 1197010450 (mod 1207959552), clock 27, endpoint 383908862 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨1197010450, 1207959552⟩, 27, [], 27⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197010450 1207959552 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 260523 (mod 262144): B = 1200494098 (mod 1207959552), clock 27, endpoint 385026149 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨1200494098, 1207959552⟩, 27, [], 27⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200494098 1207959552 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 260932 (mod 262144): B = 1202378770 (mod 1207959552), clock 27, endpoint 128543537 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨1202378770, 1207959552⟩, 27, [], 27⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202378770 1207959552 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 261044 (mod 262144): B = 1202894866 (mod 1207959552), clock 27, endpoint 42866237 + 43046721 z. -/
def route733 : Chain :=
  ⟨⟨1202894866, 1207959552⟩, 27, [], 27⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202894866 1207959552 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 261604 (mod 262144): B = 1205475346 (mod 1207959552), clock 27, endpoint 128874584 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨1205475346, 1207959552⟩, 27, [], 27⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205475346 1207959552 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 261615 (mod 262144): B = 1205526034 (mod 1207959552), clock 27, endpoint 128880002 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨1205526034, 1207959552⟩, 27, [], 27⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205526034 1207959552 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 262119 (mod 262144): B = 1207848466 (mod 1207959552), clock 27, endpoint 43042763 + 43046721 z. -/
def route736 : Chain :=
  ⟨⟨1207848466, 1207959552⟩, 27, [], 27⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207848466 1207959552 :=
  path (face J) hinv route736 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth18
