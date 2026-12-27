import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13) depth 19: 766 of 766 merged classes

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(UnifiedMergedRow13Depth17 n-5d727ccb1c,
UnifiedMergedRow13Depth18 n-76d6f3bb01, and earlier batches);
these are the minimal equal-clock merged classes at depth 19,
excluding largest subclasses:
n = 238, 570, 1538, 2194, 2891, 3272, 3406, 4103, 4406, 4691, 4738, 6990, 7051, 7414, 7858, 8199, 12834, 12867, 12935, 14466, 14838, 14926, 15190, 16034, 16386, 16651, 17033, 17480, 17787, 17923, 17998, 18667, 18891, 20122, 22011, 24839, 26907, 27318, 27842, 28619, 29378, 30006, 30118, 30266, 30274, 31227, 31414, 31491, 31643, 31883, 31930, 32137, 33102, 36846, 37048, 37776, 39291, 40139, 41323, 41656, 45110, 45442, 45451, 46083, 46859, 49998, 50178, 50427, 51010, 51510, 52203, 52274, 52482, 52699, 53259, 53641, 53814, 54155, 54475, 55062, 55866, 56674, 57821, 58267, 59371, 59698, 60670, 60935, 61243, 61435, 61917, 62464, 63766, 63874, 64431, 65646, 66590, 67075, 67331, 68075, 68680, 69722, 70850, 71222, 71970, 72194, 72274, 72531, 74938, 75271, 75318, 76291, 76371, 76523, 77362, 77370, 77803, 78027, 78798, 79482, 79674, 81667, 81782, 82226, 82370, 83003, 83659, 83984, 84152, 84547, 84899, 86126, 86216, 86267, 89634, 90119, 91003, 92067, 94731, 96267, 96459, 96790, 97218, 97382, 97931, 98038, 98504, 99586, 99835, 101242, 102919, 103222, 103627, 104395, 105462, 105694, 106219, 107419, 107675, 108342, 108539, 109315, 110302, 110851, 111438, 111563, 111688, 113173, 113334, 113539, 114653, 115960, 116098, 116635, 117422, 117627, 118667, 122274, 122571, 122755, 123126, 125347, 126811, 127067, 127990, 130819, 132894, 134310, 134873, 135106, 135864, 137611, 140883, 141278, 141346, 142511, 142813, 143030, 143463, 143837, 145694, 146626, 147339, 148098, 148994, 151427, 152315, 152798, 153142, 153659, 153883, 155214, 156847, 156894, 157065, 157094, 157250, 157755, 158419, 158859, 158939, 160016, 162027, 162582, 162651, 162723, 162742, 163099, 165449, 166072, 166690, 166779, 166946, 167035, 167474, 167496, 167555, 169038, 173051, 173195, 173865, 174198, 175290, 175694, 175995, 176075, 176178, 177065, 178398, 179378, 179400, 179704, 181819, 182592, 182606, 182818, 184495, 185032, 185685, 186379, 186742, 187682, 188990, 191106, 191363, 191888, 191995, 192770, 192834, 193310, 193543, 193586, 193966, 194632, 194747, 195083, 195115, 196034, 196331, 196747, 196811, 197682, 200011, 200706, 200942, 201723, 202379, 202550, 204510, 205035, 205147, 205474, 205512, 208395, 208826, 209230, 209899, 209963, 210343, 210635, 210894, 211435, 211990, 213238, 213243, 214466, 214814, 215179, 216108, 216793, 216910, 217126, 218306, 218631, 221942, 222347, 222394, 222607, 223115, 223522, 223834, 224046, 224194, 224722, 225394, 226306, 226395, 227203, 227403, 227579, 227806, 228730, 230283, 231702, 231707, 232666, 233142, 233694, 234187, 234306, 234718, 234902, 235355, 237827, 238750, 239350, 239523, 239675, 239883, 241291, 241846, 241954, 242178, 242187, 242242, 243446, 246219, 248402, 248654, 250042, 250243, 251131, 251273, 251945, 252499, 252907, 254054, 255965, 256533, 256763, 257910, 258354, 258563, 259230, 259246, 259358, 259667, 260201, 261899, 263243, 263278, 264203, 264222, 264758, 265609, 266281, 266552, 266614, 268371, 268854, 269370, 269563, 270670, 270825, 273411, 274155, 275506, 276731, 276800, 277435, 277499, 277838, 278099, 280514, 281218, 281667, 282818, 283102, 283299, 284667, 285963, 286089, 286171, 287816, 288030, 288386, 290618, 290735, 291147, 293475, 293670, 293929, 294178, 294714, 294750, 294795, 294928, 295119, 295147, 295627, 295675, 296515, 296526, 297728, 298451, 298883, 299024, 300207, 301384, 302018, 302315, 302334, 304099, 304118, 305739, 308743, 308814, 311946, 312267, 312378, 313630, 313755, 313987, 314702, 314883, 315531, 315842, 316552, 317447, 318238, 319111, 319354, 319810, 321270, 321590, 321666, 321906, 322819, 323867, 324642, 325179, 325734, 326178, 326874, 326987, 327211, 328683, 329026, 329355, 329451, 330407, 331062, 332115, 332288, 332707, 332931, 334855, 335926, 335947, 336939, 338951, 340662, 341147, 341323, 341882, 342435, 342659, 343819, 344264, 345878, 346155, 346334, 347450, 348313, 349179, 349723, 350614, 350774, 351298, 351760, 352846, 352907, 353067, 353193, 353803, 356922, 357698, 359042, 360734, 362119, 363352, 363574, 363704, 364210, 364830, 364939, 365099, 365874, 365967, 367448, 367646, 367650, 368971, 369027, 369186, 369915, 371165, 372534, 372971, 373115, 373195, 373326, 373385, 373526, 374050, 374827, 375690, 376171, 376634, 376987, 377622, 379026, 379920, 380035, 380944, 381030, 382411, 383739, 383778, 384002, 385334, 385538, 387122, 389294, 390319, 390475, 391218, 393929, 394434, 395150, 395742, 396219, 397634, 398158, 398942, 400169, 400363, 400387, 400502, 400507, 401602, 401611, 403826, 404891, 407227, 407291, 409603, 409641, 409782, 410195, 410306, 411194, 411638, 411731, 412446, 412619, 412730, 413112, 413763, 414070, 414347, 414763, 415170, 416775, 417627, 418178, 418315, 418435, 418816, 419323, 419483, 420034, 420258, 421174, 421726, 422934, 423491, 426782, 427010, 427030, 427074, 427793, 428342, 428546, 428587, 428681, 429323, 429760, 429859, 430987, 432707, 432886, 433352, 433410, 433474, 434187, 435842, 436347, 436499, 436647, 436982, 437451, 439034, 439619, 440080, 440731, 441274, 441718, 442187, 442654, 443190, 443426, 443954, 444262, 444558, 447034, 447262, 449691, 449771, 450240, 450603, 450899, 451019, 451355, 451651, 451662, 453203, 454198, 454202, 455067, 456878, 457747, 458290, 458854, 459298, 459542, 459723, 459834, 460974, 461379, 461634, 461854, 462046, 462471, 462670, 464251, 464643, 464875, 466466, 467128, 468731, 468811, 469331, 471528, 473138, 474112, 476067, 476418, 478211, 478843, 479286, 479766, 481314, 482715, 485371, 485938, 487482, 489238, 489693, 489718, 490115, 491915, 492035, 492488, 492834, 493072, 493362, 495785, 496009, 498754, 498998, 499753, 500091, 500718, 501131, 501315, 501960, 502786, 503499, 504054, 504219, 504843, 505154, 507926, 508950, 508958, 509051, 509371, 509575, 509603, 510786, 510851, 512464, 513858, 514427, 514795, 515106, 515139, 515539, 515894, 517218, 517963, 518010, 518219, 518550, 518658, 518891, 518902, 519075, 519847, 520295, 520331, 521666, 522283, 523958, 524235 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 38, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 766/524288 of row parameter,
pairwise disjoint, disjoint from depth <= 18 classes and from mali's
largest paid row-13 class `n = 23 (mod 32)` (excluded largest
subclasses: 3415, 21719, 65079, 67927, 149271, 167703, 179543, 186711, 195415, 205143, 291031, 308631, 337239, 338775, 363543, 368407, 380247, 409815, 422679, 446007, 452983, 456023, 474903, 522967). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Depth19
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 238 (mod 524288): B = 1127247634 (mod 2473901162496), clock 38, endpoint 58844 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨1127247634, 2473901162496⟩, 38, [], 38⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127247634 2473901162496 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 570 (mod 524288): B = 2693820178 (mod 2473901162496), clock 38, endpoint 1265582 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨2693820178, 2473901162496⟩, 38, [], 38⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693820178 2473901162496 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1538 (mod 524288): B = 7261417234 (mod 2473901162496), clock 38, endpoint 10234442 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨7261417234, 2473901162496⟩, 38, [], 38⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7261417234 2473901162496 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2194 (mod 524288): B = 10356813586 (mod 2473901162496), clock 38, endpoint 43791536 + 10460353203 z. -/
def route3 : Chain :=
  ⟨⟨10356813586, 2473901162496⟩, 38, [], 38⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10356813586 2473901162496 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2891 (mod 524288): B = 13645672210 (mod 2473901162496), clock 38, endpoint 173093276 + 31381059609 z. -/
def route4 : Chain :=
  ⟨⟨13645672210, 2473901162496⟩, 38, [], 38⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13645672210 2473901162496 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3272 (mod 524288): B = 15443455762 (mod 2473901162496), clock 38, endpoint 7255478 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨15443455762, 2473901162496⟩, 38, [], 38⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15443455762 2473901162496 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3406 (mod 524288): B = 16075747090 (mod 2473901162496), clock 38, endpoint 839171 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨16075747090, 2473901162496⟩, 38, [], 38⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16075747090 2473901162496 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4103 (mod 524288): B = 19364605714 (mod 2473901162496), clock 38, endpoint 9097670 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨19364605714, 2473901162496⟩, 38, [], 38⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19364605714 2473901162496 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4406 (mod 524288): B = 20794339090 (mod 2473901162496), clock 38, endpoint 29308115 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨20794339090, 2473901162496⟩, 38, [], 38⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20794339090 2473901162496 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4691 (mod 524288): B = 22139137810 (mod 2473901162496), clock 38, endpoint 93610532 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨22139137810, 2473901162496⟩, 38, [], 38⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22139137810 2473901162496 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4738 (mod 524288): B = 22360911634 (mod 2473901162496), clock 38, endpoint 31516085 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨22360911634, 2473901162496⟩, 38, [], 38⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22360911634 2473901162496 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6990 (mod 524288): B = 32987180818 (mod 2473901162496), clock 38, endpoint 5165894 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨32987180818, 2473901162496⟩, 38, [], 38⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32987180818 2473901162496 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7051 (mod 524288): B = 33275014930 (mod 2473901162496), clock 38, endpoint 46898723 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨33275014930, 2473901162496⟩, 38, [], 38⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33275014930 2473901162496 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7414 (mod 524288): B = 34987863826 (mod 2473901162496), clock 38, endpoint 16437620 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨34987863826, 2473901162496⟩, 38, [], 38⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34987863826 2473901162496 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7858 (mod 524288): B = 37082918674 (mod 2473901162496), clock 38, endpoint 17421896 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨37082918674, 2473901162496⟩, 38, [], 38⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37082918674 2473901162496 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 8199 (mod 524288): B = 38691958546 (mod 2473901162496), clock 38, endpoint 54533513 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨38691958546, 2473901162496⟩, 38, [], 38⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38691958546 2473901162496 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 12834 (mod 524288): B = 60562632466 (mod 2473901162496), clock 38, endpoint 28452881 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨60562632466, 2473901162496⟩, 38, [], 38⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60562632466 2473901162496 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 12867 (mod 524288): B = 60718346002 (mod 2473901162496), clock 38, endpoint 256734326 + 10460353203 z. -/
def route17 : Chain :=
  ⟨⟨60718346002, 2473901162496⟩, 38, [], 38⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60718346002 2473901162496 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 12935 (mod 524288): B = 61039210258 (mod 2473901162496), clock 38, endpoint 258091031 + 10460353203 z. -/
def route18 : Chain :=
  ⟨⟨61039210258, 2473901162496⟩, 38, [], 38⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61039210258 2473901162496 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 14466 (mod 524288): B = 68263374610 (mod 2473901162496), clock 38, endpoint 288636839 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨68263374610, 2473901162496⟩, 38, [], 38⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68263374610 2473901162496 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 14838 (mod 524288): B = 70018690834 (mod 2473901162496), clock 38, endpoint 98686271 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨70018690834, 2473901162496⟩, 38, [], 38⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70018690834 2473901162496 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 14926 (mod 524288): B = 70433926930 (mod 2473901162496), clock 38, endpoint 33090506 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨70433926930, 2473901162496⟩, 38, [], 38⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70433926930 2473901162496 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 15190 (mod 524288): B = 71679635218 (mod 2473901162496), clock 38, endpoint 101027252 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨71679635218, 2473901162496⟩, 38, [], 38⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71679635218 2473901162496 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 16034 (mod 524288): B = 75662126866 (mod 2473901162496), clock 38, endpoint 35546762 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨75662126866, 2473901162496⟩, 38, [], 38⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75662126866 2473901162496 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 16386 (mod 524288): B = 77323071250 (mod 2473901162496), clock 38, endpoint 36327089 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨77323071250, 2473901162496⟩, 38, [], 38⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77323071250 2473901162496 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 16651 (mod 524288): B = 78573498130 (mod 2473901162496), clock 38, endpoint 110743652 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨78573498130, 2473901162496⟩, 38, [], 38⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78573498130 2473901162496 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 17033 (mod 524288): B = 80376000274 (mod 2473901162496), clock 38, endpoint 37761383 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨80376000274, 2473901162496⟩, 38, [], 38⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80376000274 2473901162496 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 17480 (mod 524288): B = 82485210898 (mod 2473901162496), clock 38, endpoint 38752310 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨82485210898, 2473901162496⟩, 38, [], 38⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82485210898 2473901162496 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 17787 (mod 524288): B = 83933818642 (mod 2473901162496), clock 38, endpoint 3194063138 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨83933818642, 2473901162496⟩, 38, [], 38⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83933818642 2473901162496 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 17923 (mod 524288): B = 84575547154 (mod 2473901162496), clock 38, endpoint 357609314 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨84575547154, 2473901162496⟩, 38, [], 38⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84575547154 2473901162496 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 17998 (mod 524288): B = 84929441554 (mod 2473901162496), clock 38, endpoint 13300211 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨84929441554, 2473901162496⟩, 38, [], 38⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84929441554 2473901162496 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 18667 (mod 524288): B = 88086179602 (mod 2473901162496), clock 38, endpoint 124151087 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨88086179602, 2473901162496⟩, 38, [], 38⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88086179602 2473901162496 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 18891 (mod 524288): B = 89143144210 (mod 2473901162496), clock 38, endpoint 376922405 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨89143144210, 2473901162496⟩, 38, [], 38⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89143144210 2473901162496 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 20122 (mod 524288): B = 94951730962 (mod 2473901162496), clock 38, endpoint 44609195 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨94951730962, 2473901162496⟩, 38, [], 38⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94951730962 2473901162496 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 22011 (mod 524288): B = 103865151250 (mod 2473901162496), clock 38, endpoint 439171211 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨103865151250, 2473901162496⟩, 38, [], 38⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103865151250 2473901162496 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 24839 (mod 524288): B = 117209329426 (mod 2473901162496), clock 38, endpoint 18355340 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨117209329426, 2473901162496⟩, 38, [], 38⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117209329426 2473901162496 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 26907 (mod 524288): B = 126967377682 (mod 2473901162496), clock 38, endpoint 536853953 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨126967377682, 2473901162496⟩, 38, [], 38⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126967377682 2473901162496 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 27318 (mod 524288): B = 128906718994 (mod 2473901162496), clock 38, endpoint 60561560 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨128906718994, 2473901162496⟩, 38, [], 38⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128906718994 2473901162496 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 27842 (mod 524288): B = 131379261202 (mod 2473901162496), clock 38, endpoint 185169548 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨131379261202, 2473901162496⟩, 38, [], 38⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131379261202 2473901162496 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 28619 (mod 524288): B = 135045607186 (mod 2473901162496), clock 38, endpoint 190336997 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨135045607186, 2473901162496⟩, 38, [], 38⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135045607186 2473901162496 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 29378 (mod 524288): B = 138627018514 (mod 2473901162496), clock 38, endpoint 195384737 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨138627018514, 2473901162496⟩, 38, [], 38⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138627018514 2473901162496 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 30006 (mod 524288): B = 141590294290 (mod 2473901162496), clock 38, endpoint 1796051333 + 31381059609 z. -/
def route41 : Chain :=
  ⟨⟨141590294290, 2473901162496⟩, 38, [], 38⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141590294290 2473901162496 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 30118 (mod 524288): B = 142118776594 (mod 2473901162496), clock 38, endpoint 200306117 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨142118776594, 2473901162496⟩, 38, [], 38⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142118776594 2473901162496 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 30266 (mod 524288): B = 142817128210 (mod 2473901162496), clock 38, endpoint 201290393 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨142817128210, 2473901162496⟩, 38, [], 38⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142817128210 2473901162496 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 30274 (mod 524288): B = 142854876946 (mod 2473901162496), clock 38, endpoint 604030790 + 10460353203 z. -/
def route44 : Chain :=
  ⟨⟨142854876946, 2473901162496⟩, 38, [], 38⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142854876946 2473901162496 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 31227 (mod 524288): B = 147351695122 (mod 2473901162496), clock 38, endpoint 207681536 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨147351695122, 2473901162496⟩, 38, [], 38⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147351695122 2473901162496 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 31414 (mod 524288): B = 148234071826 (mod 2473901162496), clock 38, endpoint 208925183 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨148234071826, 2473901162496⟩, 38, [], 38⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148234071826 2473901162496 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 31491 (mod 524288): B = 148597403410 (mod 2473901162496), clock 38, endpoint 1884935441 + 31381059609 z. -/
def route47 : Chain :=
  ⟨⟨148597403410, 2473901162496⟩, 38, [], 38⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148597403410 2473901162496 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 31643 (mod 524288): B = 149314629394 (mod 2473901162496), clock 38, endpoint 1894033343 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨149314629394, 2473901162496⟩, 38, [], 38⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149314629394 2473901162496 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 31883 (mod 524288): B = 150447091474 (mod 2473901162496), clock 38, endpoint 636132818 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨150447091474, 2473901162496⟩, 38, [], 38⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150447091474 2473901162496 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 31930 (mod 524288): B = 150668865298 (mod 2473901162496), clock 38, endpoint 212356847 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨150668865298, 2473901162496⟩, 38, [], 38⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150668865298 2473901162496 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 32137 (mod 524288): B = 151645613842 (mod 2473901162496), clock 38, endpoint 213733505 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨151645613842, 2473901162496⟩, 38, [], 38⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151645613842 2473901162496 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 33102 (mod 524288): B = 156199055122 (mod 2473901162496), clock 38, endpoint 73383752 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨156199055122, 2473901162496⟩, 38, [], 38⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156199055122 2473901162496 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 36846 (mod 524288): B = 173865463570 (mod 2473901162496), clock 38, endpoint 27227864 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨173865463570, 2473901162496⟩, 38, [], 38⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173865463570 2473901162496 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 37048 (mod 524288): B = 174818619154 (mod 2473901162496), clock 38, endpoint 82131392 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨174818619154, 2473901162496⟩, 38, [], 38⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174818619154 2473901162496 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 37776 (mod 524288): B = 178253754130 (mod 2473901162496), clock 38, endpoint 251235749 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨178253754130, 2473901162496⟩, 38, [], 38⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178253754130 2473901162496 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 39291 (mod 524288): B = 185402421010 (mod 2473901162496), clock 38, endpoint 2351801486 + 31381059609 z. -/
def route56 : Chain :=
  ⟨⟨185402421010, 2473901162496⟩, 38, [], 38⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185402421010 2473901162496 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 40139 (mod 524288): B = 189403787026 (mod 2473901162496), clock 38, endpoint 800852735 + 10460353203 z. -/
def route57 : Chain :=
  ⟨⟨189403787026, 2473901162496⟩, 38, [], 38⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189403787026 2473901162496 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 41323 (mod 524288): B = 194990599954 (mod 2473901162496), clock 38, endpoint 91608374 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨194990599954, 2473901162496⟩, 38, [], 38⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194990599954 2473901162496 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 41656 (mod 524288): B = 196561891090 (mod 2473901162496), clock 38, endpoint 92346581 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨196561891090, 2473901162496⟩, 38, [], 38⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196561891090 2473901162496 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 45110 (mod 524288): B = 212859907858 (mod 2473901162496), clock 38, endpoint 900031844 + 10460353203 z. -/
def route60 : Chain :=
  ⟨⟨212859907858, 2473901162496⟩, 38, [], 38⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212859907858 2473901162496 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 45442 (mod 524288): B = 214426480402 (mod 2473901162496), clock 38, endpoint 906655754 + 10460353203 z. -/
def route61 : Chain :=
  ⟨⟨214426480402, 2473901162496⟩, 38, [], 38⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214426480402 2473901162496 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 45451 (mod 524288): B = 214468947730 (mod 2473901162496), clock 38, endpoint 2720505953 + 31381059609 z. -/
def route62 : Chain :=
  ⟨⟨214468947730, 2473901162496⟩, 38, [], 38⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214468947730 2473901162496 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 46083 (mod 524288): B = 217451097874 (mod 2473901162496), clock 38, endpoint 919444691 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨217451097874, 2473901162496⟩, 38, [], 38⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217451097874 2473901162496 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 46859 (mod 524288): B = 221112725266 (mod 2473901162496), clock 38, endpoint 311642363 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨221112725266, 2473901162496⟩, 38, [], 38⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221112725266 2473901162496 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 49998 (mod 524288): B = 235924385554 (mod 2473901162496), clock 38, endpoint 12315494 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨235924385554, 2473901162496⟩, 38, [], 38⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235924385554 2473901162496 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 50178 (mod 524288): B = 236773732114 (mod 2473901162496), clock 38, endpoint 1001146250 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨236773732114, 2473901162496⟩, 38, [], 38⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236773732114 2473901162496 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 50427 (mod 524288): B = 237948661522 (mod 2473901162496), clock 38, endpoint 3018342548 + 31381059609 z. -/
def route67 : Chain :=
  ⟨⟨237948661522, 2473901162496⟩, 38, [], 38⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237948661522 2473901162496 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 51010 (mod 524288): B = 240699600658 (mod 2473901162496), clock 38, endpoint 1017745931 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨240699600658, 2473901162496⟩, 38, [], 38⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240699600658 2473901162496 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 51510 (mod 524288): B = 243058896658 (mod 2473901162496), clock 38, endpoint 1027721702 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨243058896658, 2473901162496⟩, 38, [], 38⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243058896658 2473901162496 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 52203 (mod 524288): B = 246328880914 (mod 2473901162496), clock 38, endpoint 3124644356 + 31381059609 z. -/
def route70 : Chain :=
  ⟨⟨246328880914, 2473901162496⟩, 38, [], 38⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246328880914 2473901162496 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 52274 (mod 524288): B = 246663900946 (mod 2473901162496), clock 38, endpoint 115884965 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨246663900946, 2473901162496⟩, 38, [], 38⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246663900946 2473901162496 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 52482 (mod 524288): B = 247645368082 (mod 2473901162496), clock 38, endpoint 349038200 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨247645368082, 2473901162496⟩, 38, [], 38⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247645368082 2473901162496 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 52699 (mod 524288): B = 248669302546 (mod 2473901162496), clock 38, endpoint 1051444082 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨248669302546, 2473901162496⟩, 38, [], 38⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248669302546 2473901162496 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 53259 (mod 524288): B = 251311714066 (mod 2473901162496), clock 38, endpoint 354205649 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨251311714066, 2473901162496⟩, 38, [], 38⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251311714066 2473901162496 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 53641 (mod 524288): B = 253114216210 (mod 2473901162496), clock 38, endpoint 118915382 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨253114216210, 2473901162496⟩, 38, [], 38⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253114216210 2473901162496 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 53814 (mod 524288): B = 253930532626 (mod 2473901162496), clock 38, endpoint 357896684 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨253930532626, 2473901162496⟩, 38, [], 38⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253930532626 2473901162496 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 54155 (mod 524288): B = 255539572498 (mod 2473901162496), clock 38, endpoint 1080493526 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨255539572498, 2473901162496⟩, 38, [], 38⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255539572498 2473901162496 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 54475 (mod 524288): B = 257049521938 (mod 2473901162496), clock 38, endpoint 1086878018 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨257049521938, 2473901162496⟩, 38, [], 38⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257049521938 2473901162496 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 55062 (mod 524288): B = 259819335442 (mod 2473901162496), clock 38, endpoint 1098589574 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨259819335442, 2473901162496⟩, 38, [], 38⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259819335442 2473901162496 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 55866 (mod 524288): B = 263613083410 (mod 2473901162496), clock 38, endpoint 3343891835 + 31381059609 z. -/
def route80 : Chain :=
  ⟨⟨263613083410, 2473901162496⟩, 38, [], 38⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263613083410 2473901162496 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 56674 (mod 524288): B = 267425705746 (mod 2473901162496), clock 38, endpoint 41879684 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨267425705746, 2473901162496⟩, 38, [], 38⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267425705746 2473901162496 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 57821 (mod 524288): B = 272837930770 (mod 2473901162496), clock 38, endpoint 128181764 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨272837930770, 2473901162496⟩, 38, [], 38⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272837930770 2473901162496 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 58267 (mod 524288): B = 274942422802 (mod 2473901162496), clock 38, endpoint 1162534259 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨274942422802, 2473901162496⟩, 38, [], 38⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274942422802 2473901162496 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 59371 (mod 524288): B = 280151748370 (mod 2473901162496), clock 38, endpoint 1184560760 + 10460353203 z. -/
def route84 : Chain :=
  ⟨⟨280151748370, 2473901162496⟩, 38, [], 38⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280151748370 2473901162496 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 59698 (mod 524288): B = 281694727954 (mod 2473901162496), clock 38, endpoint 1191084914 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨281694727954, 2473901162496⟩, 38, [], 38⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281694727954 2473901162496 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 60670 (mod 524288): B = 286281199378 (mod 2473901162496), clock 38, endpoint 44832512 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨286281199378, 2473901162496⟩, 38, [], 38⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286281199378 2473901162496 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 60935 (mod 524288): B = 287531626258 (mod 2473901162496), clock 38, endpoint 405254990 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨287531626258, 2473901162496⟩, 38, [], 38⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287531626258 2473901162496 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 61243 (mod 524288): B = 288984952594 (mod 2473901162496), clock 38, endpoint 135767783 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨288984952594, 2473901162496⟩, 38, [], 38⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288984952594 2473901162496 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 61435 (mod 524288): B = 289890922258 (mod 2473901162496), clock 38, endpoint 408580247 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨289890922258, 2473901162496⟩, 38, [], 38⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289890922258 2473901162496 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 61917 (mod 524288): B = 292165283602 (mod 2473901162496), clock 38, endpoint 411785795 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨292165283602, 2473901162496⟩, 38, [], 38⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292165283602 2473901162496 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 62464 (mod 524288): B = 294746353426 (mod 2473901162496), clock 38, endpoint 138474542 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨294746353426, 2473901162496⟩, 38, [], 38⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294746353426 2473901162496 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 63766 (mod 524288): B = 300889960210 (mod 2473901162496), clock 38, endpoint 424082594 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨300889960210, 2473901162496⟩, 38, [], 38⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300889960210 2473901162496 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 63874 (mod 524288): B = 301399568146 (mod 2473901162496), clock 38, endpoint 1274402546 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨301399568146, 2473901162496⟩, 38, [], 38⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301399568146 2473901162496 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 64431 (mod 524288): B = 304027823890 (mod 2473901162496), clock 38, endpoint 428505185 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨304027823890, 2473901162496⟩, 38, [], 38⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304027823890 2473901162496 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 65646 (mod 524288): B = 309760913170 (mod 2473901162496), clock 38, endpoint 48509507 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨309760913170, 2473901162496⟩, 38, [], 38⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309760913170 2473901162496 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 66590 (mod 524288): B = 314215264018 (mod 2473901162496), clock 38, endpoint 147621215 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨314215264018, 2473901162496⟩, 38, [], 38⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314215264018 2473901162496 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 67075 (mod 524288): B = 316503781138 (mod 2473901162496), clock 38, endpoint 4014802280 + 31381059609 z. -/
def route97 : Chain :=
  ⟨⟨316503781138, 2473901162496⟩, 38, [], 38⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316503781138 2473901162496 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 67331 (mod 524288): B = 317711740690 (mod 2473901162496), clock 38, endpoint 1343375021 + 10460353203 z. -/
def route98 : Chain :=
  ⟨⟨317711740690, 2473901162496⟩, 38, [], 38⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317711740690 2473901162496 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 68075 (mod 524288): B = 321222373138 (mod 2473901162496), clock 38, endpoint 452739656 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨321222373138, 2473901162496⟩, 38, [], 38⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321222373138 2473901162496 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 68680 (mod 524288): B = 324077121298 (mod 2473901162496), clock 38, endpoint 152254406 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨324077121298, 2473901162496⟩, 38, [], 38⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324077121298 2473901162496 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 69722 (mod 524288): B = 328993894162 (mod 2473901162496), clock 38, endpoint 463693052 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨328993894162, 2473901162496⟩, 38, [], 38⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328993894162 2473901162496 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 70850 (mod 524288): B = 334316465938 (mod 2473901162496), clock 38, endpoint 471194831 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨334316465938, 2473901162496⟩, 38, [], 38⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334316465938 2473901162496 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 71222 (mod 524288): B = 336071782162 (mod 2473901162496), clock 38, endpoint 473668823 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨336071782162, 2473901162496⟩, 38, [], 38⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336071782162 2473901162496 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 71970 (mod 524288): B = 339601288978 (mod 2473901162496), clock 38, endpoint 1435930217 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨339601288978, 2473901162496⟩, 38, [], 38⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339601288978 2473901162496 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 72194 (mod 524288): B = 340658253586 (mod 2473901162496), clock 38, endpoint 160044374 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨340658253586, 2473901162496⟩, 38, [], 38⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340658253586 2473901162496 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 72274 (mod 524288): B = 341035740946 (mod 2473901162496), clock 38, endpoint 480665162 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨341035740946, 2473901162496⟩, 38, [], 38⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341035740946 2473901162496 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 72531 (mod 524288): B = 342248419090 (mod 2473901162496), clock 38, endpoint 1447123031 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨342248419090, 2473901162496⟩, 38, [], 38⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342248419090 2473901162496 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 74938 (mod 524288): B = 353606070034 (mod 2473901162496), clock 38, endpoint 498382130 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨353606070034, 2473901162496⟩, 38, [], 38⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353606070034 2473901162496 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 75271 (mod 524288): B = 355177361170 (mod 2473901162496), clock 38, endpoint 500596751 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨355177361170, 2473901162496⟩, 38, [], 38⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355177361170 2473901162496 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 75318 (mod 524288): B = 355399134994 (mod 2473901162496), clock 38, endpoint 1502727977 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨355399134994, 2473901162496⟩, 38, [], 38⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355399134994 2473901162496 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 76291 (mod 524288): B = 359990325010 (mod 2473901162496), clock 38, endpoint 4566422468 + 31381059609 z. -/
def route111 : Chain :=
  ⟨⟨359990325010, 2473901162496⟩, 38, [], 38⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359990325010 2473901162496 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 76371 (mod 524288): B = 360367812370 (mod 2473901162496), clock 38, endpoint 1523736947 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨360367812370, 2473901162496⟩, 38, [], 38⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360367812370 2473901162496 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 76523 (mod 524288): B = 361085038354 (mod 2473901162496), clock 38, endpoint 169641065 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨361085038354, 2473901162496⟩, 38, [], 38⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361085038354 2473901162496 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 77362 (mod 524288): B = 365043937042 (mod 2473901162496), clock 38, endpoint 514502975 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨365043937042, 2473901162496⟩, 38, [], 38⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365043937042 2473901162496 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 77370 (mod 524288): B = 365081685778 (mod 2473901162496), clock 38, endpoint 1543668536 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨365081685778, 2473901162496⟩, 38, [], 38⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365081685778 2473901162496 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 77803 (mod 524288): B = 367124836114 (mod 2473901162496), clock 38, endpoint 1552307552 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨367124836114, 2473901162496⟩, 38, [], 38⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367124836114 2473901162496 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 78027 (mod 524288): B = 368181800722 (mod 2473901162496), clock 38, endpoint 518925566 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨368181800722, 2473901162496⟩, 38, [], 38⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368181800722 2473901162496 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 78798 (mod 524288): B = 371819835154 (mod 2473901162496), clock 38, endpoint 19409375 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨371819835154, 2473901162496⟩, 38, [], 38⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371819835154 2473901162496 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 79482 (mod 524288): B = 375047352082 (mod 2473901162496), clock 38, endpoint 176200688 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨375047352082, 2473901162496⟩, 38, [], 38⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375047352082 2473901162496 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 79674 (mod 524288): B = 375953321746 (mod 2473901162496), clock 38, endpoint 529878962 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨375953321746, 2473901162496⟩, 38, [], 38⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375953321746 2473901162496 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 81667 (mod 524288): B = 385357475602 (mod 2473901162496), clock 38, endpoint 1629400304 + 10460353203 z. -/
def route121 : Chain :=
  ⟨⟨385357475602, 2473901162496⟩, 38, [], 38⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385357475602 2473901162496 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 81782 (mod 524288): B = 385900113682 (mod 2473901162496), clock 38, endpoint 543898244 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨385900113682, 2473901162496⟩, 38, [], 38⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385900113682 2473901162496 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 82226 (mod 524288): B = 387995168530 (mod 2473901162496), clock 38, endpoint 546851072 + 3486784401 z. -/
def route123 : Chain :=
  ⟨⟨387995168530, 2473901162496⟩, 38, [], 38⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387995168530 2473901162496 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 82370 (mod 524288): B = 388674645778 (mod 2473901162496), clock 38, endpoint 1643426237 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨388674645778, 2473901162496⟩, 38, [], 38⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388674645778 2473901162496 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 83003 (mod 524288): B = 391661514514 (mod 2473901162496), clock 38, endpoint 552018521 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨391661514514, 2473901162496⟩, 38, [], 38⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391661514514 2473901162496 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 83659 (mod 524288): B = 394756910866 (mod 2473901162496), clock 38, endpoint 1669143773 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨394756910866, 2473901162496⟩, 38, [], 38⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394756910866 2473901162496 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 83984 (mod 524288): B = 396290453266 (mod 2473901162496), clock 38, endpoint 558542675 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨396290453266, 2473901162496⟩, 38, [], 38⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396290453266 2473901162496 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 84152 (mod 524288): B = 397083176722 (mod 2473901162496), clock 38, endpoint 559659962 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨397083176722, 2473901162496⟩, 38, [], 38⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397083176722 2473901162496 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 84547 (mod 524288): B = 398947020562 (mod 2473901162496), clock 38, endpoint 1686860741 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨398947020562, 2473901162496⟩, 38, [], 38⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398947020562 2473901162496 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 84899 (mod 524288): B = 400607964946 (mod 2473901162496), clock 38, endpoint 1693883684 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨400607964946, 2473901162496⟩, 38, [], 38⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400607964946 2473901162496 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 86126 (mod 524288): B = 406397677330 (mod 2473901162496), clock 38, endpoint 190929359 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨406397677330, 2473901162496⟩, 38, [], 38⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406397677330 2473901162496 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 86216 (mod 524288): B = 406822350610 (mod 2473901162496), clock 38, endpoint 63709625 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨406822350610, 2473901162496⟩, 38, [], 38⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406822350610 2473901162496 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 86267 (mod 524288): B = 407062998802 (mod 2473901162496), clock 38, endpoint 1721177390 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨407062998802, 2473901162496⟩, 38, [], 38⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407062998802 2473901162496 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 89634 (mod 524288): B = 422950498066 (mod 2473901162496), clock 38, endpoint 1788354227 + 10460353203 z. -/
def route134 : Chain :=
  ⟨⟨422950498066, 2473901162496⟩, 38, [], 38⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422950498066 2473901162496 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 90119 (mod 524288): B = 425239015186 (mod 2473901162496), clock 38, endpoint 199781192 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨425239015186, 2473901162496⟩, 38, [], 38⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425239015186 2473901162496 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 91003 (mod 524288): B = 429410250514 (mod 2473901162496), clock 38, endpoint 5447003654 + 31381059609 z. -/
def route136 : Chain :=
  ⟨⟨429410250514, 2473901162496⟩, 38, [], 38⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429410250514 2473901162496 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 92067 (mod 524288): B = 434430832402 (mod 2473901162496), clock 38, endpoint 612298775 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨434430832402, 2473901162496⟩, 38, [], 38⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434430832402 2473901162496 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 94731 (mod 524288): B = 447001161490 (mod 2473901162496), clock 38, endpoint 630015743 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨447001161490, 2473901162496⟩, 38, [], 38⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447001161490 2473901162496 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 96267 (mod 524288): B = 454248918802 (mod 2473901162496), clock 38, endpoint 640230932 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨454248918802, 2473901162496⟩, 38, [], 38⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454248918802 2473901162496 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 96459 (mod 524288): B = 455154888466 (mod 2473901162496), clock 38, endpoint 17320711403 + 94143178827 z. -/
def route140 : Chain :=
  ⟨⟨455154888466, 2473901162496⟩, 38, [], 38⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455154888466 2473901162496 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 96790 (mod 524288): B = 456716742418 (mod 2473901162496), clock 38, endpoint 643709150 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨456716742418, 2473901162496⟩, 38, [], 38⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456716742418 2473901162496 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 97218 (mod 524288): B = 458736299794 (mod 2473901162496), clock 38, endpoint 1939666709 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨458736299794, 2473901162496⟩, 38, [], 38⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458736299794 2473901162496 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 97382 (mod 524288): B = 459510148882 (mod 2473901162496), clock 38, endpoint 647646254 + 3486784401 z. -/
def route143 : Chain :=
  ⟨⟨459510148882, 2473901162496⟩, 38, [], 38⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459510148882 2473901162496 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 97931 (mod 524288): B = 462100655890 (mod 2473901162496), clock 38, endpoint 651297386 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨462100655890, 2473901162496⟩, 38, [], 38⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462100655890 2473901162496 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 98038 (mod 524288): B = 462605545234 (mod 2473901162496), clock 38, endpoint 217336331 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨462605545234, 2473901162496⟩, 38, [], 38⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462605545234 2473901162496 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 98504 (mod 524288): B = 464804409106 (mod 2473901162496), clock 38, endpoint 218369378 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨464804409106, 2473901162496⟩, 38, [], 38⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464804409106 2473901162496 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 99586 (mod 524288): B = 469909925650 (mod 2473901162496), clock 38, endpoint 1986911957 + 10460353203 z. -/
def route147 : Chain :=
  ⟨⟨469909925650, 2473901162496⟩, 38, [], 38⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469909925650 2473901162496 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 99835 (mod 524288): B = 471084855058 (mod 2473901162496), clock 38, endpoint 5975639669 + 31381059609 z. -/
def route148 : Chain :=
  ⟨⟨471084855058, 2473901162496⟩, 38, [], 38⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471084855058 2473901162496 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 101242 (mod 524288): B = 477723914002 (mod 2473901162496), clock 38, endpoint 673317236 + 3486784401 z. -/
def route149 : Chain :=
  ⟨⟨477723914002, 2473901162496⟩, 38, [], 38⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477723914002 2473901162496 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 102919 (mod 524288): B = 485636992786 (mod 2473901162496), clock 38, endpoint 228156716 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨485636992786, 2473901162496⟩, 38, [], 38⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485636992786 2473901162496 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 103222 (mod 524288): B = 487066726162 (mod 2473901162496), clock 38, endpoint 686485253 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨487066726162, 2473901162496⟩, 38, [], 38⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487066726162 2473901162496 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 103627 (mod 524288): B = 488977755922 (mod 2473901162496), clock 38, endpoint 6202608392 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨488977755922, 2473901162496⟩, 38, [], 38⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488977755922 2473901162496 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 104395 (mod 524288): B = 492601634578 (mod 2473901162496), clock 38, endpoint 2082858914 + 10460353203 z. -/
def route153 : Chain :=
  ⟨⟨492601634578, 2473901162496⟩, 38, [], 38⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492601634578 2473901162496 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 105462 (mod 524288): B = 497636372242 (mod 2473901162496), clock 38, endpoint 2104147208 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨497636372242, 2473901162496⟩, 38, [], 38⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497636372242 2473901162496 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 105694 (mod 524288): B = 498731085586 (mod 2473901162496), clock 38, endpoint 234308441 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨498731085586, 2473901162496⟩, 38, [], 38⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498731085586 2473901162496 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 106219 (mod 524288): B = 501208346386 (mod 2473901162496), clock 38, endpoint 706416842 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨501208346386, 2473901162496⟩, 38, [], 38⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501208346386 2473901162496 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 107419 (mod 524288): B = 506870656786 (mod 2473901162496), clock 38, endpoint 6429577115 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨506870656786, 2473901162496⟩, 38, [], 38⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506870656786 2473901162496 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 107675 (mod 524288): B = 508078616338 (mod 2473901162496), clock 38, endpoint 2148299966 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨508078616338, 2473901162496⟩, 38, [], 38⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508078616338 2473901162496 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 108342 (mod 524288): B = 511225917202 (mod 2473901162496), clock 38, endpoint 240178628 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨511225917202, 2473901162496⟩, 38, [], 38⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511225917202 2473901162496 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 108539 (mod 524288): B = 512155479826 (mod 2473901162496), clock 38, endpoint 2165538098 + 10460353203 z. -/
def route160 : Chain :=
  ⟨⟨512155479826, 2473901162496⟩, 38, [], 38⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512155479826 2473901162496 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 109315 (mod 524288): B = 515817107218 (mod 2473901162496), clock 38, endpoint 19629184430 + 94143178827 z. -/
def route161 : Chain :=
  ⟨⟨515817107218, 2473901162496⟩, 38, [], 38⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515817107218 2473901162496 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 110302 (mod 524288): B = 520474357522 (mod 2473901162496), clock 38, endpoint 244523630 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨520474357522, 2473901162496⟩, 38, [], 38⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520474357522 2473901162496 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 110851 (mod 524288): B = 523064864530 (mod 2473901162496), clock 38, endpoint 2211666059 + 10460353203 z. -/
def route163 : Chain :=
  ⟨⟨523064864530, 2473901162496⟩, 38, [], 38⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523064864530 2473901162496 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 111438 (mod 524288): B = 525834678034 (mod 2473901162496), clock 38, endpoint 82347320 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨525834678034, 2473901162496⟩, 38, [], 38⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525834678034 2473901162496 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 111563 (mod 524288): B = 526424502034 (mod 2473901162496), clock 38, endpoint 6677614667 + 31381059609 z. -/
def route165 : Chain :=
  ⟨⟨526424502034, 2473901162496⟩, 38, [], 38⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526424502034 2473901162496 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 111688 (mod 524288): B = 527014326034 (mod 2473901162496), clock 38, endpoint 247596167 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨527014326034, 2473901162496⟩, 38, [], 38⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527014326034 2473901162496 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 113173 (mod 524288): B = 534021435154 (mod 2473901162496), clock 38, endpoint 752664512 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨534021435154, 2473901162496⟩, 38, [], 38⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534021435154 2473901162496 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 113334 (mod 524288): B = 534781128466 (mod 2473901162496), clock 38, endpoint 251245082 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨534781128466, 2473901162496⟩, 38, [], 38⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534781128466 2473901162496 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 113539 (mod 524288): B = 535748439826 (mod 2473901162496), clock 38, endpoint 2265295799 + 10460353203 z. -/
def route169 : Chain :=
  ⟨⟨535748439826, 2473901162496⟩, 38, [], 38⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535748439826 2473901162496 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 114653 (mod 524288): B = 541004951314 (mod 2473901162496), clock 38, endpoint 762507272 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨541004951314, 2473901162496⟩, 38, [], 38⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541004951314 2473901162496 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 115960 (mod 524288): B = 547172151058 (mod 2473901162496), clock 38, endpoint 257066498 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨547172151058, 2473901162496⟩, 38, [], 38⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547172151058 2473901162496 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 116098 (mod 524288): B = 547823316754 (mod 2473901162496), clock 38, endpoint 2316351791 + 10460353203 z. -/
def route172 : Chain :=
  ⟨⟨547823316754, 2473901162496⟩, 38, [], 38⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547823316754 2473901162496 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 116635 (mod 524288): B = 550357200658 (mod 2473901162496), clock 38, endpoint 6981197303 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨550357200658, 2473901162496⟩, 38, [], 38⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550357200658 2473901162496 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 117422 (mod 524288): B = 554070732562 (mod 2473901162496), clock 38, endpoint 260307515 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨554070732562, 2473901162496⟩, 38, [], 38⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554070732562 2473901162496 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 117627 (mod 524288): B = 555038043922 (mod 2473901162496), clock 38, endpoint 2346857696 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨555038043922, 2473901162496⟩, 38, [], 38⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555038043922 2473901162496 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 118667 (mod 524288): B = 559945379602 (mod 2473901162496), clock 38, endpoint 789202433 + 3486784401 z. -/
def route176 : Chain :=
  ⟨⟨559945379602, 2473901162496⟩, 38, [], 38⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559945379602 2473901162496 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 122274 (mod 524288): B = 576965340946 (mod 2473901162496), clock 38, endpoint 813190835 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨576965340946, 2473901162496⟩, 38, [], 38⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576965340946 2473901162496 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 122571 (mod 524288): B = 578366762770 (mod 2473901162496), clock 38, endpoint 815166038 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨578366762770, 2473901162496⟩, 38, [], 38⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578366762770 2473901162496 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 122755 (mod 524288): B = 579234983698 (mod 2473901162496), clock 38, endpoint 816389732 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨579234983698, 2473901162496⟩, 38, [], 38⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579234983698 2473901162496 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 123126 (mod 524288): B = 580985581330 (mod 2473901162496), clock 38, endpoint 818857073 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨580985581330, 2473901162496⟩, 38, [], 38⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580985581330 2473901162496 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 125347 (mod 524288): B = 591465574162 (mod 2473901162496), clock 38, endpoint 2500883588 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨591465574162, 2473901162496⟩, 38, [], 38⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591465574162 2473901162496 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 126811 (mod 524288): B = 598373592850 (mod 2473901162496), clock 38, endpoint 7590277928 + 31381059609 z. -/
def route182 : Chain :=
  ⟨⟨598373592850, 2473901162496⟩, 38, [], 38⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598373592850 2473901162496 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 127067 (mod 524288): B = 599581552402 (mod 2473901162496), clock 38, endpoint 2535200237 + 10460353203 z. -/
def route183 : Chain :=
  ⟨⟨599581552402, 2473901162496⟩, 38, [], 38⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599581552402 2473901162496 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 127990 (mod 524288): B = 603936812818 (mod 2473901162496), clock 38, endpoint 851205170 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨603936812818, 2473901162496⟩, 38, [], 38⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603936812818 2473901162496 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 130819 (mod 524288): B = 617285709586 (mod 2473901162496), clock 38, endpoint 7830175250 + 31381059609 z. -/
def route185 : Chain :=
  ⟨⟨617285709586, 2473901162496⟩, 38, [], 38⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617285709586 2473901162496 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 132894 (mod 524288): B = 627076787986 (mod 2473901162496), clock 38, endpoint 883819289 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨627076787986, 2473901162496⟩, 38, [], 38⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627076787986 2473901162496 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 134310 (mod 524288): B = 633758314258 (mod 2473901162496), clock 38, endpoint 297745472 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨633758314258, 2473901162496⟩, 38, [], 38⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633758314258 2473901162496 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 134873 (mod 524288): B = 636414881554 (mod 2473901162496), clock 38, endpoint 896980655 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨636414881554, 2473901162496⟩, 38, [], 38⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636414881554 2473901162496 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 135106 (mod 524288): B = 637514313490 (mod 2473901162496), clock 38, endpoint 299510075 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨637514313490, 2473901162496⟩, 38, [], 38⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637514313490 2473901162496 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 135864 (mod 524288): B = 641091006226 (mod 2473901162496), clock 38, endpoint 301190438 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨641091006226, 2473901162496⟩, 38, [], 38⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641091006226 2473901162496 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 137611 (mod 524288): B = 649334386450 (mod 2473901162496), clock 38, endpoint 2745569279 + 10460353203 z. -/
def route191 : Chain :=
  ⟨⟨649334386450, 2473901162496⟩, 38, [], 38⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649334386450 2473901162496 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 140883 (mod 524288): B = 664773619474 (mod 2473901162496), clock 38, endpoint 936950240 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨664773619474, 2473901162496⟩, 38, [], 38⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664773619474 2473901162496 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 141278 (mod 524288): B = 666637463314 (mod 2473901162496), clock 38, endpoint 939577193 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨666637463314, 2473901162496⟩, 38, [], 38⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666637463314 2473901162496 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 141346 (mod 524288): B = 666958327570 (mod 2473901162496), clock 38, endpoint 940029428 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨666958327570, 2473901162496⟩, 38, [], 38⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666958327570 2473901162496 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 142511 (mod 524288): B = 672455487250 (mod 2473901162496), clock 38, endpoint 947777276 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨672455487250, 2473901162496⟩, 38, [], 38⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672455487250 2473901162496 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 142813 (mod 524288): B = 673880502034 (mod 2473901162496), clock 38, endpoint 949785731 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨673880502034, 2473901162496⟩, 38, [], 38⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673880502034 2473901162496 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 143030 (mod 524288): B = 674904436498 (mod 2473901162496), clock 38, endpoint 951228893 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨674904436498, 2473901162496⟩, 38, [], 38⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674904436498 2473901162496 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 143463 (mod 524288): B = 676947586834 (mod 2473901162496), clock 38, endpoint 2862325694 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨676947586834, 2473901162496⟩, 38, [], 38⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676947586834 2473901162496 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 143837 (mod 524288): B = 678712340242 (mod 2473901162496), clock 38, endpoint 318865286 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨678712340242, 2473901162496⟩, 38, [], 38⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678712340242 2473901162496 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 145694 (mod 524288): B = 687474765586 (mod 2473901162496), clock 38, endpoint 968945861 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨687474765586, 2473901162496⟩, 38, [], 38⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687474765586 2473901162496 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 146626 (mod 524288): B = 691872493330 (mod 2473901162496), clock 38, endpoint 2925432416 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨691872493330, 2473901162496⟩, 38, [], 38⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691872493330 2473901162496 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 147339 (mod 524288): B = 695236849426 (mod 2473901162496), clock 38, endpoint 979885955 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨695236849426, 2473901162496⟩, 38, [], 38⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695236849426 2473901162496 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 148098 (mod 524288): B = 698818260754 (mod 2473901162496), clock 38, endpoint 984933695 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨698818260754, 2473901162496⟩, 38, [], 38⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698818260754 2473901162496 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 148994 (mod 524288): B = 703046119186 (mod 2473901162496), clock 38, endpoint 2972677664 + 10460353203 z. -/
def route204 : Chain :=
  ⟨⟨703046119186, 2473901162496⟩, 38, [], 38⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703046119186 2473901162496 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 151427 (mod 524288): B = 714526453522 (mod 2473901162496), clock 38, endpoint 1007073254 + 3486784401 z. -/
def route205 : Chain :=
  ⟨⟨714526453522, 2473901162496⟩, 38, [], 38⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714526453522 2473901162496 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 152315 (mod 524288): B = 718716563218 (mod 2473901162496), clock 38, endpoint 1012978910 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨718716563218, 2473901162496⟩, 38, [], 38⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718716563218 2473901162496 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 152798 (mod 524288): B = 720995643154 (mod 2473901162496), clock 38, endpoint 1016191109 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨720995643154, 2473901162496⟩, 38, [], 38⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720995643154 2473901162496 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 153142 (mod 524288): B = 722618838802 (mod 2473901162496), clock 38, endpoint 339492962 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨722618838802, 2473901162496⟩, 38, [], 38⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722618838802 2473901162496 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 153659 (mod 524288): B = 725058350866 (mod 2473901162496), clock 38, endpoint 340639067 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨725058350866, 2473901162496⟩, 38, [], 38⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725058350866 2473901162496 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 153883 (mod 524288): B = 726115315474 (mod 2473901162496), clock 38, endpoint 3070220744 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨726115315474, 2473901162496⟩, 38, [], 38⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726115315474 2473901162496 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 155214 (mod 524288): B = 732395761426 (mod 2473901162496), clock 38, endpoint 114695417 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨732395761426, 2473901162496⟩, 38, [], 38⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732395761426 2473901162496 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 156847 (mod 524288): B = 740101222162 (mod 2473901162496), clock 38, endpoint 1043119037 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨740101222162, 2473901162496⟩, 38, [], 38⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740101222162 2473901162496 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 156894 (mod 524288): B = 740322995986 (mod 2473901162496), clock 38, endpoint 3130294835 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨740322995986, 2473901162496⟩, 38, [], 38⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740322995986 2473901162496 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 157065 (mod 524288): B = 741129875218 (mod 2473901162496), clock 38, endpoint 348189617 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨741129875218, 2473901162496⟩, 38, [], 38⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741129875218 2473901162496 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 157094 (mod 524288): B = 741266714386 (mod 2473901162496), clock 38, endpoint 1044761714 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨741266714386, 2473901162496⟩, 38, [], 38⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741266714386 2473901162496 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 157250 (mod 524288): B = 742002814738 (mod 2473901162496), clock 38, endpoint 3137397581 + 10460353203 z. -/
def route216 : Chain :=
  ⟨⟨742002814738, 2473901162496⟩, 38, [], 38⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742002814738 2473901162496 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 157755 (mod 524288): B = 744385703698 (mod 2473901162496), clock 38, endpoint 1049157704 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨744385703698, 2473901162496⟩, 38, [], 38⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744385703698 2473901162496 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 158419 (mod 524288): B = 747518848786 (mod 2473901162496), clock 38, endpoint 1053573644 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨747518848786, 2473901162496⟩, 38, [], 38⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747518848786 2473901162496 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 158859 (mod 524288): B = 749595029266 (mod 2473901162496), clock 38, endpoint 3169499609 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨749595029266, 2473901162496⟩, 38, [], 38⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749595029266 2473901162496 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 158939 (mod 524288): B = 749972516626 (mod 2473901162496), clock 38, endpoint 3171095732 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨749972516626, 2473901162496⟩, 38, [], 38⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749972516626 2473901162496 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 160016 (mod 524288): B = 755054440210 (mod 2473901162496), clock 38, endpoint 1064194514 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨755054440210, 2473901162496⟩, 38, [], 38⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755054440210 2473901162496 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 162027 (mod 524288): B = 764543528722 (mod 2473901162496), clock 38, endpoint 1077568697 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨764543528722, 2473901162496⟩, 38, [], 38⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764543528722 2473901162496 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 162582 (mod 524288): B = 767162347282 (mod 2473901162496), clock 38, endpoint 1081259732 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨767162347282, 2473901162496⟩, 38, [], 38⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767162347282 2473901162496 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 162651 (mod 524288): B = 767487930130 (mod 2473901162496), clock 38, endpoint 3245155850 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨767487930130, 2473901162496⟩, 38, [], 38⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767487930130 2473901162496 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 162723 (mod 524288): B = 767827668754 (mod 2473901162496), clock 38, endpoint 360732485 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨767827668754, 2473901162496⟩, 38, [], 38⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767827668754 2473901162496 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 162742 (mod 524288): B = 767917322002 (mod 2473901162496), clock 38, endpoint 360774605 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨767917322002, 2473901162496⟩, 38, [], 38⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767917322002 2473901162496 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 163099 (mod 524288): B = 769601859346 (mod 2473901162496), clock 38, endpoint 1084698047 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨769601859346, 2473901162496⟩, 38, [], 38⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769601859346 2473901162496 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 165449 (mod 524288): B = 780690550546 (mod 2473901162496), clock 38, endpoint 1100326754 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨780690550546, 2473901162496⟩, 38, [], 38⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780690550546 2473901162496 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 166072 (mod 524288): B = 783630233362 (mod 2473901162496), clock 38, endpoint 368156675 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨783630233362, 2473901162496⟩, 38, [], 38⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783630233362 2473901162496 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 166690 (mod 524288): B = 786546323218 (mod 2473901162496), clock 38, endpoint 3325740122 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨786546323218, 2473901162496⟩, 38, [], 38⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786546323218 2473901162496 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 166779 (mod 524288): B = 786966277906 (mod 2473901162496), clock 38, endpoint 9982547426 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨786966277906, 2473901162496⟩, 38, [], 38⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786966277906 2473901162496 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 166946 (mod 524288): B = 787754282770 (mod 2473901162496), clock 38, endpoint 9992543150 + 31381059609 z. -/
def route232 : Chain :=
  ⟨⟨787754282770, 2473901162496⟩, 38, [], 38⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787754282770 2473901162496 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 167035 (mod 524288): B = 788174237458 (mod 2473901162496), clock 38, endpoint 3332623403 + 10460353203 z. -/
def route233 : Chain :=
  ⟨⟨788174237458, 2473901162496⟩, 38, [], 38⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788174237458 2473901162496 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 167474 (mod 524288): B = 790245699346 (mod 2473901162496), clock 38, endpoint 3341382131 + 10460353203 z. -/
def route234 : Chain :=
  ⟨⟨790245699346, 2473901162496⟩, 38, [], 38⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790245699346 2473901162496 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 167496 (mod 524288): B = 790349508370 (mod 2473901162496), clock 38, endpoint 371313452 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨790349508370, 2473901162496⟩, 38, [], 38⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790349508370 2473901162496 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 167555 (mod 524288): B = 790627905298 (mod 2473901162496), clock 38, endpoint 3342998204 + 10460353203 z. -/
def route236 : Chain :=
  ⟨⟨790627905298, 2473901162496⟩, 38, [], 38⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790627905298 2473901162496 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 169038 (mod 524288): B = 797625577234 (mod 2473901162496), clock 38, endpoint 124910606 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨797625577234, 2473901162496⟩, 38, [], 38⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797625577234 2473901162496 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 173051 (mod 524288): B = 816561286930 (mod 2473901162496), clock 38, endpoint 1150883957 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨816561286930, 2473901162496⟩, 38, [], 38⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816561286930 2473901162496 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 173195 (mod 524288): B = 817240764178 (mod 2473901162496), clock 38, endpoint 3455524892 + 10460353203 z. -/
def route239 : Chain :=
  ⟨⟨817240764178, 2473901162496⟩, 38, [], 38⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817240764178 2473901162496 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 173865 (mod 524288): B = 820402220818 (mod 2473901162496), clock 38, endpoint 1156297475 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨820402220818, 2473901162496⟩, 38, [], 38⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820402220818 2473901162496 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 174198 (mod 524288): B = 821973511954 (mod 2473901162496), clock 38, endpoint 1158512096 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨821973511954, 2473901162496⟩, 38, [], 38⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821973511954 2473901162496 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 175290 (mod 524288): B = 827126214418 (mod 2473901162496), clock 38, endpoint 1165774457 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨827126214418, 2473901162496⟩, 38, [], 38⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827126214418 2473901162496 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 175694 (mod 524288): B = 829032525586 (mod 2473901162496), clock 38, endpoint 389487089 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨829032525586, 2473901162496⟩, 38, [], 38⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829032525586 2473901162496 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 175995 (mod 524288): B = 830452821778 (mod 2473901162496), clock 38, endpoint 10534167614 + 31381059609 z. -/
def route244 : Chain :=
  ⟨⟨830452821778, 2473901162496⟩, 38, [], 38⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830452821778 2473901162496 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 176075 (mod 524288): B = 830830309138 (mod 2473901162496), clock 38, endpoint 3512985329 + 10460353203 z. -/
def route245 : Chain :=
  ⟨⟨830830309138, 2473901162496⟩, 38, [], 38⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830830309138 2473901162496 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 176178 (mod 524288): B = 831316324114 (mod 2473901162496), clock 38, endpoint 1171680113 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨831316324114, 2473901162496⟩, 38, [], 38⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831316324114 2473901162496 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 177065 (mod 524288): B = 835501715218 (mod 2473901162496), clock 38, endpoint 1177579118 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨835501715218, 2473901162496⟩, 38, [], 38⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835501715218 2473901162496 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 178398 (mod 524288): B = 841791598354 (mod 2473901162496), clock 38, endpoint 1186444253 + 3486784401 z. -/
def route248 : Chain :=
  ⟨⟨841791598354, 2473901162496⟩, 38, [], 38⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841791598354 2473901162496 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 179378 (mod 524288): B = 846415818514 (mod 2473901162496), clock 38, endpoint 1192961756 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨846415818514, 2473901162496⟩, 38, [], 38⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846415818514 2473901162496 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 179400 (mod 524288): B = 846519627538 (mod 2473901162496), clock 38, endpoint 1193108069 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨846519627538, 2473901162496⟩, 38, [], 38⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846519627538 2473901162496 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 179704 (mod 524288): B = 847954079506 (mod 2473901162496), clock 38, endpoint 132792203 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨847954079506, 2473901162496⟩, 38, [], 38⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847954079506 2473901162496 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 181819 (mod 524288): B = 857933901586 (mod 2473901162496), clock 38, endpoint 1209195659 + 3486784401 z. -/
def route252 : Chain :=
  ⟨⟨857933901586, 2473901162496⟩, 38, [], 38⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857933901586 2473901162496 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 182592 (mod 524288): B = 861581373202 (mod 2473901162496), clock 38, endpoint 404778836 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨861581373202, 2473901162496⟩, 38, [], 38⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861581373202 2473901162496 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 182606 (mod 524288): B = 861647433490 (mod 2473901162496), clock 38, endpoint 1214429618 + 3486784401 z. -/
def route254 : Chain :=
  ⟨⟨861647433490, 2473901162496⟩, 38, [], 38⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861647433490 2473901162496 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 182818 (mod 524288): B = 862647774994 (mod 2473901162496), clock 38, endpoint 1215839522 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨862647774994, 2473901162496⟩, 38, [], 38⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862647774994 2473901162496 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 184495 (mod 524288): B = 870560853778 (mod 2473901162496), clock 38, endpoint 408997478 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨870560853778, 2473901162496⟩, 38, [], 38⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870560853778 2473901162496 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 185032 (mod 524288): B = 873094737682 (mod 2473901162496), clock 38, endpoint 136729307 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨873094737682, 2473901162496⟩, 38, [], 38⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873094737682 2473901162496 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 185685 (mod 524288): B = 876175978258 (mod 2473901162496), clock 38, endpoint 1234906544 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨876175978258, 2473901162496⟩, 38, [], 38⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876175978258 2473901162496 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 186379 (mod 524288): B = 879450681106 (mod 2473901162496), clock 38, endpoint 3718566002 + 10460353203 z. -/
def route259 : Chain :=
  ⟨⟨879450681106, 2473901162496⟩, 38, [], 38⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879450681106 2473901162496 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 186742 (mod 524288): B = 881163530002 (mod 2473901162496), clock 38, endpoint 3725808410 + 10460353203 z. -/
def route260 : Chain :=
  ⟨⟨881163530002, 2473901162496⟩, 38, [], 38⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881163530002 2473901162496 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 187682 (mod 524288): B = 885599006482 (mod 2473901162496), clock 38, endpoint 11233688573 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨885599006482, 2473901162496⟩, 38, [], 38⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885599006482 2473901162496 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 188990 (mod 524288): B = 891770924818 (mod 2473901162496), clock 38, endpoint 139654055 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨891770924818, 2473901162496⟩, 38, [], 38⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891770924818 2473901162496 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 191106 (mod 524288): B = 901755465490 (mod 2473901162496), clock 38, endpoint 1270958978 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨901755465490, 2473901162496⟩, 38, [], 38⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901755465490 2473901162496 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 191363 (mod 524288): B = 902968143634 (mod 2473901162496), clock 38, endpoint 11454013433 + 31381059609 z. -/
def route264 : Chain :=
  ⟨⟨902968143634, 2473901162496⟩, 38, [], 38⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902968143634 2473901162496 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 191888 (mod 524288): B = 905445404434 (mod 2473901162496), clock 38, endpoint 1276159679 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨905445404434, 2473901162496⟩, 38, [], 38⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905445404434 2473901162496 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 191995 (mod 524288): B = 905950293778 (mod 2473901162496), clock 38, endpoint 3830613851 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨905950293778, 2473901162496⟩, 38, [], 38⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905950293778 2473901162496 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 192770 (mod 524288): B = 909607202578 (mod 2473901162496), clock 38, endpoint 1282025432 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨909607202578, 2473901162496⟩, 38, [], 38⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909607202578 2473901162496 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 192834 (mod 524288): B = 909909192466 (mod 2473901162496), clock 38, endpoint 3847353194 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨909909192466, 2473901162496⟩, 38, [], 38⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909909192466 2473901162496 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 193310 (mod 524288): B = 912155242258 (mod 2473901162496), clock 38, endpoint 1285616711 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨912155242258, 2473901162496⟩, 38, [], 38⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912155242258 2473901162496 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 193543 (mod 524288): B = 913254674194 (mod 2473901162496), clock 38, endpoint 429055427 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨913254674194, 2473901162496⟩, 38, [], 38⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913254674194 2473901162496 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 193586 (mod 524288): B = 913457573650 (mod 2473901162496), clock 38, endpoint 1287452252 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨913457573650, 2473901162496⟩, 38, [], 38⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913457573650 2473901162496 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 193966 (mod 524288): B = 915250638610 (mod 2473901162496), clock 38, endpoint 143331050 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨915250638610, 2473901162496⟩, 38, [], 38⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915250638610 2473901162496 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 194632 (mod 524288): B = 918393220882 (mod 2473901162496), clock 38, endpoint 143823188 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨918393220882, 2473901162496⟩, 38, [], 38⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918393220882 2473901162496 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 194747 (mod 524288): B = 918935858962 (mod 2473901162496), clock 38, endpoint 3885520490 + 10460353203 z. -/
def route274 : Chain :=
  ⟨⟨918935858962, 2473901162496⟩, 38, [], 38⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918935858962 2473901162496 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 195083 (mod 524288): B = 920521305874 (mod 2473901162496), clock 38, endpoint 1297408070 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨920521305874, 2473901162496⟩, 38, [], 38⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920521305874 2473901162496 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 195115 (mod 524288): B = 920672300818 (mod 2473901162496), clock 38, endpoint 3892862657 + 10460353203 z. -/
def route276 : Chain :=
  ⟨⟨920672300818, 2473901162496⟩, 38, [], 38⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920672300818 2473901162496 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 196034 (mod 524288): B = 925008686866 (mod 2473901162496), clock 38, endpoint 3911198123 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨925008686866, 2473901162496⟩, 38, [], 38⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925008686866 2473901162496 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 196331 (mod 524288): B = 926410108690 (mod 2473901162496), clock 38, endpoint 3917123732 + 10460353203 z. -/
def route278 : Chain :=
  ⟨⟨926410108690, 2473901162496⟩, 38, [], 38⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926410108690 2473901162496 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 196747 (mod 524288): B = 928373042962 (mod 2473901162496), clock 38, endpoint 1308474524 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨928373042962, 2473901162496⟩, 38, [], 38⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928373042962 2473901162496 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 196811 (mod 524288): B = 928675032850 (mod 2473901162496), clock 38, endpoint 3926700470 + 10460353203 z. -/
def route280 : Chain :=
  ⟨⟨928675032850, 2473901162496⟩, 38, [], 38⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928675032850 2473901162496 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 197682 (mod 524288): B = 932784926482 (mod 2473901162496), clock 38, endpoint 3944078264 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨932784926482, 2473901162496⟩, 38, [], 38⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932784926482 2473901162496 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 200011 (mod 524288): B = 943774527250 (mod 2473901162496), clock 38, endpoint 3990545399 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨943774527250, 2473901162496⟩, 38, [], 38⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943774527250 2473901162496 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 200706 (mod 524288): B = 947053948690 (mod 2473901162496), clock 38, endpoint 1334803907 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨947053948690, 2473901162496⟩, 38, [], 38⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947053948690 2473901162496 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 200942 (mod 524288): B = 948167536402 (mod 2473901162496), clock 38, endpoint 49495313 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨948167536402, 2473901162496⟩, 38, [], 38⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948167536402 2473901162496 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 201723 (mod 524288): B = 951852756754 (mod 2473901162496), clock 38, endpoint 1341567479 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨951852756754, 2473901162496⟩, 38, [], 38⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951852756754 2473901162496 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 202379 (mod 524288): B = 954948153106 (mod 2473901162496), clock 38, endpoint 4037790647 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨954948153106, 2473901162496⟩, 38, [], 38⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954948153106 2473901162496 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 202550 (mod 524288): B = 955755032338 (mod 2473901162496), clock 38, endpoint 449022485 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨955755032338, 2473901162496⟩, 38, [], 38⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955755032338 2473901162496 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 204510 (mod 524288): B = 965003472658 (mod 2473901162496), clock 38, endpoint 453367487 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨965003472658, 2473901162496⟩, 38, [], 38⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965003472658 2473901162496 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 205035 (mod 524288): B = 967480733458 (mod 2473901162496), clock 38, endpoint 1363593980 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨967480733458, 2473901162496⟩, 38, [], 38⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967480733458 2473901162496 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 205147 (mod 524288): B = 968009215762 (mod 2473901162496), clock 38, endpoint 4093016510 + 10460353203 z. -/
def route290 : Chain :=
  ⟨⟨968009215762, 2473901162496⟩, 38, [], 38⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968009215762 2473901162496 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 205474 (mod 524288): B = 969552195346 (mod 2473901162496), clock 38, endpoint 455504519 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨969552195346, 2473901162496⟩, 38, [], 38⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969552195346 2473901162496 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 205512 (mod 524288): B = 969731501842 (mod 2473901162496), clock 38, endpoint 455588759 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨969731501842, 2473901162496⟩, 38, [], 38⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969731501842 2473901162496 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 208395 (mod 524288): B = 983335202578 (mod 2473901162496), clock 38, endpoint 461979902 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨983335202578, 2473901162496⟩, 38, [], 38⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983335202578 2473901162496 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 208826 (mod 524288): B = 985368915730 (mod 2473901162496), clock 38, endpoint 1388806076 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨985368915730, 2473901162496⟩, 38, [], 38⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985368915730 2473901162496 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 209230 (mod 524288): B = 987275226898 (mod 2473901162496), clock 38, endpoint 51536774 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨987275226898, 2473901162496⟩, 38, [], 38⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987275226898 2473901162496 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 209899 (mod 524288): B = 990431964946 (mod 2473901162496), clock 38, endpoint 1395942077 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨990431964946, 2473901162496⟩, 38, [], 38⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990431964946 2473901162496 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 209963 (mod 524288): B = 990733954834 (mod 2473901162496), clock 38, endpoint 4189103129 + 10460353203 z. -/
def route297 : Chain :=
  ⟨⟨990733954834, 2473901162496⟩, 38, [], 38⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990733954834 2473901162496 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 210343 (mod 524288): B = 992527019794 (mod 2473901162496), clock 38, endpoint 1398894905 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨992527019794, 2473901162496⟩, 38, [], 38⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992527019794 2473901162496 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 210635 (mod 524288): B = 993904848658 (mod 2473901162496), clock 38, endpoint 4202510564 + 10460353203 z. -/
def route299 : Chain :=
  ⟨⟨993904848658, 2473901162496⟩, 38, [], 38⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993904848658 2473901162496 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 210894 (mod 524288): B = 995126963986 (mod 2473901162496), clock 38, endpoint 51946643 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨995126963986, 2473901162496⟩, 38, [], 38⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995126963986 2473901162496 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 211435 (mod 524288): B = 997679722258 (mod 2473901162496), clock 38, endpoint 1406157266 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨997679722258, 2473901162496⟩, 38, [], 38⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997679722258 2473901162496 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 211990 (mod 524288): B = 1000298540818 (mod 2473901162496), clock 38, endpoint 1409848301 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨1000298540818, 2473901162496⟩, 38, [], 38⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000298540818 2473901162496 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 213238 (mod 524288): B = 1006187343634 (mod 2473901162496), clock 38, endpoint 4254444425 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨1006187343634, 2473901162496⟩, 38, [], 38⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006187343634 2473901162496 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 213243 (mod 524288): B = 1006210936594 (mod 2473901162496), clock 38, endpoint 4254544181 + 10460353203 z. -/
def route304 : Chain :=
  ⟨⟨1006210936594, 2473901162496⟩, 38, [], 38⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006210936594 2473901162496 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 214466 (mod 524288): B = 1011981774610 (mod 2473901162496), clock 38, endpoint 4278944915 + 10460353203 z. -/
def route305 : Chain :=
  ⟨⟨1011981774610, 2473901162496⟩, 38, [], 38⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011981774610 2473901162496 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 214814 (mod 524288): B = 1013623844626 (mod 2473901162496), clock 38, endpoint 476209784 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨1013623844626, 2473901162496⟩, 38, [], 38⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013623844626 2473901162496 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 215179 (mod 524288): B = 1015346130706 (mod 2473901162496), clock 38, endpoint 38638533269 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨1015346130706, 2473901162496⟩, 38, [], 38⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015346130706 2473901162496 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 216108 (mod 524288): B = 1019729702674 (mod 2473901162496), clock 38, endpoint 479078372 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨1019729702674, 2473901162496⟩, 38, [], 38⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019729702674 2473901162496 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 216793 (mod 524288): B = 1022961938194 (mod 2473901162496), clock 38, endpoint 480596906 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨1022961938194, 2473901162496⟩, 38, [], 38⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022961938194 2473901162496 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 216910 (mod 524288): B = 1023514013458 (mod 2473901162496), clock 38, endpoint 480856277 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨1023514013458, 2473901162496⟩, 38, [], 38⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023514013458 2473901162496 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 217126 (mod 524288): B = 1024533229330 (mod 2473901162496), clock 38, endpoint 481335113 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨1024533229330, 2473901162496⟩, 38, [], 38⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024533229330 2473901162496 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 218306 (mod 524288): B = 1030101167890 (mod 2473901162496), clock 38, endpoint 4355558831 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨1030101167890, 2473901162496⟩, 38, [], 38⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030101167890 2473901162496 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 218631 (mod 524288): B = 1031634710290 (mod 2473901162496), clock 38, endpoint 1454014361 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨1031634710290, 2473901162496⟩, 38, [], 38⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031634710290 2473901162496 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 221942 (mod 524288): B = 1047257968402 (mod 2473901162496), clock 38, endpoint 1476034211 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨1047257968402, 2473901162496⟩, 38, [], 38⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047257968402 2473901162496 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 222347 (mod 524288): B = 1049168998162 (mod 2473901162496), clock 38, endpoint 13308549014 + 31381059609 z. -/
def route315 : Chain :=
  ⟨⟨1049168998162, 2473901162496⟩, 38, [], 38⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049168998162 2473901162496 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 222394 (mod 524288): B = 1049390771986 (mod 2473901162496), clock 38, endpoint 4437120728 + 10460353203 z. -/
def route316 : Chain :=
  ⟨⟨1049390771986, 2473901162496⟩, 38, [], 38⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049390771986 2473901162496 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 222607 (mod 524288): B = 1050395832082 (mod 2473901162496), clock 38, endpoint 1480456802 + 3486784401 z. -/
def route317 : Chain :=
  ⟨⟨1050395832082, 2473901162496⟩, 38, [], 38⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050395832082 2473901162496 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 223115 (mod 524288): B = 1052792876818 (mod 2473901162496), clock 38, endpoint 4451505788 + 10460353203 z. -/
def route318 : Chain :=
  ⟨⟨1052792876818, 2473901162496⟩, 38, [], 38⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052792876818 2473901162496 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 223522 (mod 524288): B = 1054713343762 (mod 2473901162496), clock 38, endpoint 4459626065 + 10460353203 z. -/
def route319 : Chain :=
  ⟨⟨1054713343762, 2473901162496⟩, 38, [], 38⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054713343762 2473901162496 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 223834 (mod 524288): B = 1056185544466 (mod 2473901162496), clock 38, endpoint 1488616982 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨1056185544466, 2473901162496⟩, 38, [], 38⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056185544466 2473901162496 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 224046 (mod 524288): B = 1057185885970 (mod 2473901162496), clock 38, endpoint 496675631 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨1057185885970, 2473901162496⟩, 38, [], 38⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057185885970 2473901162496 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 224194 (mod 524288): B = 1057884237586 (mod 2473901162496), clock 38, endpoint 4473033500 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨1057884237586, 2473901162496⟩, 38, [], 38⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057884237586 2473901162496 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 224722 (mod 524288): B = 1060375654162 (mod 2473901162496), clock 38, endpoint 1494522638 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨1060375654162, 2473901162496⟩, 38, [], 38⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060375654162 2473901162496 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 225394 (mod 524288): B = 1063546547986 (mod 2473901162496), clock 38, endpoint 499663928 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨1063546547986, 2473901162496⟩, 38, [], 38⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063546547986 2473901162496 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 226306 (mod 524288): B = 1067849903890 (mod 2473901162496), clock 38, endpoint 13545513461 + 31381059609 z. -/
def route325 : Chain :=
  ⟨⟨1067849903890, 2473901162496⟩, 38, [], 38⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067849903890 2473901162496 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 226395 (mod 524288): B = 1068269858578 (mod 2473901162496), clock 38, endpoint 4516946840 + 10460353203 z. -/
def route326 : Chain :=
  ⟨⟨1068269858578, 2473901162496⟩, 38, [], 38⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068269858578 2473901162496 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 227203 (mod 524288): B = 1072082480914 (mod 2473901162496), clock 38, endpoint 4533067685 + 10460353203 z. -/
def route327 : Chain :=
  ⟨⟨1072082480914, 2473901162496⟩, 38, [], 38⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072082480914 2473901162496 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 227403 (mod 524288): B = 1073026199314 (mod 2473901162496), clock 38, endpoint 13611173978 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨1073026199314, 2473901162496⟩, 38, [], 38⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073026199314 2473901162496 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 227579 (mod 524288): B = 1073856671506 (mod 2473901162496), clock 38, endpoint 4540569464 + 10460353203 z. -/
def route329 : Chain :=
  ⟨⟨1073856671506, 2473901162496⟩, 38, [], 38⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073856671506 2473901162496 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 227806 (mod 524288): B = 1074927791890 (mod 2473901162496), clock 38, endpoint 1515032822 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨1074927791890, 2473901162496⟩, 38, [], 38⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074927791890 2473901162496 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 228730 (mod 524288): B = 1079287770898 (mod 2473901162496), clock 38, endpoint 1521177896 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨1079287770898, 2473901162496⟩, 38, [], 38⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079287770898 2473901162496 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 230283 (mod 524288): B = 1086615744274 (mod 2473901162496), clock 38, endpoint 13783555289 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨1086615744274, 2473901162496⟩, 38, [], 38⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086615744274 2473901162496 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 231702 (mod 524288): B = 1093311426322 (mod 2473901162496), clock 38, endpoint 513647741 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨1093311426322, 2473901162496⟩, 38, [], 38⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093311426322 2473901162496 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 231707 (mod 524288): B = 1093335019282 (mod 2473901162496), clock 38, endpoint 13868788268 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨1093335019282, 2473901162496⟩, 38, [], 38⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093335019282 2473901162496 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 232666 (mod 524288): B = 1097860149010 (mod 2473901162496), clock 38, endpoint 515784773 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨1097860149010, 2473901162496⟩, 38, [], 38⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097860149010 2473901162496 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 233142 (mod 524288): B = 1100106198802 (mod 2473901162496), clock 38, endpoint 4651559885 + 10460353203 z. -/
def route336 : Chain :=
  ⟨⟨1100106198802, 2473901162496⟩, 38, [], 38⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100106198802 2473901162496 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 233694 (mod 524288): B = 1102710861586 (mod 2473901162496), clock 38, endpoint 1554191045 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨1102710861586, 2473901162496⟩, 38, [], 38⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102710861586 2473901162496 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 234187 (mod 524288): B = 1105037127442 (mod 2473901162496), clock 38, endpoint 1557469748 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨1105037127442, 2473901162496⟩, 38, [], 38⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105037127442 2473901162496 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 234306 (mod 524288): B = 1105598639890 (mod 2473901162496), clock 38, endpoint 42073051286 + 94143178827 z. -/
def route339 : Chain :=
  ⟨⟨1105598639890, 2473901162496⟩, 38, [], 38⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105598639890 2473901162496 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 234718 (mod 524288): B = 1107542699794 (mod 2473901162496), clock 38, endpoint 520333724 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨1107542699794, 2473901162496⟩, 38, [], 38⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107542699794 2473901162496 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 234902 (mod 524288): B = 1108410920722 (mod 2473901162496), clock 38, endpoint 520741622 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨1108410920722, 2473901162496⟩, 38, [], 38⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108410920722 2473901162496 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 235355 (mod 524288): B = 1110548442898 (mod 2473901162496), clock 38, endpoint 14087137925 + 31381059609 z. -/
def route342 : Chain :=
  ⟨⟨1110548442898, 2473901162496⟩, 38, [], 38⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110548442898 2473901162496 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 237827 (mod 524288): B = 1122212802322 (mod 2473901162496), clock 38, endpoint 4745032850 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨1122212802322, 2473901162496⟩, 38, [], 38⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122212802322 2473901162496 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 238750 (mod 524288): B = 1126568062738 (mod 2473901162496), clock 38, endpoint 176424005 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨1126568062738, 2473901162496⟩, 38, [], 38⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126568062738 2473901162496 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 239350 (mod 524288): B = 1129399217938 (mod 2473901162496), clock 38, endpoint 1591806350 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨1129399217938, 2473901162496⟩, 38, [], 38⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129399217938 2473901162496 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 239523 (mod 524288): B = 1130215534354 (mod 2473901162496), clock 38, endpoint 4778870663 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨1130215534354, 2473901162496⟩, 38, [], 38⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130215534354 2473901162496 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 239675 (mod 524288): B = 1130932760338 (mod 2473901162496), clock 38, endpoint 531322589 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨1130932760338, 2473901162496⟩, 38, [], 38⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130932760338 2473901162496 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 239883 (mod 524288): B = 1131914227474 (mod 2473901162496), clock 38, endpoint 129223436852 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨1131914227474, 2473901162496⟩, 38, [], 38⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131914227474 2473901162496 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 241291 (mod 524288): B = 1138558005010 (mod 2473901162496), clock 38, endpoint 1604714996 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨1138558005010, 2473901162496⟩, 38, [], 38⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138558005010 2473901162496 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 241846 (mod 524288): B = 1141176823570 (mod 2473901162496), clock 38, endpoint 1608406031 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨1141176823570, 2473901162496⟩, 38, [], 38⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141176823570 2473901162496 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 241954 (mod 524288): B = 1141686431506 (mod 2473901162496), clock 38, endpoint 4827372857 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨1141686431506, 2473901162496⟩, 38, [], 38⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141686431506 2473901162496 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 242178 (mod 524288): B = 1142743396114 (mod 2473901162496), clock 38, endpoint 1610614001 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨1142743396114, 2473901162496⟩, 38, [], 38⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142743396114 2473901162496 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 242187 (mod 524288): B = 1142785863442 (mod 2473901162496), clock 38, endpoint 4832021567 + 10460353203 z. -/
def route353 : Chain :=
  ⟨⟨1142785863442, 2473901162496⟩, 38, [], 38⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142785863442 2473901162496 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 242242 (mod 524288): B = 1143045386002 (mod 2473901162496), clock 38, endpoint 4833118901 + 10460353203 z. -/
def route354 : Chain :=
  ⟨⟨1143045386002, 2473901162496⟩, 38, [], 38⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143045386002 2473901162496 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 243446 (mod 524288): B = 1148726570770 (mod 2473901162496), clock 38, endpoint 4857140558 + 10460353203 z. -/
def route355 : Chain :=
  ⟨⟨1148726570770, 2473901162496⟩, 38, [], 38⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148726570770 2473901162496 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 246219 (mod 524288): B = 1161811226386 (mod 2473901162496), clock 38, endpoint 4912466177 + 10460353203 z. -/
def route356 : Chain :=
  ⟨⟨1161811226386, 2473901162496⟩, 38, [], 38⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161811226386 2473901162496 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 248402 (mod 524288): B = 1172111912722 (mod 2473901162496), clock 38, endpoint 4956020390 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨1172111912722, 2473901162496⟩, 38, [], 38⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172111912722 2473901162496 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 248654 (mod 524288): B = 1173300997906 (mod 2473901162496), clock 38, endpoint 183742526 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨1173300997906, 2473901162496⟩, 38, [], 38⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173300997906 2473901162496 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 250042 (mod 524288): B = 1179850403602 (mod 2473901162496), clock 38, endpoint 4988740916 + 10460353203 z. -/
def route359 : Chain :=
  ⟨⟨1179850403602, 2473901162496⟩, 38, [], 38⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179850403602 2473901162496 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 250243 (mod 524288): B = 1180798840594 (mod 2473901162496), clock 38, endpoint 1664250392 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨1180798840594, 2473901162496⟩, 38, [], 38⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180798840594 2473901162496 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 251131 (mod 524288): B = 1184988950290 (mod 2473901162496), clock 38, endpoint 1670156048 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨1184988950290, 2473901162496⟩, 38, [], 38⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184988950290 2473901162496 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 251273 (mod 524288): B = 1185658990354 (mod 2473901162496), clock 38, endpoint 557033474 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨1185658990354, 2473901162496⟩, 38, [], 38⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185658990354 2473901162496 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 251945 (mod 524288): B = 1188829884178 (mod 2473901162496), clock 38, endpoint 1675569566 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨1188829884178, 2473901162496⟩, 38, [], 38⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188829884178 2473901162496 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 252499 (mod 524288): B = 1191443984146 (mod 2473901162496), clock 38, endpoint 15113285552 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨1191443984146, 2473901162496⟩, 38, [], 38⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191443984146 2473901162496 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 252907 (mod 524288): B = 1193369169682 (mod 2473901162496), clock 38, endpoint 1681967360 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨1193369169682, 2473901162496⟩, 38, [], 38⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193369169682 2473901162496 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 254054 (mod 524288): B = 1198781394706 (mod 2473901162496), clock 38, endpoint 1689595499 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨1198781394706, 2473901162496⟩, 38, [], 38⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198781394706 2473901162496 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 255965 (mod 524288): B = 1207798624018 (mod 2473901162496), clock 38, endpoint 1702304630 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨1207798624018, 2473901162496⟩, 38, [], 38⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207798624018 2473901162496 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 256533 (mod 524288): B = 1210478784274 (mod 2473901162496), clock 38, endpoint 1706082122 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨1210478784274, 2473901162496⟩, 38, [], 38⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210478784274 2473901162496 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 256763 (mod 524288): B = 1211564060434 (mod 2473901162496), clock 38, endpoint 5122835219 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨1211564060434, 2473901162496⟩, 38, [], 38⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211564060434 2473901162496 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 257910 (mod 524288): B = 1216976285458 (mod 2473901162496), clock 38, endpoint 5145719636 + 10460353203 z. -/
def route370 : Chain :=
  ⟨⟨1216976285458, 2473901162496⟩, 38, [], 38⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216976285458 2473901162496 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 258354 (mod 524288): B = 1219071340306 (mod 2473901162496), clock 38, endpoint 5154578120 + 10460353203 z. -/
def route371 : Chain :=
  ⟨⟨1219071340306, 2473901162496⟩, 38, [], 38⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219071340306 2473901162496 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 258563 (mod 524288): B = 1220057526034 (mod 2473901162496), clock 38, endpoint 5158747991 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨1220057526034, 2473901162496⟩, 38, [], 38⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220057526034 2473901162496 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 259230 (mod 524288): B = 1223204826898 (mod 2473901162496), clock 38, endpoint 574672853 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨1223204826898, 2473901162496⟩, 38, [], 38⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223204826898 2473901162496 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 259246 (mod 524288): B = 1223280324370 (mod 2473901162496), clock 38, endpoint 574708322 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨1223280324370, 2473901162496⟩, 38, [], 38⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223280324370 2473901162496 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 259358 (mod 524288): B = 1223808806674 (mod 2473901162496), clock 38, endpoint 191652203 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨1223808806674, 2473901162496⟩, 38, [], 38⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223808806674 2473901162496 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 259667 (mod 524288): B = 1225266851602 (mod 2473901162496), clock 38, endpoint 5180774492 + 10460353203 z. -/
def route376 : Chain :=
  ⟨⟨1225266851602, 2473901162496⟩, 38, [], 38⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225266851602 2473901162496 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 260201 (mod 524288): B = 1227786579730 (mod 2473901162496), clock 38, endpoint 1730476205 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨1227786579730, 2473901162496⟩, 38, [], 38⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227786579730 2473901162496 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 261899 (mod 524288): B = 1235798748946 (mod 2473901162496), clock 38, endpoint 1741768778 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨1235798748946, 2473901162496⟩, 38, [], 38⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235798748946 2473901162496 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 263243 (mod 524288): B = 1242140536594 (mod 2473901162496), clock 38, endpoint 5252121200 + 10460353203 z. -/
def route379 : Chain :=
  ⟨⟨1242140536594, 2473901162496⟩, 38, [], 38⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242140536594 2473901162496 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 263278 (mod 524288): B = 1242305687314 (mod 2473901162496), clock 38, endpoint 194548871 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨1242305687314, 2473901162496⟩, 38, [], 38⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242305687314 2473901162496 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 264203 (mod 524288): B = 1246670384914 (mod 2473901162496), clock 38, endpoint 585697187 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨1246670384914, 2473901162496⟩, 38, [], 38⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246670384914 2473901162496 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 264222 (mod 524288): B = 1246760038162 (mod 2473901162496), clock 38, endpoint 585739307 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨1246760038162, 2473901162496⟩, 38, [], 38⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246760038162 2473901162496 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 264758 (mod 524288): B = 1249289203474 (mod 2473901162496), clock 38, endpoint 586927532 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨1249289203474, 2473901162496⟩, 38, [], 38⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249289203474 2473901162496 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 265609 (mod 524288): B = 1253304725266 (mod 2473901162496), clock 38, endpoint 196271354 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨1253304725266, 2473901162496⟩, 38, [], 38⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253304725266 2473901162496 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 266281 (mod 524288): B = 1256475619090 (mod 2473901162496), clock 38, endpoint 1770911327 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨1256475619090, 2473901162496⟩, 38, [], 38⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256475619090 2473901162496 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 266552 (mod 524288): B = 1257754357522 (mod 2473901162496), clock 38, endpoint 590904539 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨1257754357522, 2473901162496⟩, 38, [], 38⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257754357522 2473901162496 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 266614 (mod 524288): B = 1258046910226 (mod 2473901162496), clock 38, endpoint 1773125948 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨1258046910226, 2473901162496⟩, 38, [], 38⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258046910226 2473901162496 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 268371 (mod 524288): B = 1266337476370 (mod 2473901162496), clock 38, endpoint 1784810900 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨1266337476370, 2473901162496⟩, 38, [], 38⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266337476370 2473901162496 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 268854 (mod 524288): B = 1268616556306 (mod 2473901162496), clock 38, endpoint 1788023099 + 3486784401 z. -/
def route389 : Chain :=
  ⟨⟨1268616556306, 2473901162496⟩, 38, [], 38⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268616556306 2473901162496 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 269370 (mod 524288): B = 1271051349778 (mod 2473901162496), clock 38, endpoint 1791454763 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨1271051349778, 2473901162496⟩, 38, [], 38⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1271051349778 2473901162496 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 269563 (mod 524288): B = 1271962038034 (mod 2473901162496), clock 38, endpoint 48403934417 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨1271962038034, 2473901162496⟩, 38, [], 38⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1271962038034 2473901162496 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 270670 (mod 524288): B = 1277185519378 (mod 2473901162496), clock 38, endpoint 200011160 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨1277185519378, 2473901162496⟩, 38, [], 38⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277185519378 2473901162496 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 270825 (mod 524288): B = 1277916901138 (mod 2473901162496), clock 38, endpoint 600377087 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨1277916901138, 2473901162496⟩, 38, [], 38⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277916901138 2473901162496 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 273411 (mod 524288): B = 1290119180050 (mod 2473901162496), clock 38, endpoint 5454988463 + 10460353203 z. -/
def route394 : Chain :=
  ⟨⟨1290119180050, 2473901162496⟩, 38, [], 38⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290119180050 2473901162496 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 274155 (mod 524288): B = 1293629812498 (mod 2473901162496), clock 38, endpoint 607759157 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨1293629812498, 2473901162496⟩, 38, [], 38⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293629812498 2473901162496 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 275506 (mod 524288): B = 1300004630290 (mod 2473901162496), clock 38, endpoint 610754105 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨1300004630290, 2473901162496⟩, 38, [], 38⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300004630290 2473901162496 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 276731 (mod 524288): B = 1305784905490 (mod 2473901162496), clock 38, endpoint 16563682730 + 31381059609 z. -/
def route397 : Chain :=
  ⟨⟨1305784905490, 2473901162496⟩, 38, [], 38⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305784905490 2473901162496 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 276800 (mod 524288): B = 1306110488338 (mod 2473901162496), clock 38, endpoint 613622693 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨1306110488338, 2473901162496⟩, 38, [], 38⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306110488338 2473901162496 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 277435 (mod 524288): B = 1309106794258 (mod 2473901162496), clock 38, endpoint 1845091154 + 3486784401 z. -/
def route399 : Chain :=
  ⟨⟨1309106794258, 2473901162496⟩, 38, [], 38⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309106794258 2473901162496 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 277499 (mod 524288): B = 1309408784146 (mod 2473901162496), clock 38, endpoint 5536550360 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨1309408784146, 2473901162496⟩, 38, [], 38⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309408784146 2473901162496 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 277838 (mod 524288): B = 1311008386834 (mod 2473901162496), clock 38, endpoint 68435975 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨1311008386834, 2473901162496⟩, 38, [], 38⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1311008386834 2473901162496 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 278099 (mod 524288): B = 1312239939346 (mod 2473901162496), clock 38, endpoint 5548521284 + 10460353203 z. -/
def route402 : Chain :=
  ⟨⟨1312239939346, 2473901162496⟩, 38, [], 38⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312239939346 2473901162496 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 280514 (mod 524288): B = 1323635339026 (mod 2473901162496), clock 38, endpoint 50370338288 + 94143178827 z. -/
def route403 : Chain :=
  ⟨⟨1323635339026, 2473901162496⟩, 38, [], 38⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323635339026 2473901162496 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 281218 (mod 524288): B = 1326957227794 (mod 2473901162496), clock 38, endpoint 5610750140 + 10460353203 z. -/
def route404 : Chain :=
  ⟨⟨1326957227794, 2473901162496⟩, 38, [], 38⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326957227794 2473901162496 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 281667 (mod 524288): B = 1329075875602 (mod 2473901162496), clock 38, endpoint 5619708380 + 10460353203 z. -/
def route405 : Chain :=
  ⟨⟨1329075875602, 2473901162496⟩, 38, [], 38⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329075875602 2473901162496 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 282818 (mod 524288): B = 1334506974994 (mod 2473901162496), clock 38, endpoint 1880890868 + 3486784401 z. -/
def route406 : Chain :=
  ⟨⟨1334506974994, 2473901162496⟩, 38, [], 38⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334506974994 2473901162496 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 283102 (mod 524288): B = 1335847055122 (mod 2473901162496), clock 38, endpoint 1882779614 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨1335847055122, 2473901162496⟩, 38, [], 38⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335847055122 2473901162496 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 283299 (mod 524288): B = 1336776617746 (mod 2473901162496), clock 38, endpoint 1884089765 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨1336776617746, 2473901162496⟩, 38, [], 38⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336776617746 2473901162496 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 284667 (mod 524288): B = 1343231651602 (mod 2473901162496), clock 38, endpoint 17038689005 + 31381059609 z. -/
def route409 : Chain :=
  ⟨⟨1343231651602, 2473901162496⟩, 38, [], 38⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343231651602 2473901162496 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 285963 (mod 524288): B = 1349346946834 (mod 2473901162496), clock 38, endpoint 1901806733 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨1349346946834, 2473901162496⟩, 38, [], 38⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349346946834 2473901162496 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 286089 (mod 524288): B = 1349941489426 (mod 2473901162496), clock 38, endpoint 634214900 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨1349941489426, 2473901162496⟩, 38, [], 38⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349941489426 2473901162496 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 286171 (mod 524288): B = 1350328413970 (mod 2473901162496), clock 38, endpoint 17128710353 + 31381059609 z. -/
def route412 : Chain :=
  ⟨⟨1350328413970, 2473901162496⟩, 38, [], 38⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350328413970 2473901162496 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 287816 (mod 524288): B = 1358090497810 (mod 2473901162496), clock 38, endpoint 1914130136 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨1358090497810, 2473901162496⟩, 38, [], 38⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358090497810 2473901162496 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 288030 (mod 524288): B = 1359100276498 (mod 2473901162496), clock 38, endpoint 638517782 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨1359100276498, 2473901162496⟩, 38, [], 38⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359100276498 2473901162496 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 288386 (mod 524288): B = 1360780095250 (mod 2473901162496), clock 38, endpoint 1917920927 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨1360780095250, 2473901162496⟩, 38, [], 38⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360780095250 2473901162496 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 290618 (mod 524288): B = 1371311992594 (mod 2473901162496), clock 38, endpoint 644254958 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨1371311992594, 2473901162496⟩, 38, [], 38⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371311992594 2473901162496 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 290735 (mod 524288): B = 1371864067858 (mod 2473901162496), clock 38, endpoint 1933542983 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨1371864067858, 2473901162496⟩, 38, [], 38⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371864067858 2473901162496 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 291147 (mod 524288): B = 1373808127762 (mod 2473901162496), clock 38, endpoint 17426546948 + 31381059609 z. -/
def route418 : Chain :=
  ⟨⟨1373808127762, 2473901162496⟩, 38, [], 38⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373808127762 2473901162496 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 293475 (mod 524288): B = 1384793009938 (mod 2473901162496), clock 38, endpoint 5855296169 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨1384793009938, 2473901162496⟩, 38, [], 38⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384793009938 2473901162496 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 293670 (mod 524288): B = 1385713135378 (mod 2473901162496), clock 38, endpoint 72335639 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨1385713135378, 2473901162496⟩, 38, [], 38⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385713135378 2473901162496 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 293929 (mod 524288): B = 1386935250706 (mod 2473901162496), clock 38, endpoint 651594908 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨1386935250706, 2473901162496⟩, 38, [], 38⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386935250706 2473901162496 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 294178 (mod 524288): B = 1388110180114 (mod 2473901162496), clock 38, endpoint 5869322102 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨1388110180114, 2473901162496⟩, 38, [], 38⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388110180114 2473901162496 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 294714 (mod 524288): B = 1390639345426 (mod 2473901162496), clock 38, endpoint 1960005377 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨1390639345426, 2473901162496⟩, 38, [], 38⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390639345426 2473901162496 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 294750 (mod 524288): B = 1390809214738 (mod 2473901162496), clock 38, endpoint 1960244795 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨1390809214738, 2473901162496⟩, 38, [], 38⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390809214738 2473901162496 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 294795 (mod 524288): B = 1391021551378 (mod 2473901162496), clock 38, endpoint 5881632203 + 10460353203 z. -/
def route425 : Chain :=
  ⟨⟨1391021551378, 2473901162496⟩, 38, [], 38⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391021551378 2473901162496 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 294928 (mod 524288): B = 1391649124114 (mod 2473901162496), clock 38, endpoint 653809529 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨1391649124114, 2473901162496⟩, 38, [], 38⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391649124114 2473901162496 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 295119 (mod 524288): B = 1392550375186 (mod 2473901162496), clock 38, endpoint 1962698834 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨1392550375186, 2473901162496⟩, 38, [], 38⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392550375186 2473901162496 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 295147 (mod 524288): B = 1392682495762 (mod 2473901162496), clock 38, endpoint 5888655146 + 10460353203 z. -/
def route428 : Chain :=
  ⟨⟨1392682495762, 2473901162496⟩, 38, [], 38⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392682495762 2473901162496 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 295627 (mod 524288): B = 1394947419922 (mod 2473901162496), clock 38, endpoint 5898231884 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨1394947419922, 2473901162496⟩, 38, [], 38⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394947419922 2473901162496 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 295675 (mod 524288): B = 1395173912338 (mod 2473901162496), clock 38, endpoint 1966396520 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨1395173912338, 2473901162496⟩, 38, [], 38⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395173912338 2473901162496 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 296515 (mod 524288): B = 1399137529618 (mod 2473901162496), clock 38, endpoint 5915948852 + 10460353203 z. -/
def route431 : Chain :=
  ⟨⟨1399137529618, 2473901162496⟩, 38, [], 38⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1399137529618 2473901162496 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 296526 (mod 524288): B = 1399189434130 (mod 2473901162496), clock 38, endpoint 657352037 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨1399189434130, 2473901162496⟩, 38, [], 38⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1399189434130 2473901162496 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 297728 (mod 524288): B = 1404861181714 (mod 2473901162496), clock 38, endpoint 1980050024 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨1404861181714, 2473901162496⟩, 38, [], 38⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404861181714 2473901162496 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 298451 (mod 524288): B = 1408272723730 (mod 2473901162496), clock 38, endpoint 5954575034 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨1408272723730, 2473901162496⟩, 38, [], 38⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408272723730 2473901162496 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 298883 (mod 524288): B = 1410311155474 (mod 2473901162496), clock 38, endpoint 5963194100 + 10460353203 z. -/
def route435 : Chain :=
  ⟨⟨1410311155474, 2473901162496⟩, 38, [], 38⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410311155474 2473901162496 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 299024 (mod 524288): B = 1410976476946 (mod 2473901162496), clock 38, endpoint 1988669090 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨1410976476946, 2473901162496⟩, 38, [], 38⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410976476946 2473901162496 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 300207 (mod 524288): B = 1416558571282 (mod 2473901162496), clock 38, endpoint 1996536647 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨1416558571282, 2473901162496⟩, 38, [], 38⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416558571282 2473901162496 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 301384 (mod 524288): B = 1422112354066 (mod 2473901162496), clock 38, endpoint 668121434 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨1422112354066, 2473901162496⟩, 38, [], 38⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1422112354066 2473901162496 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 302018 (mod 524288): B = 1425103941394 (mod 2473901162496), clock 38, endpoint 18077226536 + 31381059609 z. -/
def route439 : Chain :=
  ⟨⟨1425103941394, 2473901162496⟩, 38, [], 38⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425103941394 2473901162496 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 302315 (mod 524288): B = 1426505363218 (mod 2473901162496), clock 38, endpoint 2010555929 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨1426505363218, 2473901162496⟩, 38, [], 38⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426505363218 2473901162496 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 302334 (mod 524288): B = 1426595016466 (mod 2473901162496), clock 38, endpoint 223409144 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨1426595016466, 2473901162496⟩, 38, [], 38⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426595016466 2473901162496 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 304099 (mod 524288): B = 1434923331346 (mod 2473901162496), clock 38, endpoint 6067261334 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨1434923331346, 2473901162496⟩, 38, [], 38⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1434923331346 2473901162496 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 304118 (mod 524288): B = 1435012984594 (mod 2473901162496), clock 38, endpoint 6067640414 + 10460353203 z. -/
def route443 : Chain :=
  ⟨⟨1435012984594, 2473901162496⟩, 38, [], 38⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435012984594 2473901162496 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 305739 (mod 524288): B = 1442661822226 (mod 2473901162496), clock 38, endpoint 6099981860 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨1442661822226, 2473901162496⟩, 38, [], 38⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442661822226 2473901162496 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 308743 (mod 524288): B = 1456836472594 (mod 2473901162496), clock 38, endpoint 6159916289 + 10460353203 z. -/
def route445 : Chain :=
  ⟨⟨1456836472594, 2473901162496⟩, 38, [], 38⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456836472594 2473901162496 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 308814 (mod 524288): B = 1457171492626 (mod 2473901162496), clock 38, endpoint 2053777619 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨1457171492626, 2473901162496⟩, 38, [], 38⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457171492626 2473901162496 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 311946 (mod 524288): B = 1471950122770 (mod 2473901162496), clock 38, endpoint 691535675 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨1471950122770, 2473901162496⟩, 38, [], 38⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1471950122770 2473901162496 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 312267 (mod 524288): B = 1473464790802 (mod 2473901162496), clock 38, endpoint 2076741839 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨1473464790802, 2473901162496⟩, 38, [], 38⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473464790802 2473901162496 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 312378 (mod 524288): B = 1473988554514 (mod 2473901162496), clock 38, endpoint 2077480046 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨1473988554514, 2473901162496⟩, 38, [], 38⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473988554514 2473901162496 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 313630 (mod 524288): B = 1479896231698 (mod 2473901162496), clock 38, endpoint 695268830 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨1479896231698, 2473901162496⟩, 38, [], 38⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479896231698 2473901162496 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 313755 (mod 524288): B = 1480486055698 (mod 2473901162496), clock 38, endpoint 6259913408 + 10460353203 z. -/
def route451 : Chain :=
  ⟨⟨1480486055698, 2473901162496⟩, 38, [], 38⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1480486055698 2473901162496 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 313987 (mod 524288): B = 1481580769042 (mod 2473901162496), clock 38, endpoint 2088180722 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨1481580769042, 2473901162496⟩, 38, [], 38⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481580769042 2473901162496 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 314702 (mod 524288): B = 1484954562322 (mod 2473901162496), clock 38, endpoint 232548428 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨1484954562322, 2473901162496⟩, 38, [], 38⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484954562322 2473901162496 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 314883 (mod 524288): B = 1485808627474 (mod 2473901162496), clock 38, endpoint 56541768707 + 94143178827 z. -/
def route454 : Chain :=
  ⟨⟨1485808627474, 2473901162496⟩, 38, [], 38⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485808627474 2473901162496 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 315531 (mod 524288): B = 1488866275090 (mod 2473901162496), clock 38, endpoint 6295347344 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨1488866275090, 2473901162496⟩, 38, [], 38⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488866275090 2473901162496 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 315842 (mod 524288): B = 1490333757202 (mod 2473901162496), clock 38, endpoint 18904656818 + 31381059609 z. -/
def route456 : Chain :=
  ⟨⟨1490333757202, 2473901162496⟩, 38, [], 38⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490333757202 2473901162496 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 316552 (mod 524288): B = 1493683957522 (mod 2473901162496), clock 38, endpoint 77971826 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨1493683957522, 2473901162496⟩, 38, [], 38⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493683957522 2473901162496 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 317447 (mod 524288): B = 1497907097362 (mod 2473901162496), clock 38, endpoint 2111191499 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨1497907097362, 2473901162496⟩, 38, [], 38⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497907097362 2473901162496 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 318238 (mod 524288): B = 1501639503634 (mod 2473901162496), clock 38, endpoint 705484019 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨1501639503634, 2473901162496⟩, 38, [], 38⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501639503634 2473901162496 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 319111 (mod 524288): B = 1505758834450 (mod 2473901162496), clock 38, endpoint 2122257953 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨1505758834450, 2473901162496⟩, 38, [], 38⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505758834450 2473901162496 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 319354 (mod 524288): B = 1506905452306 (mod 2473901162496), clock 38, endpoint 6371622083 + 10460353203 z. -/
def route461 : Chain :=
  ⟨⟨1506905452306, 2473901162496⟩, 38, [], 38⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506905452306 2473901162496 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 319810 (mod 524288): B = 1509057130258 (mod 2473901162496), clock 38, endpoint 6380719985 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨1509057130258, 2473901162496⟩, 38, [], 38⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509057130258 2473901162496 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 321270 (mod 524288): B = 1515946274578 (mod 2473901162496), clock 38, endpoint 712205471 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨1515946274578, 2473901162496⟩, 38, [], 38⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515946274578 2473901162496 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 321590 (mod 524288): B = 1517456224018 (mod 2473901162496), clock 38, endpoint 2138744576 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨1517456224018, 2473901162496⟩, 38, [], 38⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517456224018 2473901162496 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 321666 (mod 524288): B = 1517814837010 (mod 2473901162496), clock 38, endpoint 6417750044 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨1517814837010, 2473901162496⟩, 38, [], 38⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517814837010 2473901162496 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 321906 (mod 524288): B = 1518947299090 (mod 2473901162496), clock 38, endpoint 2140846139 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨1518947299090, 2473901162496⟩, 38, [], 38⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518947299090 2473901162496 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 322819 (mod 524288): B = 1523255373586 (mod 2473901162496), clock 38, endpoint 6440754170 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨1523255373586, 2473901162496⟩, 38, [], 38⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523255373586 2473901162496 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 323867 (mod 524288): B = 1528200458002 (mod 2473901162496), clock 38, endpoint 6461663384 + 10460353203 z. -/
def route468 : Chain :=
  ⟨⟨1528200458002, 2473901162496⟩, 38, [], 38⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528200458002 2473901162496 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 324642 (mod 524288): B = 1531857366802 (mod 2473901162496), clock 38, endpoint 2159041943 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨1531857366802, 2473901162496⟩, 38, [], 38⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531857366802 2473901162496 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 325179 (mod 524288): B = 1534391250706 (mod 2473901162496), clock 38, endpoint 2162613269 + 3486784401 z. -/
def route470 : Chain :=
  ⟨⟨1534391250706, 2473901162496⟩, 38, [], 38⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534391250706 2473901162496 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 325734 (mod 524288): B = 1537010069266 (mod 2473901162496), clock 38, endpoint 2166304304 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨1537010069266, 2473901162496⟩, 38, [], 38⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1537010069266 2473901162496 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 326178 (mod 524288): B = 1539105124114 (mod 2473901162496), clock 38, endpoint 2169257132 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨1539105124114, 2473901162496⟩, 38, [], 38⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539105124114 2473901162496 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 326874 (mod 524288): B = 1542389264146 (mod 2473901162496), clock 38, endpoint 724628630 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨1542389264146, 2473901162496⟩, 38, [], 38⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542389264146 2473901162496 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 326987 (mod 524288): B = 1542922465042 (mod 2473901162496), clock 38, endpoint 6523912190 + 10460353203 z. -/
def route474 : Chain :=
  ⟨⟨1542922465042, 2473901162496⟩, 38, [], 38⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542922465042 2473901162496 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 327211 (mod 524288): B = 1543979429650 (mod 2473901162496), clock 38, endpoint 6528381335 + 10460353203 z. -/
def route475 : Chain :=
  ⟨⟨1543979429650, 2473901162496⟩, 38, [], 38⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543979429650 2473901162496 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 328683 (mod 524288): B = 1550925197074 (mod 2473901162496), clock 38, endpoint 6557750003 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨1550925197074, 2473901162496⟩, 38, [], 38⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550925197074 2473901162496 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 329026 (mod 524288): B = 1552543674130 (mod 2473901162496), clock 38, endpoint 2188197794 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨1552543674130, 2473901162496⟩, 38, [], 38⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552543674130 2473901162496 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 329355 (mod 524288): B = 1554096090898 (mod 2473901162496), clock 38, endpoint 6571157438 + 10460353203 z. -/
def route478 : Chain :=
  ⟨⟨1554096090898, 2473901162496⟩, 38, [], 38⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554096090898 2473901162496 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 329451 (mod 524288): B = 1554549075730 (mod 2473901162496), clock 38, endpoint 19719218360 + 31381059609 z. -/
def route479 : Chain :=
  ⟨⟨1554549075730, 2473901162496⟩, 38, [], 38⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554549075730 2473901162496 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 330407 (mod 524288): B = 1559060049682 (mod 2473901162496), clock 38, endpoint 732460718 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨1559060049682, 2473901162496⟩, 38, [], 38⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559060049682 2473901162496 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 331062 (mod 524288): B = 1562150727442 (mod 2473901162496), clock 38, endpoint 2201738240 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨1562150727442, 2473901162496⟩, 38, [], 38⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562150727442 2473901162496 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 332115 (mod 524288): B = 1567119404818 (mod 2473901162496), clock 38, endpoint 2208741230 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨1567119404818, 2473901162496⟩, 38, [], 38⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567119404818 2473901162496 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 332288 (mod 524288): B = 1567935721234 (mod 2473901162496), clock 38, endpoint 2209891769 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨1567935721234, 2473901162496⟩, 38, [], 38⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567935721234 2473901162496 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 332707 (mod 524288): B = 1569912811282 (mod 2473901162496), clock 38, endpoint 2212678334 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨1569912811282, 2473901162496⟩, 38, [], 38⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569912811282 2473901162496 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 332931 (mod 524288): B = 1570969775890 (mod 2473901162496), clock 38, endpoint 6642504146 + 10460353203 z. -/
def route485 : Chain :=
  ⟨⟨1570969775890, 2473901162496⟩, 38, [], 38⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570969775890 2473901162496 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 334855 (mod 524288): B = 1580048346898 (mod 2473901162496), clock 38, endpoint 2226963638 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨1580048346898, 2473901162496⟩, 38, [], 38⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580048346898 2473901162496 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 335926 (mod 524288): B = 1585101958930 (mod 2473901162496), clock 38, endpoint 2234086337 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨1585101958930, 2473901162496⟩, 38, [], 38⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585101958930 2473901162496 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 335947 (mod 524288): B = 1585201049362 (mod 2473901162496), clock 38, endpoint 20108033975 + 31381059609 z. -/
def route488 : Chain :=
  ⟨⟨1585201049362, 2473901162496⟩, 38, [], 38⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585201049362 2473901162496 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 336939 (mod 524288): B = 1589881892626 (mod 2473901162496), clock 38, endpoint 6722469920 + 10460353203 z. -/
def route489 : Chain :=
  ⟨⟨1589881892626, 2473901162496⟩, 38, [], 38⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589881892626 2473901162496 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 338951 (mod 524288): B = 1599375699730 (mod 2473901162496), clock 38, endpoint 6762612422 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨1599375699730, 2473901162496⟩, 38, [], 38⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1599375699730 2473901162496 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 340662 (mod 524288): B = 1607449210642 (mod 2473901162496), clock 38, endpoint 2265583169 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨1607449210642, 2473901162496⟩, 38, [], 38⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607449210642 2473901162496 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 341147 (mod 524288): B = 1609737727762 (mod 2473901162496), clock 38, endpoint 20419278005 + 31381059609 z. -/
def route492 : Chain :=
  ⟨⟨1609737727762, 2473901162496⟩, 38, [], 38⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609737727762 2473901162496 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 341323 (mod 524288): B = 1610568199954 (mod 2473901162496), clock 38, endpoint 6809937473 + 10460353203 z. -/
def route493 : Chain :=
  ⟨⟨1610568199954, 2473901162496⟩, 38, [], 38⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610568199954 2473901162496 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 341882 (mod 524288): B = 1613205892882 (mod 2473901162496), clock 38, endpoint 2273696795 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨1613205892882, 2473901162496⟩, 38, [], 38⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613205892882 2473901162496 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 342435 (mod 524288): B = 1615815274258 (mod 2473901162496), clock 38, endpoint 6832123586 + 10460353203 z. -/
def route495 : Chain :=
  ⟨⟨1615815274258, 2473901162496⟩, 38, [], 38⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615815274258 2473901162496 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 342659 (mod 524288): B = 1616872238866 (mod 2473901162496), clock 38, endpoint 2278864244 + 3486784401 z. -/
def route496 : Chain :=
  ⟨⟨1616872238866, 2473901162496⟩, 38, [], 38⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616872238866 2473901162496 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 343819 (mod 524288): B = 1622345805586 (mod 2473901162496), clock 38, endpoint 762192947 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨1622345805586, 2473901162496⟩, 38, [], 38⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622345805586 2473901162496 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 344264 (mod 524288): B = 1624445579026 (mod 2473901162496), clock 38, endpoint 254393147 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨1624445579026, 2473901162496⟩, 38, [], 38⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1624445579026 2473901162496 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 345878 (mod 524288): B = 1632061386514 (mod 2473901162496), clock 38, endpoint 2300272247 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨1632061386514, 2473901162496⟩, 38, [], 38⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632061386514 2473901162496 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 346155 (mod 524288): B = 1633368436498 (mod 2473901162496), clock 38, endpoint 2302114439 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨1633368436498, 2473901162496⟩, 38, [], 38⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633368436498 2473901162496 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 346334 (mod 524288): B = 1634213064466 (mod 2473901162496), clock 38, endpoint 767768294 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨1634213064466, 2473901162496⟩, 38, [], 38⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634213064466 2473901162496 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 347450 (mod 524288): B = 1639479013138 (mod 2473901162496), clock 38, endpoint 2310726854 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨1639479013138, 2473901162496⟩, 38, [], 38⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639479013138 2473901162496 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 348313 (mod 524288): B = 1643551158034 (mod 2473901162496), clock 38, endpoint 772155416 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨1643551158034, 2473901162496⟩, 38, [], 38⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643551158034 2473901162496 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 349179 (mod 524288): B = 1647637458706 (mod 2473901162496), clock 38, endpoint 6966676775 + 10460353203 z. -/
def route504 : Chain :=
  ⟨⟨1647637458706, 2473901162496⟩, 38, [], 38⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647637458706 2473901162496 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 349723 (mod 524288): B = 1650204372754 (mod 2473901162496), clock 38, endpoint 6977530412 + 10460353203 z. -/
def route505 : Chain :=
  ⟨⟨1650204372754, 2473901162496⟩, 38, [], 38⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650204372754 2473901162496 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 350614 (mod 524288): B = 1654408638226 (mod 2473901162496), clock 38, endpoint 2331769079 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨1654408638226, 2473901162496⟩, 38, [], 38⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654408638226 2473901162496 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 350774 (mod 524288): B = 1655163612946 (mod 2473901162496), clock 38, endpoint 777611054 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨1655163612946, 2473901162496⟩, 38, [], 38⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655163612946 2473901162496 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 351298 (mod 524288): B = 1657636155154 (mod 2473901162496), clock 38, endpoint 2336318030 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨1657636155154, 2473901162496⟩, 38, [], 38⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657636155154 2473901162496 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 351760 (mod 524288): B = 1659816144658 (mod 2473901162496), clock 38, endpoint 2339390567 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨1659816144658, 2473901162496⟩, 38, [], 38⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659816144658 2473901162496 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 352846 (mod 524288): B = 1664940535570 (mod 2473901162496), clock 38, endpoint 260734781 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨1664940535570, 2473901162496⟩, 38, [], 38⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664940535570 2473901162496 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 352907 (mod 524288): B = 1665228369682 (mod 2473901162496), clock 38, endpoint 2347018706 + 3486784401 z. -/
def route511 : Chain :=
  ⟨⟨1665228369682, 2473901162496⟩, 38, [], 38⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665228369682 2473901162496 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 353067 (mod 524288): B = 1665983344402 (mod 2473901162496), clock 38, endpoint 782694263 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨1665983344402, 2473901162496⟩, 38, [], 38⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665983344402 2473901162496 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 353193 (mod 524288): B = 1666577886994 (mod 2473901162496), clock 38, endpoint 7046762258 + 10460353203 z. -/
def route513 : Chain :=
  ⟨⟨1666577886994, 2473901162496⟩, 38, [], 38⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666577886994 2473901162496 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 353803 (mod 524288): B = 1669456228114 (mod 2473901162496), clock 38, endpoint 63530394275 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨1669456228114, 2473901162496⟩, 38, [], 38⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669456228114 2473901162496 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 356922 (mod 524288): B = 1684173516562 (mod 2473901162496), clock 38, endpoint 2373720518 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨1684173516562, 2473901162496⟩, 38, [], 38⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684173516562 2473901162496 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 357698 (mod 524288): B = 1687835143954 (mod 2473901162496), clock 38, endpoint 2378881316 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨1687835143954, 2473901162496⟩, 38, [], 38⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687835143954 2473901162496 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 359042 (mod 524288): B = 1694176931602 (mod 2473901162496), clock 38, endpoint 795939869 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨1694176931602, 2473901162496⟩, 38, [], 38⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694176931602 2473901162496 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 360734 (mod 524288): B = 1702160789266 (mod 2473901162496), clock 38, endpoint 2399072276 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨1702160789266, 2473901162496⟩, 38, [], 38⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702160789266 2473901162496 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 362119 (mod 524288): B = 1708696039186 (mod 2473901162496), clock 38, endpoint 2408283236 + 3486784401 z. -/
def route519 : Chain :=
  ⟨⟨1708696039186, 2473901162496⟩, 38, [], 38⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708696039186 2473901162496 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 363352 (mod 524288): B = 1714514063122 (mod 2473901162496), clock 38, endpoint 805494440 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨1714514063122, 2473901162496⟩, 38, [], 38⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714514063122 2473901162496 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 363574 (mod 524288): B = 1715561590546 (mod 2473901162496), clock 38, endpoint 805986578 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨1715561590546, 2473901162496⟩, 38, [], 38⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715561590546 2473901162496 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 363704 (mod 524288): B = 1716175007506 (mod 2473901162496), clock 38, endpoint 806274767 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨1716175007506, 2473901162496⟩, 38, [], 38⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716175007506 2473901162496 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 364210 (mod 524288): B = 1718562615058 (mod 2473901162496), clock 38, endpoint 2422189460 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨1718562615058, 2473901162496⟩, 38, [], 38⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718562615058 2473901162496 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 364830 (mod 524288): B = 1721488142098 (mod 2473901162496), clock 38, endpoint 7278938336 + 10460353203 z. -/
def route524 : Chain :=
  ⟨⟨1721488142098, 2473901162496⟩, 38, [], 38⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721488142098 2473901162496 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 364939 (mod 524288): B = 1722002468626 (mod 2473901162496), clock 38, endpoint 7281113051 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨1722002468626, 2473901162496⟩, 38, [], 38⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722002468626 2473901162496 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 365099 (mod 524288): B = 1722757443346 (mod 2473901162496), clock 38, endpoint 7284305297 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨1722757443346, 2473901162496⟩, 38, [], 38⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722757443346 2473901162496 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 365874 (mod 524288): B = 1726414352146 (mod 2473901162496), clock 38, endpoint 2433255914 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨1726414352146, 2473901162496⟩, 38, [], 38⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726414352146 2473901162496 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 365967 (mod 524288): B = 1726853181202 (mod 2473901162496), clock 38, endpoint 2433874412 + 3486784401 z. -/
def route528 : Chain :=
  ⟨⟨1726853181202, 2473901162496⟩, 38, [], 38⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726853181202 2473901162496 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 367448 (mod 524288): B = 1733841415954 (mod 2473901162496), clock 38, endpoint 2443723823 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨1733841415954, 2473901162496⟩, 38, [], 38⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733841415954 2473901162496 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 367646 (mod 524288): B = 1734775697170 (mod 2473901162496), clock 38, endpoint 815013542 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨1734775697170, 2473901162496⟩, 38, [], 38⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734775697170 2473901162496 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 367650 (mod 524288): B = 1734794571538 (mod 2473901162496), clock 38, endpoint 2445067226 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨1734794571538, 2473901162496⟩, 38, [], 38⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734794571538 2473901162496 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 368971 (mod 524288): B = 1741027831570 (mod 2473901162496), clock 38, endpoint 66254018951 + 94143178827 z. -/
def route532 : Chain :=
  ⟨⟨1741027831570, 2473901162496⟩, 38, [], 38⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741027831570 2473901162496 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 369027 (mod 524288): B = 1741292072722 (mod 2473901162496), clock 38, endpoint 7362674948 + 10460353203 z. -/
def route533 : Chain :=
  ⟨⟨1741292072722, 2473901162496⟩, 38, [], 38⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741292072722 2473901162496 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 369186 (mod 524288): B = 1742042328850 (mod 2473901162496), clock 38, endpoint 2455282415 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨1742042328850, 2473901162496⟩, 38, [], 38⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742042328850 2473901162496 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 369915 (mod 524288): B = 1745482182418 (mod 2473901162496), clock 38, endpoint 7380391916 + 10460353203 z. -/
def route535 : Chain :=
  ⟨⟨1745482182418, 2473901162496⟩, 38, [], 38⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745482182418 2473901162496 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 371165 (mod 524288): B = 1751380422418 (mod 2473901162496), clock 38, endpoint 2468443781 + 3486784401 z. -/
def route536 : Chain :=
  ⟨⟨1751380422418, 2473901162496⟩, 38, [], 38⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751380422418 2473901162496 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 372534 (mod 524288): B = 1757840174866 (mod 2473901162496), clock 38, endpoint 2477548334 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨1757840174866, 2473901162496⟩, 38, [], 38⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757840174866 2473901162496 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 372971 (mod 524288): B = 1759902199570 (mod 2473901162496), clock 38, endpoint 826818203 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨1759902199570, 2473901162496⟩, 38, [], 38⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759902199570 2473901162496 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 373115 (mod 524288): B = 1760581676818 (mod 2473901162496), clock 38, endpoint 7444236845 + 10460353203 z. -/
def route539 : Chain :=
  ⟨⟨1760581676818, 2473901162496⟩, 38, [], 38⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760581676818 2473901162496 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 373195 (mod 524288): B = 1760959164178 (mod 2473901162496), clock 38, endpoint 7445832968 + 10460353203 z. -/
def route540 : Chain :=
  ⟨⟨1760959164178, 2473901162496⟩, 38, [], 38⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760959164178 2473901162496 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 373326 (mod 524288): B = 1761577299730 (mod 2473901162496), clock 38, endpoint 827605181 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨1761577299730, 2473901162496⟩, 38, [], 38⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761577299730 2473901162496 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 373385 (mod 524288): B = 1761855696658 (mod 2473901162496), clock 38, endpoint 2483207921 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨1761855696658, 2473901162496⟩, 38, [], 38⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761855696658 2473901162496 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 373526 (mod 524288): B = 1762521018130 (mod 2473901162496), clock 38, endpoint 828048548 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨1762521018130, 2473901162496⟩, 38, [], 38⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762521018130 2473901162496 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 374050 (mod 524288): B = 1764993560338 (mod 2473901162496), clock 38, endpoint 2487630512 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨1764993560338, 2473901162496⟩, 38, [], 38⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764993560338 2473901162496 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 374827 (mod 524288): B = 1768659906322 (mod 2473901162496), clock 38, endpoint 2492797961 + 3486784401 z. -/
def route545 : Chain :=
  ⟨⟨1768659906322, 2473901162496⟩, 38, [], 38⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768659906322 2473901162496 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 375690 (mod 524288): B = 1772732051218 (mod 2473901162496), clock 38, endpoint 277615262 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨1772732051218, 2473901162496⟩, 38, [], 38⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1772732051218 2473901162496 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 376171 (mod 524288): B = 1775001693970 (mod 2473901162496), clock 38, endpoint 833912084 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨1775001693970, 2473901162496⟩, 38, [], 38⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775001693970 2473901162496 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 376634 (mod 524288): B = 1777186402066 (mod 2473901162496), clock 38, endpoint 834938480 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨1777186402066, 2473901162496⟩, 38, [], 38⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777186402066 2473901162496 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 376987 (mod 524288): B = 1778852065042 (mod 2473901162496), clock 38, endpoint 7521489209 + 10460353203 z. -/
def route549 : Chain :=
  ⟨⟨1778852065042, 2473901162496⟩, 38, [], 38⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778852065042 2473901162496 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 377622 (mod 524288): B = 1781848370962 (mod 2473901162496), clock 38, endpoint 2511386147 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨1781848370962, 2473901162496⟩, 38, [], 38⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781848370962 2473901162496 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 379026 (mod 524288): B = 1788473274130 (mod 2473901162496), clock 38, endpoint 2520723467 + 3486784401 z. -/
def route551 : Chain :=
  ⟨⟨1788473274130, 2473901162496⟩, 38, [], 38⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788473274130 2473901162496 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 379920 (mod 524288): B = 1792691695378 (mod 2473901162496), clock 38, endpoint 2526669026 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨1792691695378, 2473901162496⟩, 38, [], 38⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792691695378 2473901162496 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 380035 (mod 524288): B = 1793234333458 (mod 2473901162496), clock 38, endpoint 7582301504 + 10460353203 z. -/
def route553 : Chain :=
  ⟨⟨1793234333458, 2473901162496⟩, 38, [], 38⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793234333458 2473901162496 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 380944 (mod 524288): B = 1797523533586 (mod 2473901162496), clock 38, endpoint 844493051 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨1797523533586, 2473901162496⟩, 38, [], 38⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797523533586 2473901162496 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 381030 (mod 524288): B = 1797929332498 (mod 2473901162496), clock 38, endpoint 2534051096 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨1797929332498, 2473901162496⟩, 38, [], 38⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797929332498 2473901162496 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 382411 (mod 524288): B = 1804445708050 (mod 2473901162496), clock 38, endpoint 2543235455 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨1804445708050, 2473901162496⟩, 38, [], 38⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804445708050 2473901162496 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 383739 (mod 524288): B = 1810711998226 (mod 2473901162496), clock 38, endpoint 7656202010 + 10460353203 z. -/
def route557 : Chain :=
  ⟨⟨1810711998226, 2473901162496⟩, 38, [], 38⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810711998226 2473901162496 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 383778 (mod 524288): B = 1810896023314 (mod 2473901162496), clock 38, endpoint 7656980120 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨1810896023314, 2473901162496⟩, 38, [], 38⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810896023314 2473901162496 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 384002 (mod 524288): B = 1811952987922 (mod 2473901162496), clock 38, endpoint 2553816422 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨1811952987922, 2473901162496⟩, 38, [], 38⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811952987922 2473901162496 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 385334 (mod 524288): B = 1818238152466 (mod 2473901162496), clock 38, endpoint 2562674906 + 3486784401 z. -/
def route560 : Chain :=
  ⟨⟨1818238152466, 2473901162496⟩, 38, [], 38⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1818238152466 2473901162496 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 385538 (mod 524288): B = 1819200745234 (mod 2473901162496), clock 38, endpoint 2564031611 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨1819200745234, 2473901162496⟩, 38, [], 38⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819200745234 2473901162496 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 387122 (mod 524288): B = 1826674994962 (mod 2473901162496), clock 38, endpoint 858188675 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨1826674994962, 2473901162496⟩, 38, [], 38⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826674994962 2473901162496 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 389294 (mod 524288): B = 1836923776786 (mod 2473901162496), clock 38, endpoint 2589010940 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨1836923776786, 2473901162496⟩, 38, [], 38⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836923776786 2473901162496 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 390319 (mod 524288): B = 1841760333586 (mod 2473901162496), clock 38, endpoint 7787483147 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨1841760333586, 2473901162496⟩, 38, [], 38⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841760333586 2473901162496 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 390475 (mod 524288): B = 1842496433938 (mod 2473901162496), clock 38, endpoint 23371786757 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨1842496433938, 2473901162496⟩, 38, [], 38⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842496433938 2473901162496 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 391218 (mod 524288): B = 1846002347794 (mod 2473901162496), clock 38, endpoint 2601806528 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨1846002347794, 2473901162496⟩, 38, [], 38⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846002347794 2473901162496 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 393929 (mod 524288): B = 1858794450706 (mod 2473901162496), clock 38, endpoint 291092897 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨1858794450706, 2473901162496⟩, 38, [], 38⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858794450706 2473901162496 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 394434 (mod 524288): B = 1861177339666 (mod 2473901162496), clock 38, endpoint 23608751204 + 31381059609 z. -/
def route568 : Chain :=
  ⟨⟨1861177339666, 2473901162496⟩, 38, [], 38⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861177339666 2473901162496 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 395150 (mod 524288): B = 1864555851538 (mod 2473901162496), clock 38, endpoint 97331717 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨1864555851538, 2473901162496⟩, 38, [], 38⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864555851538 2473901162496 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 395742 (mod 524288): B = 1867349258002 (mod 2473901162496), clock 38, endpoint 877297817 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨1867349258002, 2473901162496⟩, 38, [], 38⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867349258002 2473901162496 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 396219 (mod 524288): B = 1869600026386 (mod 2473901162496), clock 38, endpoint 7905197234 + 10460353203 z. -/
def route571 : Chain :=
  ⟨⟨1869600026386, 2473901162496⟩, 38, [], 38⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869600026386 2473901162496 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 397634 (mod 524288): B = 1876276834066 (mod 2473901162496), clock 38, endpoint 23800285991 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨1876276834066, 2473901162496⟩, 38, [], 38⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876276834066 2473901162496 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 398158 (mod 524288): B = 1878749376274 (mod 2473901162496), clock 38, endpoint 882653699 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨1878749376274, 2473901162496⟩, 38, [], 38⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878749376274 2473901162496 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 398942 (mod 524288): B = 1882448752402 (mod 2473901162496), clock 38, endpoint 884391698 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨1882448752402, 2473901162496⟩, 38, [], 38⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882448752402 2473901162496 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 400169 (mod 524288): B = 1888238464786 (mod 2473901162496), clock 38, endpoint 2661335273 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨1888238464786, 2473901162496⟩, 38, [], 38⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888238464786 2473901162496 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 400363 (mod 524288): B = 1889153871634 (mod 2473901162496), clock 38, endpoint 7987876418 + 10460353203 z. -/
def route576 : Chain :=
  ⟨⟨1889153871634, 2473901162496⟩, 38, [], 38⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889153871634 2473901162496 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 400387 (mod 524288): B = 1889267117842 (mod 2473901162496), clock 38, endpoint 7988355254 + 10460353203 z. -/
def route577 : Chain :=
  ⟨⟨1889267117842, 2473901162496⟩, 38, [], 38⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889267117842 2473901162496 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 400502 (mod 524288): B = 1889809755922 (mod 2473901162496), clock 38, endpoint 2663549894 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨1889809755922, 2473901162496⟩, 38, [], 38⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889809755922 2473901162496 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 400507 (mod 524288): B = 1889833348882 (mod 2473901162496), clock 38, endpoint 23972248316 + 31381059609 z. -/
def route579 : Chain :=
  ⟨⟨1889833348882, 2473901162496⟩, 38, [], 38⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889833348882 2473901162496 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 401602 (mod 524288): B = 1895000207122 (mod 2473901162496), clock 38, endpoint 8012596376 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨1895000207122, 2473901162496⟩, 38, [], 38⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895000207122 2473901162496 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 401611 (mod 524288): B = 1895042674450 (mod 2473901162496), clock 38, endpoint 24038327819 + 31381059609 z. -/
def route581 : Chain :=
  ⟨⟨1895042674450, 2473901162496⟩, 38, [], 38⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895042674450 2473901162496 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 403826 (mod 524288): B = 1905494355730 (mod 2473901162496), clock 38, endpoint 895218734 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨1905494355730, 2473901162496⟩, 38, [], 38⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905494355730 2473901162496 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 404891 (mod 524288): B = 1910519656210 (mod 2473901162496), clock 38, endpoint 24234650975 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨1910519656210, 2473901162496⟩, 38, [], 38⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910519656210 2473901162496 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 407227 (mod 524288): B = 1921542287122 (mod 2473901162496), clock 38, endpoint 8124823790 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨1921542287122, 2473901162496⟩, 38, [], 38⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921542287122 2473901162496 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 407291 (mod 524288): B = 1921844277010 (mod 2473901162496), clock 38, endpoint 2708700230 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨1921844277010, 2473901162496⟩, 38, [], 38⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921844277010 2473901162496 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 409603 (mod 524288): B = 1932753661714 (mod 2473901162496), clock 38, endpoint 2724076217 + 3486784401 z. -/
def route586 : Chain :=
  ⟨⟨1932753661714, 2473901162496⟩, 38, [], 38⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932753661714 2473901162496 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 409641 (mod 524288): B = 1932932968210 (mod 2473901162496), clock 38, endpoint 2724328937 + 3486784401 z. -/
def route587 : Chain :=
  ⟨⟨1932932968210, 2473901162496⟩, 38, [], 38⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932932968210 2473901162496 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 409782 (mod 524288): B = 1933598289682 (mod 2473901162496), clock 38, endpoint 908422220 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨1933598289682, 2473901162496⟩, 38, [], 38⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933598289682 2473901162496 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 410195 (mod 524288): B = 1935547068178 (mod 2473901162496), clock 38, endpoint 2728013321 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨1935547068178, 2473901162496⟩, 38, [], 38⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935547068178 2473901162496 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 410306 (mod 524288): B = 1936070831890 (mod 2473901162496), clock 38, endpoint 2728751528 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨1936070831890, 2473901162496⟩, 38, [], 38⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936070831890 2473901162496 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 411194 (mod 524288): B = 1940260941586 (mod 2473901162496), clock 38, endpoint 2734657184 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨1940260941586, 2473901162496⟩, 38, [], 38⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940260941586 2473901162496 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 411638 (mod 524288): B = 1942355996434 (mod 2473901162496), clock 38, endpoint 2737610012 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨1942355996434, 2473901162496⟩, 38, [], 38⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942355996434 2473901162496 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 411731 (mod 524288): B = 1942794825490 (mod 2473901162496), clock 38, endpoint 2738228510 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨1942794825490, 2473901162496⟩, 38, [], 38⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942794825490 2473901162496 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 412446 (mod 524288): B = 1946168618770 (mod 2473901162496), clock 38, endpoint 914327876 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨1946168618770, 2473901162496⟩, 38, [], 38⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946168618770 2473901162496 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 412619 (mod 524288): B = 1946984935186 (mod 2473901162496), clock 38, endpoint 2744134166 + 3486784401 z. -/
def route595 : Chain :=
  ⟨⟨1946984935186, 2473901162496⟩, 38, [], 38⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946984935186 2473901162496 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 412730 (mod 524288): B = 1947508698898 (mod 2473901162496), clock 38, endpoint 2744872373 + 3486784401 z. -/
def route596 : Chain :=
  ⟨⟨1947508698898, 2473901162496⟩, 38, [], 38⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947508698898 2473901162496 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 413112 (mod 524288): B = 1949311201042 (mod 2473901162496), clock 38, endpoint 915804290 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨1949311201042, 2473901162496⟩, 38, [], 38⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949311201042 2473901162496 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 413763 (mod 524288): B = 1952383004434 (mod 2473901162496), clock 38, endpoint 8255227058 + 10460353203 z. -/
def route598 : Chain :=
  ⟨⟨1952383004434, 2473901162496⟩, 38, [], 38⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952383004434 2473901162496 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 414070 (mod 524288): B = 1953831612178 (mod 2473901162496), clock 38, endpoint 8261352182 + 10460353203 z. -/
def route599 : Chain :=
  ⟨⟨1953831612178, 2473901162496⟩, 38, [], 38⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953831612178 2473901162496 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 414347 (mod 524288): B = 1955138662162 (mod 2473901162496), clock 38, endpoint 8266878758 + 10460353203 z. -/
def route600 : Chain :=
  ⟨⟨1955138662162, 2473901162496⟩, 38, [], 38⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955138662162 2473901162496 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 414763 (mod 524288): B = 1957101596434 (mod 2473901162496), clock 38, endpoint 24825535796 + 31381059609 z. -/
def route601 : Chain :=
  ⟨⟨1957101596434, 2473901162496⟩, 38, [], 38⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957101596434 2473901162496 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 415170 (mod 524288): B = 1959022063378 (mod 2473901162496), clock 38, endpoint 24849896627 + 31381059609 z. -/
def route602 : Chain :=
  ⟨⟨1959022063378, 2473901162496⟩, 38, [], 38⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959022063378 2473901162496 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 416775 (mod 524288): B = 1966595403538 (mod 2473901162496), clock 38, endpoint 923924567 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨1966595403538, 2473901162496⟩, 38, [], 38⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966595403538 2473901162496 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 417627 (mod 524288): B = 1970615643922 (mod 2473901162496), clock 38, endpoint 8332319810 + 10460353203 z. -/
def route604 : Chain :=
  ⟨⟨1970615643922, 2473901162496⟩, 38, [], 38⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970615643922 2473901162496 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 418178 (mod 524288): B = 1973215588114 (mod 2473901162496), clock 38, endpoint 8343313109 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨1973215588114, 2473901162496⟩, 38, [], 38⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973215588114 2473901162496 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 418315 (mod 524288): B = 1973862035218 (mod 2473901162496), clock 38, endpoint 25038139412 + 31381059609 z. -/
def route606 : Chain :=
  ⟨⟨1973862035218, 2473901162496⟩, 38, [], 38⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973862035218 2473901162496 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 418435 (mod 524288): B = 1974428266258 (mod 2473901162496), clock 38, endpoint 8348440655 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨1974428266258, 2473901162496⟩, 38, [], 38⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974428266258 2473901162496 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 418816 (mod 524288): B = 1976226049810 (mod 2473901162496), clock 38, endpoint 2785347398 + 3486784401 z. -/
def route608 : Chain :=
  ⟨⟨1976226049810, 2473901162496⟩, 38, [], 38⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976226049810 2473901162496 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 419323 (mod 524288): B = 1978618375954 (mod 2473901162496), clock 38, endpoint 8366157623 + 10460353203 z. -/
def route609 : Chain :=
  ⟨⟨1978618375954, 2473901162496⟩, 38, [], 38⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978618375954 2473901162496 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 419483 (mod 524288): B = 1979373350674 (mod 2473901162496), clock 38, endpoint 8369349869 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨1979373350674, 2473901162496⟩, 38, [], 38⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979373350674 2473901162496 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 420034 (mod 524288): B = 1981973294866 (mod 2473901162496), clock 38, endpoint 8380343168 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨1981973294866, 2473901162496⟩, 38, [], 38⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981973294866 2473901162496 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 420258 (mod 524288): B = 1983030259474 (mod 2473901162496), clock 38, endpoint 2794937438 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨1983030259474, 2473901162496⟩, 38, [], 38⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983030259474 2473901162496 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 421174 (mod 524288): B = 1987352489746 (mod 2473901162496), clock 38, endpoint 8403087926 + 10460353203 z. -/
def route613 : Chain :=
  ⟨⟨1987352489746, 2473901162496⟩, 38, [], 38⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987352489746 2473901162496 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 421726 (mod 524288): B = 1989957152530 (mod 2473901162496), clock 38, endpoint 2804700392 + 3486784401 z. -/
def route614 : Chain :=
  ⟨⟨1989957152530, 2473901162496⟩, 38, [], 38⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989957152530 2473901162496 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 422934 (mod 524288): B = 1995657211666 (mod 2473901162496), clock 38, endpoint 937578071 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨1995657211666, 2473901162496⟩, 38, [], 38⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1995657211666 2473901162496 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 423491 (mod 524288): B = 1998285467410 (mod 2473901162496), clock 38, endpoint 8449315643 + 10460353203 z. -/
def route616 : Chain :=
  ⟨⟨1998285467410, 2473901162496⟩, 38, [], 38⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998285467410 2473901162496 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 426782 (mod 524288): B = 2013814353682 (mod 2473901162496), clock 38, endpoint 315369488 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨2013814353682, 2473901162496⟩, 38, [], 38⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013814353682 2473901162496 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 427010 (mod 524288): B = 2014890192658 (mod 2473901162496), clock 38, endpoint 2839841705 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨2014890192658, 2473901162496⟩, 38, [], 38⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014890192658 2473901162496 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 427030 (mod 524288): B = 2014984564498 (mod 2473901162496), clock 38, endpoint 2839974716 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨2014984564498, 2473901162496⟩, 38, [], 38⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014984564498 2473901162496 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 427074 (mod 524288): B = 2015192182546 (mod 2473901162496), clock 38, endpoint 8520802013 + 10460353203 z. -/
def route620 : Chain :=
  ⟨⟨2015192182546, 2473901162496⟩, 38, [], 38⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015192182546 2473901162496 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 427793 (mod 524288): B = 2018584850194 (mod 2473901162496), clock 38, endpoint 2845049057 + 3486784401 z. -/
def route621 : Chain :=
  ⟨⟨2018584850194, 2473901162496⟩, 38, [], 38⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018584850194 2473901162496 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 428342 (mod 524288): B = 2021175357202 (mod 2473901162496), clock 38, endpoint 2848700189 + 3486784401 z. -/
def route622 : Chain :=
  ⟨⟨2021175357202, 2473901162496⟩, 38, [], 38⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021175357202 2473901162496 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 428546 (mod 524288): B = 2022137949970 (mod 2473901162496), clock 38, endpoint 2850056894 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨2022137949970, 2473901162496⟩, 38, [], 38⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022137949970 2473901162496 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 428587 (mod 524288): B = 2022331412242 (mod 2473901162496), clock 38, endpoint 25652966078 + 31381059609 z. -/
def route624 : Chain :=
  ⟨⟨2022331412242, 2473901162496⟩, 38, [], 38⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022331412242 2473901162496 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 428681 (mod 524288): B = 2022774959890 (mod 2473901162496), clock 38, endpoint 2850954713 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨2022774959890, 2473901162496⟩, 38, [], 38⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022774959890 2473901162496 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 429323 (mod 524288): B = 2025804295954 (mod 2473901162496), clock 38, endpoint 2855224343 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨2025804295954, 2473901162496⟩, 38, [], 38⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025804295954 2473901162496 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 429760 (mod 524288): B = 2027866320658 (mod 2473901162496), clock 38, endpoint 317570069 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨2027866320658, 2473901162496⟩, 38, [], 38⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027866320658 2473901162496 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 429859 (mod 524288): B = 2028333461266 (mod 2473901162496), clock 38, endpoint 2858789018 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨2028333461266, 2473901162496⟩, 38, [], 38⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028333461266 2473901162496 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 430987 (mod 524288): B = 2033656033042 (mod 2473901162496), clock 38, endpoint 2866290797 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨2033656033042, 2473901162496⟩, 38, [], 38⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2033656033042 2473901162496 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 432707 (mod 524288): B = 2041772011282 (mod 2473901162496), clock 38, endpoint 2877729680 + 3486784401 z. -/
def route630 : Chain :=
  ⟨⟨2041772011282, 2473901162496⟩, 38, [], 38⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2041772011282 2473901162496 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 432886 (mod 524288): B = 2042616639250 (mod 2473901162496), clock 38, endpoint 959640041 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨2042616639250, 2473901162496⟩, 38, [], 38⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2042616639250 2473901162496 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 433352 (mod 524288): B = 2044815503122 (mod 2473901162496), clock 38, endpoint 960673088 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨2044815503122, 2473901162496⟩, 38, [], 38⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044815503122 2473901162496 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 433410 (mod 524288): B = 2045089181458 (mod 2473901162496), clock 38, endpoint 2882404991 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨2045089181458, 2473901162496⟩, 38, [], 38⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045089181458 2473901162496 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 433474 (mod 524288): B = 2045391171346 (mod 2473901162496), clock 38, endpoint 8648491871 + 10460353203 z. -/
def route634 : Chain :=
  ⟨⟨2045391171346, 2473901162496⟩, 38, [], 38⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045391171346 2473901162496 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 434187 (mod 524288): B = 2048755527442 (mod 2473901162496), clock 38, endpoint 2887572440 + 3486784401 z. -/
def route635 : Chain :=
  ⟨⟨2048755527442, 2473901162496⟩, 38, [], 38⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048755527442 2473901162496 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 435842 (mod 524288): B = 2056564797202 (mod 2473901162496), clock 38, endpoint 8695737119 + 10460353203 z. -/
def route636 : Chain :=
  ⟨⟨2056564797202, 2473901162496⟩, 38, [], 38⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056564797202 2473901162496 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 436347 (mod 524288): B = 2058947686162 (mod 2473901162496), clock 38, endpoint 8705812646 + 10460353203 z. -/
def route637 : Chain :=
  ⟨⟨2058947686162, 2473901162496⟩, 38, [], 38⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058947686162 2473901162496 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 436499 (mod 524288): B = 2059664912146 (mod 2473901162496), clock 38, endpoint 2902948427 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨2059664912146, 2473901162496⟩, 38, [], 38⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059664912146 2473901162496 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 436647 (mod 524288): B = 2060363263762 (mod 2473901162496), clock 38, endpoint 2903932703 + 3486784401 z. -/
def route639 : Chain :=
  ⟨⟨2060363263762, 2473901162496⟩, 38, [], 38⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060363263762 2473901162496 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 436982 (mod 524288): B = 2061943992082 (mod 2473901162496), clock 38, endpoint 2906160626 + 3486784401 z. -/
def route640 : Chain :=
  ⟨⟨2061943992082, 2473901162496⟩, 38, [], 38⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061943992082 2473901162496 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 437451 (mod 524288): B = 2064157011730 (mod 2473901162496), clock 38, endpoint 8727839147 + 10460353203 z. -/
def route641 : Chain :=
  ⟨⟨2064157011730, 2473901162496⟩, 38, [], 38⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064157011730 2473901162496 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 439034 (mod 524288): B = 2071626542866 (mod 2473901162496), clock 38, endpoint 2919807479 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨2071626542866, 2473901162496⟩, 38, [], 38⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071626542866 2473901162496 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 439619 (mod 524288): B = 2074386919186 (mod 2473901162496), clock 38, endpoint 974566010 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨2074386919186, 2473901162496⟩, 38, [], 38⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074386919186 2473901162496 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 440080 (mod 524288): B = 2076562190098 (mod 2473901162496), clock 38, endpoint 8780291747 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨2076562190098, 2473901162496⟩, 38, [], 38⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076562190098 2473901162496 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 440731 (mod 524288): B = 2079633993490 (mod 2473901162496), clock 38, endpoint 8793280199 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨2079633993490, 2473901162496⟩, 38, [], 38⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079633993490 2473901162496 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 441274 (mod 524288): B = 2082196188946 (mod 2473901162496), clock 38, endpoint 8804113886 + 10460353203 z. -/
def route646 : Chain :=
  ⟨⟨2082196188946, 2473901162496⟩, 38, [], 38⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082196188946 2473901162496 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 441718 (mod 524288): B = 2084291243794 (mod 2473901162496), clock 38, endpoint 8812972370 + 10460353203 z. -/
def route647 : Chain :=
  ⟨⟨2084291243794, 2473901162496⟩, 38, [], 38⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084291243794 2473901162496 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 442187 (mod 524288): B = 2086504263442 (mod 2473901162496), clock 38, endpoint 26466988925 + 31381059609 z. -/
def route648 : Chain :=
  ⟨⟨2086504263442, 2473901162496⟩, 38, [], 38⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086504263442 2473901162496 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 442654 (mod 524288): B = 2088707845906 (mod 2473901162496), clock 38, endpoint 981294113 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨2088707845906, 2473901162496⟩, 38, [], 38⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088707845906 2473901162496 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 443190 (mod 524288): B = 2091237011218 (mod 2473901162496), clock 38, endpoint 982482338 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨2091237011218, 2473901162496⟩, 38, [], 38⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091237011218 2473901162496 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 443426 (mod 524288): B = 2092350598930 (mod 2473901162496), clock 38, endpoint 8847049601 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨2092350598930, 2473901162496⟩, 38, [], 38⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092350598930 2473901162496 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 443954 (mod 524288): B = 2094842015506 (mod 2473901162496), clock 38, endpoint 2952528005 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨2094842015506, 2473901162496⟩, 38, [], 38⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094842015506 2473901162496 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 444262 (mod 524288): B = 2096295341842 (mod 2473901162496), clock 38, endpoint 984858788 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨2096295341842, 2473901162496⟩, 38, [], 38⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096295341842 2473901162496 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 444558 (mod 524288): B = 2097692045074 (mod 2473901162496), clock 38, endpoint 36500555 + 43046721 z. -/
def route654 : Chain :=
  ⟨⟨2097692045074, 2473901162496⟩, 38, [], 38⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097692045074 2473901162496 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 447034 (mod 524288): B = 2109375278866 (mod 2473901162496), clock 38, endpoint 8919034760 + 10460353203 z. -/
def route655 : Chain :=
  ⟨⟨2109375278866, 2473901162496⟩, 38, [], 38⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109375278866 2473901162496 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 447262 (mod 524288): B = 2110451117842 (mod 2473901162496), clock 38, endpoint 991509302 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨2110451117842, 2473901162496⟩, 38, [], 38⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110451117842 2473901162496 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 449691 (mod 524288): B = 2121912577810 (mod 2473901162496), clock 38, endpoint 26916138002 + 31381059609 z. -/
def route657 : Chain :=
  ⟨⟨2121912577810, 2473901162496⟩, 38, [], 38⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121912577810 2473901162496 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 449771 (mod 524288): B = 2122290065170 (mod 2473901162496), clock 38, endpoint 8973642125 + 10460353203 z. -/
def route658 : Chain :=
  ⟨⟨2122290065170, 2473901162496⟩, 38, [], 38⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122290065170 2473901162496 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 450240 (mod 524288): B = 2124503084818 (mod 2473901162496), clock 38, endpoint 998111045 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨2124503084818, 2473901162496⟩, 38, [], 38⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124503084818 2473901162496 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 450603 (mod 524288): B = 2126215933714 (mod 2473901162496), clock 38, endpoint 8990241806 + 10460353203 z. -/
def route660 : Chain :=
  ⟨⟨2126215933714, 2473901162496⟩, 38, [], 38⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126215933714 2473901162496 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 450899 (mod 524288): B = 2127612636946 (mod 2473901162496), clock 38, endpoint 8996147462 + 10460353203 z. -/
def route661 : Chain :=
  ⟨⟨2127612636946, 2473901162496⟩, 38, [], 38⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127612636946 2473901162496 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 451019 (mod 524288): B = 2128178867986 (mod 2473901162496), clock 38, endpoint 26995624940 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨2128178867986, 2473901162496⟩, 38, [], 38⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128178867986 2473901162496 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 451355 (mod 524288): B = 2129764314898 (mod 2473901162496), clock 38, endpoint 9005245364 + 10460353203 z. -/
def route663 : Chain :=
  ⟨⟨2129764314898, 2473901162496⟩, 38, [], 38⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2129764314898 2473901162496 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 451651 (mod 524288): B = 2131161018130 (mod 2473901162496), clock 38, endpoint 9011151020 + 10460353203 z. -/
def route664 : Chain :=
  ⟨⟨2131161018130, 2473901162496⟩, 38, [], 38⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131161018130 2473901162496 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 451662 (mod 524288): B = 2131212922642 (mod 2473901162496), clock 38, endpoint 333754463 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨2131212922642, 2473901162496⟩, 38, [], 38⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131212922642 2473901162496 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 453203 (mod 524288): B = 2138484272914 (mod 2473901162496), clock 38, endpoint 3014038604 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨2138484272914, 2473901162496⟩, 38, [], 38⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138484272914 2473901162496 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 454198 (mod 524288): B = 2143179271954 (mod 2473901162496), clock 38, endpoint 1006885289 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨2143179271954, 2473901162496⟩, 38, [], 38⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143179271954 2473901162496 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 454202 (mod 524288): B = 2143198146322 (mod 2473901162496), clock 38, endpoint 3020682467 + 3486784401 z. -/
def route668 : Chain :=
  ⟨⟨2143198146322, 2473901162496⟩, 38, [], 38⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143198146322 2473901162496 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 455067 (mod 524288): B = 2147279728402 (mod 2473901162496), clock 38, endpoint 9079305482 + 10460353203 z. -/
def route669 : Chain :=
  ⟨⟨2147279728402, 2473901162496⟩, 38, [], 38⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147279728402 2473901162496 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 456878 (mod 524288): B = 2155825098514 (mod 2473901162496), clock 38, endpoint 1012826414 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨2155825098514, 2473901162496⟩, 38, [], 38⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155825098514 2473901162496 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 457747 (mod 524288): B = 2159925554962 (mod 2473901162496), clock 38, endpoint 1014752846 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨2159925554962, 2473901162496⟩, 38, [], 38⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159925554962 2473901162496 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 458290 (mod 524288): B = 2162487750418 (mod 2473901162496), clock 38, endpoint 3047869766 + 3486784401 z. -/
def route672 : Chain :=
  ⟨⟨2162487750418, 2473901162496⟩, 38, [], 38⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162487750418 2473901162496 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 458854 (mod 524288): B = 2165149036306 (mod 2473901162496), clock 38, endpoint 9154861967 + 10460353203 z. -/
def route673 : Chain :=
  ⟨⟨2165149036306, 2473901162496⟩, 38, [], 38⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165149036306 2473901162496 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 459298 (mod 524288): B = 2167244091154 (mod 2473901162496), clock 38, endpoint 9163720451 + 10460353203 z. -/
def route674 : Chain :=
  ⟨⟨2167244091154, 2473901162496⟩, 38, [], 38⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167244091154 2473901162496 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 459542 (mod 524288): B = 2168395427602 (mod 2473901162496), clock 38, endpoint 1018732070 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨2168395427602, 2473901162496⟩, 38, [], 38⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168395427602 2473901162496 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 459723 (mod 524288): B = 2169249492754 (mod 2473901162496), clock 38, endpoint 9172199855 + 10460353203 z. -/
def route676 : Chain :=
  ⟨⟨2169249492754, 2473901162496⟩, 38, [], 38⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169249492754 2473901162496 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 459834 (mod 524288): B = 2169773256466 (mod 2473901162496), clock 38, endpoint 9174414476 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨2169773256466, 2473901162496⟩, 38, [], 38⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169773256466 2473901162496 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 460974 (mod 524288): B = 2175152451346 (mod 2473901162496), clock 38, endpoint 3065719745 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨2175152451346, 2473901162496⟩, 38, [], 38⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175152451346 2473901162496 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 461379 (mod 524288): B = 2177063481106 (mod 2473901162496), clock 38, endpoint 3068413202 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨2177063481106, 2473901162496⟩, 38, [], 38⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177063481106 2473901162496 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 461634 (mod 524288): B = 2178266722066 (mod 2473901162496), clock 38, endpoint 9210327248 + 10460353203 z. -/
def route680 : Chain :=
  ⟨⟨2178266722066, 2473901162496⟩, 38, [], 38⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178266722066 2473901162496 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 461854 (mod 524288): B = 2179304812306 (mod 2473901162496), clock 38, endpoint 1023857399 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨2179304812306, 2473901162496⟩, 38, [], 38⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179304812306 2473901162496 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 462046 (mod 524288): B = 2180210781970 (mod 2473901162496), clock 38, endpoint 3072849095 + 3486784401 z. -/
def route682 : Chain :=
  ⟨⟨2180210781970, 2473901162496⟩, 38, [], 38⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180210781970 2473901162496 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 462471 (mod 524288): B = 2182216183570 (mod 2473901162496), clock 38, endpoint 3075675563 + 3486784401 z. -/
def route683 : Chain :=
  ⟨⟨2182216183570, 2473901162496⟩, 38, [], 38⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182216183570 2473901162496 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 462670 (mod 524288): B = 2183155183378 (mod 2473901162496), clock 38, endpoint 341888780 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨2183155183378, 2473901162496⟩, 38, [], 38⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183155183378 2473901162496 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 464251 (mod 524288): B = 2190615277330 (mod 2473901162496), clock 38, endpoint 27787621286 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨2190615277330, 2473901162496⟩, 38, [], 38⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190615277330 2473901162496 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 464643 (mod 524288): B = 2192464965394 (mod 2473901162496), clock 38, endpoint 9270361433 + 10460353203 z. -/
def route686 : Chain :=
  ⟨⟨2192464965394, 2473901162496⟩, 38, [], 38⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192464965394 2473901162496 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 464875 (mod 524288): B = 2193559678738 (mod 2473901162496), clock 38, endpoint 3091663397 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨2193559678738, 2473901162496⟩, 38, [], 38⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193559678738 2473901162496 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 466466 (mod 524288): B = 2201066958610 (mod 2473901162496), clock 38, endpoint 3102244364 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨2201066958610, 2473901162496⟩, 38, [], 38⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201066958610 2473901162496 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 467128 (mod 524288): B = 2204190666514 (mod 2473901162496), clock 38, endpoint 1035549002 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨2204190666514, 2473901162496⟩, 38, [], 38⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204190666514 2473901162496 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 468731 (mod 524288): B = 2211754569490 (mod 2473901162496), clock 38, endpoint 9351923330 + 10460353203 z. -/
def route690 : Chain :=
  ⟨⟨2211754569490, 2473901162496⟩, 38, [], 38⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211754569490 2473901162496 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 468811 (mod 524288): B = 2212132056850 (mod 2473901162496), clock 38, endpoint 9353519453 + 10460353203 z. -/
def route691 : Chain :=
  ⟨⟨2212132056850, 2473901162496⟩, 38, [], 38⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212132056850 2473901162496 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 469331 (mod 524288): B = 2214585724690 (mod 2473901162496), clock 38, endpoint 9363894254 + 10460353203 z. -/
def route692 : Chain :=
  ⟨⟨2214585724690, 2473901162496⟩, 38, [], 38⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214585724690 2473901162496 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 471528 (mod 524288): B = 2224952471314 (mod 2473901162496), clock 38, endpoint 348434363 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨2224952471314, 2473901162496⟩, 38, [], 38⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224952471314 2473901162496 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 473138 (mod 524288): B = 2232549404434 (mod 2473901162496), clock 38, endpoint 1048872197 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨2232549404434, 2473901162496⟩, 38, [], 38⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232549404434 2473901162496 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 474112 (mod 524288): B = 2237145313042 (mod 2473901162496), clock 38, endpoint 3153094190 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨2237145313042, 2473901162496⟩, 38, [], 38⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237145313042 2473901162496 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 476067 (mod 524288): B = 2246370160402 (mod 2473901162496), clock 38, endpoint 3166095944 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨2246370160402, 2473901162496⟩, 38, [], 38⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246370160402 2473901162496 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 476418 (mod 524288): B = 2248026386194 (mod 2473901162496), clock 38, endpoint 3168430274 + 3486784401 z. -/
def route697 : Chain :=
  ⟨⟨2248026386194, 2473901162496⟩, 38, [], 38⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248026386194 2473901162496 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 478211 (mod 524288): B = 2256486821650 (mod 2473901162496), clock 38, endpoint 28623191798 + 31381059609 z. -/
def route698 : Chain :=
  ⟨⟨2256486821650, 2473901162496⟩, 38, [], 38⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256486821650 2473901162496 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 478843 (mod 524288): B = 2259468971794 (mod 2473901162496), clock 38, endpoint 9553673306 + 10460353203 z. -/
def route699 : Chain :=
  ⟨⟨2259468971794, 2473901162496⟩, 38, [], 38⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259468971794 2473901162496 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 479286 (mod 524288): B = 2261559308050 (mod 2473901162496), clock 38, endpoint 3187503947 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨2261559308050, 2473901162496⟩, 38, [], 38⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261559308050 2473901162496 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 479766 (mod 524288): B = 2263824232210 (mod 2473901162496), clock 38, endpoint 3190696193 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨2263824232210, 2473901162496⟩, 38, [], 38⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263824232210 2473901162496 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 481314 (mod 524288): B = 2271128612626 (mod 2473901162496), clock 38, endpoint 1066997063 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨2271128612626, 2473901162496⟩, 38, [], 38⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271128612626 2473901162496 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 482715 (mod 524288): B = 2277739360018 (mod 2473901162496), clock 38, endpoint 86678331032 + 94143178827 z. -/
def route703 : Chain :=
  ⟨⟨2277739360018, 2473901162496⟩, 38, [], 38⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2277739360018 2473901162496 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 485371 (mod 524288): B = 2290271940370 (mod 2473901162496), clock 38, endpoint 3227972321 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨2290271940370, 2473901162496⟩, 38, [], 38⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290271940370 2473901162496 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 485938 (mod 524288): B = 2292947382034 (mod 2473901162496), clock 38, endpoint 1077247721 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨2292947382034, 2473901162496⟩, 38, [], 38⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292947382034 2473901162496 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 487482 (mod 524288): B = 2300232888082 (mod 2473901162496), clock 38, endpoint 9726034664 + 10460353203 z. -/
def route706 : Chain :=
  ⟨⟨2300232888082, 2473901162496⟩, 38, [], 38⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300232888082 2473901162496 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 489238 (mod 524288): B = 2308518735634 (mod 2473901162496), clock 38, endpoint 3253689857 + 3486784401 z. -/
def route707 : Chain :=
  ⟨⟨2308518735634, 2473901162496⟩, 38, [], 38⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308518735634 2473901162496 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 489693 (mod 524288): B = 2310665694994 (mod 2473901162496), clock 38, endpoint 1085571947 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨2310665694994, 2473901162496⟩, 38, [], 38⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310665694994 2473901162496 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 489718 (mod 524288): B = 2310783659794 (mod 2473901162496), clock 38, endpoint 3256882103 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨2310783659794, 2473901162496⟩, 38, [], 38⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310783659794 2473901162496 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 490115 (mod 524288): B = 2312656940818 (mod 2473901162496), clock 38, endpoint 9778567070 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨2312656940818, 2473901162496⟩, 38, [], 38⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312656940818 2473901162496 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 491915 (mod 524288): B = 2321150406418 (mod 2473901162496), clock 38, endpoint 9814479842 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨2321150406418, 2473901162496⟩, 38, [], 38⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321150406418 2473901162496 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 492035 (mod 524288): B = 2321716637458 (mod 2473901162496), clock 38, endpoint 29450622080 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨2321716637458, 2473901162496⟩, 38, [], 38⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321716637458 2473901162496 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 492488 (mod 524288): B = 2323854159634 (mod 2473901162496), clock 38, endpoint 363922670 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨2323854159634, 2473901162496⟩, 38, [], 38⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323854159634 2473901162496 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 492834 (mod 524288): B = 2325486792466 (mod 2473901162496), clock 38, endpoint 9832815308 + 10460353203 z. -/
def route714 : Chain :=
  ⟨⟨2325486792466, 2473901162496⟩, 38, [], 38⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325486792466 2473901162496 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 493072 (mod 524288): B = 2326609817362 (mod 2473901162496), clock 38, endpoint 3279187925 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨2326609817362, 2473901162496⟩, 38, [], 38⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326609817362 2473901162496 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 493362 (mod 524288): B = 2327978209042 (mod 2473901162496), clock 38, endpoint 3281116574 + 3486784401 z. -/
def route716 : Chain :=
  ⟨⟨2327978209042, 2473901162496⟩, 38, [], 38⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327978209042 2473901162496 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 495785 (mod 524288): B = 2339411357458 (mod 2473901162496), clock 38, endpoint 3297230768 + 3486784401 z. -/
def route717 : Chain :=
  ⟨⟨2339411357458, 2473901162496⟩, 38, [], 38⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339411357458 2473901162496 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 496009 (mod 524288): B = 2340468322066 (mod 2473901162496), clock 38, endpoint 3298720484 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨2340468322066, 2473901162496⟩, 38, [], 38⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340468322066 2473901162496 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 498754 (mod 524288): B = 2353420857106 (mod 2473901162496), clock 38, endpoint 9950928428 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨2353420857106, 2473901162496⟩, 38, [], 38⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353420857106 2473901162496 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 498998 (mod 524288): B = 2354572193554 (mod 2473901162496), clock 38, endpoint 1106199623 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨2354572193554, 2473901162496⟩, 38, [], 38⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354572193554 2473901162496 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 499753 (mod 524288): B = 2358134730514 (mod 2473901162496), clock 38, endpoint 9970860017 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨2358134730514, 2473901162496⟩, 38, [], 38⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358134730514 2473901162496 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 500091 (mod 524288): B = 2359729614610 (mod 2473901162496), clock 38, endpoint 9977603636 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨2359729614610, 2473901162496⟩, 38, [], 38⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2359729614610 2473901162496 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 500718 (mod 524288): B = 2362688171794 (mod 2473901162496), clock 38, endpoint 370004195 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨2362688171794, 2473901162496⟩, 38, [], 38⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362688171794 2473901162496 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 501131 (mod 524288): B = 2364636950290 (mod 2473901162496), clock 38, endpoint 3332784413 + 3486784401 z. -/
def route724 : Chain :=
  ⟨⟨2364636950290, 2473901162496⟩, 38, [], 38⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364636950290 2473901162496 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 501315 (mod 524288): B = 2365505171218 (mod 2473901162496), clock 38, endpoint 30006072965 + 31381059609 z. -/
def route725 : Chain :=
  ⟨⟨2365505171218, 2473901162496⟩, 38, [], 38⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365505171218 2473901162496 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 501960 (mod 524288): B = 2368548663058 (mod 2473901162496), clock 38, endpoint 1112765897 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨2368548663058, 2473901162496⟩, 38, [], 38⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368548663058 2473901162496 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 502786 (mod 524288): B = 2372446220050 (mod 2473901162496), clock 38, endpoint 10031373038 + 10460353203 z. -/
def route727 : Chain :=
  ⟨⟨2372446220050, 2473901162496⟩, 38, [], 38⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372446220050 2473901162496 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 503499 (mod 524288): B = 2375810576146 (mod 2473901162496), clock 38, endpoint 3348532829 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨2375810576146, 2473901162496⟩, 38, [], 38⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375810576146 2473901162496 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 504054 (mod 524288): B = 2378429394706 (mod 2473901162496), clock 38, endpoint 3352223864 + 3486784401 z. -/
def route729 : Chain :=
  ⟨⟨2378429394706, 2473901162496⟩, 38, [], 38⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378429394706 2473901162496 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 504219 (mod 524288): B = 2379207962386 (mod 2473901162496), clock 38, endpoint 30179890784 + 31381059609 z. -/
def route730 : Chain :=
  ⟨⟨2379207962386, 2473901162496⟩, 38, [], 38⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379207962386 2473901162496 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 504843 (mod 524288): B = 2382152363794 (mod 2473901162496), clock 38, endpoint 1119157040 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨2382152363794, 2473901162496⟩, 38, [], 38⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382152363794 2473901162496 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 505154 (mod 524288): B = 2383619845906 (mod 2473901162496), clock 38, endpoint 10078618286 + 10460353203 z. -/
def route732 : Chain :=
  ⟨⟨2383619845906, 2473901162496⟩, 38, [], 38⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383619845906 2473901162496 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 507926 (mod 524288): B = 2396699782930 (mod 2473901162496), clock 38, endpoint 3377974652 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨2396699782930, 2473901162496⟩, 38, [], 38⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396699782930 2473901162496 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 508950 (mod 524288): B = 2401531621138 (mod 2473901162496), clock 38, endpoint 1128261593 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨2401531621138, 2473901162496⟩, 38, [], 38⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401531621138 2473901162496 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 508958 (mod 524288): B = 2401569369874 (mod 2473901162496), clock 38, endpoint 3384837983 + 3486784401 z. -/
def route735 : Chain :=
  ⟨⟨2401569369874, 2473901162496⟩, 38, [], 38⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401569369874 2473901162496 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 509051 (mod 524288): B = 2402008198930 (mod 2473901162496), clock 38, endpoint 30469108313 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨2402008198930, 2473901162496⟩, 38, [], 38⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402008198930 2473901162496 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 509371 (mod 524288): B = 2403518148370 (mod 2473901162496), clock 38, endpoint 10162753931 + 10460353203 z. -/
def route737 : Chain :=
  ⟨⟨2403518148370, 2473901162496⟩, 38, [], 38⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403518148370 2473901162496 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 509575 (mod 524288): B = 2404480741138 (mod 2473901162496), clock 38, endpoint 10166824046 + 10460353203 z. -/
def route738 : Chain :=
  ⟨⟨2404480741138, 2473901162496⟩, 38, [], 38⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404480741138 2473901162496 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 509603 (mod 524288): B = 2404612861714 (mod 2473901162496), clock 38, endpoint 3389127563 + 3486784401 z. -/
def route739 : Chain :=
  ⟨⟨2404612861714, 2473901162496⟩, 38, [], 38⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404612861714 2473901162496 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 510786 (mod 524288): B = 2410194956050 (mod 2473901162496), clock 38, endpoint 30572956082 + 31381059609 z. -/
def route740 : Chain :=
  ⟨⟨2410194956050, 2473901162496⟩, 38, [], 38⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410194956050 2473901162496 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 510851 (mod 524288): B = 2410501664530 (mod 2473901162496), clock 38, endpoint 10192282211 + 10460353203 z. -/
def route741 : Chain :=
  ⟨⟨2410501664530, 2473901162496⟩, 38, [], 38⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410501664530 2473901162496 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 512464 (mod 524288): B = 2418112753426 (mod 2473901162496), clock 38, endpoint 1136051561 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨2418112753426, 2473901162496⟩, 38, [], 38⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418112753426 2473901162496 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 513858 (mod 524288): B = 2424690470674 (mod 2473901162496), clock 38, endpoint 3417425498 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨2424690470674, 2473901162496⟩, 38, [], 38⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2424690470674 2473901162496 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 514427 (mod 524288): B = 2427375349522 (mod 2473901162496), clock 38, endpoint 10263628919 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨2427375349522, 2473901162496⟩, 38, [], 38⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2427375349522 2473901162496 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 514795 (mod 524288): B = 2429111791378 (mod 2473901162496), clock 38, endpoint 1141219010 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨2429111791378, 2473901162496⟩, 38, [], 38⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429111791378 2473901162496 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 515106 (mod 524288): B = 2430579273490 (mod 2473901162496), clock 38, endpoint 10277176016 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨2430579273490, 2473901162496⟩, 38, [], 38⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430579273490 2473901162496 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 515139 (mod 524288): B = 2430734987026 (mod 2473901162496), clock 38, endpoint 30833503247 + 31381059609 z. -/
def route747 : Chain :=
  ⟨⟨2430734987026, 2473901162496⟩, 38, [], 38⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430734987026 2473901162496 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 515539 (mod 524288): B = 2432622423826 (mod 2473901162496), clock 38, endpoint 10285815032 + 10460353203 z. -/
def route748 : Chain :=
  ⟨⟨2432622423826, 2473901162496⟩, 38, [], 38⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432622423826 2473901162496 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 515894 (mod 524288): B = 2434297523986 (mod 2473901162496), clock 38, endpoint 3430965944 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨2434297523986, 2473901162496⟩, 38, [], 38⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434297523986 2473901162496 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 517218 (mod 524288): B = 2440544939794 (mod 2473901162496), clock 38, endpoint 1146590408 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨2440544939794, 2473901162496⟩, 38, [], 38⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440544939794 2473901162496 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 517963 (mod 524288): B = 2444060290834 (mod 2473901162496), clock 38, endpoint 31002532697 + 31381059609 z. -/
def route751 : Chain :=
  ⟨⟨2444060290834, 2473901162496⟩, 38, [], 38⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444060290834 2473901162496 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 518010 (mod 524288): B = 2444282064658 (mod 2473901162496), clock 38, endpoint 10335115289 + 10460353203 z. -/
def route752 : Chain :=
  ⟨⟨2444282064658, 2473901162496⟩, 38, [], 38⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444282064658 2473901162496 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 518219 (mod 524288): B = 2445268250386 (mod 2473901162496), clock 38, endpoint 10339285160 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨2445268250386, 2473901162496⟩, 38, [], 38⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445268250386 2473901162496 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 518550 (mod 524288): B = 2446830104338 (mod 2473901162496), clock 38, endpoint 1149543236 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨2446830104338, 2473901162496⟩, 38, [], 38⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2446830104338 2473901162496 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 518658 (mod 524288): B = 2447339712274 (mod 2473901162496), clock 38, endpoint 10348043888 + 10460353203 z. -/
def route755 : Chain :=
  ⟨⟨2447339712274, 2473901162496⟩, 38, [], 38⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447339712274 2473901162496 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 518891 (mod 524288): B = 2448439144210 (mod 2473901162496), clock 38, endpoint 3450897533 + 3486784401 z. -/
def route756 : Chain :=
  ⟨⟨2448439144210, 2473901162496⟩, 38, [], 38⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448439144210 2473901162496 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 518902 (mod 524288): B = 2448491048722 (mod 2473901162496), clock 38, endpoint 1150323563 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨2448491048722, 2473901162496⟩, 38, [], 38⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448491048722 2473901162496 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 519075 (mod 524288): B = 2449307365138 (mod 2473901162496), clock 38, endpoint 3452121227 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨2449307365138, 2473901162496⟩, 38, [], 38⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449307365138 2473901162496 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 519847 (mod 524288): B = 2452950118162 (mod 2473901162496), clock 38, endpoint 1152418475 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨2452950118162, 2473901162496⟩, 38, [], 38⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452950118162 2473901162496 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 520295 (mod 524288): B = 2455064047378 (mod 2473901162496), clock 38, endpoint 3460234853 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨2455064047378, 2473901162496⟩, 38, [], 38⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455064047378 2473901162496 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 520331 (mod 524288): B = 2455233916690 (mod 2473901162496), clock 38, endpoint 31144268441 + 31381059609 z. -/
def route761 : Chain :=
  ⟨⟨2455233916690, 2473901162496⟩, 38, [], 38⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455233916690 2473901162496 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 521666 (mod 524288): B = 2461533237010 (mod 2473901162496), clock 38, endpoint 10408058120 + 10460353203 z. -/
def route762 : Chain :=
  ⟨⟨2461533237010, 2473901162496⟩, 38, [], 38⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461533237010 2473901162496 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 522283 (mod 524288): B = 2464444608274 (mod 2473901162496), clock 38, endpoint 10420368221 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨2464444608274, 2473901162496⟩, 38, [], 38⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464444608274 2473901162496 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 523958 (mod 524288): B = 2472348249874 (mod 2473901162496), clock 38, endpoint 3484595684 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨2472348249874, 2473901162496⟩, 38, [], 38⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2472348249874 2473901162496 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 524235 (mod 524288): B = 2473655299858 (mod 2473901162496), clock 38, endpoint 3486437876 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨2473655299858, 2473901162496⟩, 38, [], 38⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473655299858 2473901162496 :=
  path (face J) hinv route765 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Depth19
