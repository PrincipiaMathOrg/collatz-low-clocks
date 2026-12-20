import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11) depth 19: 856 of 856 merged classes

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(UnifiedMergedRow11Depth17 n-845007506c,
UnifiedMergedRow11Depth18 n-cdad7bea29, and earlier batches);
these are the minimal equal-clock merged classes at depth 19,
excluding largest subclasses:
n = 1161, 1613, 2099, 2385, 2955, 3641, 4459, 5298, 5299, 5490, 5634, 6438, 6633, 8683, 9435, 9682, 9906, 11571, 11914, 12693, 13011, 13579, 14121, 15231, 16890, 16915, 16979, 17315, 17981, 19327, 19541, 19621, 19931, 20971, 21891, 21970, 22003, 22186, 23889, 24147, 25961, 26829, 27755, 27959, 28469, 29225, 29261, 31331, 31805, 31935, 34025, 34161, 34185, 35154, 35191, 36969, 37129, 37171, 37911, 38906, 39453, 39743, 39871, 40785, 45734, 46441, 47066, 48491, 49129, 49237, 49830, 50470, 50729, 50901, 51162, 51493, 51789, 52234, 52402, 53467, 55101, 57099, 57425, 59314, 59997, 60351, 60403, 60779, 60995, 62758, 64475, 64935, 65603, 65755, 66739, 69713, 70633, 71787, 73010, 73963, 74610, 74837, 74987, 75634, 75756, 75942, 76663, 76947, 76966, 77595, 78669, 79629, 79641, 80843, 80905, 84075, 84210, 85561, 86627, 88195, 88693, 90483, 90795, 90906, 90962, 91165, 92523, 93147, 93484, 93803, 93909, 94502, 95139, 95241, 95771, 95805, 96333, 96341, 96579, 96861, 97143, 97499, 97510, 98453, 98527, 98645, 99122, 99607, 99977, 100451, 100582, 100995, 102866, 103474, 104114, 105577, 108099, 108413, 108498, 108507, 109077, 109740, 110397, 112195, 112395, 112818, 114714, 115677, 116581, 116655, 116774, 118098, 119487, 120115, 120213, 121373, 122519, 122705, 122889, 123019, 123483, 123729, 123747, 123819, 124018, 124369, 124665, 125097, 125405, 126071, 126466, 126731, 127403, 127774, 128266, 128959, 128978, 129273, 129345, 130295, 131314, 131849, 132403, 132417, 133699, 133951, 134322, 134572, 135369, 137907, 138610, 138754, 139537, 140351, 143881, 144649, 145321, 145749, 145885, 145981, 146551, 147314, 147826, 148611, 149385, 149737, 149843, 151050, 151218, 151322, 151346, 151865, 152041, 152745, 153523, 153587, 154153, 154195, 156841, 157154, 159811, 160249, 161239, 163634, 164451, 164531, 164553, 164665, 167787, 167858, 169097, 169766, 170115, 171529, 171769, 172139, 172211, 172763, 173397, 173426, 174057, 174505, 175865, 178420, 178551, 179043, 179179, 179699, 179723, 180122, 180146, 181055, 182035, 182786, 183107, 183785, 184358, 184691, 185193, 185375, 186411, 186445, 186673, 186930, 187115, 187657, 188009, 188454, 188995, 190018, 190019, 190333, 190387, 191849, 192201, 192523, 194051, 194057, 194261, 195241, 196073, 196297, 197369, 198349, 199084, 199959, 200063, 200602, 202153, 202610, 203266, 203923, 203955, 204262, 205759, 206249, 206346, 207595, 207666, 207961, 208109, 208979, 211282, 211871, 212281, 212389, 212571, 212937, 213234, 213270, 213299, 214258, 214531, 214547, 214627, 214659, 218579, 218931, 218987, 219523, 219954, 220170, 220749, 220966, 221356, 221853, 221890, 223003, 223037, 223167, 223481, 223593, 223963, 224445, 224850, 225971, 226923, 227442, 227775, 227917, 227921, 229459, 230962, 231795, 231898, 231899, 231923, 232442, 232898, 232919, 233138, 233139, 233741, 233785, 234162, 235857, 235881, 236097, 237873, 237931, 238403, 238601, 238761, 239411, 239910, 240018, 240139, 241365, 242805, 242907, 243250, 243331, 243369, 243693, 244211, 244365, 245050, 246183, 246777, 247327, 247701, 248361, 249033, 250051, 251637, 251698, 251970, 252085, 252379, 252665, 252978, 253689, 254743, 255754, 256337, 257721, 257955, 258278, 258387, 258653, 258985, 261643, 261995, 262611, 262697, 262975, 263273, 263369, 263955, 263974, 263999, 266731, 266971, 267274, 267692, 267730, 268265, 268457, 268663, 268931, 269013, 269067, 269931, 270003, 270271, 270601, 270675, 271370, 271707, 271831, 272445, 272964, 273321, 273539, 273686, 274295, 275209, 275628, 276203, 276607, 276969, 277183, 277325, 277643, 278201, 278217, 278329, 279162, 280881, 280954, 281179, 281602, 282587, 282601, 283177, 283193, 283273, 283305, 286635, 288009, 288169, 288243, 288341, 290113, 291611, 291683, 291947, 292874, 293091, 294761, 299082, 300531, 300885, 301635, 302073, 303053, 303081, 303699, 306187, 306487, 306539, 306687, 306779, 307001, 307462, 307913, 308442, 308518, 309853, 310700, 310921, 311515, 312439, 313407, 313715, 313721, 314362, 314645, 314739, 315017, 315386, 315418, 315473, 315497, 316035, 316777, 316810, 317547, 317673, 317865, 317971, 318636, 318653, 318986, 319005, 320131, 320293, 320987, 321305, 321650, 321983, 322109, 322281, 322947, 322982, 323442, 323821, 324945, 326258, 326962, 327281, 327785, 327942, 328279, 328713, 330687, 331314, 331349, 331371, 332275, 332601, 334859, 335113, 337209, 338325, 338354, 338522, 338539, 340747, 340877, 341091, 341887, 342282, 344939, 345367, 345845, 346290, 346918, 348170, 349194, 349915, 350451, 351043, 352179, 352191, 353003, 353459, 354243, 355244, 356173, 356818, 357463, 358569, 360219, 360329, 360459, 360614, 360853, 362826, 363017, 363770, 363825, 364425, 364777, 365067, 365305, 366770, 366822, 367747, 368413, 368754, 368873, 369067, 369087, 369154, 369190, 370185, 370246, 370411, 370473, 371817, 372140, 372226, 373722, 375019, 375893, 376108, 376795, 377027, 377754, 378162, 378163, 378445, 379110, 379705, 382083, 382675, 382825, 383181, 383801, 384105, 384681, 385727, 386098, 386519, 386617, 386825, 387066, 387299, 388157, 388777, 389723, 390377, 390755, 391131, 393591, 396501, 396937, 397106, 397578, 397787, 397955, 398015, 398025, 398251, 398657, 401745, 402011, 402563, 403379, 407539, 407563, 407977, 409201, 409226, 410891, 410945, 411659, 412179, 412919, 413899, 413975, 414202, 414627, 414713, 415195, 415293, 415849, 415954, 416205, 416489, 417155, 417161, 417347, 417515, 417913, 417971, 418903, 419153, 419191, 420466, 421170, 422429, 422797, 423287, 423333, 423761, 424427, 425426, 425769, 425906, 426633, 426857, 427429, 428883, 429106, 430165, 431417, 431701, 435115, 435378, 436819, 438123, 439497, 439778, 440099, 440102, 440697, 441833, 442362, 443099, 443313, 445105, 445321, 445673, 445753, 446345, 446697, 449187, 449449, 449711, 450674, 451007, 451026, 451122, 452031, 452266, 456803, 457009, 458098, 458739, 459275, 459283, 460245, 460810, 461322, 461625, 462299, 462925, 464235, 464259, 465234, 465714, 466005, 466089, 466214, 466233, 466257, 466601, 467251, 468587, 469211, 469227, 470633, 471935, 473169, 473173, 473611, 473867, 476722, 477261, 477606, 477612, 477683, 477931, 478389, 478805, 479573, 479827, 480825, 481017, 481641, 482583, 482907, 482995, 483211, 483939, 486307, 486579, 486973, 488539, 489483, 490546, 490773, 491757, 493097, 494091, 494495, 496407, 497714, 498604, 499435, 501531, 501747, 503770, 504114, 504909, 505094, 505545, 506453, 508325, 508683, 508819, 509019, 509349, 509356, 509442, 510218, 510441, 511014, 511426, 512178, 512333, 512691, 513001, 514290, 515436, 515497, 516331, 516434, 516435, 516459, 516637, 516745, 516978, 517969, 518310, 518394, 518438, 520713, 521245, 521435, 522334, 522581, 522715, 523266 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 36, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 856/524288 of row parameter,
pairwise disjoint, disjoint from depth <= 18 classes and from mali's
largest paid row-11 class `n = 59 (mod 64)` (excluded largest
subclasses: 1147, 8315, 12539, 20987, 25275, 27003, 32443, 32507, 39291, 45179, 48123, 59131, 81147, 83323, 84987, 92155, 103803, 104635, 108731, 120507, 120571, 127739, 128635, 164603, 175035, 180219, 182139, 187067, 193147, 213243, 238267, 246779, 258171, 261755, 269691, 272763, 287867, 297979, 304763, 341243, 343739, 344571, 346299, 353467, 366203, 377595, 380603, 403451, 407291, 409979, 423803, 430459, 437371, 440315, 463995, 471675, 499899, 503419, 512699). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth19
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1161 (mod 524288): B = 1369665298 (mod 618475290624), clock 36, endpoint 7721777 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨1369665298, 618475290624⟩, 36, [], 36⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369665298 618475290624 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1613 (mod 524288): B = 1902866194 (mod 618475290624), clock 36, endpoint 32183426 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨1902866194, 618475290624⟩, 36, [], 36⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902866194 618475290624 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2099 (mod 524288): B = 2476175122 (mod 618475290624), clock 36, endpoint 1551107 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨2476175122, 618475290624⟩, 36, [], 36⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476175122 618475290624 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2385 (mod 524288): B = 2813554450 (mod 618475290624), clock 36, endpoint 15862007 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨2813554450, 618475290624⟩, 36, [], 36⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813554450 618475290624 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2955 (mod 524288): B = 3485953810 (mod 618475290624), clock 36, endpoint 2183645 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨3485953810, 618475290624⟩, 36, [], 36⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485953810 618475290624 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3641 (mod 524288): B = 4295192338 (mod 618475290624), clock 36, endpoint 24215051 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨4295192338, 618475290624⟩, 36, [], 36⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295192338 618475290624 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 4459 (mod 524288): B = 5260144402 (mod 618475290624), clock 36, endpoint 29655173 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨5260144402, 618475290624⟩, 36, [], 36⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5260144402 618475290624 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5298 (mod 524288): B = 6249869074 (mod 618475290624), clock 36, endpoint 11744984 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨6249869074, 618475290624⟩, 36, [], 36⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249869074 618475290624 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5299 (mod 524288): B = 6251048722 (mod 618475290624), clock 36, endpoint 1305245 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨6251048722, 618475290624⟩, 36, [], 36⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251048722 618475290624 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 5490 (mod 524288): B = 6476361490 (mod 618475290624), clock 36, endpoint 36511850 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨6476361490, 618475290624⟩, 36, [], 36⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6476361490 618475290624 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5634 (mod 524288): B = 6646230802 (mod 618475290624), clock 36, endpoint 12489842 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨6646230802, 618475290624⟩, 36, [], 36⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6646230802 618475290624 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6438 (mod 524288): B = 7594667794 (mod 618475290624), clock 36, endpoint 42816539 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨7594667794, 618475290624⟩, 36, [], 36⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7594667794 618475290624 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6633 (mod 524288): B = 7824699154 (mod 618475290624), clock 36, endpoint 14704463 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨7824699154, 618475290624⟩, 36, [], 36⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7824699154 618475290624 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 8683 (mod 524288): B = 10242977554 (mod 618475290624), clock 36, endpoint 6416327 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨10242977554, 618475290624⟩, 36, [], 36⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10242977554 618475290624 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 9435 (mod 524288): B = 11130072850 (mod 618475290624), clock 36, endpoint 62748128 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨11130072850, 618475290624⟩, 36, [], 36⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11130072850 618475290624 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 9682 (mod 524288): B = 11421445906 (mod 618475290624), clock 36, endpoint 7154534 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨11421445906, 618475290624⟩, 36, [], 36⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11421445906 618475290624 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 9906 (mod 524288): B = 11685687058 (mod 618475290624), clock 36, endpoint 21960173 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨11685687058, 618475290624⟩, 36, [], 36⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11685687058 618475290624 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 11571 (mod 524288): B = 13649800978 (mod 618475290624), clock 36, endpoint 25651208 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨13649800978, 618475290624⟩, 36, [], 36⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13649800978 618475290624 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 11914 (mod 524288): B = 14054420242 (mod 618475290624), clock 36, endpoint 79234748 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨14054420242, 618475290624⟩, 36, [], 36⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14054420242 618475290624 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 12693 (mod 524288): B = 14973366034 (mod 618475290624), clock 36, endpoint 253246493 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨14973366034, 618475290624⟩, 36, [], 36⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14973366034 618475290624 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 13011 (mod 524288): B = 15348494098 (mod 618475290624), clock 36, endpoint 28843454 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨15348494098, 618475290624⟩, 36, [], 36⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15348494098 618475290624 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 13579 (mod 524288): B = 16018534162 (mod 618475290624), clock 36, endpoint 90307853 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨16018534162, 618475290624⟩, 36, [], 36⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16018534162 618475290624 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 14121 (mod 524288): B = 16657903378 (mod 618475290624), clock 36, endpoint 31304144 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨16657903378, 618475290624⟩, 36, [], 36⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16657903378 618475290624 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 15231 (mod 524288): B = 17967312658 (mod 618475290624), clock 36, endpoint 33764834 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨17967312658, 618475290624⟩, 36, [], 36⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17967312658 618475290624 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 16890 (mod 524288): B = 19924348690 (mod 618475290624), clock 36, endpoint 112327703 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨19924348690, 618475290624⟩, 36, [], 36⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19924348690 618475290624 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 16915 (mod 524288): B = 19953839890 (mod 618475290624), clock 36, endpoint 37497989 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨19953839890, 618475290624⟩, 36, [], 36⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19953839890 618475290624 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 16979 (mod 524288): B = 20029337362 (mod 618475290624), clock 36, endpoint 12546623 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨20029337362, 618475290624⟩, 36, [], 36⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20029337362 618475290624 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 17315 (mod 524288): B = 20425699090 (mod 618475290624), clock 36, endpoint 115154171 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨20425699090, 618475290624⟩, 36, [], 36⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20425699090 618475290624 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 17981 (mod 524288): B = 21211344658 (mod 618475290624), clock 36, endpoint 119583413 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨21211344658, 618475290624⟩, 36, [], 36⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21211344658 618475290624 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 19327 (mod 524288): B = 22799150866 (mod 618475290624), clock 36, endpoint 128535005 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨22799150866, 618475290624⟩, 36, [], 36⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22799150866 618475290624 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 19541 (mod 524288): B = 23051595538 (mod 618475290624), clock 36, endpoint 43319405 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨23051595538, 618475290624⟩, 36, [], 36⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23051595538 618475290624 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 19621 (mod 524288): B = 23145967378 (mod 618475290624), clock 36, endpoint 130490255 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨23145967378, 618475290624⟩, 36, [], 36⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23145967378 618475290624 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 19931 (mod 524288): B = 23511658258 (mod 618475290624), clock 36, endpoint 44183972 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨23511658258, 618475290624⟩, 36, [], 36⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23511658258 618475290624 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 20971 (mod 524288): B = 24738492178 (mod 618475290624), clock 36, endpoint 46489484 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨24738492178, 618475290624⟩, 36, [], 36⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24738492178 618475290624 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 21891 (mod 524288): B = 25823768338 (mod 618475290624), clock 36, endpoint 48528974 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨25823768338, 618475290624⟩, 36, [], 36⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25823768338 618475290624 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 21970 (mod 524288): B = 25916960530 (mod 618475290624), clock 36, endpoint 48704105 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨25916960530, 618475290624⟩, 36, [], 36⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25916960530 618475290624 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 22003 (mod 524288): B = 25955888914 (mod 618475290624), clock 36, endpoint 16259087 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨25955888914, 618475290624⟩, 36, [], 36⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25955888914 618475290624 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 22186 (mod 524288): B = 26171764498 (mod 618475290624), clock 36, endpoint 49182941 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨26171764498, 618475290624⟩, 36, [], 36⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26171764498 618475290624 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 23889 (mod 524288): B = 28180705042 (mod 618475290624), clock 36, endpoint 52958216 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨28180705042, 618475290624⟩, 36, [], 36⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28180705042 618475290624 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 24147 (mod 524288): B = 28485054226 (mod 618475290624), clock 36, endpoint 5947796 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨28485054226, 618475290624⟩, 36, [], 36⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28485054226 618475290624 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 25961 (mod 524288): B = 30624935698 (mod 618475290624), clock 36, endpoint 19183835 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨30624935698, 618475290624⟩, 36, [], 36⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30624935698 618475290624 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 26829 (mod 524288): B = 31648870162 (mod 618475290624), clock 36, endpoint 59475719 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨31648870162, 618475290624⟩, 36, [], 36⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31648870162 618475290624 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 27755 (mod 524288): B = 32741224210 (mod 618475290624), clock 36, endpoint 553756601 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨32741224210, 618475290624⟩, 36, [], 36⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32741224210 618475290624 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 27959 (mod 524288): B = 32981872402 (mod 618475290624), clock 36, endpoint 20660249 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨32981872402, 618475290624⟩, 36, [], 36⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32981872402 618475290624 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 28469 (mod 524288): B = 33583492882 (mod 618475290624), clock 36, endpoint 189333998 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨33583492882, 618475290624⟩, 36, [], 36⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33583492882 618475290624 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 29225 (mod 524288): B = 34475306770 (mod 618475290624), clock 36, endpoint 194361788 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨34475306770, 618475290624⟩, 36, [], 36⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34475306770 618475290624 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 29261 (mod 524288): B = 34517774098 (mod 618475290624), clock 36, endpoint 583803614 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨34517774098, 618475290624⟩, 36, [], 36⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34517774098 618475290624 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 31331 (mod 524288): B = 36959645458 (mod 618475290624), clock 36, endpoint 208367768 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨36959645458, 618475290624⟩, 36, [], 36⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36959645458 618475290624 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 31805 (mod 524288): B = 37518798610 (mod 618475290624), clock 36, endpoint 70506704 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨37518798610, 618475290624⟩, 36, [], 36⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37518798610 618475290624 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 31935 (mod 524288): B = 37672152850 (mod 618475290624), clock 36, endpoint 70794893 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨37672152850, 618475290624⟩, 36, [], 36⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37672152850 618475290624 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 34025 (mod 524288): B = 40137617170 (mod 618475290624), clock 36, endpoint 75428084 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨40137617170, 618475290624⟩, 36, [], 36⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40137617170 618475290624 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 34161 (mod 524288): B = 40298049298 (mod 618475290624), clock 36, endpoint 227188721 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨40298049298, 618475290624⟩, 36, [], 36⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40298049298 618475290624 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 34185 (mod 524288): B = 40326360850 (mod 618475290624), clock 36, endpoint 227348333 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨40326360850, 618475290624⟩, 36, [], 36⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40326360850 618475290624 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 35154 (mod 524288): B = 41469439762 (mod 618475290624), clock 36, endpoint 77930894 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨41469439762, 618475290624⟩, 36, [], 36⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41469439762 618475290624 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 35191 (mod 524288): B = 41513086738 (mod 618475290624), clock 36, endpoint 78012917 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨41513086738, 618475290624⟩, 36, [], 36⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41513086738 618475290624 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 36969 (mod 524288): B = 43610500882 (mod 618475290624), clock 36, endpoint 27318152 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨43610500882, 618475290624⟩, 36, [], 36⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43610500882 618475290624 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 37129 (mod 524288): B = 43799244562 (mod 618475290624), clock 36, endpoint 740782334 + 10460353203 z. -/
def route56 : Chain :=
  ⟨⟨43799244562, 618475290624⟩, 36, [], 36⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43799244562 618475290624 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 37171 (mod 524288): B = 43848789778 (mod 618475290624), clock 36, endpoint 82402256 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨43848789778, 618475290624⟩, 36, [], 36⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43848789778 618475290624 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 37911 (mod 524288): B = 44721729298 (mod 618475290624), clock 36, endpoint 28014239 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨44721729298, 618475290624⟩, 36, [], 36⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44721729298 618475290624 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 38906 (mod 524288): B = 45895479058 (mod 618475290624), clock 36, endpoint 776236223 + 10460353203 z. -/
def route59 : Chain :=
  ⟨⟨45895479058, 618475290624⟩, 36, [], 36⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45895479058 618475290624 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 39453 (mod 524288): B = 46540746514 (mod 618475290624), clock 36, endpoint 262383239 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨46540746514, 618475290624⟩, 36, [], 36⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46540746514 618475290624 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 39743 (mod 524288): B = 46882844434 (mod 618475290624), clock 36, endpoint 88103963 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨46882844434, 618475290624⟩, 36, [], 36⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46882844434 618475290624 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 39871 (mod 524288): B = 47033839378 (mod 618475290624), clock 36, endpoint 29462573 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨47033839378, 618475290624⟩, 36, [], 36⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47033839378 618475290624 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 40785 (mod 524288): B = 48112037650 (mod 618475290624), clock 36, endpoint 271241723 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨48112037650, 618475290624⟩, 36, [], 36⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48112037650 618475290624 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 45734 (mod 524288): B = 53950115602 (mod 618475290624), clock 36, endpoint 101385038 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨53950115602, 618475290624⟩, 36, [], 36⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53950115602 618475290624 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 46441 (mod 524288): B = 54784126738 (mod 618475290624), clock 36, endpoint 102952343 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨54784126738, 618475290624⟩, 36, [], 36⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54784126738 618475290624 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 47066 (mod 524288): B = 55521406738 (mod 618475290624), clock 36, endpoint 104337866 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨55521406738, 618475290624⟩, 36, [], 36⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55521406738 618475290624 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 48491 (mod 524288): B = 57202405138 (mod 618475290624), clock 36, endpoint 35832287 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨57202405138, 618475290624⟩, 36, [], 36⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57202405138 618475290624 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 49129 (mod 524288): B = 57955020562 (mod 618475290624), clock 36, endpoint 326733608 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨57955020562, 618475290624⟩, 36, [], 36⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57955020562 618475290624 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 49237 (mod 524288): B = 58082422546 (mod 618475290624), clock 36, endpoint 327451862 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨58082422546, 618475290624⟩, 36, [], 36⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58082422546 618475290624 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 49830 (mod 524288): B = 58781953810 (mod 618475290624), clock 36, endpoint 331395617 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨58781953810, 618475290624⟩, 36, [], 36⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58781953810 618475290624 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 50470 (mod 524288): B = 59536928530 (mod 618475290624), clock 36, endpoint 37294661 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨59536928530, 618475290624⟩, 36, [], 36⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59536928530 618475290624 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 50729 (mod 524288): B = 59842457362 (mod 618475290624), clock 36, endpoint 112458143 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨59842457362, 618475290624⟩, 36, [], 36⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59842457362 618475290624 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 50901 (mod 524288): B = 60045356818 (mod 618475290624), clock 36, endpoint 338518316 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨60045356818, 618475290624⟩, 36, [], 36⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60045356818 618475290624 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 51162 (mod 524288): B = 60353244946 (mod 618475290624), clock 36, endpoint 340254101 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨60353244946, 618475290624⟩, 36, [], 36⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60353244946 618475290624 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 51493 (mod 524288): B = 60743708434 (mod 618475290624), clock 36, endpoint 342455420 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨60743708434, 618475290624⟩, 36, [], 36⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60743708434 618475290624 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 51789 (mod 524288): B = 61092884242 (mod 618475290624), clock 36, endpoint 344423972 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨61092884242, 618475290624⟩, 36, [], 36⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61092884242 618475290624 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 52234 (mod 524288): B = 61617827602 (mod 618475290624), clock 36, endpoint 347383451 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨61617827602, 618475290624⟩, 36, [], 36⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61617827602 618475290624 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 52402 (mod 524288): B = 61816008466 (mod 618475290624), clock 36, endpoint 348500738 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨61816008466, 618475290624⟩, 36, [], 36⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61816008466 618475290624 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 53467 (mod 524288): B = 63072333586 (mod 618475290624), clock 36, endpoint 39509282 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨63072333586, 618475290624⟩, 36, [], 36⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63072333586 618475290624 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 55101 (mod 524288): B = 64999878418 (mod 618475290624), clock 36, endpoint 366450473 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨64999878418, 618475290624⟩, 36, [], 36⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64999878418 618475290624 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 57099 (mod 524288): B = 67356815122 (mod 618475290624), clock 36, endpoint 379738199 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨67356815122, 618475290624⟩, 36, [], 36⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67356815122 618475290624 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 57425 (mod 524288): B = 67741380370 (mod 618475290624), clock 36, endpoint 42434030 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨67741380370, 618475290624⟩, 36, [], 36⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67741380370 618475290624 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 59314 (mod 524288): B = 69969735442 (mod 618475290624), clock 36, endpoint 131489696 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨69969735442, 618475290624⟩, 36, [], 36⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69969735442 618475290624 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 59997 (mod 524288): B = 70775435026 (mod 618475290624), clock 36, endpoint 14778200 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨70775435026, 618475290624⟩, 36, [], 36⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70775435026 618475290624 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 60351 (mod 524288): B = 71193030418 (mod 618475290624), clock 36, endpoint 133788557 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨71193030418, 618475290624⟩, 36, [], 36⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71193030418 618475290624 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 60403 (mod 524288): B = 71254372114 (mod 618475290624), clock 36, endpoint 44634611 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨71254372114, 618475290624⟩, 36, [], 36⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71254372114 618475290624 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 60779 (mod 524288): B = 71697919762 (mod 618475290624), clock 36, endpoint 134737364 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨71697919762, 618475290624⟩, 36, [], 36⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71697919762 618475290624 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 60995 (mod 524288): B = 71952723730 (mod 618475290624), clock 36, endpoint 135216200 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨71952723730, 618475290624⟩, 36, [], 36⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71952723730 618475290624 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 62758 (mod 524288): B = 74032443154 (mod 618475290624), clock 36, endpoint 139124486 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨74032443154, 618475290624⟩, 36, [], 36⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74032443154 618475290624 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 64475 (mod 524288): B = 76057898770 (mod 618475290624), clock 36, endpoint 47643599 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨76057898770, 618475290624⟩, 36, [], 36⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76057898770 618475290624 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 64935 (mod 524288): B = 76600536850 (mod 618475290624), clock 36, endpoint 15994505 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨76600536850, 618475290624⟩, 36, [], 36⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76600536850 618475290624 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 65603 (mod 524288): B = 77388541714 (mod 618475290624), clock 36, endpoint 145431389 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨77388541714, 618475290624⟩, 36, [], 36⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77388541714 618475290624 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 65755 (mod 524288): B = 77567848210 (mod 618475290624), clock 36, endpoint 145768349 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨77567848210, 618475290624⟩, 36, [], 36⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77567848210 618475290624 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 66739 (mod 524288): B = 78728621842 (mod 618475290624), clock 36, endpoint 49316573 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨78728621842, 618475290624⟩, 36, [], 36⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78728621842 618475290624 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 69713 (mod 524288): B = 82236894994 (mod 618475290624), clock 36, endpoint 154542593 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨82236894994, 618475290624⟩, 36, [], 36⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82236894994 618475290624 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 70633 (mod 524288): B = 83322171154 (mod 618475290624), clock 36, endpoint 156582083 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨83322171154, 618475290624⟩, 36, [], 36⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83322171154 618475290624 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 71787 (mod 524288): B = 84683484946 (mod 618475290624), clock 36, endpoint 159140315 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨84683484946, 618475290624⟩, 36, [], 36⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84683484946 618475290624 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 73010 (mod 524288): B = 86126194450 (mod 618475290624), clock 36, endpoint 485554520 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨86126194450, 618475290624⟩, 36, [], 36⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86126194450 618475290624 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 73963 (mod 524288): B = 87250398994 (mod 618475290624), clock 36, endpoint 163964153 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨87250398994, 618475290624⟩, 36, [], 36⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87250398994 618475290624 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 74610 (mod 524288): B = 88013631250 (mod 618475290624), clock 36, endpoint 165398447 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨88013631250, 618475290624⟩, 36, [], 36⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88013631250 618475290624 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 74837 (mod 524288): B = 88281411346 (mod 618475290624), clock 36, endpoint 4479345056 + 31381059609 z. -/
def route101 : Chain :=
  ⟨⟨88281411346, 618475290624⟩, 36, [], 36⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88281411346 618475290624 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 74987 (mod 524288): B = 88458358546 (mod 618475290624), clock 36, endpoint 498702584 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨88458358546, 618475290624⟩, 36, [], 36⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88458358546 618475290624 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 75634 (mod 524288): B = 89221590802 (mod 618475290624), clock 36, endpoint 503005466 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨89221590802, 618475290624⟩, 36, [], 36⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89221590802 618475290624 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 75756 (mod 524288): B = 89365507858 (mod 618475290624), clock 36, endpoint 55979648 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨89365507858, 618475290624⟩, 36, [], 36⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89365507858 618475290624 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 75942 (mod 524288): B = 89584922386 (mod 618475290624), clock 36, endpoint 168351275 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨89584922386, 618475290624⟩, 36, [], 36⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89584922386 618475290624 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 76663 (mod 524288): B = 90435448594 (mod 618475290624), clock 36, endpoint 56649872 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨90435448594, 618475290624⟩, 36, [], 36⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90435448594 618475290624 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 76947 (mod 524288): B = 90770468626 (mod 618475290624), clock 36, endpoint 511737590 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨90770468626, 618475290624⟩, 36, [], 36⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90770468626 618475290624 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 76966 (mod 524288): B = 90792881938 (mod 618475290624), clock 36, endpoint 511863950 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨90792881938, 618475290624⟩, 36, [], 36⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90792881938 618475290624 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 77595 (mod 524288): B = 91534880530 (mod 618475290624), clock 36, endpoint 57338570 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨91534880530, 618475290624⟩, 36, [], 36⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91534880530 618475290624 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 78669 (mod 524288): B = 92801822482 (mod 618475290624), clock 36, endpoint 1569569321 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨92801822482, 618475290624⟩, 36, [], 36⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92801822482 618475290624 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 79629 (mod 524288): B = 93934284562 (mod 618475290624), clock 36, endpoint 529574267 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨93934284562, 618475290624⟩, 36, [], 36⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93934284562 618475290624 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 79641 (mod 524288): B = 93948440338 (mod 618475290624), clock 36, endpoint 58850453 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨93948440338, 618475290624⟩, 36, [], 36⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93948440338 618475290624 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 80843 (mod 524288): B = 95366377234 (mod 618475290624), clock 36, endpoint 19912889 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨95366377234, 618475290624⟩, 36, [], 36⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95366377234 618475290624 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 80905 (mod 524288): B = 95439515410 (mod 618475290624), clock 36, endpoint 538060322 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨95439515410, 618475290624⟩, 36, [], 36⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95439515410 618475290624 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 84075 (mod 524288): B = 99178999570 (mod 618475290624), clock 36, endpoint 559142453 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨99178999570, 618475290624⟩, 36, [], 36⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99178999570 618475290624 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 84210 (mod 524288): B = 99338252050 (mod 618475290624), clock 36, endpoint 186680090 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨99338252050, 618475290624⟩, 36, [], 36⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99338252050 618475290624 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 85561 (mod 524288): B = 100931956498 (mod 618475290624), clock 36, endpoint 189675038 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨100931956498, 618475290624⟩, 36, [], 36⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100931956498 618475290624 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 86627 (mod 524288): B = 102189461266 (mod 618475290624), clock 36, endpoint 576114560 + 3486784401 z. -/
def route118 : Chain :=
  ⟨⟨102189461266, 618475290624⟩, 36, [], 36⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102189461266 618475290624 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 88195 (mod 524288): B = 104039149330 (mod 618475290624), clock 36, endpoint 586542566 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨104039149330, 618475290624⟩, 36, [], 36⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104039149330 618475290624 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 88693 (mod 524288): B = 104626614034 (mod 618475290624), clock 36, endpoint 589854521 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨104626614034, 618475290624⟩, 36, [], 36⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104626614034 618475290624 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 90483 (mod 524288): B = 106738183954 (mod 618475290624), clock 36, endpoint 200586314 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨106738183954, 618475290624⟩, 36, [], 36⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106738183954 618475290624 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 90795 (mod 524288): B = 107106234130 (mod 618475290624), clock 36, endpoint 22364219 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨107106234130, 618475290624⟩, 36, [], 36⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107106234130 618475290624 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 90906 (mod 524288): B = 107237175058 (mod 618475290624), clock 36, endpoint 67174679 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨107237175058, 618475290624⟩, 36, [], 36⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107237175058 618475290624 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 90962 (mod 524288): B = 107303235346 (mod 618475290624), clock 36, endpoint 201648179 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨107303235346, 618475290624⟩, 36, [], 36⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107303235346 618475290624 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 91165 (mod 524288): B = 107542703890 (mod 618475290624), clock 36, endpoint 202098197 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨107542703890, 618475290624⟩, 36, [], 36⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107542703890 618475290624 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 92523 (mod 524288): B = 109144665874 (mod 618475290624), clock 36, endpoint 68369555 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨109144665874, 618475290624⟩, 36, [], 36⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109144665874 618475290624 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 93147 (mod 524288): B = 109880766226 (mod 618475290624), clock 36, endpoint 206491970 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨109880766226, 618475290624⟩, 36, [], 36⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109880766226 618475290624 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 93484 (mod 524288): B = 110278307602 (mod 618475290624), clock 36, endpoint 69079682 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨110278307602, 618475290624⟩, 36, [], 36⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110278307602 618475290624 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 93803 (mod 524288): B = 110654615314 (mod 618475290624), clock 36, endpoint 207946217 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨110654615314, 618475290624⟩, 36, [], 36⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110654615314 618475290624 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 93909 (mod 524288): B = 110779658002 (mod 618475290624), clock 36, endpoint 624543599 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨110779658002, 618475290624⟩, 36, [], 36⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110779658002 618475290624 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 94502 (mod 524288): B = 111479189266 (mod 618475290624), clock 36, endpoint 69831929 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨111479189266, 618475290624⟩, 36, [], 36⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111479189266 618475290624 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 95139 (mod 524288): B = 112230625042 (mod 618475290624), clock 36, endpoint 1898171192 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨112230625042, 618475290624⟩, 36, [], 36⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112230625042 618475290624 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 95241 (mod 524288): B = 112350949138 (mod 618475290624), clock 36, endpoint 633402083 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨112350949138, 618475290624⟩, 36, [], 36⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112350949138 618475290624 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 95771 (mod 524288): B = 112976162578 (mod 618475290624), clock 36, endpoint 23589884 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨112976162578, 618475290624⟩, 36, [], 36⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112976162578 618475290624 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 95805 (mod 524288): B = 113016270610 (mod 618475290624), clock 36, endpoint 1911458918 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨113016270610, 618475290624⟩, 36, [], 36⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113016270610 618475290624 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 96333 (mod 524288): B = 113639124754 (mod 618475290624), clock 36, endpoint 640664444 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨113639124754, 618475290624⟩, 36, [], 36⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113639124754 618475290624 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 96341 (mod 524288): B = 113648561938 (mod 618475290624), clock 36, endpoint 1922152943 + 10460353203 z. -/
def route137 : Chain :=
  ⟨⟨113648561938, 618475290624⟩, 36, [], 36⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113648561938 618475290624 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 96579 (mod 524288): B = 113929318162 (mod 618475290624), clock 36, endpoint 642300470 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨113929318162, 618475290624⟩, 36, [], 36⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113929318162 618475290624 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 96861 (mod 524288): B = 114261978898 (mod 618475290624), clock 36, endpoint 71575103 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨114261978898, 618475290624⟩, 36, [], 36⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114261978898 618475290624 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 97143 (mod 524288): B = 114594639634 (mod 618475290624), clock 36, endpoint 215350454 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨114594639634, 618475290624⟩, 36, [], 36⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114594639634 618475290624 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 97499 (mod 524288): B = 115014594322 (mod 618475290624), clock 36, endpoint 72046550 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨115014594322, 618475290624⟩, 36, [], 36⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115014594322 618475290624 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 97510 (mod 524288): B = 115027570450 (mod 618475290624), clock 36, endpoint 216164033 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨115027570450, 618475290624⟩, 36, [], 36⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115027570450 618475290624 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 98453 (mod 524288): B = 116139978514 (mod 618475290624), clock 36, endpoint 218254511 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨116139978514, 618475290624⟩, 36, [], 36⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116139978514 618475290624 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 98527 (mod 524288): B = 116227272466 (mod 618475290624), clock 36, endpoint 72806186 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨116227272466, 618475290624⟩, 36, [], 36⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116227272466 618475290624 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 98645 (mod 524288): B = 116366470930 (mod 618475290624), clock 36, endpoint 656040431 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨116366470930, 618475290624⟩, 36, [], 36⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116366470930 618475290624 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 99122 (mod 524288): B = 116929163026 (mod 618475290624), clock 36, endpoint 219737576 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨116929163026, 618475290624⟩, 36, [], 36⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116929163026 618475290624 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 99607 (mod 524288): B = 117501292306 (mod 618475290624), clock 36, endpoint 220812743 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨117501292306, 618475290624⟩, 36, [], 36⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117501292306 618475290624 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 99977 (mod 524288): B = 117937762066 (mod 618475290624), clock 36, endpoint 664898915 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨117937762066, 618475290624⟩, 36, [], 36⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117937762066 618475290624 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 100451 (mod 524288): B = 118496915218 (mod 618475290624), clock 36, endpoint 222683753 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨118496915218, 618475290624⟩, 36, [], 36⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118496915218 618475290624 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 100582 (mod 524288): B = 118651449106 (mod 618475290624), clock 36, endpoint 74324720 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨118651449106, 618475290624⟩, 36, [], 36⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118651449106 618475290624 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 100995 (mod 524288): B = 119138643730 (mod 618475290624), clock 36, endpoint 671669138 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨119138643730, 618475290624⟩, 36, [], 36⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119138643730 618475290624 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 102866 (mod 524288): B = 121345765138 (mod 618475290624), clock 36, endpoint 684112250 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨121345765138, 618475290624⟩, 36, [], 36⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121345765138 618475290624 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 103474 (mod 524288): B = 122062991122 (mod 618475290624), clock 36, endpoint 76461752 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨122062991122, 618475290624⟩, 36, [], 36⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122062991122 618475290624 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 104114 (mod 524288): B = 122817965842 (mod 618475290624), clock 36, endpoint 230804030 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨122817965842, 618475290624⟩, 36, [], 36⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122817965842 618475290624 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 105577 (mod 524288): B = 124543790866 (mod 618475290624), clock 36, endpoint 78015755 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨124543790866, 618475290624⟩, 36, [], 36⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124543790866 618475290624 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 108099 (mod 524288): B = 127518863122 (mod 618475290624), clock 36, endpoint 718914386 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨127518863122, 618475290624⟩, 36, [], 36⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127518863122 618475290624 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 108413 (mod 524288): B = 127889272594 (mod 618475290624), clock 36, endpoint 721002647 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨127889272594, 618475290624⟩, 36, [], 36⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127889272594 618475290624 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 108498 (mod 524288): B = 127989542674 (mod 618475290624), clock 36, endpoint 80174216 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨127989542674, 618475290624⟩, 36, [], 36⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127989542674 618475290624 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 108507 (mod 524288): B = 128000159506 (mod 618475290624), clock 36, endpoint 80180867 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨128000159506, 618475290624⟩, 36, [], 36⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128000159506 618475290624 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 109077 (mod 524288): B = 128672558866 (mod 618475290624), clock 36, endpoint 725418587 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨128672558866, 618475290624⟩, 36, [], 36⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128672558866 618475290624 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 109740 (mod 524288): B = 129454665490 (mod 618475290624), clock 36, endpoint 243275960 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨129454665490, 618475290624⟩, 36, [], 36⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129454665490 618475290624 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 110397 (mod 524288): B = 130229694226 (mod 618475290624), clock 36, endpoint 734197265 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨130229694226, 618475290624⟩, 36, [], 36⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130229694226 618475290624 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 112195 (mod 524288): B = 132350701330 (mod 618475290624), clock 36, endpoint 2238464666 + 10460353203 z. -/
def route163 : Chain :=
  ⟨⟨132350701330, 618475290624⟩, 36, [], 36⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132350701330 618475290624 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 112395 (mod 524288): B = 132586630930 (mod 618475290624), clock 36, endpoint 747484991 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨132586630930, 618475290624⟩, 36, [], 36⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132586630930 618475290624 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 112818 (mod 524288): B = 133085622034 (mod 618475290624), clock 36, endpoint 750298160 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨133085622034, 618475290624⟩, 36, [], 36⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133085622034 618475290624 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 114714 (mod 524288): B = 135322234642 (mod 618475290624), clock 36, endpoint 28255835 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨135322234642, 618475290624⟩, 36, [], 36⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135322234642 618475290624 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 115677 (mod 524288): B = 136458235666 (mod 618475290624), clock 36, endpoint 256437326 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨136458235666, 618475290624⟩, 36, [], 36⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136458235666 618475290624 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 116581 (mod 524288): B = 137524637458 (mod 618475290624), clock 36, endpoint 258441347 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨137524637458, 618475290624⟩, 36, [], 36⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137524637458 618475290624 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 116655 (mod 524288): B = 137611931410 (mod 618475290624), clock 36, endpoint 28733933 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨137611931410, 618475290624⟩, 36, [], 36⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137611931410 618475290624 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 116774 (mod 524288): B = 137752309522 (mod 618475290624), clock 36, endpoint 776607590 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨137752309522, 618475290624⟩, 36, [], 36⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137752309522 618475290624 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 118098 (mod 524288): B = 139314163474 (mod 618475290624), clock 36, endpoint 87268097 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨139314163474, 618475290624⟩, 36, [], 36⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139314163474 618475290624 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 119487 (mod 524288): B = 140952694546 (mod 618475290624), clock 36, endpoint 88294493 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨140952694546, 618475290624⟩, 36, [], 36⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140952694546 618475290624 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 120115 (mod 524288): B = 141693513490 (mod 618475290624), clock 36, endpoint 88758551 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨141693513490, 618475290624⟩, 36, [], 36⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141693513490 618475290624 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 120213 (mod 524288): B = 141809118994 (mod 618475290624), clock 36, endpoint 799478705 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨141809118994, 618475290624⟩, 36, [], 36⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141809118994 618475290624 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 121373 (mod 524288): B = 143177510674 (mod 618475290624), clock 36, endpoint 269064434 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨143177510674, 618475290624⟩, 36, [], 36⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143177510674 618475290624 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 122519 (mod 524288): B = 144529387282 (mod 618475290624), clock 36, endpoint 90534977 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨144529387282, 618475290624⟩, 36, [], 36⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144529387282 618475290624 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 122705 (mod 524288): B = 144748801810 (mod 618475290624), clock 36, endpoint 272017262 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨144748801810, 618475290624⟩, 36, [], 36⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144748801810 618475290624 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 122889 (mod 524288): B = 144965857042 (mod 618475290624), clock 36, endpoint 272425160 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨144965857042, 618475290624⟩, 36, [], 36⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144965857042 618475290624 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 123019 (mod 524288): B = 145119211282 (mod 618475290624), clock 36, endpoint 272713349 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨145119211282, 618475290624⟩, 36, [], 36⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145119211282 618475290624 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 123483 (mod 524288): B = 145666567954 (mod 618475290624), clock 36, endpoint 91247321 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨145666567954, 618475290624⟩, 36, [], 36⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145666567954 618475290624 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 123729 (mod 524288): B = 145956761362 (mod 618475290624), clock 36, endpoint 822861911 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨145956761362, 618475290624⟩, 36, [], 36⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145956761362 618475290624 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 123747 (mod 524288): B = 145977995026 (mod 618475290624), clock 36, endpoint 822981620 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨145977995026, 618475290624⟩, 36, [], 36⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145977995026 618475290624 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 123819 (mod 524288): B = 146062929682 (mod 618475290624), clock 36, endpoint 30498536 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨146062929682, 618475290624⟩, 36, [], 36⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146062929682 618475290624 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 124018 (mod 524288): B = 146297679634 (mod 618475290624), clock 36, endpoint 274927970 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨146297679634, 618475290624⟩, 36, [], 36⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146297679634 618475290624 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 124369 (mod 524288): B = 146711736082 (mod 618475290624), clock 36, endpoint 275706080 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨146711736082, 618475290624⟩, 36, [], 36⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146711736082 618475290624 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 124665 (mod 524288): B = 147060911890 (mod 618475290624), clock 36, endpoint 276362264 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨147060911890, 618475290624⟩, 36, [], 36⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147060911890 618475290624 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 125097 (mod 524288): B = 147570519826 (mod 618475290624), clock 36, endpoint 831959813 + 3486784401 z. -/
def route187 : Chain :=
  ⟨⟨147570519826, 618475290624⟩, 36, [], 36⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147570519826 618475290624 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 125405 (mod 524288): B = 147933851410 (mod 618475290624), clock 36, endpoint 92667575 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨147933851410, 618475290624⟩, 36, [], 36⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147933851410 618475290624 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 126071 (mod 524288): B = 148719496978 (mod 618475290624), clock 36, endpoint 93159713 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨148719496978, 618475290624⟩, 36, [], 36⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148719496978 618475290624 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 126466 (mod 524288): B = 149185457938 (mod 618475290624), clock 36, endpoint 280354790 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨149185457938, 618475290624⟩, 36, [], 36⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149185457938 618475290624 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 126731 (mod 524288): B = 149498064658 (mod 618475290624), clock 36, endpoint 842826752 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨149498064658, 618475290624⟩, 36, [], 36⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149498064658 618475290624 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 127403 (mod 524288): B = 150290788114 (mod 618475290624), clock 36, endpoint 94143989 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨150290788114, 618475290624⟩, 36, [], 36⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150290788114 618475290624 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 127774 (mod 524288): B = 150728437522 (mod 618475290624), clock 36, endpoint 94418138 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨150728437522, 618475290624⟩, 36, [], 36⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150728437522 618475290624 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 128266 (mod 524288): B = 151308824338 (mod 618475290624), clock 36, endpoint 853035290 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨151308824338, 618475290624⟩, 36, [], 36⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151308824338 618475290624 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 128959 (mod 524288): B = 152126320402 (mod 618475290624), clock 36, endpoint 285881366 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨152126320402, 618475290624⟩, 36, [], 36⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152126320402 618475290624 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 128978 (mod 524288): B = 152148733714 (mod 618475290624), clock 36, endpoint 285923486 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨152148733714, 618475290624⟩, 36, [], 36⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152148733714 618475290624 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 129273 (mod 524288): B = 152496729874 (mod 618475290624), clock 36, endpoint 286577453 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨152496729874, 618475290624⟩, 36, [], 36⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152496729874 618475290624 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 129345 (mod 524288): B = 152581664530 (mod 618475290624), clock 36, endpoint 286737065 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨152581664530, 618475290624⟩, 36, [], 36⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152581664530 618475290624 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 130295 (mod 524288): B = 153702330130 (mod 618475290624), clock 36, endpoint 96281021 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨153702330130, 618475290624⟩, 36, [], 36⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153702330130 618475290624 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 131314 (mod 524288): B = 154904391442 (mod 618475290624), clock 36, endpoint 873306056 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨154904391442, 618475290624⟩, 36, [], 36⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154904391442 618475290624 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 131849 (mod 524288): B = 155535503122 (mod 618475290624), clock 36, endpoint 876864080 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨155535503122, 618475290624⟩, 36, [], 36⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155535503122 618475290624 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 132403 (mod 524288): B = 156189028114 (mod 618475290624), clock 36, endpoint 293516156 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨156189028114, 618475290624⟩, 36, [], 36⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156189028114 618475290624 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 132417 (mod 524288): B = 156205543186 (mod 618475290624), clock 36, endpoint 97849064 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨156205543186, 618475290624⟩, 36, [], 36⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156205543186 618475290624 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 133699 (mod 524288): B = 157717851922 (mod 618475290624), clock 36, endpoint 889167530 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨157717851922, 618475290624⟩, 36, [], 36⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157717851922 618475290624 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 133951 (mod 524288): B = 158015123218 (mod 618475290624), clock 36, endpoint 296947820 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨158015123218, 618475290624⟩, 36, [], 36⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158015123218 618475290624 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 134322 (mod 524288): B = 158452772626 (mod 618475290624), clock 36, endpoint 297770267 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨158452772626, 618475290624⟩, 36, [], 36⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158452772626 618475290624 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 134572 (mod 524288): B = 158747684626 (mod 618475290624), clock 36, endpoint 298324478 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨158747684626, 618475290624⟩, 36, [], 36⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158747684626 618475290624 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 135369 (mod 524288): B = 159687864082 (mod 618475290624), clock 36, endpoint 900273887 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨159687864082, 618475290624⟩, 36, [], 36⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159687864082 618475290624 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 137907 (mod 524288): B = 162681810706 (mod 618475290624), clock 36, endpoint 917152895 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨162681810706, 618475290624⟩, 36, [], 36⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162681810706 618475290624 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 138610 (mod 524288): B = 163511103250 (mod 618475290624), clock 36, endpoint 2765484605 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨163511103250, 618475290624⟩, 36, [], 36⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163511103250 618475290624 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 138754 (mod 524288): B = 163680972562 (mod 618475290624), clock 36, endpoint 922785878 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨163680972562, 618475290624⟩, 36, [], 36⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163680972562 618475290624 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 139537 (mod 524288): B = 164604636946 (mod 618475290624), clock 36, endpoint 34370120 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨164604636946, 618475290624⟩, 36, [], 36⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164604636946 618475290624 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 140351 (mod 524288): B = 165564870418 (mod 618475290624), clock 36, endpoint 311135582 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨165564870418, 618475290624⟩, 36, [], 36⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165564870418 618475290624 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 143881 (mod 524288): B = 169729027858 (mod 618475290624), clock 36, endpoint 2870649173 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨169729027858, 618475290624⟩, 36, [], 36⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169729027858 618475290624 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 144649 (mod 524288): B = 170634997522 (mod 618475290624), clock 36, endpoint 961990652 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨170634997522, 618475290624⟩, 36, [], 36⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170634997522 618475290624 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 145321 (mod 524288): B = 171427720978 (mod 618475290624), clock 36, endpoint 966459797 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨171427720978, 618475290624⟩, 36, [], 36⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171427720978 618475290624 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 145749 (mod 524288): B = 171932610322 (mod 618475290624), clock 36, endpoint 2907918650 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨171932610322, 618475290624⟩, 36, [], 36⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171932610322 618475290624 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 145885 (mod 524288): B = 172093042450 (mod 618475290624), clock 36, endpoint 323403563 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨172093042450, 618475290624⟩, 36, [], 36⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172093042450 618475290624 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 145981 (mod 524288): B = 172206288658 (mod 618475290624), clock 36, endpoint 970849136 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨172206288658, 618475290624⟩, 36, [], 36⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172206288658 618475290624 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 146551 (mod 524288): B = 172878688018 (mod 618475290624), clock 36, endpoint 324879977 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨172878688018, 618475290624⟩, 36, [], 36⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172878688018 618475290624 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 147314 (mod 524288): B = 173778759442 (mod 618475290624), clock 36, endpoint 979714271 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨173778759442, 618475290624⟩, 36, [], 36⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173778759442 618475290624 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 147826 (mod 524288): B = 174382739218 (mod 618475290624), clock 36, endpoint 327706445 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨174382739218, 618475290624⟩, 36, [], 36⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174382739218 618475290624 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 148611 (mod 524288): B = 175308762898 (mod 618475290624), clock 36, endpoint 988339988 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨175308762898, 618475290624⟩, 36, [], 36⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175308762898 618475290624 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 149385 (mod 524288): B = 176221810450 (mod 618475290624), clock 36, endpoint 993487484 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨176221810450, 618475290624⟩, 36, [], 36⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176221810450 618475290624 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 149737 (mod 524288): B = 176637046546 (mod 618475290624), clock 36, endpoint 995828465 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨176637046546, 618475290624⟩, 36, [], 36⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176637046546 618475290624 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 149843 (mod 524288): B = 176762089234 (mod 618475290624), clock 36, endpoint 332177807 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨176762089234, 618475290624⟩, 36, [], 36⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176762089234 618475290624 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 151050 (mod 524288): B = 178185924370 (mod 618475290624), clock 36, endpoint 1004560589 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨178185924370, 618475290624⟩, 36, [], 36⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178185924370 618475290624 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 151218 (mod 524288): B = 178384105234 (mod 618475290624), clock 36, endpoint 1005677876 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨178384105234, 618475290624⟩, 36, [], 36⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178384105234 618475290624 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 151322 (mod 524288): B = 178506788626 (mod 618475290624), clock 36, endpoint 111818837 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨178506788626, 618475290624⟩, 36, [], 36⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178506788626 618475290624 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 151346 (mod 524288): B = 178535100178 (mod 618475290624), clock 36, endpoint 335509715 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨178535100178, 618475290624⟩, 36, [], 36⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178535100178 618475290624 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 151865 (mod 524288): B = 179147337490 (mod 618475290624), clock 36, endpoint 1009980758 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨179147337490, 618475290624⟩, 36, [], 36⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179147337490 618475290624 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 152041 (mod 524288): B = 179354955538 (mod 618475290624), clock 36, endpoint 3033453746 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨179354955538, 618475290624⟩, 36, [], 36⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179354955538 618475290624 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 152745 (mod 524288): B = 180185427730 (mod 618475290624), clock 36, endpoint 338611070 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨180185427730, 618475290624⟩, 36, [], 36⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180185427730 618475290624 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 153523 (mod 524288): B = 181103193874 (mod 618475290624), clock 36, endpoint 37815086 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨181103193874, 618475290624⟩, 36, [], 36⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181103193874 618475290624 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 153587 (mod 524288): B = 181178691346 (mod 618475290624), clock 36, endpoint 1021432943 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨181178691346, 618475290624⟩, 36, [], 36⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181178691346 618475290624 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 154153 (mod 524288): B = 181846372114 (mod 618475290624), clock 36, endpoint 341732378 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨181846372114, 618475290624⟩, 36, [], 36⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181846372114 618475290624 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 154195 (mod 524288): B = 181895917330 (mod 618475290624), clock 36, endpoint 113941829 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨181895917330, 618475290624⟩, 36, [], 36⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181895917330 618475290624 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 156841 (mod 524288): B = 185017265938 (mod 618475290624), clock 36, endpoint 1043073713 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨185017265938, 618475290624⟩, 36, [], 36⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185017265938 618475290624 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 157154 (mod 524288): B = 185386495762 (mod 618475290624), clock 36, endpoint 116128370 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨185386495762, 618475290624⟩, 36, [], 36⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185386495762 618475290624 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 159811 (mod 524288): B = 188520820498 (mod 618475290624), clock 36, endpoint 354275246 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨188520820498, 618475290624⟩, 36, [], 36⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188520820498 618475290624 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 160249 (mod 524288): B = 189037506322 (mod 618475290624), clock 36, endpoint 1065738662 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨189037506322, 618475290624⟩, 36, [], 36⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189037506322 618475290624 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 161239 (mod 524288): B = 190205357842 (mod 618475290624), clock 36, endpoint 13238552 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨190205357842, 618475290624⟩, 36, [], 36⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190205357842 618475290624 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 163634 (mod 524288): B = 193030614802 (mod 618475290624), clock 36, endpoint 1088250653 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨193030614802, 618475290624⟩, 36, [], 36⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193030614802 618475290624 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 164451 (mod 524288): B = 193994387218 (mod 618475290624), clock 36, endpoint 3281052359 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨193994387218, 618475290624⟩, 36, [], 36⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193994387218 618475290624 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 164531 (mod 524288): B = 194088759058 (mod 618475290624), clock 36, endpoint 40526525 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨194088759058, 618475290624⟩, 36, [], 36⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194088759058 618475290624 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 164553 (mod 524288): B = 194114711314 (mod 618475290624), clock 36, endpoint 1094362472 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨194114711314, 618475290624⟩, 36, [], 36⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194114711314 618475290624 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 164665 (mod 524288): B = 194246831890 (mod 618475290624), clock 36, endpoint 1095107330 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨194246831890, 618475290624⟩, 36, [], 36⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194246831890 618475290624 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 167787 (mod 524288): B = 197929692946 (mod 618475290624), clock 36, endpoint 371956745 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨197929692946, 618475290624⟩, 36, [], 36⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197929692946 618475290624 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 167858 (mod 524288): B = 198013447954 (mod 618475290624), clock 36, endpoint 124038047 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨198013447954, 618475290624⟩, 36, [], 36⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198013447954 618475290624 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 169097 (mod 524288): B = 199475031826 (mod 618475290624), clock 36, endpoint 374860802 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨199475031826, 618475290624⟩, 36, [], 36⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199475031826 618475290624 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 169766 (mod 524288): B = 200264216338 (mod 618475290624), clock 36, endpoint 376343867 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨200264216338, 618475290624⟩, 36, [], 36⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200264216338 618475290624 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 170115 (mod 524288): B = 200675913490 (mod 618475290624), clock 36, endpoint 377117543 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨200675913490, 618475290624⟩, 36, [], 36⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200675913490 618475290624 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 171529 (mod 524288): B = 202343935762 (mod 618475290624), clock 36, endpoint 3422269361 + 10460353203 z. -/
def route253 : Chain :=
  ⟨⟨202343935762, 618475290624⟩, 36, [], 36⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202343935762 618475290624 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 171769 (mod 524288): B = 202627051282 (mod 618475290624), clock 36, endpoint 1142352578 + 3486784401 z. -/
def route254 : Chain :=
  ⟨⟨202627051282, 618475290624⟩, 36, [], 36⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202627051282 618475290624 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 172139 (mod 524288): B = 203063521042 (mod 618475290624), clock 36, endpoint 127201475 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨203063521042, 618475290624⟩, 36, [], 36⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203063521042 618475290624 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 172211 (mod 524288): B = 203148455698 (mod 618475290624), clock 36, endpoint 381764036 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨203148455698, 618475290624⟩, 36, [], 36⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203148455698 618475290624 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 172763 (mod 524288): B = 203799621394 (mod 618475290624), clock 36, endpoint 382987730 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨203799621394, 618475290624⟩, 36, [], 36⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203799621394 618475290624 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 173397 (mod 524288): B = 204547518226 (mod 618475290624), clock 36, endpoint 3459538838 + 10460353203 z. -/
def route258 : Chain :=
  ⟨⟨204547518226, 618475290624⟩, 36, [], 36⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204547518226 618475290624 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 173426 (mod 524288): B = 204581728018 (mod 618475290624), clock 36, endpoint 384457493 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨204581728018, 618475290624⟩, 36, [], 36⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204581728018 618475290624 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 174057 (mod 524288): B = 205326085906 (mod 618475290624), clock 36, endpoint 385856318 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨205326085906, 618475290624⟩, 36, [], 36⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205326085906 618475290624 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 174505 (mod 524288): B = 205854568210 (mod 618475290624), clock 36, endpoint 1160548382 + 3486784401 z. -/
def route261 : Chain :=
  ⟨⟨205854568210, 618475290624⟩, 36, [], 36⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205854568210 618475290624 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 175865 (mod 524288): B = 207458889490 (mod 618475290624), clock 36, endpoint 3508779242 + 10460353203 z. -/
def route262 : Chain :=
  ⟨⟨207458889490, 618475290624⟩, 36, [], 36⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207458889490 618475290624 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 178420 (mod 524288): B = 210472890130 (mod 618475290624), clock 36, endpoint 395528381 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨210472890130, 618475290624⟩, 36, [], 36⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210472890130 618475290624 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 178551 (mod 524288): B = 210627424018 (mod 618475290624), clock 36, endpoint 395818787 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨210627424018, 618475290624⟩, 36, [], 36⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210627424018 618475290624 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 179043 (mod 524288): B = 211207810834 (mod 618475290624), clock 36, endpoint 1190728412 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨211207810834, 618475290624⟩, 36, [], 36⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211207810834 618475290624 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 179179 (mod 524288): B = 211368242962 (mod 618475290624), clock 36, endpoint 397210961 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨211368242962, 618475290624⟩, 36, [], 36⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211368242962 618475290624 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 179699 (mod 524288): B = 211981659922 (mod 618475290624), clock 36, endpoint 398363717 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨211981659922, 618475290624⟩, 36, [], 36⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211981659922 618475290624 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 179723 (mod 524288): B = 212009971474 (mod 618475290624), clock 36, endpoint 1195250762 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨212009971474, 618475290624⟩, 36, [], 36⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212009971474 618475290624 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 180122 (mod 524288): B = 212480651026 (mod 618475290624), clock 36, endpoint 133100480 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨212480651026, 618475290624⟩, 36, [], 36⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212480651026 618475290624 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 180146 (mod 524288): B = 212508962578 (mod 618475290624), clock 36, endpoint 399354644 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨212508962578, 618475290624⟩, 36, [], 36⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212508962578 618475290624 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 181055 (mod 524288): B = 213581262610 (mod 618475290624), clock 36, endpoint 1204109246 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨213581262610, 618475290624⟩, 36, [], 36⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213581262610 618475290624 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 182035 (mod 524288): B = 214737317650 (mod 618475290624), clock 36, endpoint 1210626749 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨214737317650, 618475290624⟩, 36, [], 36⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214737317650 618475290624 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 182786 (mod 524288): B = 215623233298 (mod 618475290624), clock 36, endpoint 135069032 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨215623233298, 618475290624⟩, 36, [], 36⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215623233298 618475290624 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 183107 (mod 524288): B = 216001900306 (mod 618475290624), clock 36, endpoint 1217756099 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨216001900306, 618475290624⟩, 36, [], 36⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216001900306 618475290624 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 183785 (mod 524288): B = 216801701650 (mod 618475290624), clock 36, endpoint 135807239 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨216801701650, 618475290624⟩, 36, [], 36⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216801701650 618475290624 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 184358 (mod 524288): B = 217477639954 (mod 618475290624), clock 36, endpoint 408691964 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨217477639954, 618475290624⟩, 36, [], 36⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217477639954 618475290624 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 184691 (mod 524288): B = 217870462738 (mod 618475290624), clock 36, endpoint 409430171 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨217870462738, 618475290624⟩, 36, [], 36⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217870462738 618475290624 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 185193 (mod 524288): B = 218462646034 (mod 618475290624), clock 36, endpoint 136847675 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨218462646034, 618475290624⟩, 36, [], 36⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218462646034 618475290624 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 185375 (mod 524288): B = 218677341970 (mod 618475290624), clock 36, endpoint 410946488 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨218677341970, 618475290624⟩, 36, [], 36⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218677341970 618475290624 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 186411 (mod 524288): B = 219899457298 (mod 618475290624), clock 36, endpoint 137747711 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨219899457298, 618475290624⟩, 36, [], 36⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219899457298 618475290624 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 186445 (mod 524288): B = 219939565330 (mod 618475290624), clock 36, endpoint 3719866538 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨219939565330, 618475290624⟩, 36, [], 36⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219939565330 618475290624 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 186673 (mod 524288): B = 220208525074 (mod 618475290624), clock 36, endpoint 413823944 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨220208525074, 618475290624⟩, 36, [], 36⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220208525074 618475290624 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 186930 (mod 524288): B = 220511694610 (mod 618475290624), clock 36, endpoint 3729543041 + 10460353203 z. -/
def route283 : Chain :=
  ⟨⟨220511694610, 618475290624⟩, 36, [], 36⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220511694610 618475290624 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 187115 (mod 524288): B = 220729929490 (mod 618475290624), clock 36, endpoint 138267929 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨220729929490, 618475290624⟩, 36, [], 36⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220729929490 618475290624 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 187657 (mod 524288): B = 221369298706 (mod 618475290624), clock 36, endpoint 1248015935 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨221369298706, 618475290624⟩, 36, [], 36⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221369298706 618475290624 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 188009 (mod 524288): B = 221784534802 (mod 618475290624), clock 36, endpoint 138928547 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨221784534802, 618475290624⟩, 36, [], 36⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221784534802 618475290624 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 188454 (mod 524288): B = 222309478162 (mod 618475290624), clock 36, endpoint 1253316395 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨222309478162, 618475290624⟩, 36, [], 36⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222309478162 618475290624 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 188995 (mod 524288): B = 222947667730 (mod 618475290624), clock 36, endpoint 1256914322 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨222947667730, 618475290624⟩, 36, [], 36⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222947667730 618475290624 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 190018 (mod 524288): B = 224154447634 (mod 618475290624), clock 36, endpoint 421239266 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨224154447634, 618475290624⟩, 36, [], 36⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224154447634 618475290624 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 190019 (mod 524288): B = 224155627282 (mod 618475290624), clock 36, endpoint 421241483 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨224155627282, 618475290624⟩, 36, [], 36⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224155627282 618475290624 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 190333 (mod 524288): B = 224526036754 (mod 618475290624), clock 36, endpoint 421937570 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨224526036754, 618475290624⟩, 36, [], 36⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224526036754 618475290624 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 190387 (mod 524288): B = 224589737746 (mod 618475290624), clock 36, endpoint 140685761 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨224589737746, 618475290624⟩, 36, [], 36⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224589737746 618475290624 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 191849 (mod 524288): B = 226314383122 (mod 618475290624), clock 36, endpoint 3827684666 + 10460353203 z. -/
def route293 : Chain :=
  ⟨⟨226314383122, 618475290624⟩, 36, [], 36⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226314383122 618475290624 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 192201 (mod 524288): B = 226729619218 (mod 618475290624), clock 36, endpoint 426078623 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨226729619218, 618475290624⟩, 36, [], 36⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226729619218 618475290624 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 192523 (mod 524288): B = 227109465874 (mod 618475290624), clock 36, endpoint 1280377334 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨227109465874, 618475290624⟩, 36, [], 36⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227109465874 618475290624 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 194051 (mod 524288): B = 228911968018 (mod 618475290624), clock 36, endpoint 143393258 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨228911968018, 618475290624⟩, 36, [], 36⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228911968018 618475290624 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 194057 (mod 524288): B = 228919045906 (mod 618475290624), clock 36, endpoint 1290579221 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨228919045906, 618475290624⟩, 36, [], 36⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228919045906 618475290624 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 194261 (mod 524288): B = 229159694098 (mod 618475290624), clock 36, endpoint 1291935926 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨229159694098, 618475290624⟩, 36, [], 36⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229159694098 618475290624 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 195241 (mod 524288): B = 230315749138 (mod 618475290624), clock 36, endpoint 11686080863 + 31381059609 z. -/
def route299 : Chain :=
  ⟨⟨230315749138, 618475290624⟩, 36, [], 36⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230315749138 618475290624 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 196073 (mod 524288): B = 231297216274 (mod 618475290624), clock 36, endpoint 434662220 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨231297216274, 618475290624⟩, 36, [], 36⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231297216274 618475290624 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 196297 (mod 524288): B = 231561457426 (mod 618475290624), clock 36, endpoint 1305476372 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨231561457426, 618475290624⟩, 36, [], 36⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231561457426 618475290624 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 197369 (mod 524288): B = 232826040082 (mod 618475290624), clock 36, endpoint 1312605722 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨232826040082, 618475290624⟩, 36, [], 36⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232826040082 618475290624 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 198349 (mod 524288): B = 233982095122 (mod 618475290624), clock 36, endpoint 1319123225 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨233982095122, 618475290624⟩, 36, [], 36⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233982095122 618475290624 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 199084 (mod 524288): B = 234849136402 (mod 618475290624), clock 36, endpoint 147112373 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨234849136402, 618475290624⟩, 36, [], 36⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234849136402 618475290624 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 199959 (mod 524288): B = 235881328402 (mod 618475290624), clock 36, endpoint 147758951 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨235881328402, 618475290624⟩, 36, [], 36⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235881328402 618475290624 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 200063 (mod 524288): B = 236004011794 (mod 618475290624), clock 36, endpoint 443507402 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨236004011794, 618475290624⟩, 36, [], 36⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236004011794 618475290624 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 200602 (mod 524288): B = 236639842066 (mod 618475290624), clock 36, endpoint 444702278 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨236639842066, 618475290624⟩, 36, [], 36⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236639842066 618475290624 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 202153 (mod 524288): B = 238469476114 (mod 618475290624), clock 36, endpoint 448140593 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨238469476114, 618475290624⟩, 36, [], 36⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238469476114 618475290624 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 202610 (mod 524288): B = 239008575250 (mod 618475290624), clock 36, endpoint 1347461063 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨239008575250, 618475290624⟩, 36, [], 36⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239008575250 618475290624 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 203266 (mod 524288): B = 239782424338 (mod 618475290624), clock 36, endpoint 450607934 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨239782424338, 618475290624⟩, 36, [], 36⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239782424338 618475290624 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 203923 (mod 524288): B = 240557453074 (mod 618475290624), clock 36, endpoint 1356193187 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨240557453074, 618475290624⟩, 36, [], 36⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240557453074 618475290624 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 203955 (mod 524288): B = 240595201810 (mod 618475290624), clock 36, endpoint 150711779 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨240595201810, 618475290624⟩, 36, [], 36⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240595201810 618475290624 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 204262 (mod 524288): B = 240957353746 (mod 618475290624), clock 36, endpoint 452815904 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨240957353746, 618475290624⟩, 36, [], 36⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240957353746 618475290624 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 205759 (mod 524288): B = 242723286802 (mod 618475290624), clock 36, endpoint 4105210592 + 10460353203 z. -/
def route314 : Chain :=
  ⟨⟨242723286802, 618475290624⟩, 36, [], 36⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242723286802 618475290624 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 206249 (mod 524288): B = 243301314322 (mod 618475290624), clock 36, endpoint 1371662282 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨243301314322, 618475290624⟩, 36, [], 36⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243301314322 618475290624 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 206346 (mod 524288): B = 243415740178 (mod 618475290624), clock 36, endpoint 1372307381 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨243415740178, 618475290624⟩, 36, [], 36⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243415740178 618475290624 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 207595 (mod 524288): B = 244889120530 (mod 618475290624), clock 36, endpoint 460204625 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨244889120530, 618475290624⟩, 36, [], 36⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244889120530 618475290624 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 207666 (mod 524288): B = 244972875538 (mod 618475290624), clock 36, endpoint 153454007 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨244972875538, 618475290624⟩, 36, [], 36⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244972875538 618475290624 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 207961 (mod 524288): B = 245320871698 (mod 618475290624), clock 36, endpoint 153671996 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨245320871698, 618475290624⟩, 36, [], 36⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245320871698 618475290624 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 208109 (mod 524288): B = 245495459602 (mod 618475290624), clock 36, endpoint 461344079 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨245495459602, 618475290624⟩, 36, [], 36⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245495459602 618475290624 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 208979 (mod 524288): B = 246521753362 (mod 618475290624), clock 36, endpoint 154424243 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨246521753362, 618475290624⟩, 36, [], 36⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246521753362 618475290624 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 211282 (mod 524288): B = 249238482706 (mod 618475290624), clock 36, endpoint 1405134317 + 3486784401 z. -/
def route322 : Chain :=
  ⟨⟨249238482706, 618475290624⟩, 36, [], 36⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249238482706 618475290624 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 211871 (mod 524288): B = 249933295378 (mod 618475290624), clock 36, endpoint 156561275 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨249933295378, 618475290624⟩, 36, [], 36⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249933295378 618475290624 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 212281 (mod 524288): B = 250416951058 (mod 618475290624), clock 36, endpoint 1411778180 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨250416951058, 618475290624⟩, 36, [], 36⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250416951058 618475290624 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 212389 (mod 524288): B = 250544353042 (mod 618475290624), clock 36, endpoint 1412496434 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨250544353042, 618475290624⟩, 36, [], 36⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250544353042 618475290624 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 212571 (mod 524288): B = 250759048978 (mod 618475290624), clock 36, endpoint 471235610 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨250759048978, 618475290624⟩, 36, [], 36⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250759048978 618475290624 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 212937 (mod 524288): B = 251190800146 (mod 618475290624), clock 36, endpoint 157348991 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨251190800146, 618475290624⟩, 36, [], 36⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251190800146 618475290624 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 213234 (mod 524288): B = 251541155602 (mod 618475290624), clock 36, endpoint 472705373 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨251541155602, 618475290624⟩, 36, [], 36⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251541155602 618475290624 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 213270 (mod 524288): B = 251583622930 (mod 618475290624), clock 36, endpoint 157595060 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨251583622930, 618475290624⟩, 36, [], 36⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251583622930 618475290624 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 213299 (mod 524288): B = 251617832722 (mod 618475290624), clock 36, endpoint 1418548403 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨251617832722, 618475290624⟩, 36, [], 36⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251617832722 618475290624 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 214258 (mod 524288): B = 252749115154 (mod 618475290624), clock 36, endpoint 1424926244 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨252749115154, 618475290624⟩, 36, [], 36⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252749115154 618475290624 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 214531 (mod 524288): B = 253071159058 (mod 618475290624), clock 36, endpoint 475580612 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨253071159058, 618475290624⟩, 36, [], 36⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253071159058 618475290624 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 214547 (mod 524288): B = 253090033426 (mod 618475290624), clock 36, endpoint 475616081 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨253090033426, 618475290624⟩, 36, [], 36⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253090033426 618475290624 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 214627 (mod 524288): B = 253184405266 (mod 618475290624), clock 36, endpoint 1427380283 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨253184405266, 618475290624⟩, 36, [], 36⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253184405266 618475290624 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 214659 (mod 524288): B = 253222154002 (mod 618475290624), clock 36, endpoint 158621456 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨253222154002, 618475290624⟩, 36, [], 36⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253222154002 618475290624 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 218579 (mod 524288): B = 257846374162 (mod 618475290624), clock 36, endpoint 161518124 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨257846374162, 618475290624⟩, 36, [], 36⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257846374162 618475290624 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 218931 (mod 524288): B = 258261610258 (mod 618475290624), clock 36, endpoint 161778233 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨258261610258, 618475290624⟩, 36, [], 36⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258261610258 618475290624 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 218987 (mod 524288): B = 258327670546 (mod 618475290624), clock 36, endpoint 485458841 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨258327670546, 618475290624⟩, 36, [], 36⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258327670546 618475290624 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 219523 (mod 524288): B = 258959961874 (mod 618475290624), clock 36, endpoint 486647066 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨258959961874, 618475290624⟩, 36, [], 36⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258959961874 618475290624 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 219954 (mod 524288): B = 259468390162 (mod 618475290624), clock 36, endpoint 487602524 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨259468390162, 618475290624⟩, 36, [], 36⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259468390162 618475290624 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 220170 (mod 524288): B = 259723194130 (mod 618475290624), clock 36, endpoint 488081360 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨259723194130, 618475290624⟩, 36, [], 36⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259723194130 618475290624 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 220749 (mod 524288): B = 260406210322 (mod 618475290624), clock 36, endpoint 13212852536 + 31381059609 z. -/
def route342 : Chain :=
  ⟨⟨260406210322, 618475290624⟩, 36, [], 36⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260406210322 618475290624 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 220966 (mod 524288): B = 260662193938 (mod 618475290624), clock 36, endpoint 489845963 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨260662193938, 618475290624⟩, 36, [], 36⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260662193938 618475290624 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 221356 (mod 524288): B = 261122256658 (mod 618475290624), clock 36, endpoint 490710530 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨261122256658, 618475290624⟩, 36, [], 36⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261122256658 618475290624 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 221853 (mod 524288): B = 261708541714 (mod 618475290624), clock 36, endpoint 491812298 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨261708541714, 618475290624⟩, 36, [], 36⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261708541714 618475290624 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 221890 (mod 524288): B = 261752188690 (mod 618475290624), clock 36, endpoint 163964774 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨261752188690, 618475290624⟩, 36, [], 36⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261752188690 618475290624 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 223003 (mod 524288): B = 263065136914 (mod 618475290624), clock 36, endpoint 164787221 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨263065136914, 618475290624⟩, 36, [], 36⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263065136914 618475290624 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 223037 (mod 524288): B = 263105244946 (mod 618475290624), clock 36, endpoint 494437034 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨263105244946, 618475290624⟩, 36, [], 36⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263105244946 618475290624 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 223167 (mod 524288): B = 263258599186 (mod 618475290624), clock 36, endpoint 494725223 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨263258599186, 618475290624⟩, 36, [], 36⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263258599186 618475290624 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 223481 (mod 524288): B = 263629008658 (mod 618475290624), clock 36, endpoint 495421310 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨263629008658, 618475290624⟩, 36, [], 36⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263629008658 618475290624 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 223593 (mod 524288): B = 263761129234 (mod 618475290624), clock 36, endpoint 165223199 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨263761129234, 618475290624⟩, 36, [], 36⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263761129234 618475290624 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 223963 (mod 524288): B = 264197598994 (mod 618475290624), clock 36, endpoint 496489826 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨264197598994, 618475290624⟩, 36, [], 36⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264197598994 618475290624 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 224445 (mod 524288): B = 264766189330 (mod 618475290624), clock 36, endpoint 497558342 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨264766189330, 618475290624⟩, 36, [], 36⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264766189330 618475290624 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 224850 (mod 524288): B = 265243946770 (mod 618475290624), clock 36, endpoint 498456161 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨265243946770, 618475290624⟩, 36, [], 36⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265243946770 618475290624 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 225971 (mod 524288): B = 266566332178 (mod 618475290624), clock 36, endpoint 166980413 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨266566332178, 618475290624⟩, 36, [], 36⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266566332178 618475290624 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 226923 (mod 524288): B = 267689357074 (mod 618475290624), clock 36, endpoint 167683889 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨267689357074, 618475290624⟩, 36, [], 36⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267689357074 618475290624 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 227442 (mod 524288): B = 268301594386 (mod 618475290624), clock 36, endpoint 504202205 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨268301594386, 618475290624⟩, 36, [], 36⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268301594386 618475290624 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 227775 (mod 524288): B = 268694417170 (mod 618475290624), clock 36, endpoint 504940412 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨268694417170, 618475290624⟩, 36, [], 36⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268694417170 618475290624 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 227917 (mod 524288): B = 268861927186 (mod 618475290624), clock 36, endpoint 4547296820 + 10460353203 z. -/
def route359 : Chain :=
  ⟨⟨268861927186, 618475290624⟩, 36, [], 36⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268861927186 618475290624 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 227921 (mod 524288): B = 268866645778 (mod 618475290624), clock 36, endpoint 505264070 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨268866645778, 618475290624⟩, 36, [], 36⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268866645778 618475290624 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 229459 (mod 524288): B = 270680944402 (mod 618475290624), clock 36, endpoint 508673567 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨270680944402, 618475290624⟩, 36, [], 36⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270680944402 618475290624 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 230962 (mod 524288): B = 272453955346 (mod 618475290624), clock 36, endpoint 512005475 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨272453955346, 618475290624⟩, 36, [], 36⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272453955346 618475290624 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 231795 (mod 524288): B = 273436602130 (mod 618475290624), clock 36, endpoint 1541556299 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨273436602130, 618475290624⟩, 36, [], 36⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273436602130 618475290624 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 231898 (mod 524288): B = 273558105874 (mod 618475290624), clock 36, endpoint 514080434 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨273558105874, 618475290624⟩, 36, [], 36⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273558105874 618475290624 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 231899 (mod 524288): B = 273559285522 (mod 618475290624), clock 36, endpoint 171360884 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨273559285522, 618475290624⟩, 36, [], 36⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273559285522 618475290624 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 231923 (mod 524288): B = 273587597074 (mod 618475290624), clock 36, endpoint 514135856 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨273587597074, 618475290624⟩, 36, [], 36⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273587597074 618475290624 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 232442 (mod 524288): B = 274199834386 (mod 618475290624), clock 36, endpoint 1545859181 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨274199834386, 618475290624⟩, 36, [], 36⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274199834386 618475290624 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 232898 (mod 524288): B = 274737753874 (mod 618475290624), clock 36, endpoint 172099091 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨274737753874, 618475290624⟩, 36, [], 36⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274737753874 618475290624 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 232919 (mod 524288): B = 274762526482 (mod 618475290624), clock 36, endpoint 57371537 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨274762526482, 618475290624⟩, 36, [], 36⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274762526482 618475290624 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 233138 (mod 524288): B = 275020869394 (mod 618475290624), clock 36, endpoint 516829313 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨275020869394, 618475290624⟩, 36, [], 36⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275020869394 618475290624 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 233139 (mod 524288): B = 275022049042 (mod 618475290624), clock 36, endpoint 57425726 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨275022049042, 618475290624⟩, 36, [], 36⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275022049042 618475290624 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 233741 (mod 524288): B = 275732197138 (mod 618475290624), clock 36, endpoint 1554498197 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨275732197138, 618475290624⟩, 36, [], 36⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275732197138 618475290624 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 233785 (mod 524288): B = 275784101650 (mod 618475290624), clock 36, endpoint 518263607 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨275784101650, 618475290624⟩, 36, [], 36⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275784101650 618475290624 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 234162 (mod 524288): B = 276228828946 (mod 618475290624), clock 36, endpoint 1557298064 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨276228828946, 618475290624⟩, 36, [], 36⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276228828946 618475290624 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 235857 (mod 524288): B = 278228332306 (mod 618475290624), clock 36, endpoint 174285632 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨278228332306, 618475290624⟩, 36, [], 36⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278228332306 618475290624 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 235881 (mod 524288): B = 278256643858 (mod 618475290624), clock 36, endpoint 522910100 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨278256643858, 618475290624⟩, 36, [], 36⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278256643858 618475290624 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 236097 (mod 524288): B = 278511447826 (mod 618475290624), clock 36, endpoint 523388936 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨278511447826, 618475290624⟩, 36, [], 36⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278511447826 618475290624 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 237873 (mod 524288): B = 280606502674 (mod 618475290624), clock 36, endpoint 527326040 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨280606502674, 618475290624⟩, 36, [], 36⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280606502674 618475290624 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 237931 (mod 524288): B = 280674922258 (mod 618475290624), clock 36, endpoint 175818206 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨280674922258, 618475290624⟩, 36, [], 36⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280674922258 618475290624 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 238403 (mod 524288): B = 281231716114 (mod 618475290624), clock 36, endpoint 1585502891 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨281231716114, 618475290624⟩, 36, [], 36⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281231716114 618475290624 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 238601 (mod 524288): B = 281465286418 (mod 618475290624), clock 36, endpoint 1586819693 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨281465286418, 618475290624⟩, 36, [], 36⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281465286418 618475290624 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 238761 (mod 524288): B = 281654030098 (mod 618475290624), clock 36, endpoint 529294592 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨281654030098, 618475290624⟩, 36, [], 36⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281654030098 618475290624 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 239411 (mod 524288): B = 282420801298 (mod 618475290624), clock 36, endpoint 530735537 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨282420801298, 618475290624⟩, 36, [], 36⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282420801298 618475290624 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 239910 (mod 524288): B = 283009445650 (mod 618475290624), clock 36, endpoint 177280580 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨283009445650, 618475290624⟩, 36, [], 36⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283009445650 618475290624 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 240018 (mod 524288): B = 283136847634 (mod 618475290624), clock 36, endpoint 59120129 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨283136847634, 618475290624⟩, 36, [], 36⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283136847634 618475290624 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 240139 (mod 524288): B = 283279585042 (mod 618475290624), clock 36, endpoint 1597048184 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨283279585042, 618475290624⟩, 36, [], 36⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283279585042 618475290624 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 241365 (mod 524288): B = 284725833490 (mod 618475290624), clock 36, endpoint 4815605135 + 10460353203 z. -/
def route387 : Chain :=
  ⟨⟨284725833490, 618475290624⟩, 36, [], 36⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284725833490 618475290624 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 242805 (mod 524288): B = 286424526610 (mod 618475290624), clock 36, endpoint 1614778451 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨286424526610, 618475290624⟩, 36, [], 36⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286424526610 618475290624 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 242907 (mod 524288): B = 286544850706 (mod 618475290624), clock 36, endpoint 179495201 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨286544850706, 618475290624⟩, 36, [], 36⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286544850706 618475290624 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 243250 (mod 524288): B = 286949469970 (mod 618475290624), clock 36, endpoint 1617737933 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨286949469970, 618475290624⟩, 36, [], 36⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286949469970 618475290624 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 243331 (mod 524288): B = 287045021458 (mod 618475290624), clock 36, endpoint 539425541 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨287045021458, 618475290624⟩, 36, [], 36⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287045021458 618475290624 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 243369 (mod 524288): B = 287089848082 (mod 618475290624), clock 36, endpoint 539509781 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨287089848082, 618475290624⟩, 36, [], 36⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287089848082 618475290624 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 243693 (mod 524288): B = 287472054034 (mod 618475290624), clock 36, endpoint 1620684107 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨287472054034, 618475290624⟩, 36, [], 36⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287472054034 618475290624 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 244211 (mod 524288): B = 288083111698 (mod 618475290624), clock 36, endpoint 1624129076 + 3486784401 z. -/
def route394 : Chain :=
  ⟨⟨288083111698, 618475290624⟩, 36, [], 36⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288083111698 618475290624 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 244365 (mod 524288): B = 288264777490 (mod 618475290624), clock 36, endpoint 541717751 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨288264777490, 618475290624⟩, 36, [], 36⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288264777490 618475290624 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 245050 (mod 524288): B = 289072836370 (mod 618475290624), clock 36, endpoint 543236285 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨289072836370, 618475290624⟩, 36, [], 36⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289072836370 618475290624 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 246183 (mod 524288): B = 290409377554 (mod 618475290624), clock 36, endpoint 60638663 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨290409377554, 618475290624⟩, 36, [], 36⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290409377554 618475290624 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 246777 (mod 524288): B = 291110088466 (mod 618475290624), clock 36, endpoint 1641194291 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨291110088466, 618475290624⟩, 36, [], 36⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291110088466 618475290624 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 247327 (mod 524288): B = 291758894866 (mod 618475290624), clock 36, endpoint 548284025 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨291758894866, 618475290624⟩, 36, [], 36⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291758894866 618475290624 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 247701 (mod 524288): B = 292200083218 (mod 618475290624), clock 36, endpoint 1647339365 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨292200083218, 618475290624⟩, 36, [], 36⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292200083218 618475290624 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 248361 (mod 524288): B = 292978650898 (mod 618475290624), clock 36, endpoint 550576235 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨292978650898, 618475290624⟩, 36, [], 36⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292978650898 618475290624 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 249033 (mod 524288): B = 293771374354 (mod 618475290624), clock 36, endpoint 1656197849 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨293771374354, 618475290624⟩, 36, [], 36⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293771374354 618475290624 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 250051 (mod 524288): B = 294972256018 (mod 618475290624), clock 36, endpoint 1662968072 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨294972256018, 618475290624⟩, 36, [], 36⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294972256018 618475290624 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 251637 (mod 524288): B = 296843177746 (mod 618475290624), clock 36, endpoint 557838596 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨296843177746, 618475290624⟩, 36, [], 36⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296843177746 618475290624 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 251698 (mod 524288): B = 296915136274 (mod 618475290624), clock 36, endpoint 185991275 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨296915136274, 618475290624⟩, 36, [], 36⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296915136274 618475290624 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 251970 (mod 524288): B = 297236000530 (mod 618475290624), clock 36, endpoint 558576803 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨297236000530, 618475290624⟩, 36, [], 36⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297236000530 618475290624 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 252085 (mod 524288): B = 297371660050 (mod 618475290624), clock 36, endpoint 1676495216 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨297371660050, 618475290624⟩, 36, [], 36⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297371660050 618475290624 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 252379 (mod 524288): B = 297718476562 (mod 618475290624), clock 36, endpoint 559483490 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨297718476562, 618475290624⟩, 36, [], 36⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297718476562 618475290624 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 252665 (mod 524288): B = 298055855890 (mod 618475290624), clock 36, endpoint 1680352514 + 3486784401 z. -/
def route409 : Chain :=
  ⟨⟨298055855890, 618475290624⟩, 36, [], 36⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298055855890 618475290624 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 252978 (mod 524288): B = 298425085714 (mod 618475290624), clock 36, endpoint 560811377 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨298425085714, 618475290624⟩, 36, [], 36⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298425085714 618475290624 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 253689 (mod 524288): B = 299263815442 (mod 618475290624), clock 36, endpoint 562387547 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨299263815442, 618475290624⟩, 36, [], 36⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299263815442 618475290624 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 254743 (mod 524288): B = 300507164434 (mod 618475290624), clock 36, endpoint 188241365 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨300507164434, 618475290624⟩, 36, [], 36⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300507164434 618475290624 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 255754 (mod 524288): B = 301699788562 (mod 618475290624), clock 36, endpoint 1700895950 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨301699788562, 618475290624⟩, 36, [], 36⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301699788562 618475290624 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 256337 (mod 524288): B = 302387523346 (mod 618475290624), clock 36, endpoint 568257734 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨302387523346, 618475290624⟩, 36, [], 36⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302387523346 618475290624 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 257721 (mod 524288): B = 304020156178 (mod 618475290624), clock 36, endpoint 190441946 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨304020156178, 618475290624⟩, 36, [], 36⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304020156178 618475290624 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 257955 (mod 524288): B = 304296193810 (mod 618475290624), clock 36, endpoint 1715533730 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨304296193810, 618475290624⟩, 36, [], 36⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304296193810 618475290624 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 258278 (mod 524288): B = 304677220114 (mod 618475290624), clock 36, endpoint 572560616 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨304677220114, 618475290624⟩, 36, [], 36⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304677220114 618475290624 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 258387 (mod 524288): B = 304805801746 (mod 618475290624), clock 36, endpoint 190934084 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨304805801746, 618475290624⟩, 36, [], 36⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304805801746 618475290624 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 258653 (mod 524288): B = 305119588114 (mod 618475290624), clock 36, endpoint 191130644 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨305119588114, 618475290624⟩, 36, [], 36⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305119588114 618475290624 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 258985 (mod 524288): B = 305511231250 (mod 618475290624), clock 36, endpoint 1722383759 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨305511231250, 618475290624⟩, 36, [], 36⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305511231250 618475290624 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 261643 (mod 524288): B = 308646735634 (mod 618475290624), clock 36, endpoint 580020275 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨308646735634, 618475290624⟩, 36, [], 36⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308646735634 618475290624 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 261995 (mod 524288): B = 309061971730 (mod 618475290624), clock 36, endpoint 580800602 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨309061971730, 618475290624⟩, 36, [], 36⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309061971730 618475290624 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 262611 (mod 524288): B = 309788634898 (mod 618475290624), clock 36, endpoint 194055392 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨309788634898, 618475290624⟩, 36, [], 36⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309788634898 618475290624 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 262697 (mod 524288): B = 309890084626 (mod 618475290624), clock 36, endpoint 194118941 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨309890084626, 618475290624⟩, 36, [], 36⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309890084626 618475290624 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 262975 (mod 524288): B = 310218026770 (mod 618475290624), clock 36, endpoint 582973103 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨310218026770, 618475290624⟩, 36, [], 36⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310218026770 618475290624 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 263273 (mod 524288): B = 310569561874 (mod 618475290624), clock 36, endpoint 583633721 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨310569561874, 618475290624⟩, 36, [], 36⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310569561874 618475290624 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 263369 (mod 524288): B = 310682808082 (mod 618475290624), clock 36, endpoint 1751539610 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨310682808082, 618475290624⟩, 36, [], 36⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310682808082 618475290624 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 263955 (mod 524288): B = 311374081810 (mod 618475290624), clock 36, endpoint 585145604 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨311374081810, 618475290624⟩, 36, [], 36⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311374081810 618475290624 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 263974 (mod 524288): B = 311396495122 (mod 618475290624), clock 36, endpoint 585187724 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨311396495122, 618475290624⟩, 36, [], 36⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311396495122 618475290624 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 263999 (mod 524288): B = 311425986322 (mod 618475290624), clock 36, endpoint 1755729434 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨311425986322, 618475290624⟩, 36, [], 36⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311425986322 618475290624 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 266731 (mod 524288): B = 314648784658 (mod 618475290624), clock 36, endpoint 197099849 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨314648784658, 618475290624⟩, 36, [], 36⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314648784658 618475290624 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 266971 (mod 524288): B = 314931900178 (mod 618475290624), clock 36, endpoint 591831587 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨314931900178, 618475290624⟩, 36, [], 36⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314931900178 618475290624 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 267274 (mod 524288): B = 315289333522 (mod 618475290624), clock 36, endpoint 1777509866 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨315289333522, 618475290624⟩, 36, [], 36⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315289333522 618475290624 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 267692 (mod 524288): B = 315782426386 (mod 618475290624), clock 36, endpoint 197809976 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨315782426386, 618475290624⟩, 36, [], 36⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315782426386 618475290624 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 267730 (mod 524288): B = 315827253010 (mod 618475290624), clock 36, endpoint 197838056 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨315827253010, 618475290624⟩, 36, [], 36⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315827253010 618475290624 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 268265 (mod 524288): B = 316458364690 (mod 618475290624), clock 36, endpoint 594700175 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨316458364690, 618475290624⟩, 36, [], 36⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316458364690 618475290624 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 268457 (mod 524288): B = 316684857106 (mod 618475290624), clock 36, endpoint 1785377423 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨316684857106, 618475290624⟩, 36, [], 36⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316684857106 618475290624 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 268663 (mod 524288): B = 316927864594 (mod 618475290624), clock 36, endpoint 1786747430 + 3486784401 z. -/
def route438 : Chain :=
  ⟨⟨316927864594, 618475290624⟩, 36, [], 36⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316927864594 618475290624 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 268931 (mod 524288): B = 317244010258 (mod 618475290624), clock 36, endpoint 596176589 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨317244010258, 618475290624⟩, 36, [], 36⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317244010258 618475290624 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 269013 (mod 524288): B = 317340741394 (mod 618475290624), clock 36, endpoint 5367225323 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨317340741394, 618475290624⟩, 36, [], 36⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317340741394 618475290624 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 269067 (mod 524288): B = 317404442386 (mod 618475290624), clock 36, endpoint 1789434236 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨317404442386, 618475290624⟩, 36, [], 36⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317404442386 618475290624 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 269931 (mod 524288): B = 318423658258 (mod 618475290624), clock 36, endpoint 66488159 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨318423658258, 618475290624⟩, 36, [], 36⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318423658258 618475290624 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 270003 (mod 524288): B = 318508592914 (mod 618475290624), clock 36, endpoint 199517681 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨318508592914, 618475290624⟩, 36, [], 36⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318508592914 618475290624 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 270271 (mod 524288): B = 318824738578 (mod 618475290624), clock 36, endpoint 1797441455 + 3486784401 z. -/
def route444 : Chain :=
  ⟨⟨318824738578, 618475290624⟩, 36, [], 36⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318824738578 618475290624 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 270601 (mod 524288): B = 319214022418 (mod 618475290624), clock 36, endpoint 16196725109 + 31381059609 z. -/
def route445 : Chain :=
  ⟨⟨319214022418, 618475290624⟩, 36, [], 36⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319214022418 618475290624 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 270675 (mod 524288): B = 319301316370 (mod 618475290624), clock 36, endpoint 600042755 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨319301316370, 618475290624⟩, 36, [], 36⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319301316370 618475290624 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 271370 (mod 524288): B = 320121171730 (mod 618475290624), clock 36, endpoint 5414251106 + 10460353203 z. -/
def route447 : Chain :=
  ⟨⟨320121171730, 618475290624⟩, 36, [], 36⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320121171730 618475290624 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 271707 (mod 524288): B = 320518713106 (mod 618475290624), clock 36, endpoint 200776844 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨320518713106, 618475290624⟩, 36, [], 36⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320518713106 618475290624 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 271831 (mod 524288): B = 320664989458 (mod 618475290624), clock 36, endpoint 66956159 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨320664989458, 618475290624⟩, 36, [], 36⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320664989458 618475290624 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 272445 (mod 524288): B = 321389293330 (mod 618475290624), clock 36, endpoint 603966557 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨321389293330, 618475290624⟩, 36, [], 36⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321389293330 618475290624 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 272964 (mod 524288): B = 322001530642 (mod 618475290624), clock 36, endpoint 605117096 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨322001530642, 618475290624⟩, 36, [], 36⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322001530642 618475290624 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 273321 (mod 524288): B = 322422664978 (mod 618475290624), clock 36, endpoint 1817725520 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨322422664978, 618475290624⟩, 36, [], 36⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322422664978 618475290624 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 273539 (mod 524288): B = 322679828242 (mod 618475290624), clock 36, endpoint 606391778 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨322679828242, 618475290624⟩, 36, [], 36⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322679828242 618475290624 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 273686 (mod 524288): B = 322853236498 (mod 618475290624), clock 36, endpoint 202239218 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨322853236498, 618475290624⟩, 36, [], 36⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322853236498 618475290624 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 274295 (mod 524288): B = 323571642130 (mod 618475290624), clock 36, endpoint 202689236 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨323571642130, 618475290624⟩, 36, [], 36⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323571642130 618475290624 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 275209 (mod 524288): B = 324649840402 (mod 618475290624), clock 36, endpoint 1830281690 + 3486784401 z. -/
def route456 : Chain :=
  ⟨⟨324649840402, 618475290624⟩, 36, [], 36⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324649840402 618475290624 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 275628 (mod 524288): B = 325144112914 (mod 618475290624), clock 36, endpoint 611022752 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨325144112914, 618475290624⟩, 36, [], 36⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325144112914 618475290624 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 276203 (mod 524288): B = 325822410514 (mod 618475290624), clock 36, endpoint 612297434 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨325822410514, 618475290624⟩, 36, [], 36⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325822410514 618475290624 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 276607 (mod 524288): B = 326298988306 (mod 618475290624), clock 36, endpoint 204397679 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨326298988306, 618475290624⟩, 36, [], 36⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326298988306 618475290624 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 276969 (mod 524288): B = 326726020882 (mod 618475290624), clock 36, endpoint 1841986595 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨326726020882, 618475290624⟩, 36, [], 36⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326726020882 618475290624 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 277183 (mod 524288): B = 326978465554 (mod 618475290624), clock 36, endpoint 614469935 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨326978465554, 618475290624⟩, 36, [], 36⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326978465554 618475290624 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 277325 (mod 524288): B = 327145975570 (mod 618475290624), clock 36, endpoint 5533062527 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨327145975570, 618475290624⟩, 36, [], 36⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327145975570 618475290624 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 277643 (mod 524288): B = 327521103634 (mod 618475290624), clock 36, endpoint 615489680 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨327521103634, 618475290624⟩, 36, [], 36⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327521103634 618475290624 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 278201 (mod 524288): B = 328179347218 (mod 618475290624), clock 36, endpoint 616726676 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨328179347218, 618475290624⟩, 36, [], 36⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328179347218 618475290624 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 278217 (mod 524288): B = 328198221586 (mod 618475290624), clock 36, endpoint 616762145 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨328198221586, 618475290624⟩, 36, [], 36⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328198221586 618475290624 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 278329 (mod 524288): B = 328330342162 (mod 618475290624), clock 36, endpoint 205670144 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨328330342162, 618475290624⟩, 36, [], 36⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328330342162 618475290624 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 279162 (mod 524288): B = 329312988946 (mod 618475290624), clock 36, endpoint 618857057 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨329312988946, 618475290624⟩, 36, [], 36⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329312988946 618475290624 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 280881 (mod 524288): B = 331340803858 (mod 618475290624), clock 36, endpoint 622667801 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨331340803858, 618475290624⟩, 36, [], 36⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331340803858 618475290624 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 280954 (mod 524288): B = 331426918162 (mod 618475290624), clock 36, endpoint 622829630 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨331426918162, 618475290624⟩, 36, [], 36⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331426918162 618475290624 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 281179 (mod 524288): B = 331692338962 (mod 618475290624), clock 36, endpoint 623328419 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨331692338962, 618475290624⟩, 36, [], 36⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331692338962 618475290624 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 281602 (mod 524288): B = 332191330066 (mod 618475290624), clock 36, endpoint 208088714 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨332191330066, 618475290624⟩, 36, [], 36⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332191330066 618475290624 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 282587 (mod 524288): B = 333353283346 (mod 618475290624), clock 36, endpoint 626449727 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨333353283346, 618475290624⟩, 36, [], 36⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333353283346 618475290624 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 282601 (mod 524288): B = 333369798418 (mod 618475290624), clock 36, endpoint 208826921 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨333369798418, 618475290624⟩, 36, [], 36⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333369798418 618475290624 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 283177 (mod 524288): B = 334049275666 (mod 618475290624), clock 36, endpoint 627757661 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨334049275666, 618475290624⟩, 36, [], 36⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334049275666 618475290624 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 283193 (mod 524288): B = 334068150034 (mod 618475290624), clock 36, endpoint 627793130 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨334068150034, 618475290624⟩, 36, [], 36⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334068150034 618475290624 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 283273 (mod 524288): B = 334162521874 (mod 618475290624), clock 36, endpoint 1883911430 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨334162521874, 618475290624⟩, 36, [], 36⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334162521874 618475290624 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 283305 (mod 524288): B = 334200270610 (mod 618475290624), clock 36, endpoint 209347139 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨334200270610, 618475290624⟩, 36, [], 36⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334200270610 618475290624 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 286635 (mod 524288): B = 338128498450 (mod 618475290624), clock 36, endpoint 211807829 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨338128498450, 618475290624⟩, 36, [], 36⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338128498450 618475290624 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 288009 (mod 524288): B = 339749334802 (mod 618475290624), clock 36, endpoint 1915408262 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨339749334802, 618475290624⟩, 36, [], 36⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339749334802 618475290624 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 288169 (mod 524288): B = 339938078482 (mod 618475290624), clock 36, endpoint 638824115 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨339938078482, 618475290624⟩, 36, [], 36⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339938078482 618475290624 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 288243 (mod 524288): B = 340025372434 (mod 618475290624), clock 36, endpoint 212996054 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨340025372434, 618475290624⟩, 36, [], 36⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340025372434 618475290624 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 288341 (mod 524288): B = 340140977938 (mod 618475290624), clock 36, endpoint 1917616232 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨340140977938, 618475290624⟩, 36, [], 36⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340140977938 618475290624 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 290113 (mod 524288): B = 342231314194 (mod 618475290624), clock 36, endpoint 643133648 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨342231314194, 618475290624⟩, 36, [], 36⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342231314194 618475290624 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 291611 (mod 524288): B = 343998426898 (mod 618475290624), clock 36, endpoint 215484824 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨343998426898, 618475290624⟩, 36, [], 36⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343998426898 618475290624 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 291683 (mod 524288): B = 344083361554 (mod 618475290624), clock 36, endpoint 646614083 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨344083361554, 618475290624⟩, 36, [], 36⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344083361554 618475290624 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 291947 (mod 524288): B = 344394788626 (mod 618475290624), clock 36, endpoint 71911037 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨344394788626, 618475290624⟩, 36, [], 36⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344394788626 618475290624 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 292874 (mod 524288): B = 345488322322 (mod 618475290624), clock 36, endpoint 1947763010 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨345488322322, 618475290624⟩, 36, [], 36⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345488322322 618475290624 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 293091 (mod 524288): B = 345744305938 (mod 618475290624), clock 36, endpoint 649735391 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨345744305938, 618475290624⟩, 36, [], 36⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345744305938 618475290624 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 294761 (mod 524288): B = 347714318098 (mod 618475290624), clock 36, endpoint 17642812763 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨347714318098, 618475290624⟩, 36, [], 36⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347714318098 618475290624 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 299082 (mod 524288): B = 352811577106 (mod 618475290624), clock 36, endpoint 663016466 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨352811577106, 618475290624⟩, 36, [], 36⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352811577106 618475290624 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 300531 (mod 524288): B = 354520887058 (mod 618475290624), clock 36, endpoint 666228665 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨354520887058, 618475290624⟩, 36, [], 36⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354520887058 618475290624 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 300885 (mod 524288): B = 354938482450 (mod 618475290624), clock 36, endpoint 6003120818 + 10460353203 z. -/
def route492 : Chain :=
  ⟨⟨354938482450, 618475290624⟩, 36, [], 36⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354938482450 618475290624 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 301635 (mod 524288): B = 355823218450 (mod 618475290624), clock 36, endpoint 668676053 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨355823218450, 618475290624⟩, 36, [], 36⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355823218450 618475290624 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 302073 (mod 524288): B = 356339904274 (mod 618475290624), clock 36, endpoint 2008941083 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨356339904274, 618475290624⟩, 36, [], 36⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356339904274 618475290624 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 303053 (mod 524288): B = 357495959314 (mod 618475290624), clock 36, endpoint 2015458586 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨357495959314, 618475290624⟩, 36, [], 36⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357495959314 618475290624 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 303081 (mod 524288): B = 357528989458 (mod 618475290624), clock 36, endpoint 671881601 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨357528989458, 618475290624⟩, 36, [], 36⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357528989458 618475290624 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 303699 (mod 524288): B = 358258011922 (mod 618475290624), clock 36, endpoint 673251608 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨358258011922, 618475290624⟩, 36, [], 36⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358258011922 618475290624 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 306187 (mod 524288): B = 361192976146 (mod 618475290624), clock 36, endpoint 226255700 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨361192976146, 618475290624⟩, 36, [], 36⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361192976146 618475290624 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 306487 (mod 524288): B = 361546870546 (mod 618475290624), clock 36, endpoint 679432151 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨361546870546, 618475290624⟩, 36, [], 36⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361546870546 618475290624 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 306539 (mod 524288): B = 361608212242 (mod 618475290624), clock 36, endpoint 226515809 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨361608212242, 618475290624⟩, 36, [], 36⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361608212242 618475290624 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 306687 (mod 524288): B = 361782800146 (mod 618475290624), clock 36, endpoint 679875518 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨361782800146, 618475290624⟩, 36, [], 36⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361782800146 618475290624 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 306779 (mod 524288): B = 361891327762 (mod 618475290624), clock 36, endpoint 680079467 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨361891327762, 618475290624⟩, 36, [], 36⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361891327762 618475290624 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 307001 (mod 524288): B = 362153209618 (mod 618475290624), clock 36, endpoint 680571605 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨362153209618, 618475290624⟩, 36, [], 36⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362153209618 618475290624 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 307462 (mod 524288): B = 362697027346 (mod 618475290624), clock 36, endpoint 227197856 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨362697027346, 618475290624⟩, 36, [], 36⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362697027346 618475290624 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 307913 (mod 524288): B = 363229048594 (mod 618475290624), clock 36, endpoint 2047780082 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨363229048594, 618475290624⟩, 36, [], 36⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363229048594 618475290624 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 308442 (mod 524288): B = 363853082386 (mod 618475290624), clock 36, endpoint 227922023 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨363853082386, 618475290624⟩, 36, [], 36⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363853082386 618475290624 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 308518 (mod 524288): B = 363942735634 (mod 618475290624), clock 36, endpoint 227978183 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨363942735634, 618475290624⟩, 36, [], 36⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363942735634 618475290624 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 309853 (mod 524288): B = 365517565714 (mod 618475290624), clock 36, endpoint 76321559 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨365517565714, 618475290624⟩, 36, [], 36⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365517565714 618475290624 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 310700 (mod 524288): B = 366516727570 (mod 618475290624), clock 36, endpoint 76530188 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨366516727570, 618475290624⟩, 36, [], 36⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366516727570 618475290624 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 310921 (mod 524288): B = 366777429778 (mod 618475290624), clock 36, endpoint 689261609 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨366777429778, 618475290624⟩, 36, [], 36⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366777429778 618475290624 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 311515 (mod 524288): B = 367478140690 (mod 618475290624), clock 36, endpoint 230192804 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨367478140690, 618475290624⟩, 36, [], 36⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367478140690 618475290624 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 312439 (mod 524288): B = 368568135442 (mod 618475290624), clock 36, endpoint 692626769 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨368568135442, 618475290624⟩, 36, [], 36⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368568135442 618475290624 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 313407 (mod 524288): B = 369710034706 (mod 618475290624), clock 36, endpoint 2084318003 + 3486784401 z. -/
def route513 : Chain :=
  ⟨⟨369710034706, 618475290624⟩, 36, [], 36⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369710034706 618475290624 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 313715 (mod 524288): B = 370073366290 (mod 618475290624), clock 36, endpoint 695455454 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨370073366290, 618475290624⟩, 36, [], 36⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370073366290 618475290624 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 313721 (mod 524288): B = 370080444178 (mod 618475290624), clock 36, endpoint 2086406264 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨370080444178, 618475290624⟩, 36, [], 36⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370080444178 618475290624 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 314362 (mod 524288): B = 370836598546 (mod 618475290624), clock 36, endpoint 696889748 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨370836598546, 618475290624⟩, 36, [], 36⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370836598546 618475290624 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 314645 (mod 524288): B = 371170438930 (mod 618475290624), clock 36, endpoint 2092551338 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨371170438930, 618475290624⟩, 36, [], 36⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371170438930 618475290624 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 314739 (mod 524288): B = 371281325842 (mod 618475290624), clock 36, endpoint 2093176487 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨371281325842, 618475290624⟩, 36, [], 36⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371281325842 618475290624 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 315017 (mod 524288): B = 371609267986 (mod 618475290624), clock 36, endpoint 2095025330 + 3486784401 z. -/
def route519 : Chain :=
  ⟨⟨371609267986, 618475290624⟩, 36, [], 36⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371609267986 618475290624 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 315386 (mod 524288): B = 372044558098 (mod 618475290624), clock 36, endpoint 2097479369 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨372044558098, 618475290624⟩, 36, [], 36⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372044558098 618475290624 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 315418 (mod 524288): B = 372082306834 (mod 618475290624), clock 36, endpoint 77692304 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨372082306834, 618475290624⟩, 36, [], 36⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372082306834 618475290624 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 315473 (mod 524288): B = 372147187474 (mod 618475290624), clock 36, endpoint 233117552 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨372147187474, 618475290624⟩, 36, [], 36⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372147187474 618475290624 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 315497 (mod 524288): B = 372175499026 (mod 618475290624), clock 36, endpoint 699405860 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨372175499026, 618475290624⟩, 36, [], 36⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372175499026 618475290624 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 316035 (mod 524288): B = 372810149650 (mod 618475290624), clock 36, endpoint 2101795553 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨372810149650, 618475290624⟩, 36, [], 36⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372810149650 618475290624 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 316777 (mod 524288): B = 373685448466 (mod 618475290624), clock 36, endpoint 2106730235 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨373685448466, 618475290624⟩, 36, [], 36⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373685448466 618475290624 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 316810 (mod 524288): B = 373724376850 (mod 618475290624), clock 36, endpoint 2106949700 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨373724376850, 618475290624⟩, 36, [], 36⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373724376850 618475290624 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 317547 (mod 524288): B = 374593777426 (mod 618475290624), clock 36, endpoint 234650126 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨374593777426, 618475290624⟩, 36, [], 36⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374593777426 618475290624 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 317673 (mod 524288): B = 374742413074 (mod 618475290624), clock 36, endpoint 704229698 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨374742413074, 618475290624⟩, 36, [], 36⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374742413074 618475290624 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 317865 (mod 524288): B = 374968905490 (mod 618475290624), clock 36, endpoint 2113965992 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨374968905490, 618475290624⟩, 36, [], 36⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374968905490 618475290624 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 317971 (mod 524288): B = 375093948178 (mod 618475290624), clock 36, endpoint 704890316 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨375093948178, 618475290624⟩, 36, [], 36⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375093948178 618475290624 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 318636 (mod 524288): B = 375878414098 (mod 618475290624), clock 36, endpoint 706364513 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨375878414098, 618475290624⟩, 36, [], 36⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375878414098 618475290624 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 318653 (mod 524288): B = 375898468114 (mod 618475290624), clock 36, endpoint 706402199 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨375898468114, 618475290624⟩, 36, [], 36⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375898468114 618475290624 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 318986 (mod 524288): B = 376291290898 (mod 618475290624), clock 36, endpoint 707140406 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨376291290898, 618475290624⟩, 36, [], 36⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376291290898 618475290624 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 319005 (mod 524288): B = 376313704210 (mod 618475290624), clock 36, endpoint 707182526 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨376313704210, 618475290624⟩, 36, [], 36⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376313704210 618475290624 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 320131 (mod 524288): B = 377641987858 (mod 618475290624), clock 36, endpoint 6387108167 + 10460353203 z. -/
def route535 : Chain :=
  ⟨⟨377641987858, 618475290624⟩, 36, [], 36⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377641987858 618475290624 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 320293 (mod 524288): B = 377833090834 (mod 618475290624), clock 36, endpoint 2130113438 + 3486784401 z. -/
def route536 : Chain :=
  ⟨⟨377833090834, 618475290624⟩, 36, [], 36⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377833090834 618475290624 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 320987 (mod 524288): B = 378651766546 (mod 618475290624), clock 36, endpoint 711576299 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨378651766546, 618475290624⟩, 36, [], 36⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378651766546 618475290624 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 321305 (mod 524288): B = 379026894610 (mod 618475290624), clock 36, endpoint 237427085 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨379026894610, 618475290624⟩, 36, [], 36⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379026894610 618475290624 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 321650 (mod 524288): B = 379433873170 (mod 618475290624), clock 36, endpoint 713046062 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨379433873170, 618475290624⟩, 36, [], 36⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379433873170 618475290624 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 321983 (mod 524288): B = 379826695954 (mod 618475290624), clock 36, endpoint 713784269 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨379826695954, 618475290624⟩, 36, [], 36⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379826695954 618475290624 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 322109 (mod 524288): B = 379975331602 (mod 618475290624), clock 36, endpoint 6426572312 + 10460353203 z. -/
def route541 : Chain :=
  ⟨⟨379975331602, 618475290624⟩, 36, [], 36⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379975331602 618475290624 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 322281 (mod 524288): B = 380178231058 (mod 618475290624), clock 36, endpoint 714444887 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨380178231058, 618475290624⟩, 36, [], 36⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380178231058 618475290624 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 322947 (mod 524288): B = 380963876626 (mod 618475290624), clock 36, endpoint 715921301 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨380963876626, 618475290624⟩, 36, [], 36⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380963876626 618475290624 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 322982 (mod 524288): B = 381005164306 (mod 618475290624), clock 36, endpoint 715998890 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨381005164306, 618475290624⟩, 36, [], 36⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381005164306 618475290624 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 323442 (mod 524288): B = 381547802386 (mod 618475290624), clock 36, endpoint 6453167717 + 10460353203 z. -/
def route545 : Chain :=
  ⟨⟨381547802386, 618475290624⟩, 36, [], 36⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381547802386 618475290624 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 323821 (mod 524288): B = 381994888978 (mod 618475290624), clock 36, endpoint 2153576450 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨381994888978, 618475290624⟩, 36, [], 36⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381994888978 618475290624 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 324945 (mod 524288): B = 383320813330 (mod 618475290624), clock 36, endpoint 720350543 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨383320813330, 618475290624⟩, 36, [], 36⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383320813330 618475290624 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 326258 (mod 524288): B = 384869691154 (mod 618475290624), clock 36, endpoint 723261251 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨384869691154, 618475290624⟩, 36, [], 36⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384869691154 618475290624 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 326962 (mod 524288): B = 385700163346 (mod 618475290624), clock 36, endpoint 724821905 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨385700163346, 618475290624⟩, 36, [], 36⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385700163346 618475290624 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 327281 (mod 524288): B = 386076471058 (mod 618475290624), clock 36, endpoint 2176587227 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨386076471058, 618475290624⟩, 36, [], 36⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386076471058 618475290624 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 327785 (mod 524288): B = 386671013650 (mod 618475290624), clock 36, endpoint 2179939088 + 3486784401 z. -/
def route551 : Chain :=
  ⟨⟨386671013650, 618475290624⟩, 36, [], 36⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386671013650 618475290624 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 327942 (mod 524288): B = 386856218386 (mod 618475290624), clock 36, endpoint 726994406 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨386856218386, 618475290624⟩, 36, [], 36⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386856218386 618475290624 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 328279 (mod 524288): B = 387253759762 (mod 618475290624), clock 36, endpoint 242580494 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨387253759762, 618475290624⟩, 36, [], 36⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387253759762 618475290624 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 328713 (mod 524288): B = 387765726994 (mod 618475290624), clock 36, endpoint 6558332285 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨387765726994, 618475290624⟩, 36, [], 36⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387765726994 618475290624 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 330687 (mod 524288): B = 390094352146 (mod 618475290624), clock 36, endpoint 2199238877 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨390094352146, 618475290624⟩, 36, [], 36⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390094352146 618475290624 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 331314 (mod 524288): B = 390833991442 (mod 618475290624), clock 36, endpoint 244823195 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨390833991442, 618475290624⟩, 36, [], 36⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390833991442 618475290624 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 331349 (mod 524288): B = 390875279122 (mod 618475290624), clock 36, endpoint 2203641515 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨390875279122, 618475290624⟩, 36, [], 36⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390875279122 618475290624 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 331371 (mod 524288): B = 390901231378 (mod 618475290624), clock 36, endpoint 244865315 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨390901231378, 618475290624⟩, 36, [], 36⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390901231378 618475290624 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 332275 (mod 524288): B = 391967633170 (mod 618475290624), clock 36, endpoint 245533322 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨391967633170, 618475290624⟩, 36, [], 36⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391967633170 618475290624 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 332601 (mod 524288): B = 392352198418 (mod 618475290624), clock 36, endpoint 737322653 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨392352198418, 618475290624⟩, 36, [], 36⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392352198418 618475290624 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 334859 (mod 524288): B = 395015843602 (mod 618475290624), clock 36, endpoint 742328273 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨395015843602, 618475290624⟩, 36, [], 36⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395015843602 618475290624 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 335113 (mod 524288): B = 395315474194 (mod 618475290624), clock 36, endpoint 6686022143 + 10460353203 z. -/
def route562 : Chain :=
  ⟨⟨395315474194, 618475290624⟩, 36, [], 36⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395315474194 618475290624 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 337209 (mod 524288): B = 397788016402 (mod 618475290624), clock 36, endpoint 747537842 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨397788016402, 618475290624⟩, 36, [], 36⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397788016402 618475290624 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 338325 (mod 524288): B = 399104503570 (mod 618475290624), clock 36, endpoint 6750106490 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨399104503570, 618475290624⟩, 36, [], 36⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399104503570 618475290624 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 338354 (mod 524288): B = 399138713362 (mod 618475290624), clock 36, endpoint 750076121 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨399138713362, 618475290624⟩, 36, [], 36⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399138713362 618475290624 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 338522 (mod 524288): B = 399336894226 (mod 618475290624), clock 36, endpoint 750448550 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨399336894226, 618475290624⟩, 36, [], 36⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399336894226 618475290624 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 338539 (mod 524288): B = 399356948242 (mod 618475290624), clock 36, endpoint 83387360 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨399356948242, 618475290624⟩, 36, [], 36⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399356948242 618475290624 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 340747 (mod 524288): B = 401961611026 (mod 618475290624), clock 36, endpoint 2266143041 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨401961611026, 618475290624⟩, 36, [], 36⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401961611026 618475290624 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 340877 (mod 524288): B = 402114965266 (mod 618475290624), clock 36, endpoint 2267007608 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨402114965266, 618475290624⟩, 36, [], 36⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402114965266 618475290624 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 341091 (mod 524288): B = 402367409938 (mod 618475290624), clock 36, endpoint 756143606 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨402367409938, 618475290624⟩, 36, [], 36⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402367409938 618475290624 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 341887 (mod 524288): B = 403306409746 (mod 618475290624), clock 36, endpoint 757908209 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨403306409746, 618475290624⟩, 36, [], 36⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403306409746 618475290624 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 342282 (mod 524288): B = 403772370706 (mod 618475290624), clock 36, endpoint 2276351579 + 3486784401 z. -/
def route572 : Chain :=
  ⟨⟨403772370706, 618475290624⟩, 36, [], 36⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403772370706 618475290624 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 344939 (mod 524288): B = 406906695442 (mod 618475290624), clock 36, endpoint 254891333 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨406906695442, 618475290624⟩, 36, [], 36⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406906695442 618475290624 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 345367 (mod 524288): B = 407411584786 (mod 618475290624), clock 36, endpoint 255207602 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨407411584786, 618475290624⟩, 36, [], 36⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407411584786 618475290624 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 345845 (mod 524288): B = 407975456530 (mod 618475290624), clock 36, endpoint 766682453 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨407975456530, 618475290624⟩, 36, [], 36⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407975456530 618475290624 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 346290 (mod 524288): B = 408500399890 (mod 618475290624), clock 36, endpoint 255889649 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨408500399890, 618475290624⟩, 36, [], 36⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408500399890 618475290624 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 346918 (mod 524288): B = 409241218834 (mod 618475290624), clock 36, endpoint 256353707 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨409241218834, 618475290624⟩, 36, [], 36⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409241218834 618475290624 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 348170 (mod 524288): B = 410718138130 (mod 618475290624), clock 36, endpoint 2315509802 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨410718138130, 618475290624⟩, 36, [], 36⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410718138130 618475290624 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 349194 (mod 524288): B = 411926097682 (mod 618475290624), clock 36, endpoint 774106643 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨411926097682, 618475290624⟩, 36, [], 36⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411926097682 618475290624 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 349915 (mod 524288): B = 412776623890 (mod 618475290624), clock 36, endpoint 258568328 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨412776623890, 618475290624⟩, 36, [], 36⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412776623890 618475290624 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 350451 (mod 524288): B = 413408915218 (mod 618475290624), clock 36, endpoint 86321468 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨413408915218, 618475290624⟩, 36, [], 36⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413408915218 618475290624 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 351043 (mod 524288): B = 414107266834 (mod 618475290624), clock 36, endpoint 778205576 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨414107266834, 618475290624⟩, 36, [], 36⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414107266834 618475290624 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 352179 (mod 524288): B = 415447346962 (mod 618475290624), clock 36, endpoint 260241302 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨415447346962, 618475290624⟩, 36, [], 36⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415447346962 618475290624 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 352191 (mod 524288): B = 415461502738 (mod 618475290624), clock 36, endpoint 780750506 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨415461502738, 618475290624⟩, 36, [], 36⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415461502738 618475290624 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 353003 (mod 524288): B = 416419376914 (mod 618475290624), clock 36, endpoint 7042955204 + 10460353203 z. -/
def route585 : Chain :=
  ⟨⟨416419376914, 618475290624⟩, 36, [], 36⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416419376914 618475290624 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 353459 (mod 524288): B = 416957296402 (mod 618475290624), clock 36, endpoint 783561458 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨416957296402, 618475290624⟩, 36, [], 36⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416957296402 618475290624 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 354243 (mod 524288): B = 417882140434 (mod 618475290624), clock 36, endpoint 785299457 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨417882140434, 618475290624⟩, 36, [], 36⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417882140434 618475290624 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 355244 (mod 524288): B = 419062968082 (mod 618475290624), clock 36, endpoint 787518512 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨419062968082, 618475290624⟩, 36, [], 36⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419062968082 618475290624 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 356173 (mod 524288): B = 420158861074 (mod 618475290624), clock 36, endpoint 2368733861 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨420158861074, 618475290624⟩, 36, [], 36⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420158861074 618475290624 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 356818 (mod 524288): B = 420919734034 (mod 618475290624), clock 36, endpoint 791007815 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨420919734034, 618475290624⟩, 36, [], 36⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420919734034 618475290624 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 357463 (mod 524288): B = 421680606994 (mod 618475290624), clock 36, endpoint 88048631 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨421680606994, 618475290624⟩, 36, [], 36⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421680606994 618475290624 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 358569 (mod 524288): B = 422985297682 (mod 618475290624), clock 36, endpoint 7154005475 + 10460353203 z. -/
def route592 : Chain :=
  ⟨⟨422985297682, 618475290624⟩, 36, [], 36⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422985297682 618475290624 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 360219 (mod 524288): B = 424931716882 (mod 618475290624), clock 36, endpoint 266182427 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨424931716882, 618475290624⟩, 36, [], 36⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424931716882 618475290624 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 360329 (mod 524288): B = 425061478162 (mod 618475290624), clock 36, endpoint 798791132 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨425061478162, 618475290624⟩, 36, [], 36⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425061478162 618475290624 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 360459 (mod 524288): B = 425214832402 (mod 618475290624), clock 36, endpoint 799079321 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨425214832402, 618475290624⟩, 36, [], 36⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425214832402 618475290624 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 360614 (mod 524288): B = 425397677842 (mod 618475290624), clock 36, endpoint 2398268792 + 3486784401 z. -/
def route596 : Chain :=
  ⟨⟨425397677842, 618475290624⟩, 36, [], 36⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425397677842 618475290624 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 360853 (mod 524288): B = 425679613714 (mod 618475290624), clock 36, endpoint 2399858264 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨425679613714, 618475290624⟩, 36, [], 36⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425679613714 618475290624 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 362826 (mod 524288): B = 428007059218 (mod 618475290624), clock 36, endpoint 268108859 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨428007059218, 618475290624⟩, 36, [], 36⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428007059218 618475290624 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 363017 (mod 524288): B = 428232371986 (mod 618475290624), clock 36, endpoint 21728249777 + 31381059609 z. -/
def route599 : Chain :=
  ⟨⟨428232371986, 618475290624⟩, 36, [], 36⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428232371986 618475290624 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 363770 (mod 524288): B = 429120646930 (mod 618475290624), clock 36, endpoint 806419271 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨429120646930, 618475290624⟩, 36, [], 36⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429120646930 618475290624 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 363825 (mod 524288): B = 429185527570 (mod 618475290624), clock 36, endpoint 268847066 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨429185527570, 618475290624⟩, 36, [], 36⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429185527570 618475290624 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 364425 (mod 524288): B = 429893316370 (mod 618475290624), clock 36, endpoint 2423613899 + 3486784401 z. -/
def route602 : Chain :=
  ⟨⟨429893316370, 618475290624⟩, 36, [], 36⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429893316370 618475290624 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 364777 (mod 524288): B = 430308552466 (mod 618475290624), clock 36, endpoint 2425954880 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨430308552466, 618475290624⟩, 36, [], 36⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430308552466 618475290624 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 365067 (mod 524288): B = 430650650386 (mod 618475290624), clock 36, endpoint 809294510 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨430650650386, 618475290624⟩, 36, [], 36⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430650650386 618475290624 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 365305 (mod 524288): B = 430931406610 (mod 618475290624), clock 36, endpoint 809822117 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨430931406610, 618475290624⟩, 36, [], 36⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430931406610 618475290624 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 366770 (mod 524288): B = 432659590930 (mod 618475290624), clock 36, endpoint 813069785 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨432659590930, 618475290624⟩, 36, [], 36⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432659590930 618475290624 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 366822 (mod 524288): B = 432720932626 (mod 618475290624), clock 36, endpoint 271061687 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨432720932626, 618475290624⟩, 36, [], 36⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432720932626 618475290624 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 367747 (mod 524288): B = 433812107026 (mod 618475290624), clock 36, endpoint 815235635 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨433812107026, 618475290624⟩, 36, [], 36⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433812107026 618475290624 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 368413 (mod 524288): B = 434597752594 (mod 618475290624), clock 36, endpoint 816712049 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨434597752594, 618475290624⟩, 36, [], 36⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434597752594 618475290624 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 368754 (mod 524288): B = 435000012562 (mod 618475290624), clock 36, endpoint 2452403972 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨435000012562, 618475290624⟩, 36, [], 36⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435000012562 618475290624 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 368873 (mod 524288): B = 435140390674 (mod 618475290624), clock 36, endpoint 7359586148 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨435140390674, 618475290624⟩, 36, [], 36⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435140390674 618475290624 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 369067 (mod 524288): B = 435369242386 (mod 618475290624), clock 36, endpoint 272720621 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨435369242386, 618475290624⟩, 36, [], 36⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435369242386 618475290624 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 369087 (mod 524288): B = 435392835346 (mod 618475290624), clock 36, endpoint 2454618593 + 3486784401 z. -/
def route613 : Chain :=
  ⟨⟨435392835346, 618475290624⟩, 36, [], 36⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435392835346 618475290624 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 369154 (mod 524288): B = 435471871762 (mod 618475290624), clock 36, endpoint 818354726 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨435471871762, 618475290624⟩, 36, [], 36⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435471871762 618475290624 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 369190 (mod 524288): B = 435514339090 (mod 618475290624), clock 36, endpoint 818434532 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨435514339090, 618475290624⟩, 36, [], 36⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435514339090 618475290624 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 370185 (mod 524288): B = 436688088850 (mod 618475290624), clock 36, endpoint 7385762567 + 10460353203 z. -/
def route616 : Chain :=
  ⟨⟨436688088850, 618475290624⟩, 36, [], 36⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436688088850 618475290624 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 370246 (mod 524288): B = 436760047378 (mod 618475290624), clock 36, endpoint 820775513 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨436760047378, 618475290624⟩, 36, [], 36⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436760047378 618475290624 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 370411 (mod 524288): B = 436954689298 (mod 618475290624), clock 36, endpoint 821141291 + 1162261467 z. -/
def route618 : Chain :=
  ⟨⟨436954689298, 618475290624⟩, 36, [], 36⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436954689298 618475290624 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 370473 (mod 524288): B = 437027827474 (mod 618475290624), clock 36, endpoint 2463836204 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨437027827474, 618475290624⟩, 36, [], 36⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437027827474 618475290624 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 371817 (mod 524288): B = 438613274386 (mod 618475290624), clock 36, endpoint 274752722 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨438613274386, 618475290624⟩, 36, [], 36⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438613274386 618475290624 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 372140 (mod 524288): B = 438994300690 (mod 618475290624), clock 36, endpoint 274991402 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨438994300690, 618475290624⟩, 36, [], 36⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438994300690 618475290624 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 372226 (mod 524288): B = 439095750418 (mod 618475290624), clock 36, endpoint 275054951 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨439095750418, 618475290624⟩, 36, [], 36⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439095750418 618475290624 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 373722 (mod 524288): B = 440860503826 (mod 618475290624), clock 36, endpoint 828481241 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨440860503826, 618475290624⟩, 36, [], 36⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440860503826 618475290624 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 375019 (mod 524288): B = 442390507282 (mod 618475290624), clock 36, endpoint 831356480 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨442390507282, 618475290624⟩, 36, [], 36⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442390507282 618475290624 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 375893 (mod 524288): B = 443421519634 (mod 618475290624), clock 36, endpoint 2499881987 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨443421519634, 618475290624⟩, 36, [], 36⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443421519634 618475290624 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 376108 (mod 524288): B = 443675143954 (mod 618475290624), clock 36, endpoint 277923539 + 387420489 z. -/
def route626 : Chain :=
  ⟨⟨443675143954, 618475290624⟩, 36, [], 36⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443675143954 618475290624 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 376795 (mod 524288): B = 444485562130 (mod 618475290624), clock 36, endpoint 835293584 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨444485562130, 618475290624⟩, 36, [], 36⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444485562130 618475290624 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 377027 (mod 524288): B = 444759240466 (mod 618475290624), clock 36, endpoint 2507423669 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨444759240466, 618475290624⟩, 36, [], 36⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444759240466 618475290624 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 377754 (mod 524288): B = 445616844562 (mod 618475290624), clock 36, endpoint 279139844 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨445616844562, 618475290624⟩, 36, [], 36⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445616844562 618475290624 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 378162 (mod 524288): B = 446098140946 (mod 618475290624), clock 36, endpoint 838324001 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨446098140946, 618475290624⟩, 36, [], 36⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446098140946 618475290624 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 378163 (mod 524288): B = 446099320594 (mod 618475290624), clock 36, endpoint 279442073 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨446099320594, 618475290624⟩, 36, [], 36⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446099320594 618475290624 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 378445 (mod 524288): B = 446431981330 (mod 618475290624), clock 36, endpoint 2516854097 + 3486784401 z. -/
def route632 : Chain :=
  ⟨⟨446431981330, 618475290624⟩, 36, [], 36⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446431981330 618475290624 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 379110 (mod 524288): B = 447216447250 (mod 618475290624), clock 36, endpoint 840425564 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨447216447250, 618475290624⟩, 36, [], 36⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447216447250 618475290624 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 379705 (mod 524288): B = 447918337810 (mod 618475290624), clock 36, endpoint 2525233745 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨447918337810, 618475290624⟩, 36, [], 36⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447918337810 618475290624 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 382083 (mod 524288): B = 450723540754 (mod 618475290624), clock 36, endpoint 282338741 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨450723540754, 618475290624⟩, 36, [], 36⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450723540754 618475290624 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 382675 (mod 524288): B = 451421892370 (mod 618475290624), clock 36, endpoint 848328590 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨451421892370, 618475290624⟩, 36, [], 36⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451421892370 618475290624 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 382825 (mod 524288): B = 451598839570 (mod 618475290624), clock 36, endpoint 282887039 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨451598839570, 618475290624⟩, 36, [], 36⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451598839570 618475290624 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 383181 (mod 524288): B = 452018794258 (mod 618475290624), clock 36, endpoint 2548350929 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨452018794258, 618475290624⟩, 36, [], 36⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452018794258 618475290624 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 383801 (mod 524288): B = 452750176018 (mod 618475290624), clock 36, endpoint 7657422743 + 10460353203 z. -/
def route639 : Chain :=
  ⟨⟨452750176018, 618475290624⟩, 36, [], 36⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452750176018 618475290624 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 384105 (mod 524288): B = 453108789010 (mod 618475290624), clock 36, endpoint 851498669 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨453108789010, 618475290624⟩, 36, [], 36⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453108789010 618475290624 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 384681 (mod 524288): B = 453788266258 (mod 618475290624), clock 36, endpoint 2558326700 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨453788266258, 618475290624⟩, 36, [], 36⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453788266258 618475290624 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 385727 (mod 524288): B = 455022178066 (mod 618475290624), clock 36, endpoint 285031460 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨455022178066, 618475290624⟩, 36, [], 36⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455022178066 618475290624 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 386098 (mod 524288): B = 455459827474 (mod 618475290624), clock 36, endpoint 285305609 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨455459827474, 618475290624⟩, 36, [], 36⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455459827474 618475290624 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 386519 (mod 524288): B = 455956459282 (mod 618475290624), clock 36, endpoint 31735190 + 43046721 z. -/
def route644 : Chain :=
  ⟨⟨455956459282, 618475290624⟩, 36, [], 36⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455956459282 618475290624 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 386617 (mod 524288): B = 456072064786 (mod 618475290624), clock 36, endpoint 857067365 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨456072064786, 618475290624⟩, 36, [], 36⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456072064786 618475290624 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 386825 (mod 524288): B = 456317431570 (mod 618475290624), clock 36, endpoint 2572585400 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨456317431570, 618475290624⟩, 36, [], 36⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456317431570 618475290624 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 387066 (mod 524288): B = 456601726738 (mod 618475290624), clock 36, endpoint 2574188174 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨456601726738, 618475290624⟩, 36, [], 36⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456601726738 618475290624 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 387299 (mod 524288): B = 456876584722 (mod 618475290624), clock 36, endpoint 858579248 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨456876584722, 618475290624⟩, 36, [], 36⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456876584722 618475290624 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 388157 (mod 524288): B = 457888722706 (mod 618475290624), clock 36, endpoint 2581443884 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨457888722706, 618475290624⟩, 36, [], 36⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457888722706 618475290624 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 388777 (mod 524288): B = 458620104466 (mod 618475290624), clock 36, endpoint 7756701608 + 10460353203 z. -/
def route650 : Chain :=
  ⟨⟨458620104466, 618475290624⟩, 36, [], 36⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458620104466 618475290624 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 389723 (mod 524288): B = 459736051474 (mod 618475290624), clock 36, endpoint 287984288 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨459736051474, 618475290624⟩, 36, [], 36⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459736051474 618475290624 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 390377 (mod 524288): B = 460507541266 (mod 618475290624), clock 36, endpoint 2596208024 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨460507541266, 618475290624⟩, 36, [], 36⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460507541266 618475290624 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 390755 (mod 524288): B = 460953448210 (mod 618475290624), clock 36, endpoint 7796165753 + 10460353203 z. -/
def route653 : Chain :=
  ⟨⟨460953448210, 618475290624⟩, 36, [], 36⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460953448210 618475290624 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 391131 (mod 524288): B = 461396995858 (mod 618475290624), clock 36, endpoint 289024724 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨461396995858, 618475290624⟩, 36, [], 36⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461396995858 618475290624 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 393591 (mod 524288): B = 464298929938 (mod 618475290624), clock 36, endpoint 872527592 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨464298929938, 618475290624⟩, 36, [], 36⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464298929938 618475290624 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 396501 (mod 524288): B = 467731705618 (mod 618475290624), clock 36, endpoint 7910807303 + 10460353203 z. -/
def route656 : Chain :=
  ⟨⟨467731705618, 618475290624⟩, 36, [], 36⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467731705618 618475290624 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 396937 (mod 524288): B = 468246032146 (mod 618475290624), clock 36, endpoint 879945131 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨468246032146, 618475290624⟩, 36, [], 36⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468246032146 618475290624 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 397106 (mod 524288): B = 468445392658 (mod 618475290624), clock 36, endpoint 293439926 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨468445392658, 618475290624⟩, 36, [], 36⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468445392658 618475290624 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 397578 (mod 524288): B = 469002186514 (mod 618475290624), clock 36, endpoint 2644098371 + 3486784401 z. -/
def route659 : Chain :=
  ⟨⟨469002186514, 618475290624⟩, 36, [], 36⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469002186514 618475290624 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 397787 (mod 524288): B = 469248732946 (mod 618475290624), clock 36, endpoint 7936464989 + 10460353203 z. -/
def route660 : Chain :=
  ⟨⟨469248732946, 618475290624⟩, 36, [], 36⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469248732946 618475290624 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 397955 (mod 524288): B = 469446913810 (mod 618475290624), clock 36, endpoint 882201872 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨469446913810, 618475290624⟩, 36, [], 36⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469446913810 618475290624 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 398015 (mod 524288): B = 469517692690 (mod 618475290624), clock 36, endpoint 882334883 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨469517692690, 618475290624⟩, 36, [], 36⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469517692690 618475290624 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 398025 (mod 524288): B = 469529489170 (mod 618475290624), clock 36, endpoint 7941213452 + 10460353203 z. -/
def route663 : Chain :=
  ⟨⟨469529489170, 618475290624⟩, 36, [], 36⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469529489170 618475290624 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 398251 (mod 524288): B = 469796089618 (mod 618475290624), clock 36, endpoint 98095340 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨469796089618, 618475290624⟩, 36, [], 36⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469796089618 618475290624 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 398657 (mod 524288): B = 470275026706 (mod 618475290624), clock 36, endpoint 294586031 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨470275026706, 618475290624⟩, 36, [], 36⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470275026706 618475290624 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 401745 (mod 524288): B = 473917779730 (mod 618475290624), clock 36, endpoint 8015433185 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨473917779730, 618475290624⟩, 36, [], 36⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473917779730 618475290624 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 402011 (mod 524288): B = 474231566098 (mod 618475290624), clock 36, endpoint 891193367 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨474231566098, 618475290624⟩, 36, [], 36⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474231566098 618475290624 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 402563 (mod 524288): B = 474882731794 (mod 618475290624), clock 36, endpoint 892417061 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨474882731794, 618475290624⟩, 36, [], 36⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474882731794 618475290624 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 403379 (mod 524288): B = 475845324562 (mod 618475290624), clock 36, endpoint 99358445 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨475845324562, 618475290624⟩, 36, [], 36⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475845324562 618475290624 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 407539 (mod 524288): B = 480752660242 (mod 618475290624), clock 36, endpoint 903448046 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨480752660242, 618475290624⟩, 36, [], 36⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480752660242 618475290624 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 407563 (mod 524288): B = 480780971794 (mod 618475290624), clock 36, endpoint 2710503749 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨480780971794, 618475290624⟩, 36, [], 36⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480780971794 618475290624 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 407977 (mod 524288): B = 481269346066 (mod 618475290624), clock 36, endpoint 8139771182 + 10460353203 z. -/
def route672 : Chain :=
  ⟨⟨481269346066, 618475290624⟩, 36, [], 36⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481269346066 618475290624 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 409201 (mod 524288): B = 482713235218 (mod 618475290624), clock 36, endpoint 907132430 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨482713235218, 618475290624⟩, 36, [], 36⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482713235218 618475290624 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 409226 (mod 524288): B = 482742726418 (mod 618475290624), clock 36, endpoint 2721563552 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨482742726418, 618475290624⟩, 36, [], 36⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482742726418 618475290624 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 410891 (mod 524288): B = 484706840338 (mod 618475290624), clock 36, endpoint 2732636657 + 3486784401 z. -/
def route675 : Chain :=
  ⟨⟨484706840338, 618475290624⟩, 36, [], 36⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484706840338 618475290624 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 410945 (mod 524288): B = 484770541330 (mod 618475290624), clock 36, endpoint 910998596 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨484770541330, 618475290624⟩, 36, [], 36⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484770541330 618475290624 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 411659 (mod 524288): B = 485612810002 (mod 618475290624), clock 36, endpoint 8213232755 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨485612810002, 618475290624⟩, 36, [], 36⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485612810002 618475290624 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 412179 (mod 524288): B = 486226226962 (mod 618475290624), clock 36, endpoint 913734173 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨486226226962, 618475290624⟩, 36, [], 36⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486226226962 618475290624 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 412919 (mod 524288): B = 487099166482 (mod 618475290624), clock 36, endpoint 305124878 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨487099166482, 618475290624⟩, 36, [], 36⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487099166482 618475290624 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 413899 (mod 524288): B = 488255221522 (mod 618475290624), clock 36, endpoint 305849045 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨488255221522, 618475290624⟩, 36, [], 36⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488255221522 618475290624 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 413975 (mod 524288): B = 488344874770 (mod 618475290624), clock 36, endpoint 305905205 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨488344874770, 618475290624⟩, 36, [], 36⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488344874770 618475290624 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 414202 (mod 524288): B = 488612654866 (mod 618475290624), clock 36, endpoint 2754656507 + 3486784401 z. -/
def route682 : Chain :=
  ⟨⟨488612654866, 618475290624⟩, 36, [], 36⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488612654866 618475290624 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 414627 (mod 524288): B = 489114005266 (mod 618475290624), clock 36, endpoint 2757482975 + 3486784401 z. -/
def route683 : Chain :=
  ⟨⟨489114005266, 618475290624⟩, 36, [], 36⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489114005266 618475290624 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 414713 (mod 524288): B = 489215454994 (mod 618475290624), clock 36, endpoint 919351640 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨489215454994, 618475290624⟩, 36, [], 36⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489215454994 618475290624 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 415195 (mod 524288): B = 489784045330 (mod 618475290624), clock 36, endpoint 920420156 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨489784045330, 618475290624⟩, 36, [], 36⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489784045330 618475290624 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 415293 (mod 524288): B = 489899650834 (mod 618475290624), clock 36, endpoint 2761912217 + 3486784401 z. -/
def route686 : Chain :=
  ⟨⟨489899650834, 618475290624⟩, 36, [], 36⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489899650834 618475290624 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 415849 (mod 524288): B = 490555535122 (mod 618475290624), clock 36, endpoint 307289990 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨490555535122, 618475290624⟩, 36, [], 36⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490555535122 618475290624 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 415954 (mod 524288): B = 490679398162 (mod 618475290624), clock 36, endpoint 307367579 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨490679398162, 618475290624⟩, 36, [], 36⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490679398162 618475290624 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 416205 (mod 524288): B = 490975489810 (mod 618475290624), clock 36, endpoint 2767977485 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨490975489810, 618475290624⟩, 36, [], 36⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490975489810 618475290624 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 416489 (mod 524288): B = 491310509842 (mod 618475290624), clock 36, endpoint 923288744 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨491310509842, 618475290624⟩, 36, [], 36⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491310509842 618475290624 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 417155 (mod 524288): B = 492096155410 (mod 618475290624), clock 36, endpoint 924765158 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨492096155410, 618475290624⟩, 36, [], 36⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492096155410 618475290624 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 417161 (mod 524288): B = 492103233298 (mod 618475290624), clock 36, endpoint 2774335376 + 3486784401 z. -/
def route692 : Chain :=
  ⟨⟨492103233298, 618475290624⟩, 36, [], 36⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492103233298 618475290624 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 417347 (mod 524288): B = 492322647826 (mod 618475290624), clock 36, endpoint 2775572372 + 3486784401 z. -/
def route693 : Chain :=
  ⟨⟨492322647826, 618475290624⟩, 36, [], 36⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492322647826 618475290624 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 417515 (mod 524288): B = 492520828690 (mod 618475290624), clock 36, endpoint 2776689659 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨492520828690, 618475290624⟩, 36, [], 36⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492520828690 618475290624 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 417913 (mod 524288): B = 492990328594 (mod 618475290624), clock 36, endpoint 926445521 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨492990328594, 618475290624⟩, 36, [], 36⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492990328594 618475290624 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 417971 (mod 524288): B = 493058748178 (mod 618475290624), clock 36, endpoint 308858033 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨493058748178, 618475290624⟩, 36, [], 36⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493058748178 618475290624 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 418903 (mod 524288): B = 494158180114 (mod 618475290624), clock 36, endpoint 309546731 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨494158180114, 618475290624⟩, 36, [], 36⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494158180114 618475290624 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 419153 (mod 524288): B = 494453092114 (mod 618475290624), clock 36, endpoint 929194400 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨494453092114, 618475290624⟩, 36, [], 36⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494453092114 618475290624 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 419191 (mod 524288): B = 494497918738 (mod 618475290624), clock 36, endpoint 929278640 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨494497918738, 618475290624⟩, 36, [], 36⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494497918738 618475290624 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 420466 (mod 524288): B = 496001969938 (mod 618475290624), clock 36, endpoint 932105108 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨496001969938, 618475290624⟩, 36, [], 36⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496001969938 618475290624 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 421170 (mod 524288): B = 496832442130 (mod 618475290624), clock 36, endpoint 933665762 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨496832442130, 618475290624⟩, 36, [], 36⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496832442130 618475290624 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 422429 (mod 524288): B = 498317618962 (mod 618475290624), clock 36, endpoint 936456761 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨498317618962, 618475290624⟩, 36, [], 36⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498317618962 618475290624 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 422797 (mod 524288): B = 498751729426 (mod 618475290624), clock 36, endpoint 937272557 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨498751729426, 618475290624⟩, 36, [], 36⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498751729426 618475290624 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 423287 (mod 524288): B = 499329756946 (mod 618475290624), clock 36, endpoint 2815076423 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨499329756946, 618475290624⟩, 36, [], 36⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499329756946 618475290624 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 423333 (mod 524288): B = 499384020754 (mod 618475290624), clock 36, endpoint 938460782 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨499384020754, 618475290624⟩, 36, [], 36⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499384020754 618475290624 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 423761 (mod 524288): B = 499888910098 (mod 618475290624), clock 36, endpoint 939409589 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨499888910098, 618475290624⟩, 36, [], 36⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499888910098 618475290624 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 424427 (mod 524288): B = 500674555666 (mod 618475290624), clock 36, endpoint 940886003 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨500674555666, 618475290624⟩, 36, [], 36⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500674555666 618475290624 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 425426 (mod 524288): B = 501853024018 (mod 618475290624), clock 36, endpoint 943100624 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨501853024018, 618475290624⟩, 36, [], 36⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501853024018 618475290624 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 425769 (mod 524288): B = 502257643282 (mod 618475290624), clock 36, endpoint 2831582996 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨502257643282, 618475290624⟩, 36, [], 36⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502257643282 618475290624 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 425906 (mod 524288): B = 502419255058 (mod 618475290624), clock 36, endpoint 314721569 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨502419255058, 618475290624⟩, 36, [], 36⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502419255058 618475290624 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 426633 (mod 524288): B = 503276859154 (mod 618475290624), clock 36, endpoint 2837329040 + 3486784401 z. -/
def route711 : Chain :=
  ⟨⟨503276859154, 618475290624⟩, 36, [], 36⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503276859154 618475290624 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 426857 (mod 524288): B = 503541100306 (mod 618475290624), clock 36, endpoint 315424307 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨503541100306, 618475290624⟩, 36, [], 36⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503541100306 618475290624 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 427429 (mod 524288): B = 504215858962 (mod 618475290624), clock 36, endpoint 2842622849 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨504215858962, 618475290624⟩, 36, [], 36⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504215858962 618475290624 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 428883 (mod 524288): B = 505931067154 (mod 618475290624), clock 36, endpoint 950764232 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨505931067154, 618475290624⟩, 36, [], 36⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505931067154 618475290624 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 429106 (mod 524288): B = 506194128658 (mod 618475290624), clock 36, endpoint 105695399 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨506194128658, 618475290624⟩, 36, [], 36⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506194128658 618475290624 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 430165 (mod 524288): B = 507443375890 (mod 618475290624), clock 36, endpoint 2860818653 + 3486784401 z. -/
def route716 : Chain :=
  ⟨⟨507443375890, 618475290624⟩, 36, [], 36⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507443375890 618475290624 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 431417 (mod 524288): B = 508920295186 (mod 618475290624), clock 36, endpoint 956381699 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨508920295186, 618475290624⟩, 36, [], 36⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508920295186 618475290624 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 431701 (mod 524288): B = 509255315218 (mod 618475290624), clock 36, endpoint 2871033842 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨509255315218, 618475290624⟩, 36, [], 36⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509255315218 618475290624 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 435115 (mod 524288): B = 513282633490 (mod 618475290624), clock 36, endpoint 321526523 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨513282633490, 618475290624⟩, 36, [], 36⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513282633490 618475290624 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 435378 (mod 524288): B = 513592880914 (mod 618475290624), clock 36, endpoint 965162594 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨513592880914, 618475290624⟩, 36, [], 36⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513592880914 618475290624 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 436819 (mod 524288): B = 515292753682 (mod 618475290624), clock 36, endpoint 322785686 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨515292753682, 618475290624⟩, 36, [], 36⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515292753682 618475290624 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 438123 (mod 524288): B = 516831014674 (mod 618475290624), clock 36, endpoint 2913743441 + 3486784401 z. -/
def route722 : Chain :=
  ⟨⟨516831014674, 618475290624⟩, 36, [], 36⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516831014674 618475290624 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 439497 (mod 524288): B = 518451851026 (mod 618475290624), clock 36, endpoint 8768643734 + 10460353203 z. -/
def route723 : Chain :=
  ⟨⟨518451851026, 618475290624⟩, 36, [], 36⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518451851026 618475290624 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 439778 (mod 524288): B = 518783332114 (mod 618475290624), clock 36, endpoint 324972227 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨518783332114, 618475290624⟩, 36, [], 36⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518783332114 618475290624 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 440099 (mod 524288): B = 519161999122 (mod 618475290624), clock 36, endpoint 2926884854 + 3486784401 z. -/
def route725 : Chain :=
  ⟨⟨519161999122, 618475290624⟩, 36, [], 36⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519161999122 618475290624 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 440102 (mod 524288): B = 519165538066 (mod 618475290624), clock 36, endpoint 2926904807 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨519165538066, 618475290624⟩, 36, [], 36⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519165538066 618475290624 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 440697 (mod 524288): B = 519867428626 (mod 618475290624), clock 36, endpoint 2930861861 + 3486784401 z. -/
def route727 : Chain :=
  ⟨⟨519867428626, 618475290624⟩, 36, [], 36⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519867428626 618475290624 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 441833 (mod 524288): B = 521207508754 (mod 618475290624), clock 36, endpoint 326490761 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨521207508754, 618475290624⟩, 36, [], 36⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521207508754 618475290624 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 442362 (mod 524288): B = 521831542546 (mod 618475290624), clock 36, endpoint 2941934966 + 3486784401 z. -/
def route729 : Chain :=
  ⟨⟨521831542546, 618475290624⟩, 36, [], 36⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521831542546 618475290624 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 443099 (mod 524288): B = 522700943122 (mod 618475290624), clock 36, endpoint 2946836396 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨522700943122, 618475290624⟩, 36, [], 36⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522700943122 618475290624 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 443313 (mod 524288): B = 522953387794 (mod 618475290624), clock 36, endpoint 982753202 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨522953387794, 618475290624⟩, 36, [], 36⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522953387794 618475290624 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 445105 (mod 524288): B = 525067317010 (mod 618475290624), clock 36, endpoint 986725775 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨525067317010, 618475290624⟩, 36, [], 36⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525067317010 618475290624 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 445321 (mod 524288): B = 525322120978 (mod 618475290624), clock 36, endpoint 2961613835 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨525322120978, 618475290624⟩, 36, [], 36⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525322120978 618475290624 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 445673 (mod 524288): B = 525737357074 (mod 618475290624), clock 36, endpoint 2963954816 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨525737357074, 618475290624⟩, 36, [], 36⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525737357074 618475290624 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 445753 (mod 524288): B = 525831728914 (mod 618475290624), clock 36, endpoint 329387429 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨525831728914, 618475290624⟩, 36, [], 36⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525831728914 618475290624 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 446345 (mod 524288): B = 526530080530 (mod 618475290624), clock 36, endpoint 989474654 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨526530080530, 618475290624⟩, 36, [], 36⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526530080530 618475290624 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 446697 (mod 524288): B = 526945316626 (mod 618475290624), clock 36, endpoint 990254981 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨526945316626, 618475290624⟩, 36, [], 36⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526945316626 618475290624 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 449187 (mod 524288): B = 529882640146 (mod 618475290624), clock 36, endpoint 2987324720 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨529882640146, 618475290624⟩, 36, [], 36⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529882640146 618475290624 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 449449 (mod 524288): B = 530191707922 (mod 618475290624), clock 36, endpoint 8967201464 + 10460353203 z. -/
def route739 : Chain :=
  ⟨⟨530191707922, 618475290624⟩, 36, [], 36⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530191707922 618475290624 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 449711 (mod 524288): B = 530500775698 (mod 618475290624), clock 36, endpoint 332312177 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨530500775698, 618475290624⟩, 36, [], 36⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530500775698 618475290624 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 450674 (mod 524288): B = 531636776722 (mod 618475290624), clock 36, endpoint 999071345 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨531636776722, 618475290624⟩, 36, [], 36⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531636776722 618475290624 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 451007 (mod 524288): B = 532029599506 (mod 618475290624), clock 36, endpoint 999809552 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨532029599506, 618475290624⟩, 36, [], 36⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532029599506 618475290624 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 451026 (mod 524288): B = 532052012818 (mod 618475290624), clock 36, endpoint 999851672 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨532052012818, 618475290624⟩, 36, [], 36⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532052012818 618475290624 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 451122 (mod 524288): B = 532165259026 (mod 618475290624), clock 36, endpoint 111118277 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨532165259026, 618475290624⟩, 36, [], 36⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532165259026 618475290624 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 452031 (mod 524288): B = 533237559058 (mod 618475290624), clock 36, endpoint 3006238781 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨533237559058, 618475290624⟩, 36, [], 36⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533237559058 618475290624 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 452266 (mod 524288): B = 533514776338 (mod 618475290624), clock 36, endpoint 1002600551 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨533514776338, 618475290624⟩, 36, [], 36⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533514776338 618475290624 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 456803 (mod 524288): B = 538866839314 (mod 618475290624), clock 36, endpoint 3037975031 + 3486784401 z. -/
def route747 : Chain :=
  ⟨⟨538866839314, 618475290624⟩, 36, [], 36⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538866839314 618475290624 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 457009 (mod 524288): B = 539109846802 (mod 618475290624), clock 36, endpoint 3039345038 + 3486784401 z. -/
def route748 : Chain :=
  ⟨⟨539109846802, 618475290624⟩, 36, [], 36⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539109846802 618475290624 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 458098 (mod 524288): B = 540394483474 (mod 618475290624), clock 36, endpoint 3046587446 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨540394483474, 618475290624⟩, 36, [], 36⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540394483474 618475290624 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 458739 (mod 524288): B = 541150637842 (mod 618475290624), clock 36, endpoint 1016950142 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨541150637842, 618475290624⟩, 36, [], 36⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541150637842 618475290624 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 459275 (mod 524288): B = 541782929170 (mod 618475290624), clock 36, endpoint 1018138367 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨541782929170, 618475290624⟩, 36, [], 36⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541782929170 618475290624 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 459283 (mod 524288): B = 541792366354 (mod 618475290624), clock 36, endpoint 3054468305 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨541792366354, 618475290624⟩, 36, [], 36⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541792366354 618475290624 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 460245 (mod 524288): B = 542927187730 (mod 618475290624), clock 36, endpoint 9182598293 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨542927187730, 618475290624⟩, 36, [], 36⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542927187730 618475290624 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 460810 (mod 524288): B = 543593688850 (mod 618475290624), clock 36, endpoint 1021541213 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨543593688850, 618475290624⟩, 36, [], 36⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543593688850 618475290624 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 461322 (mod 524288): B = 544197668626 (mod 618475290624), clock 36, endpoint 3068028701 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨544197668626, 618475290624⟩, 36, [], 36⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544197668626 618475290624 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 461625 (mod 524288): B = 544555101970 (mod 618475290624), clock 36, endpoint 1023347936 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨544555101970, 618475290624⟩, 36, [], 36⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544555101970 618475290624 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 462299 (mod 524288): B = 545350184722 (mod 618475290624), clock 36, endpoint 3074526254 + 3486784401 z. -/
def route757 : Chain :=
  ⟨⟨545350184722, 618475290624⟩, 36, [], 36⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545350184722 618475290624 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 462925 (mod 524288): B = 546088644370 (mod 618475290624), clock 36, endpoint 3078689474 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨546088644370, 618475290624⟩, 36, [], 36⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546088644370 618475290624 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 464235 (mod 524288): B = 547633983250 (mod 618475290624), clock 36, endpoint 1029133883 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨547633983250, 618475290624⟩, 36, [], 36⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547633983250 618475290624 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 464259 (mod 524288): B = 547662294802 (mod 618475290624), clock 36, endpoint 3087561260 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨547662294802, 618475290624⟩, 36, [], 36⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547662294802 618475290624 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 465234 (mod 524288): B = 548812451602 (mod 618475290624), clock 36, endpoint 1031348504 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨548812451602, 618475290624⟩, 36, [], 36⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548812451602 618475290624 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 465714 (mod 524288): B = 549378682642 (mod 618475290624), clock 36, endpoint 344137529 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨549378682642, 618475290624⟩, 36, [], 36⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549378682642 618475290624 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 466005 (mod 524288): B = 549721960210 (mod 618475290624), clock 36, endpoint 9297519167 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨549721960210, 618475290624⟩, 36, [], 36⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549721960210 618475290624 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 466089 (mod 524288): B = 549821050642 (mod 618475290624), clock 36, endpoint 3099731699 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨549821050642, 618475290624⟩, 36, [], 36⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549821050642 618475290624 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 466214 (mod 524288): B = 549968506642 (mod 618475290624), clock 36, endpoint 1033521005 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨549968506642, 618475290624⟩, 36, [], 36⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549968506642 618475290624 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 466233 (mod 524288): B = 549990919954 (mod 618475290624), clock 36, endpoint 1033563125 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨549990919954, 618475290624⟩, 36, [], 36⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549990919954 618475290624 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 466257 (mod 524288): B = 550019231506 (mod 618475290624), clock 36, endpoint 3100848986 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨550019231506, 618475290624⟩, 36, [], 36⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550019231506 618475290624 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 466601 (mod 524288): B = 550425030418 (mod 618475290624), clock 36, endpoint 1034378921 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨550425030418, 618475290624⟩, 36, [], 36⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550425030418 618475290624 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 467251 (mod 524288): B = 551191801618 (mod 618475290624), clock 36, endpoint 1035819866 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨551191801618, 618475290624⟩, 36, [], 36⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551191801618 618475290624 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 468587 (mod 524288): B = 552767811346 (mod 618475290624), clock 36, endpoint 346260521 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨552767811346, 618475290624⟩, 36, [], 36⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552767811346 618475290624 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 469211 (mod 524288): B = 553503911698 (mod 618475290624), clock 36, endpoint 1040164868 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨553503911698, 618475290624⟩, 36, [], 36⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553503911698 618475290624 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 469227 (mod 524288): B = 553522786066 (mod 618475290624), clock 36, endpoint 1040200337 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨553522786066, 618475290624⟩, 36, [], 36⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553522786066 618475290624 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 470633 (mod 524288): B = 555181371154 (mod 618475290624), clock 36, endpoint 347772404 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨555181371154, 618475290624⟩, 36, [], 36⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555181371154 618475290624 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 471935 (mod 524288): B = 556717272850 (mod 618475290624), clock 36, endpoint 3138610601 + 3486784401 z. -/
def route774 : Chain :=
  ⟨⟨556717272850, 618475290624⟩, 36, [], 36⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556717272850 618475290624 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 473169 (mod 524288): B = 558172958482 (mod 618475290624), clock 36, endpoint 1048939112 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨558172958482, 618475290624⟩, 36, [], 36⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558172958482 618475290624 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 473173 (mod 524288): B = 558177677074 (mod 618475290624), clock 36, endpoint 3146843936 + 3486784401 z. -/
def route776 : Chain :=
  ⟨⟨558177677074, 618475290624⟩, 36, [], 36⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558177677074 618475290624 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 473611 (mod 524288): B = 558694362898 (mod 618475290624), clock 36, endpoint 349972985 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨558694362898, 618475290624⟩, 36, [], 36⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558694362898 618475290624 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 473867 (mod 524288): B = 558996352786 (mod 618475290624), clock 36, endpoint 9454378178 + 10460353203 z. -/
def route778 : Chain :=
  ⟨⟨558996352786, 618475290624⟩, 36, [], 36⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558996352786 618475290624 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 476722 (mod 524288): B = 562364247826 (mod 618475290624), clock 36, endpoint 352271846 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨562364247826, 618475290624⟩, 36, [], 36⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562364247826 618475290624 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 477261 (mod 524288): B = 563000078098 (mod 618475290624), clock 36, endpoint 3174031235 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨563000078098, 618475290624⟩, 36, [], 36⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563000078098 618475290624 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 477606 (mod 524288): B = 563407056658 (mod 618475290624), clock 36, endpoint 1058775221 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨563407056658, 618475290624⟩, 36, [], 36⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563407056658 618475290624 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 477612 (mod 524288): B = 563414134546 (mod 618475290624), clock 36, endpoint 1058788523 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨563414134546, 618475290624⟩, 36, [], 36⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563414134546 618475290624 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 477683 (mod 524288): B = 563497889554 (mod 618475290624), clock 36, endpoint 352981973 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨563497889554, 618475290624⟩, 36, [], 36⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563497889554 618475290624 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 477931 (mod 524288): B = 563790442258 (mod 618475290624), clock 36, endpoint 3178487081 + 3486784401 z. -/
def route784 : Chain :=
  ⟨⟨563790442258, 618475290624⟩, 36, [], 36⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563790442258 618475290624 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 478389 (mod 524288): B = 564330721042 (mod 618475290624), clock 36, endpoint 3181533014 + 3486784401 z. -/
def route785 : Chain :=
  ⟨⟨564330721042, 618475290624⟩, 36, [], 36⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564330721042 618475290624 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 478805 (mod 524288): B = 564821454610 (mod 618475290624), clock 36, endpoint 9552898883 + 10460353203 z. -/
def route786 : Chain :=
  ⟨⟨564821454610, 618475290624⟩, 36, [], 36⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564821454610 618475290624 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 479573 (mod 524288): B = 565727424274 (mod 618475290624), clock 36, endpoint 3189407222 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨565727424274, 618475290624⟩, 36, [], 36⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565727424274 618475290624 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 479827 (mod 524288): B = 566027054866 (mod 618475290624), clock 36, endpoint 118188758 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨566027054866, 618475290624⟩, 36, [], 36⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566027054866 618475290624 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 480825 (mod 524288): B = 567204343570 (mod 618475290624), clock 36, endpoint 1065911222 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨567204343570, 618475290624⟩, 36, [], 36⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567204343570 618475290624 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 481017 (mod 524288): B = 567430835986 (mod 618475290624), clock 36, endpoint 3199010564 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨567430835986, 618475290624⟩, 36, [], 36⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567430835986 618475290624 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 481641 (mod 524288): B = 568166936338 (mod 618475290624), clock 36, endpoint 355906721 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨568166936338, 618475290624⟩, 36, [], 36⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568166936338 618475290624 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 482583 (mod 524288): B = 569278164754 (mod 618475290624), clock 36, endpoint 356602808 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨569278164754, 618475290624⟩, 36, [], 36⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569278164754 618475290624 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 482907 (mod 524288): B = 569660370706 (mod 618475290624), clock 36, endpoint 3211580036 + 3486784401 z. -/
def route793 : Chain :=
  ⟨⟨569660370706, 618475290624⟩, 36, [], 36⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569660370706 618475290624 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 482995 (mod 524288): B = 569764179730 (mod 618475290624), clock 36, endpoint 118969085 + 129140163 z. -/
def route794 : Chain :=
  ⟨⟨569764179730, 618475290624⟩, 36, [], 36⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569764179730 618475290624 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 483211 (mod 524288): B = 570018983698 (mod 618475290624), clock 36, endpoint 357066866 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨570018983698, 618475290624⟩, 36, [], 36⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570018983698 618475290624 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 483939 (mod 524288): B = 570877767442 (mod 618475290624), clock 36, endpoint 3218443364 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨570877767442, 618475290624⟩, 36, [], 36⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570877767442 618475290624 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 486307 (mod 524288): B = 573671173906 (mod 618475290624), clock 36, endpoint 3234191780 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨573671173906, 618475290624⟩, 36, [], 36⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573671173906 618475290624 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 486579 (mod 524288): B = 573992038162 (mod 618475290624), clock 36, endpoint 359555636 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨573992038162, 618475290624⟩, 36, [], 36⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573992038162 618475290624 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 486973 (mod 524288): B = 574456819474 (mod 618475290624), clock 36, endpoint 3238621022 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨574456819474, 618475290624⟩, 36, [], 36⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574456819474 618475290624 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 488539 (mod 524288): B = 576304148242 (mod 618475290624), clock 36, endpoint 361003970 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨576304148242, 618475290624⟩, 36, [], 36⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576304148242 618475290624 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 489483 (mod 524288): B = 577417735954 (mod 618475290624), clock 36, endpoint 1085104604 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨577417735954, 618475290624⟩, 36, [], 36⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577417735954 618475290624 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 490546 (mod 524288): B = 578671701778 (mod 618475290624), clock 36, endpoint 362487035 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨578671701778, 618475290624⟩, 36, [], 36⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578671701778 618475290624 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 490773 (mod 524288): B = 578939481874 (mod 618475290624), clock 36, endpoint 9791678918 + 10460353203 z. -/
def route803 : Chain :=
  ⟨⟨578939481874, 618475290624⟩, 36, [], 36⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578939481874 618475290624 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 491757 (mod 524288): B = 580100255506 (mod 618475290624), clock 36, endpoint 1090145693 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨580100255506, 618475290624⟩, 36, [], 36⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580100255506 618475290624 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 493097 (mod 524288): B = 581680983826 (mod 618475290624), clock 36, endpoint 3279348767 + 3486784401 z. -/
def route805 : Chain :=
  ⟨⟨581680983826, 618475290624⟩, 36, [], 36⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581680983826 618475290624 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 494091 (mod 524288): B = 582853553938 (mod 618475290624), clock 36, endpoint 1095319793 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨582853553938, 618475290624⟩, 36, [], 36⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582853553938 618475290624 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 494495 (mod 524288): B = 583330131730 (mod 618475290624), clock 36, endpoint 365405132 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨583330131730, 618475290624⟩, 36, [], 36⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583330131730 618475290624 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 496407 (mod 524288): B = 585585618706 (mod 618475290624), clock 36, endpoint 366817997 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨585585618706, 618475290624⟩, 36, [], 36⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585585618706 618475290624 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 497714 (mod 524288): B = 587127418642 (mod 618475290624), clock 36, endpoint 122594600 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨587127418642, 618475290624⟩, 36, [], 36⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587127418642 618475290624 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 498604 (mod 524288): B = 588177305362 (mod 618475290624), clock 36, endpoint 1105324382 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨588177305362, 618475290624⟩, 36, [], 36⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588177305362 618475290624 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 499435 (mod 524288): B = 589157592850 (mod 618475290624), clock 36, endpoint 1107166574 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨589157592850, 618475290624⟩, 36, [], 36⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589157592850 618475290624 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 501531 (mod 524288): B = 591630135058 (mod 618475290624), clock 36, endpoint 1111813067 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨591630135058, 618475290624⟩, 36, [], 36⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591630135058 618475290624 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 501747 (mod 524288): B = 591884939026 (mod 618475290624), clock 36, endpoint 1112291903 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨591884939026, 618475290624⟩, 36, [], 36⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591884939026 618475290624 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 503770 (mod 524288): B = 594271366930 (mod 618475290624), clock 36, endpoint 3350329697 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨594271366930, 618475290624⟩, 36, [], 36⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594271366930 618475290624 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 504114 (mod 524288): B = 594677165842 (mod 618475290624), clock 36, endpoint 372513053 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨594677165842, 618475290624⟩, 36, [], 36⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594677165842 618475290624 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 504909 (mod 524288): B = 595614986002 (mod 618475290624), clock 36, endpoint 1119301544 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨595614986002, 618475290624⟩, 36, [], 36⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595614986002 618475290624 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 505094 (mod 524288): B = 595833220882 (mod 618475290624), clock 36, endpoint 373237220 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨595833220882, 618475290624⟩, 36, [], 36⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595833220882 618475290624 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 505545 (mod 524288): B = 596365242130 (mod 618475290624), clock 36, endpoint 3362134358 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨596365242130, 618475290624⟩, 36, [], 36⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596365242130 618475290624 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 506453 (mod 524288): B = 597436362514 (mod 618475290624), clock 36, endpoint 10104519071 + 10460353203 z. -/
def route819 : Chain :=
  ⟨⟨597436362514, 618475290624⟩, 36, [], 36⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597436362514 618475290624 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 508325 (mod 524288): B = 599644663570 (mod 618475290624), clock 36, endpoint 3380622785 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨599644663570, 618475290624⟩, 36, [], 36⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599644663570 618475290624 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 508683 (mod 524288): B = 600066977554 (mod 618475290624), clock 36, endpoint 1127667890 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨600066977554, 618475290624⟩, 36, [], 36⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600066977554 618475290624 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 508819 (mod 524288): B = 600227409682 (mod 618475290624), clock 36, endpoint 3383908139 + 3486784401 z. -/
def route822 : Chain :=
  ⟨⟨600227409682, 618475290624⟩, 36, [], 36⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600227409682 618475290624 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 509019 (mod 524288): B = 600463339282 (mod 618475290624), clock 36, endpoint 1128412748 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨600463339282, 618475290624⟩, 36, [], 36⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600463339282 618475290624 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 509349 (mod 524288): B = 600852623122 (mod 618475290624), clock 36, endpoint 1129144304 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨600852623122, 618475290624⟩, 36, [], 36⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600852623122 618475290624 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 509356 (mod 524288): B = 600860880658 (mod 618475290624), clock 36, endpoint 376386608 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨600860880658, 618475290624⟩, 36, [], 36⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600860880658 618475290624 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 509442 (mod 524288): B = 600962330386 (mod 618475290624), clock 36, endpoint 376450157 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨600962330386, 618475290624⟩, 36, [], 36⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600962330386 618475290624 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 510218 (mod 524288): B = 601877737234 (mod 618475290624), clock 36, endpoint 1131070736 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨601877737234, 618475290624⟩, 36, [], 36⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601877737234 618475290624 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 510441 (mod 524288): B = 602140798738 (mod 618475290624), clock 36, endpoint 377188364 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨602140798738, 618475290624⟩, 36, [], 36⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602140798738 618475290624 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 511014 (mod 524288): B = 602816737042 (mod 618475290624), clock 36, endpoint 1132835339 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨602816737042, 618475290624⟩, 36, [], 36⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602816737042 618475290624 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 511426 (mod 524288): B = 603302752018 (mod 618475290624), clock 36, endpoint 1133748677 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨603302752018, 618475290624⟩, 36, [], 36⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603302752018 618475290624 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 512178 (mod 524288): B = 604189847314 (mod 618475290624), clock 36, endpoint 10218741644 + 10460353203 z. -/
def route831 : Chain :=
  ⟨⟨604189847314, 618475290624⟩, 36, [], 36⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604189847314 618475290624 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 512333 (mod 524288): B = 604372692754 (mod 618475290624), clock 36, endpoint 3407278043 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨604372692754, 618475290624⟩, 36, [], 36⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604372692754 618475290624 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 512691 (mod 524288): B = 604795006738 (mod 618475290624), clock 36, endpoint 1136552978 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨604795006738, 618475290624⟩, 36, [], 36⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604795006738 618475290624 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 513001 (mod 524288): B = 605160697618 (mod 618475290624), clock 36, endpoint 3411720587 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨605160697618, 618475290624⟩, 36, [], 36⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605160697618 618475290624 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 514290 (mod 524288): B = 606681263890 (mod 618475290624), clock 36, endpoint 1140097700 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨606681263890, 618475290624⟩, 36, [], 36⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606681263890 618475290624 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 515436 (mod 524288): B = 608033140498 (mod 618475290624), clock 36, endpoint 380879399 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨608033140498, 618475290624⟩, 36, [], 36⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608033140498 618475290624 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 515497 (mod 524288): B = 608105099026 (mod 618475290624), clock 36, endpoint 3428320268 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨608105099026, 618475290624⟩, 36, [], 36⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608105099026 618475290624 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 516331 (mod 524288): B = 609088925458 (mod 618475290624), clock 36, endpoint 3433866797 + 3486784401 z. -/
def route838 : Chain :=
  ⟨⟨609088925458, 618475290624⟩, 36, [], 36⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609088925458 618475290624 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 516434 (mod 524288): B = 609210429202 (mod 618475290624), clock 36, endpoint 1144850600 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨609210429202, 618475290624⟩, 36, [], 36⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609210429202 618475290624 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 516435 (mod 524288): B = 609211608850 (mod 618475290624), clock 36, endpoint 381617606 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨609211608850, 618475290624⟩, 36, [], 36⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609211608850 618475290624 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 516459 (mod 524288): B = 609239920402 (mod 618475290624), clock 36, endpoint 1144906022 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨609239920402, 618475290624⟩, 36, [], 36⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609239920402 618475290624 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 516637 (mod 524288): B = 609449897746 (mod 618475290624), clock 36, endpoint 1145300618 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨609449897746, 618475290624⟩, 36, [], 36⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609449897746 618475290624 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 516745 (mod 524288): B = 609577299730 (mod 618475290624), clock 36, endpoint 10309860326 + 10460353203 z. -/
def route843 : Chain :=
  ⟨⟨609577299730, 618475290624⟩, 36, [], 36⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609577299730 618475290624 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 516978 (mod 524288): B = 609852157714 (mod 618475290624), clock 36, endpoint 3438169679 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨609852157714, 618475290624⟩, 36, [], 36⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609852157714 618475290624 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 517969 (mod 524288): B = 611021188882 (mod 618475290624), clock 36, endpoint 1148253446 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨611021188882, 618475290624⟩, 36, [], 36⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611021188882 618475290624 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 518310 (mod 524288): B = 611423448850 (mod 618475290624), clock 36, endpoint 3447028163 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨611423448850, 618475290624⟩, 36, [], 36⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611423448850 618475290624 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 518394 (mod 524288): B = 611522539282 (mod 618475290624), clock 36, endpoint 1149195602 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨611522539282, 618475290624⟩, 36, [], 36⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611522539282 618475290624 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 518438 (mod 524288): B = 611574443794 (mod 618475290624), clock 36, endpoint 1149293144 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨611574443794, 618475290624⟩, 36, [], 36⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611574443794 618475290624 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 520713 (mod 524288): B = 614258142994 (mod 618475290624), clock 36, endpoint 3463009346 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨614258142994, 618475290624⟩, 36, [], 36⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614258142994 618475290624 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 521245 (mod 524288): B = 614885715730 (mod 618475290624), clock 36, endpoint 1155515807 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨614885715730, 618475290624⟩, 36, [], 36⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614885715730 618475290624 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 521435 (mod 524288): B = 615109848850 (mod 618475290624), clock 36, endpoint 1155937007 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨615109848850, 618475290624⟩, 36, [], 36⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615109848850 618475290624 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 522334 (mod 524288): B = 616170352402 (mod 618475290624), clock 36, endpoint 385976648 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨616170352402, 618475290624⟩, 36, [], 36⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616170352402 618475290624 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 522581 (mod 524288): B = 616461725458 (mod 618475290624), clock 36, endpoint 3475432505 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨616461725458, 618475290624⟩, 36, [], 36⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616461725458 618475290624 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 522715 (mod 524288): B = 616619798290 (mod 618475290624), clock 36, endpoint 3476323676 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨616619798290, 618475290624⟩, 36, [], 36⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616619798290 618475290624 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 523266 (mod 524288): B = 617269784338 (mod 618475290624), clock 36, endpoint 386665346 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨617269784338, 618475290624⟩, 36, [], 36⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617269784338 618475290624 :=
  path (face J) hinv route855 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth19
