import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 19: 1491 merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13,
UnifiedMergedRow3Depth14, UnifiedMergedRow3Depth15,
UnifiedMergedRow3Depth16, UnifiedMergedRow3Depth17 n-c6aa598ae9,
UnifiedMergedRow3Depth18 n-5b58a1ae18); these are the
minimal equal-clock merged classes at depth 19, excluding largest
subclasses:
n = 340, 676, 1419, 2313, 2655, 2855, 3147, 3197, 3407, 3559, 4406, 4540, 4663, 4679, 6289, 6471, 7527, 7756, 7917, 8124, 8827, 8831, 9993, 10091, 10292, 10380, 10383, 11075, 11455, 11520, 12017, 12913, 12941, 13121, 13788, 14187, 14197, 14292, 14596, 14683, 14976, 16052, 16263, 16629, 16743, 17616, 18164, 18707, 19371, 19391, 19953, 20028, 20161, 20487, 20491, 20705, 21167, 21179, 21323, 21521, 21712, 22404, 22580, 22596, 23211, 23441, 24383, 24491, 24701, 24811, 25227, 25524, 25623, 25991, 27307, 27716, 29427, 29905, 30019, 30532, 31131, 31799, 31884, 32079, 32179, 32308, 32327, 32711, 32947, 32959, 33053, 33244, 33460, 33545, 33596, 33607, 33631, 34729, 34975, 35011, 35229, 35337, 36308, 36783, 37259, 37919, 38016, 38268, 38743, 39332, 39723, 40407, 40427, 41140, 42015, 42044, 42327, 42812, 43025, 43335, 43652, 43793, 44173, 44395, 44980, 45071, 45109, 45591, 45631, 46697, 47044, 47255, 47345, 47696, 48001, 48596, 49076, 49292, 49793, 50871, 50929, 52843, 53044, 53131, 53185, 53611, 53889, 54100, 54109, 54299, 54647, 55164, 55327, 55847, 56071, 56487, 56498, 57355, 58001, 58047, 59095, 59332, 59855, 60275, 60433, 60578, 60836, 61279, 61531, 61604, 61663, 61683, 61911, 62095, 62196, 62530, 62644, 62833, 62859, 62929, 63159, 63471, 64267, 64867, 66335, 67083, 67771, 67915, 68581, 68771, 68887, 69037, 69199, 69362, 69504, 70033, 71426, 72215, 72815, 73345, 73553, 73557, 73936, 74023, 74583, 74635, 74689, 75247, 75555, 76049, 76401, 76587, 76668, 77083, 77191, 77511, 78169, 78244, 78623, 78977, 80137, 80188, 81073, 81233, 81378, 81986, 82548, 83527, 83729, 83753, 83975, 84028, 84849, 84879, 85335, 85617, 86539, 86987, 86999, 87029, 87111, 87732, 87789, 88004, 88151, 88636, 88719, 88989, 89169, 89908, 90375, 90551, 90635, 90765, 90987, 91511, 91755, 92097, 92119, 92203, 92476, 92795, 93327, 93355, 93764, 93813, 93860, 94231, 95164, 95591, 96043, 96245, 96316, 96340, 96373, 96591, 96617, 97815, 97831, 97969, 99207, 100119, 100139, 100891, 100939, 101007, 101023, 101540, 101795, 101972, 102528, 102660, 102737, 102791, 103040, 103428, 103556, 104639, 104668, 105343, 105392, 105535, 105607, 106143, 106523, 106683, 106887, 106980, 107152, 107275, 107599, 107843, 107951, 108959, 109175, 109940, 109969, 110155, 110225, 110587, 111248, 111272, 112004, 112252, 112479, 113951, 113983, 114059, 114143, 114304, 114876, 115010, 115068, 115124, 115332, 115780, 116063, 117311, 117975, 119367, 119473, 119606, 119987, 120687, 120843, 121476, 121995, 122279, 122513, 122812, 122993, 123455, 123855, 124455, 125007, 125447, 125471, 125825, 125876, 126208, 126351, 126579, 126644, 126780, 126795, 126833, 126837, 126951, 127243, 129659, 130119, 130728, 131115, 131441, 132137, 132459, 132687, 132831, 132903, 132935, 133655, 134125, 134353, 134639, 134711, 135248, 135281, 135403, 135647, 135879, 136053, 136332, 136354, 136380, 137345, 137759, 137969, 138221, 139031, 139121, 139239, 139499, 139507, 140261, 140439, 140623, 140753, 141657, 142599, 142612, 143551, 143668, 144052, 144644, 145180, 145415, 146160, 146695, 147473, 147635, 148148, 148167, 148319, 148348, 149633, 149639, 150349, 150404, 150477, 150537, 151381, 152383, 152477, 152516, 152583, 152651, 152693, 152727, 152811, 153856, 153873, 153924, 153943, 154191, 154839, 155057, 155732, 156683, 156932, 157404, 157681, 157711, 157873, 158605, 158763, 159071, 159147, 159876, 159884, 160343, 161468, 161855, 161887, 162315, 162372, 162855, 163477, 163644, 163729, 163752, 163819, 163980, 164807, 164948, 164951, 165284, 165617, 165969, 166212, 166431, 166660, 166733, 166927, 167405, 167812, 169585, 169716, 169767, 169791, 170708, 171025, 171684, 171855, 172149, 172503, 173218, 173524, 173981, 174417, 174567, 174759, 174885, 175093, 175121, 175492, 176107, 176245, 176839, 177471, 177792, 178257, 178305, 178405, 178953, 178976, 179137, 179173, 179185, 179279, 179332, 179467, 179495, 180247, 181311, 182283, 183216, 183419, 183428, 183563, 183663, 183780, 184027, 184145, 185223, 185407, 185908, 186564, 186975, 187024, 187260, 187339, 187396, 187399, 188214, 188241, 188836, 188909, 189367, 189581, 191153, 191540, 191711, 192095, 192199, 192477, 192932, 193447, 193519, 193665, 194207, 194587, 196015, 196068, 196079, 196251, 196263, 196471, 196548, 196615, 196996, 197519, 198507, 198527, 198727, 198951, 198975, 199837, 200564, 200867, 201455, 201540, 201551, 201553, 201972, 202324, 202689, 202819, 202922, 203047, 203323, 203551, 203627, 204273, 204363, 205127, 205351, 205851, 206443, 206449, 206453, 206785, 207195, 207927, 208060, 208080, 209651, 209717, 209735, 209963, 211305, 211383, 211435, 211543, 211627, 211980, 212561, 213329, 213547, 213655, 213997, 214023, 214225, 214901, 215669, 215687, 215772, 215843, 215844, 216204, 216477, 216772, 217404, 218191, 218327, 218447, 219981, 220732, 221371, 222084, 222228, 222275, 222491, 222788, 222955, 223471, 223607, 223863, 224017, 224063, 224207, 224260, 224279, 225339, 225545, 225757, 226081, 226327, 226767, 226855, 227147, 227345, 227467, 227650, 227679, 227780, 228060, 228575, 229012, 230065, 230315, 230372, 230383, 230943, 230987, 233131, 233255, 233396, 233483, 234159, 235215, 235243, 235595, 235599, 237012, 237143, 237175, 237321, 237627, 238063, 238303, 238516, 239127, 239695, 239959, 240257, 240864, 241239, 241332, 241552, 241828, 241951, 243275, 244407, 245156, 245300, 245775, 245803, 246239, 246972, 249028, 249425, 249476, 249609, 250257, 250513, 250519, 250865, 251227, 251455, 251871, 252327, 253015, 253045, 253347, 253719, 254063, 254516, 254619, 254672, 254785, 256089, 256327, 256555, 256732, 257063, 257476, 257759, 258207, 258239, 258393, 258516, 259009, 259234, 259359, 259371, 259458, 259799, 260209, 260228, 260471, 260996, 261855, 262023, 262207, 262540, 262975, 263537, 263915, 264167, 264335, 264471, 264514, 264687, 265276, 265876, 265967, 266213, 266868, 266907, 267039, 267153, 267236, 267639, 268619, 269095, 269339, 269967, 269975, 270409, 271158, 271233, 271579, 272092, 272479, 272949, 273615, 274071, 274372, 274727, 274850, 274955, 274975, 276392, 276643, 277871, 278020, 278281, 278404, 279733, 279767, 279796, 280075, 280260, 280383, 280892, 281927, 281940, 282500, 282692, 283087, 283575, 283991, 284215, 284459, 284479, 284743, 285469, 285583, 286003, 286023, 286039, 286849, 286935, 287191, 287471, 288543, 289191, 289195, 289579, 289777, 291140, 291691, 291711, 291892, 292063, 292079, 292387, 292807, 293641, 293699, 293861, 293871, 294050, 294468, 294517, 294528, 294695, 295307, 295579, 295991, 297105, 297799, 297943, 298171, 298919, 298971, 299979, 300503, 300612, 301035, 301948, 302089, 302396, 302543, 302567, 302737, 304041, 304269, 304564, 305314, 305345, 305474, 305931, 306207, 306639, 306855, 307083, 307979, 308081, 308919, 309195, 310023, 310459, 310939, 311057, 311843, 312487, 312576, 312951, 312976, 313256, 313507, 313631, 313695, 313775, 314335, 314964, 315649, 316597, 316835, 317047, 317263, 317324, 317679, 318375, 318823, 319264, 319568, 319975, 320260, 320669, 321751, 322471, 323345, 323697, 323727, 324039, 325163, 325892, 326059, 326580, 326852, 327655, 327903, 328017, 328427, 328775, 328868, 329540, 329711, 330823, 330847, 330967, 332496, 332879, 333079, 333212, 333535, 333679, 333975, 334211, 334363, 334646, 335039, 335787, 335903, 336847, 337179, 337297, 338151, 339012, 339435, 339479, 339787, 340233, 340643, 340813, 341072, 341156, 341186, 342895, 343135, 343165, 343723, 344084, 344151, 344321, 344455, 344753, 344892, 345201, 345295, 345583, 345895, 346063, 346332, 346435, 346752, 346948, 347327, 347777, 348027, 348375, 348816, 349159, 349355, 349585, 349777, 349940, 350039, 350348, 351623, 352017, 352413, 352543, 352679, 352799, 353503, 354216, 354628, 355243, 355311, 355552, 355691, 355703, 356132, 356843, 357727, 358468, 358559, 358663, 358747, 359040, 359339, 359739, 359775, 360072, 360129, 360367, 360565, 360927, 361119, 361147, 361489, 361660, 362555, 362564, 362951, 364523, 364673, 364724, 365276, 365577, 365628, 365685, 365981, 366475, 366673, 367087, 367588, 367748, 367881, 368435, 369315, 369535, 369567, 369727, 369828, 369951, 369963, 369986, 370268, 371099, 371508, 371807, 371840, 372459, 372868, 373021, 373172, 373188, 374047, 374239, 374247, 374429, 374847, 374951, 375684, 375789, 376132, 376279, 377012, 377479, 377663, 378257, 378748, 378995, 379300, 379345, 379652, 380375, 383420, 383439, 383820, 384207, 384263, 384484, 385161, 385167, 385921, 386027, 386075, 387167, 387367, 387697, 387949, 388043, 388177, 388487, 388519, 388868, 388935, 389547, 389595, 390400, 390801, 391003, 391036, 392159, 392400, 392465, 392487, 392693, 393153, 394151, 394805, 394823, 395531, 395789, 395808, 396788, 396940, 396996, 397453, 398015, 398325, 398487, 399523, 400413, 401220, 402065, 402163, 403028, 403343, 403415, 403691, 403724, 403796, 404123, 404231, 404465, 404532, 404703, 404803, 404817, 405988, 406511, 406603, 407967, 408081, 408433, 408814, 410276, 411115, 411179, 411259, 411819, 412235, 412340, 413133, 413159, 413426, 413904, 414119, 414447, 414731, 415264, 415623, 416529, 416681, 417091, 417105, 417301, 417335, 417439, 418043, 418728, 419175, 419247, 420375, 420535, 421131, 421543, 421553, 421772, 421820, 422263, 422871, 423775, 424577, 424911, 425340, 425355, 425387, 425892, 426043, 426225, 426244, 426577, 426967, 427757, 427851, 427855, 427915, 428052, 428331, 428612, 428679, 429469, 430363, 430567, 430855, 431019, 431312, 431951, 432229, 432263, 432501, 433291, 433387, 433571, 433588, 433841, 434339, 434340, 434663, 434855, 436691, 436895, 437103, 437205, 437713, 437896, 438133, 438299, 438460, 438685, 438916, 439364, 439745, 440132, 440619, 440630, 440895, 440991, 441572, 441805, 442769, 443100, 444388, 444397, 445012, 445263, 445271, 445763, 445844, 446175, 446195, 446529, 446643, 447547, 448866, 449031, 449935, 450001, 450015, 450027, 450283, 450587, 450748, 450833, 450905, 450987, 451295, 451382, 451615, 451778, 452433, 452775, 453545, 453749, 454111, 454545, 454852, 454907, 455211, 455307, 455899, 456043, 456271, 457143, 457259, 457300, 457540, 458391, 458411, 458603, 459303, 459553, 459857, 460343, 460932, 461123, 461181, 461636, 462204, 462219, 462911, 463121, 463489, 463511, 463709, 463727, 464577, 464625, 464916, 465175, 465319, 465553, 465773, 465995, 466376, 466527, 466547, 467028, 467051, 467231, 467394, 467435, 468145, 468559, 468644, 468827, 469007, 469291, 469899, 470485, 471199, 471531, 471723, 473463, 474764, 475547, 476015, 476061, 476247, 477639, 477668, 478268, 478637, 478673, 478773, 478807, 479105, 479325, 479647, 480009, 480415, 480932, 481261, 481265, 481947, 481975, 482129, 482313, 482959, 483780, 484183, 484480, 484651, 484887, 485538, 485652, 485794, 485899, 485905, 485975, 486638, 487040, 487764, 487876, 488349, 488391, 489643, 490055, 490637, 490959, 491037, 491207, 491793, 492175, 492596, 493364, 493492, 493500, 493553, 493939, 494033, 494396, 494505, 494604, 496079, 496523, 496565, 497803, 498230, 498647, 498677, 498769, 498875, 498895, 499076, 501055, 501188, 501367, 501436, 501644, 501940, 502187, 503391, 503716, 503887, 505009, 505268, 505451, 505860, 506517, 506791, 506811, 506903, 507153, 507373, 507524, 507655, 507911, 508815, 509503, 509604, 510103, 510631, 510883, 511364, 511412, 511831, 511911, 512272, 513111, 513343, 514466, 514515, 514661, 514727, 514923, 514943, 515118, 515407, 515637, 516580, 517569, 517749, 517791, 518323, 518352, 518559, 518676, 518695, 519007, 519223, 519284, 519307, 519513, 519599, 519919, 519943, 520055, 520159, 520379, 521031, 521073, 521259, 521344, 521783, 522243, 522653, 522839, 522847, 522871, 523547, 523591, 523915, 524215 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1491/524288 of row parameter,
pairwise disjoint, disjoint from depth <= 18 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (excluded largest
subclasses: 256499). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth19
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 340 (mod 524288): B = 1570834 (mod 2415919104), clock 28, endpoint 251903 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨1570834, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570834 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 676 (mod 524288): B = 3119122 (mod 2415919104), clock 28, endpoint 55577 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨3119122, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119122 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1419 (mod 524288): B = 6542866 (mod 2415919104), clock 28, endpoint 349742 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨6542866, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6542866 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2313 (mod 524288): B = 10662418 (mod 2415919104), clock 28, endpoint 189983 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨10662418, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10662418 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2655 (mod 524288): B = 12238354 (mod 2415919104), clock 28, endpoint 218063 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨12238354, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12238354 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2855 (mod 524288): B = 13159954 (mod 2415919104), clock 28, endpoint 703451 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨13159954, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13159954 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3147 (mod 524288): B = 14505490 (mod 2415919104), clock 28, endpoint 2326124 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨14505490, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14505490 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3197 (mod 524288): B = 14735890 (mod 2415919104), clock 28, endpoint 787691 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨14735890, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14735890 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3407 (mod 524288): B = 15703570 (mod 2415919104), clock 28, endpoint 93269 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨15703570, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15703570 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3559 (mod 524288): B = 16403986 (mod 2415919104), clock 28, endpoint 292286 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨16403986, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16403986 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4406 (mod 524288): B = 20306962 (mod 2415919104), clock 28, endpoint 361829 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨20306962, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20306962 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4540 (mod 524288): B = 20924434 (mod 2415919104), clock 28, endpoint 1118492 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨20924434, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20924434 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4663 (mod 524288): B = 21491218 (mod 2415919104), clock 28, endpoint 1148789 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨21491218, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21491218 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4679 (mod 524288): B = 21564946 (mod 2415919104), clock 28, endpoint 1152731 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨21564946, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21564946 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6289 (mod 524288): B = 28983826 (mod 2415919104), clock 28, endpoint 172145 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨28983826, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28983826 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6471 (mod 524288): B = 29822482 (mod 2415919104), clock 28, endpoint 1594127 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨29822482, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29822482 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7527 (mod 524288): B = 34688530 (mod 2415919104), clock 28, endpoint 1854236 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨34688530, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34688530 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7756 (mod 524288): B = 35743762 (mod 2415919104), clock 28, endpoint 212294 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨35743762, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35743762 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7917 (mod 524288): B = 36485650 (mod 2415919104), clock 28, endpoint 1950299 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨36485650, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36485650 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8124 (mod 524288): B = 37439506 (mod 2415919104), clock 28, endpoint 2001287 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨37439506, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37439506 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8827 (mod 524288): B = 40678930 (mod 2415919104), clock 28, endpoint 6523337 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨40678930, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40678930 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8831 (mod 524288): B = 40697362 (mod 2415919104), clock 28, endpoint 241715 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨40697362, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40697362 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 9993 (mod 524288): B = 46051858 (mod 2415919104), clock 28, endpoint 7384952 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨46051858, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46051858 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 10091 (mod 524288): B = 46503442 (mod 2415919104), clock 28, endpoint 7457366 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨46503442, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46503442 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 10292 (mod 524288): B = 47429650 (mod 2415919104), clock 28, endpoint 7605893 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨47429650, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47429650 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 10380 (mod 524288): B = 47835154 (mod 2415919104), clock 28, endpoint 2556974 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨47835154, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47835154 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 10383 (mod 524288): B = 47848978 (mod 2415919104), clock 28, endpoint 23019410 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨47848978, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47848978 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 11075 (mod 524288): B = 51037714 (mod 2415919104), clock 28, endpoint 2728163 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨51037714, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51037714 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 11455 (mod 524288): B = 52788754 (mod 2415919104), clock 28, endpoint 2821763 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨52788754, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52788754 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 11520 (mod 524288): B = 53088274 (mod 2415919104), clock 28, endpoint 2837774 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨53088274, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53088274 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 12017 (mod 524288): B = 55378450 (mod 2415919104), clock 28, endpoint 2960192 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨55378450, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55378450 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 12913 (mod 524288): B = 59507218 (mod 2415919104), clock 28, endpoint 28628012 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨59507218, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59507218 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 12941 (mod 524288): B = 59636242 (mod 2415919104), clock 28, endpoint 1062596 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨59636242, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59636242 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 13121 (mod 524288): B = 60465682 (mod 2415919104), clock 28, endpoint 3232124 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨60465682, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60465682 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 13788 (mod 524288): B = 63539218 (mod 2415919104), clock 28, endpoint 1132139 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨63539218, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63539218 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 14187 (mod 524288): B = 65377810 (mod 2415919104), clock 28, endpoint 1164899 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨65377810, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65377810 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 14197 (mod 524288): B = 65423890 (mod 2415919104), clock 28, endpoint 3497159 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨65423890, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65423890 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 14292 (mod 524288): B = 65861650 (mod 2415919104), clock 28, endpoint 3520559 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨65861650, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65861650 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 14596 (mod 524288): B = 67262482 (mod 2415919104), clock 28, endpoint 3595439 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨67262482, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67262482 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 14683 (mod 524288): B = 67663378 (mod 2415919104), clock 28, endpoint 1205624 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨67663378, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67663378 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 14976 (mod 524288): B = 69013522 (mod 2415919104), clock 28, endpoint 1229681 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨69013522, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69013522 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 16052 (mod 524288): B = 73971730 (mod 2415919104), clock 28, endpoint 1318025 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨73971730, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73971730 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 16263 (mod 524288): B = 74944018 (mod 2415919104), clock 28, endpoint 36054416 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨74944018, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74944018 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 16629 (mod 524288): B = 76630546 (mod 2415919104), clock 28, endpoint 12288593 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨76630546, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76630546 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 16743 (mod 524288): B = 77155858 (mod 2415919104), clock 28, endpoint 12372833 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨77155858, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77155858 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 17616 (mod 524288): B = 81178642 (mod 2415919104), clock 28, endpoint 13017935 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨81178642, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81178642 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 18164 (mod 524288): B = 83703826 (mod 2415919104), clock 28, endpoint 497144 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨83703826, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83703826 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 18707 (mod 524288): B = 86205970 (mod 2415919104), clock 28, endpoint 1536014 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨86205970, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86205970 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 19371 (mod 524288): B = 89265682 (mod 2415919104), clock 28, endpoint 4771595 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨89265682, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89265682 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 19391 (mod 524288): B = 89357842 (mod 2415919104), clock 28, endpoint 1592174 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨89357842, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89357842 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 19953 (mod 524288): B = 91947538 (mod 2415919104), clock 28, endpoint 1638317 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨91947538, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91947538 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 20028 (mod 524288): B = 92293138 (mod 2415919104), clock 28, endpoint 4933424 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨92293138, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92293138 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 20161 (mod 524288): B = 92906002 (mod 2415919104), clock 28, endpoint 4966184 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨92906002, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92906002 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 20487 (mod 524288): B = 94408210 (mod 2415919104), clock 28, endpoint 45418340 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨94408210, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94408210 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 20491 (mod 524288): B = 94426642 (mod 2415919104), clock 28, endpoint 15142403 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨94426642, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94426642 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 20705 (mod 524288): B = 95412754 (mod 2415919104), clock 28, endpoint 566687 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨95412754, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95412754 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 21167 (mod 524288): B = 97541650 (mod 2415919104), clock 28, endpoint 15641930 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨97541650, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97541650 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 21179 (mod 524288): B = 97596946 (mod 2415919104), clock 28, endpoint 5216933 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨97596946, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97596946 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 21323 (mod 524288): B = 98260498 (mod 2415919104), clock 28, endpoint 5252402 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨98260498, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98260498 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 21521 (mod 524288): B = 99172882 (mod 2415919104), clock 28, endpoint 5301173 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨99172882, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99172882 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 21712 (mod 524288): B = 100053010 (mod 2415919104), clock 28, endpoint 1782740 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨100053010, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100053010 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 22404 (mod 524288): B = 103241746 (mod 2415919104), clock 28, endpoint 1839557 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨103241746, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103241746 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 22580 (mod 524288): B = 104052754 (mod 2415919104), clock 28, endpoint 50058182 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨104052754, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104052754 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 22596 (mod 524288): B = 104126482 (mod 2415919104), clock 28, endpoint 5565962 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨104126482, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104126482 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 23211 (mod 524288): B = 106960402 (mod 2415919104), clock 28, endpoint 17152337 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨106960402, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106960402 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 23441 (mod 524288): B = 108020242 (mod 2415919104), clock 28, endpoint 641567 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨108020242, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108020242 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 24383 (mod 524288): B = 112360978 (mod 2415919104), clock 28, endpoint 2002043 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨112360978, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112360978 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 24491 (mod 524288): B = 112858642 (mod 2415919104), clock 28, endpoint 6032729 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨112858642, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112858642 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 24701 (mod 524288): B = 113826322 (mod 2415919104), clock 28, endpoint 2028152 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨113826322, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113826322 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 24811 (mod 524288): B = 114333202 (mod 2415919104), clock 28, endpoint 6111551 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨114333202, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114333202 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 25227 (mod 524288): B = 116250130 (mod 2415919104), clock 28, endpoint 18642050 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨116250130, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116250130 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 25524 (mod 524288): B = 117618706 (mod 2415919104), clock 28, endpoint 18861518 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨117618706, 2415919104⟩, 28, [], 28⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117618706 2415919104 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 25623 (mod 524288): B = 118074898 (mod 2415919104), clock 28, endpoint 6311558 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨118074898, 2415919104⟩, 28, [], 28⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118074898 2415919104 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 25991 (mod 524288): B = 119770642 (mod 2415919104), clock 28, endpoint 19206605 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨119770642, 2415919104⟩, 28, [], 28⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119770642 2415919104 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 27307 (mod 524288): B = 125834770 (mod 2415919104), clock 28, endpoint 2242118 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨125834770, 2415919104⟩, 28, [], 28⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125834770 2415919104 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 27716 (mod 524288): B = 127719442 (mod 2415919104), clock 28, endpoint 6827096 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨127719442, 2415919104⟩, 28, [], 28⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127719442 2415919104 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 29427 (mod 524288): B = 135603730 (mod 2415919104), clock 28, endpoint 805394 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨135603730, 2415919104⟩, 28, [], 28⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135603730 2415919104 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 29905 (mod 524288): B = 137806354 (mod 2415919104), clock 28, endpoint 2455427 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨137806354, 2415919104⟩, 28, [], 28⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137806354 2415919104 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 30019 (mod 524288): B = 138331666 (mod 2415919104), clock 28, endpoint 2464787 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨138331666, 2415919104⟩, 28, [], 28⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138331666 2415919104 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 30532 (mod 524288): B = 140695570 (mod 2415919104), clock 28, endpoint 2506907 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨140695570, 2415919104⟩, 28, [], 28⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140695570 2415919104 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 31131 (mod 524288): B = 143455762 (mod 2415919104), clock 28, endpoint 7668263 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨143455762, 2415919104⟩, 28, [], 28⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143455762 2415919104 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 31799 (mod 524288): B = 146533906 (mod 2415919104), clock 28, endpoint 70495211 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨146533906, 2415919104⟩, 28, [], 28⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146533906 2415919104 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 31884 (mod 524288): B = 146925586 (mod 2415919104), clock 28, endpoint 2617913 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨146925586, 2415919104⟩, 28, [], 28⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146925586 2415919104 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 32079 (mod 524288): B = 147824146 (mod 2415919104), clock 28, endpoint 2633924 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨147824146, 2415919104⟩, 28, [], 28⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147824146 2415919104 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 32179 (mod 524288): B = 148284946 (mod 2415919104), clock 28, endpoint 7926401 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨148284946, 2415919104⟩, 28, [], 28⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148284946 2415919104 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 32308 (mod 524288): B = 148879378 (mod 2415919104), clock 28, endpoint 23874527 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨148879378, 2415919104⟩, 28, [], 28⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148879378 2415919104 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 32327 (mod 524288): B = 148966930 (mod 2415919104), clock 28, endpoint 23888567 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨148966930, 2415919104⟩, 28, [], 28⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148966930 2415919104 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 32711 (mod 524288): B = 150736402 (mod 2415919104), clock 28, endpoint 8057441 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨150736402, 2415919104⟩, 28, [], 28⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150736402 2415919104 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 32947 (mod 524288): B = 151823890 (mod 2415919104), clock 28, endpoint 8115572 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨151823890, 2415919104⟩, 28, [], 28⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151823890 2415919104 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 32959 (mod 524288): B = 151879186 (mod 2415919104), clock 28, endpoint 2706176 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨151879186, 2415919104⟩, 28, [], 28⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151879186 2415919104 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 33053 (mod 524288): B = 152312338 (mod 2415919104), clock 28, endpoint 8141681 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨152312338, 2415919104⟩, 28, [], 28⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152312338 2415919104 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 33244 (mod 524288): B = 153192466 (mod 2415919104), clock 28, endpoint 2729576 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨153192466, 2415919104⟩, 28, [], 28⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153192466 2415919104 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 33460 (mod 524288): B = 154187794 (mod 2415919104), clock 28, endpoint 8241932 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨154187794, 2415919104⟩, 28, [], 28⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154187794 2415919104 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 33545 (mod 524288): B = 154579474 (mod 2415919104), clock 28, endpoint 2754290 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨154579474, 2415919104⟩, 28, [], 28⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154579474 2415919104 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 33596 (mod 524288): B = 154814482 (mod 2415919104), clock 28, endpoint 8275430 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨154814482, 2415919104⟩, 28, [], 28⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154814482 2415919104 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 33607 (mod 524288): B = 154865170 (mod 2415919104), clock 28, endpoint 74503253 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨154865170, 2415919104⟩, 28, [], 28⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154865170 2415919104 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 33631 (mod 524288): B = 154975762 (mod 2415919104), clock 28, endpoint 8284052 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨154975762, 2415919104⟩, 28, [], 28⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154975762 2415919104 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 34729 (mod 524288): B = 160035346 (mod 2415919104), clock 28, endpoint 950501 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨160035346, 2415919104⟩, 28, [], 28⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160035346 2415919104 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 34975 (mod 524288): B = 161168914 (mod 2415919104), clock 28, endpoint 8615099 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨161168914, 2415919104⟩, 28, [], 28⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161168914 2415919104 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 35011 (mod 524288): B = 161334802 (mod 2415919104), clock 28, endpoint 2874656 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨161334802, 2415919104⟩, 28, [], 28⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161334802 2415919104 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 35229 (mod 524288): B = 162339346 (mod 2415919104), clock 28, endpoint 26032988 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨162339346, 2415919104⟩, 28, [], 28⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162339346 2415919104 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 35337 (mod 524288): B = 162837010 (mod 2415919104), clock 28, endpoint 2901422 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨162837010, 2415919104⟩, 28, [], 28⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162837010 2415919104 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 36308 (mod 524288): B = 167311378 (mod 2415919104), clock 28, endpoint 8943437 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨167311378, 2415919104⟩, 28, [], 28⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167311378 2415919104 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 36783 (mod 524288): B = 169500178 (mod 2415919104), clock 28, endpoint 9060437 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨169500178, 2415919104⟩, 28, [], 28⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169500178 2415919104 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 37259 (mod 524288): B = 171693586 (mod 2415919104), clock 28, endpoint 3059228 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨171693586, 2415919104⟩, 28, [], 28⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171693586 2415919104 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 37919 (mod 524288): B = 174734866 (mod 2415919104), clock 28, endpoint 28020755 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨174734866, 2415919104⟩, 28, [], 28⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174734866 2415919104 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 38016 (mod 524288): B = 175181842 (mod 2415919104), clock 28, endpoint 3121382 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨175181842, 2415919104⟩, 28, [], 28⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175181842 2415919104 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 38268 (mod 524288): B = 176343058 (mod 2415919104), clock 28, endpoint 9426215 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨176343058, 2415919104⟩, 28, [], 28⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176343058 2415919104 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 38743 (mod 524288): B = 178531858 (mod 2415919104), clock 28, endpoint 9543215 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨178531858, 2415919104⟩, 28, [], 28⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178531858 2415919104 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 39332 (mod 524288): B = 181245970 (mod 2415919104), clock 28, endpoint 9688295 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨181245970, 2415919104⟩, 28, [], 28⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181245970 2415919104 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 39723 (mod 524288): B = 183047698 (mod 2415919104), clock 28, endpoint 9784604 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨183047698, 2415919104⟩, 28, [], 28⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183047698 2415919104 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 40407 (mod 524288): B = 186199570 (mod 2415919104), clock 28, endpoint 9953084 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨186199570, 2415919104⟩, 28, [], 28⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186199570 2415919104 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 40427 (mod 524288): B = 186291730 (mod 2415919104), clock 28, endpoint 3319337 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨186291730, 2415919104⟩, 28, [], 28⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186291730 2415919104 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 41140 (mod 524288): B = 189577234 (mod 2415919104), clock 28, endpoint 10133633 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨189577234, 2415919104⟩, 28, [], 28⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189577234 2415919104 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 42015 (mod 524288): B = 193609234 (mod 2415919104), clock 28, endpoint 3449720 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨193609234, 2415919104⟩, 28, [], 28⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193609234 2415919104 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 42044 (mod 524288): B = 193742866 (mod 2415919104), clock 28, endpoint 10356302 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨193742866, 2415919104⟩, 28, [], 28⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193742866 2415919104 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 42327 (mod 524288): B = 195046930 (mod 2415919104), clock 28, endpoint 31278026 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨195046930, 2415919104⟩, 28, [], 28⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195046930 2415919104 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 42812 (mod 524288): B = 197281810 (mod 2415919104), clock 28, endpoint 31636415 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨197281810, 2415919104⟩, 28, [], 28⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197281810 2415919104 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 43025 (mod 524288): B = 198263314 (mod 2415919104), clock 28, endpoint 3532646 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨198263314, 2415919104⟩, 28, [], 28⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198263314 2415919104 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 43335 (mod 524288): B = 199691794 (mod 2415919104), clock 28, endpoint 32022884 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨199691794, 2415919104⟩, 28, [], 28⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199691794 2415919104 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 43652 (mod 524288): B = 201152530 (mod 2415919104), clock 28, endpoint 3584126 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨201152530, 2415919104⟩, 28, [], 28⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201152530 2415919104 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 43793 (mod 524288): B = 201802258 (mod 2415919104), clock 28, endpoint 1198568 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨201802258, 2415919104⟩, 28, [], 28⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201802258 2415919104 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 44173 (mod 524288): B = 203553298 (mod 2415919104), clock 28, endpoint 3626903 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨203553298, 2415919104⟩, 28, [], 28⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203553298 2415919104 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 44395 (mod 524288): B = 204576274 (mod 2415919104), clock 28, endpoint 10935389 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨204576274, 2415919104⟩, 28, [], 28⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204576274 2415919104 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 44980 (mod 524288): B = 207271954 (mod 2415919104), clock 28, endpoint 33238451 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨207271954, 2415919104⟩, 28, [], 28⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207271954 2415919104 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 45071 (mod 524288): B = 207691282 (mod 2415919104), clock 28, endpoint 11101898 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨207691282, 2415919104⟩, 28, [], 28⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207691282 2415919104 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 45109 (mod 524288): B = 207866386 (mod 2415919104), clock 28, endpoint 11111258 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨207866386, 2415919104⟩, 28, [], 28⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207866386 2415919104 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 45591 (mod 524288): B = 210087442 (mod 2415919104), clock 28, endpoint 303209507 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨210087442, 2415919104⟩, 28, [], 28⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210087442 2415919104 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 45631 (mod 524288): B = 210271762 (mod 2415919104), clock 28, endpoint 3746612 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨210271762, 2415919104⟩, 28, [], 28⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210271762 2415919104 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 46697 (mod 524288): B = 215183890 (mod 2415919104), clock 28, endpoint 11502407 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨215183890, 2415919104⟩, 28, [], 28⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215183890 2415919104 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 47044 (mod 524288): B = 216782866 (mod 2415919104), clock 28, endpoint 11587880 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨216782866, 2415919104⟩, 28, [], 28⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216782866 2415919104 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 47255 (mod 524288): B = 217755154 (mod 2415919104), clock 28, endpoint 34919552 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨217755154, 2415919104⟩, 28, [], 28⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217755154 2415919104 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 47345 (mod 524288): B = 218169874 (mod 2415919104), clock 28, endpoint 11662019 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨218169874, 2415919104⟩, 28, [], 28⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218169874 2415919104 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 47696 (mod 524288): B = 219787282 (mod 2415919104), clock 28, endpoint 11748476 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨219787282, 2415919104⟩, 28, [], 28⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219787282 2415919104 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 48001 (mod 524288): B = 221192722 (mod 2415919104), clock 28, endpoint 3941201 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨221192722, 2415919104⟩, 28, [], 28⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221192722 2415919104 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 48596 (mod 524288): B = 223934482 (mod 2415919104), clock 28, endpoint 35910479 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨223934482, 2415919104⟩, 28, [], 28⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223934482 2415919104 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 49076 (mod 524288): B = 226146322 (mod 2415919104), clock 28, endpoint 4029464 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨226146322, 2415919104⟩, 28, [], 28⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226146322 2415919104 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 49292 (mod 524288): B = 227141650 (mod 2415919104), clock 28, endpoint 12141596 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨227141650, 2415919104⟩, 28, [], 28⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227141650 2415919104 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 49793 (mod 524288): B = 229450258 (mod 2415919104), clock 28, endpoint 36794999 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨229450258, 2415919104⟩, 28, [], 28⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229450258 2415919104 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 50871 (mod 524288): B = 234417682 (mod 2415919104), clock 28, endpoint 37591580 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨234417682, 2415919104⟩, 28, [], 28⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234417682 2415919104 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 50929 (mod 524288): B = 234684946 (mod 2415919104), clock 28, endpoint 12544814 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨234684946, 2415919104⟩, 28, [], 28⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234684946 2415919104 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 52843 (mod 524288): B = 243504658 (mod 2415919104), clock 28, endpoint 13016261 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨243504658, 2415919104⟩, 28, [], 28⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243504658 2415919104 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 53044 (mod 524288): B = 244430866 (mod 2415919104), clock 28, endpoint 13065770 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨244430866, 2415919104⟩, 28, [], 28⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244430866 2415919104 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 53131 (mod 524288): B = 244831762 (mod 2415919104), clock 28, endpoint 117784793 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨244831762, 2415919104⟩, 28, [], 28⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244831762 2415919104 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 53185 (mod 524288): B = 245080594 (mod 2415919104), clock 28, endpoint 13100501 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨245080594, 2415919104⟩, 28, [], 28⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245080594 2415919104 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 53611 (mod 524288): B = 247043602 (mod 2415919104), clock 28, endpoint 39616292 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨247043602, 2415919104⟩, 28, [], 28⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247043602 2415919104 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 53889 (mod 524288): B = 248324626 (mod 2415919104), clock 28, endpoint 4424636 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨248324626, 2415919104⟩, 28, [], 28⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248324626 2415919104 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 54100 (mod 524288): B = 249296914 (mod 2415919104), clock 28, endpoint 13325879 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨249296914, 2415919104⟩, 28, [], 28⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249296914 2415919104 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 54109 (mod 524288): B = 249338386 (mod 2415919104), clock 28, endpoint 4442699 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨249338386, 2415919104⟩, 28, [], 28⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249338386 2415919104 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 54299 (mod 524288): B = 250213906 (mod 2415919104), clock 28, endpoint 1486100 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨250213906, 2415919104⟩, 28, [], 28⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250213906 2415919104 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 54647 (mod 524288): B = 251817490 (mod 2415919104), clock 28, endpoint 40381841 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨251817490, 2415919104⟩, 28, [], 28⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251817490 2415919104 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 55164 (mod 524288): B = 254199826 (mod 2415919104), clock 28, endpoint 13587959 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨254199826, 2415919104⟩, 28, [], 28⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254199826 2415919104 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 55327 (mod 524288): B = 254950930 (mod 2415919104), clock 28, endpoint 122652974 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨254950930, 2415919104⟩, 28, [], 28⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254950930 2415919104 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 55847 (mod 524288): B = 257347090 (mod 2415919104), clock 28, endpoint 41268575 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨257347090, 2415919104⟩, 28, [], 28⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257347090 2415919104 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 56071 (mod 524288): B = 258379282 (mod 2415919104), clock 28, endpoint 124302296 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨258379282, 2415919104⟩, 28, [], 28⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258379282 2415919104 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 56487 (mod 524288): B = 260296210 (mod 2415919104), clock 28, endpoint 4637945 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨260296210, 2415919104⟩, 28, [], 28⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260296210 2415919104 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 56498 (mod 524288): B = 260346898 (mod 2415919104), clock 28, endpoint 1546283 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨260346898, 2415919104⟩, 28, [], 28⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260346898 2415919104 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 57355 (mod 524288): B = 264295954 (mod 2415919104), clock 28, endpoint 127148717 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨264295954, 2415919104⟩, 28, [], 28⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264295954 2415919104 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 58001 (mod 524288): B = 267272722 (mod 2415919104), clock 28, endpoint 4762253 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨267272722, 2415919104⟩, 28, [], 28⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267272722 2415919104 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 58047 (mod 524288): B = 267484690 (mod 2415919104), clock 28, endpoint 14298086 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨267484690, 2415919104⟩, 28, [], 28⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267484690 2415919104 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 59095 (mod 524288): B = 272313874 (mod 2415919104), clock 28, endpoint 14556224 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨272313874, 2415919104⟩, 28, [], 28⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272313874 2415919104 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 59332 (mod 524288): B = 273405970 (mod 2415919104), clock 28, endpoint 1623845 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨273405970, 2415919104⟩, 28, [], 28⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273405970 2415919104 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 59855 (mod 524288): B = 275815954 (mod 2415919104), clock 28, endpoint 14743424 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨275815954, 2415919104⟩, 28, [], 28⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275815954 2415919104 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 60275 (mod 524288): B = 277751314 (mod 2415919104), clock 28, endpoint 14846876 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨277751314, 2415919104⟩, 28, [], 28⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277751314 2415919104 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 60433 (mod 524288): B = 278479378 (mod 2415919104), clock 28, endpoint 14885795 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨278479378, 2415919104⟩, 28, [], 28⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278479378 2415919104 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 60578 (mod 524288): B = 279147538 (mod 2415919104), clock 28, endpoint 1657946 + 14348907 z. -/
def route165 : Chain :=
  ⟨⟨279147538, 2415919104⟩, 28, [], 28⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279147538 2415919104 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 60836 (mod 524288): B = 280336402 (mod 2415919104), clock 28, endpoint 4995020 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨280336402, 2415919104⟩, 28, [], 28⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280336402 2415919104 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 61279 (mod 524288): B = 282377746 (mod 2415919104), clock 28, endpoint 45282530 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨282377746, 2415919104⟩, 28, [], 28⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282377746 2415919104 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 61531 (mod 524288): B = 283538962 (mod 2415919104), clock 28, endpoint 1684028 + 14348907 z. -/
def route168 : Chain :=
  ⟨⟨283538962, 2415919104⟩, 28, [], 28⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283538962 2415919104 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 61604 (mod 524288): B = 283875346 (mod 2415919104), clock 28, endpoint 1686026 + 14348907 z. -/
def route169 : Chain :=
  ⟨⟨283875346, 2415919104⟩, 28, [], 28⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283875346 2415919104 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 61663 (mod 524288): B = 284147218 (mod 2415919104), clock 28, endpoint 15188762 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨284147218, 2415919104⟩, 28, [], 28⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284147218 2415919104 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 61683 (mod 524288): B = 284239378 (mod 2415919104), clock 28, endpoint 5064563 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨284239378, 2415919104⟩, 28, [], 28⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284239378 2415919104 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 61911 (mod 524288): B = 285290002 (mod 2415919104), clock 28, endpoint 5083283 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨285290002, 2415919104⟩, 28, [], 28⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285290002 2415919104 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 62095 (mod 524288): B = 286137874 (mod 2415919104), clock 28, endpoint 45885509 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨286137874, 2415919104⟩, 28, [], 28⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286137874 2415919104 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 62196 (mod 524288): B = 286603282 (mod 2415919104), clock 28, endpoint 5106683 + 43046721 z. -/
def route174 : Chain :=
  ⟨⟨286603282, 2415919104⟩, 28, [], 28⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286603282 2415919104 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 62530 (mod 524288): B = 288142354 (mod 2415919104), clock 28, endpoint 5134106 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨288142354, 2415919104⟩, 28, [], 28⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288142354 2415919104 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 62644 (mod 524288): B = 288667666 (mod 2415919104), clock 28, endpoint 5143466 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨288667666, 2415919104⟩, 28, [], 28⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288667666 2415919104 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 62833 (mod 524288): B = 289538578 (mod 2415919104), clock 28, endpoint 15476951 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨289538578, 2415919104⟩, 28, [], 28⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289538578 2415919104 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 62859 (mod 524288): B = 289658386 (mod 2415919104), clock 28, endpoint 46450064 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨289658386, 2415919104⟩, 28, [], 28⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289658386 2415919104 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 62929 (mod 524288): B = 289980946 (mod 2415919104), clock 28, endpoint 5166866 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨289980946, 2415919104⟩, 28, [], 28⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289980946 2415919104 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 63159 (mod 524288): B = 291040786 (mod 2415919104), clock 28, endpoint 140015243 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨291040786, 2415919104⟩, 28, [], 28⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291040786 2415919104 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 63471 (mod 524288): B = 292478482 (mod 2415919104), clock 28, endpoint 15634100 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨292478482, 2415919104⟩, 28, [], 28⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292478482 2415919104 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 64267 (mod 524288): B = 296146450 (mod 2415919104), clock 28, endpoint 47490500 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨296146450, 2415919104⟩, 28, [], 28⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296146450 2415919104 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 64867 (mod 524288): B = 298911250 (mod 2415919104), clock 28, endpoint 5325986 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨298911250, 2415919104⟩, 28, [], 28⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298911250 2415919104 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 66335 (mod 524288): B = 305675794 (mod 2415919104), clock 28, endpoint 16339547 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨305675794, 2415919104⟩, 28, [], 28⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305675794 2415919104 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 67083 (mod 524288): B = 309122578 (mod 2415919104), clock 28, endpoint 49571372 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨309122578, 2415919104⟩, 28, [], 28⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309122578 2415919104 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 67771 (mod 524288): B = 312292882 (mod 2415919104), clock 28, endpoint 16693256 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨312292882, 2415919104⟩, 28, [], 28⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312292882 2415919104 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 67915 (mod 524288): B = 312956434 (mod 2415919104), clock 28, endpoint 16728725 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨312956434, 2415919104⟩, 28, [], 28⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312956434 2415919104 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 68581 (mod 524288): B = 316025362 (mod 2415919104), clock 28, endpoint 5630924 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨316025362, 2415919104⟩, 28, [], 28⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316025362 2415919104 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 68771 (mod 524288): B = 316900882 (mod 2415919104), clock 28, endpoint 627392 + 4782969 z. -/
def route189 : Chain :=
  ⟨⟨316900882, 2415919104⟩, 28, [], 28⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316900882 2415919104 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 68887 (mod 524288): B = 317435410 (mod 2415919104), clock 28, endpoint 1374419603 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨317435410, 2415919104⟩, 28, [], 28⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317435410 2415919104 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 69037 (mod 524288): B = 318126610 (mod 2415919104), clock 28, endpoint 5668364 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨318126610, 2415919104⟩, 28, [], 28⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318126610 2415919104 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 69199 (mod 524288): B = 318873106 (mod 2415919104), clock 28, endpoint 17044994 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨318873106, 2415919104⟩, 28, [], 28⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318873106 2415919104 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 69362 (mod 524288): B = 319624210 (mod 2415919104), clock 28, endpoint 5695049 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨319624210, 2415919104⟩, 28, [], 28⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319624210 2415919104 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 69504 (mod 524288): B = 320278546 (mod 2415919104), clock 28, endpoint 634079 + 4782969 z. -/
def route194 : Chain :=
  ⟨⟨320278546, 2415919104⟩, 28, [], 28⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320278546 2415919104 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 70033 (mod 524288): B = 322716178 (mod 2415919104), clock 28, endpoint 1916714 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨322716178, 2415919104⟩, 28, [], 28⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322716178 2415919104 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 71426 (mod 524288): B = 329135122 (mod 2415919104), clock 28, endpoint 1954838 + 14348907 z. -/
def route196 : Chain :=
  ⟨⟨329135122, 2415919104⟩, 28, [], 28⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329135122 2415919104 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 72215 (mod 524288): B = 332770834 (mod 2415919104), clock 28, endpoint 17787881 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨332770834, 2415919104⟩, 28, [], 28⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332770834 2415919104 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 72815 (mod 524288): B = 335535634 (mod 2415919104), clock 28, endpoint 17935670 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨335535634, 2415919104⟩, 28, [], 28⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335535634 2415919104 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 73345 (mod 524288): B = 337977874 (mod 2415919104), clock 28, endpoint 6022073 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨337977874, 2415919104⟩, 28, [], 28⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337977874 2415919104 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 73553 (mod 524288): B = 338936338 (mod 2415919104), clock 28, endpoint 18117452 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨338936338, 2415919104⟩, 28, [], 28⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338936338 2415919104 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 73557 (mod 524288): B = 338954770 (mod 2415919104), clock 28, endpoint 6039479 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨338954770, 2415919104⟩, 28, [], 28⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338954770 2415919104 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 73936 (mod 524288): B = 340701202 (mod 2415919104), clock 28, endpoint 18211790 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨340701202, 2415919104⟩, 28, [], 28⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340701202 2415919104 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 74023 (mod 524288): B = 341102098 (mod 2415919104), clock 28, endpoint 18233219 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨341102098, 2415919104⟩, 28, [], 28⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341102098 2415919104 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 74583 (mod 524288): B = 343682578 (mod 2415919104), clock 28, endpoint 6123719 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨343682578, 2415919104⟩, 28, [], 28⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343682578 2415919104 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 74635 (mod 524288): B = 343922194 (mod 2415919104), clock 28, endpoint 55151891 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨343922194, 2415919104⟩, 28, [], 28⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343922194 2415919104 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 74689 (mod 524288): B = 344171026 (mod 2415919104), clock 28, endpoint 6132422 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨344171026, 2415919104⟩, 28, [], 28⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344171026 2415919104 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 75247 (mod 524288): B = 346742290 (mod 2415919104), clock 28, endpoint 55604126 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨346742290, 2415919104⟩, 28, [], 28⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346742290 2415919104 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 75555 (mod 524288): B = 348161554 (mod 2415919104), clock 28, endpoint 2067842 + 14348907 z. -/
def route208 : Chain :=
  ⟨⟨348161554, 2415919104⟩, 28, [], 28⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348161554 2415919104 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 76049 (mod 524288): B = 350437906 (mod 2415919104), clock 28, endpoint 6244085 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨350437906, 2415919104⟩, 28, [], 28⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350437906 2415919104 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 76401 (mod 524288): B = 352059922 (mod 2415919104), clock 28, endpoint 18818957 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨352059922, 2415919104⟩, 28, [], 28⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352059922 2415919104 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 76587 (mod 524288): B = 352917010 (mod 2415919104), clock 28, endpoint 56594315 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨352917010, 2415919104⟩, 28, [], 28⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352917010 2415919104 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 76668 (mod 524288): B = 353290258 (mod 2415919104), clock 28, endpoint 6294908 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨353290258, 2415919104⟩, 28, [], 28⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353290258 2415919104 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 77083 (mod 524288): B = 355202578 (mod 2415919104), clock 28, endpoint 6328982 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨355202578, 2415919104⟩, 28, [], 28⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355202578 2415919104 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 77191 (mod 524288): B = 355700242 (mod 2415919104), clock 28, endpoint 19013546 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨355700242, 2415919104⟩, 28, [], 28⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355700242 2415919104 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 77511 (mod 524288): B = 357174802 (mod 2415919104), clock 28, endpoint 19092368 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨357174802, 2415919104⟩, 28, [], 28⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357174802 2415919104 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 78169 (mod 524288): B = 360206866 (mod 2415919104), clock 28, endpoint 2139383 + 14348907 z. -/
def route216 : Chain :=
  ⟨⟨360206866, 2415919104⟩, 28, [], 28⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360206866 2415919104 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 78244 (mod 524288): B = 360552466 (mod 2415919104), clock 28, endpoint 19272917 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨360552466, 2415919104⟩, 28, [], 28⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360552466 2415919104 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 78623 (mod 524288): B = 362298898 (mod 2415919104), clock 28, endpoint 58098809 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨362298898, 2415919104⟩, 28, [], 28⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362298898 2415919104 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 78977 (mod 524288): B = 363930130 (mod 2415919104), clock 28, endpoint 19453466 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨363930130, 2415919104⟩, 28, [], 28⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363930130 2415919104 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 80137 (mod 524288): B = 369275410 (mod 2415919104), clock 28, endpoint 6579731 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨369275410, 2415919104⟩, 28, [], 28⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369275410 2415919104 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 80188 (mod 524288): B = 369510418 (mod 2415919104), clock 28, endpoint 19751753 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨369510418, 2415919104⟩, 28, [], 28⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369510418 2415919104 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 81073 (mod 524288): B = 373588498 (mod 2415919104), clock 28, endpoint 19969742 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨373588498, 2415919104⟩, 28, [], 28⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373588498 2415919104 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 81233 (mod 524288): B = 374325778 (mod 2415919104), clock 28, endpoint 20009153 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨374325778, 2415919104⟩, 28, [], 28⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374325778 2415919104 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 81378 (mod 524288): B = 374993938 (mod 2415919104), clock 28, endpoint 742403 + 4782969 z. -/
def route224 : Chain :=
  ⟨⟨374993938, 2415919104⟩, 28, [], 28⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374993938 2415919104 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 81986 (mod 524288): B = 377795602 (mod 2415919104), clock 28, endpoint 6731543 + 43046721 z. -/
def route225 : Chain :=
  ⟨⟨377795602, 2415919104⟩, 28, [], 28⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377795602 2415919104 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 82548 (mod 524288): B = 380385298 (mod 2415919104), clock 28, endpoint 6777686 + 43046721 z. -/
def route226 : Chain :=
  ⟨⟨380385298, 2415919104⟩, 28, [], 28⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380385298 2415919104 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 83527 (mod 524288): B = 384896530 (mod 2415919104), clock 28, endpoint 20574200 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨384896530, 2415919104⟩, 28, [], 28⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384896530 2415919104 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 83729 (mod 524288): B = 385827346 (mod 2415919104), clock 28, endpoint 61871870 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨385827346, 2415919104⟩, 28, [], 28⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385827346 2415919104 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 83753 (mod 524288): B = 385937938 (mod 2415919104), clock 28, endpoint 6876623 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨385937938, 2415919104⟩, 28, [], 28⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385937938 2415919104 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 83975 (mod 524288): B = 386960914 (mod 2415919104), clock 28, endpoint 20684549 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨386960914, 2415919104⟩, 28, [], 28⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386960914 2415919104 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 84028 (mod 524288): B = 387205138 (mod 2415919104), clock 28, endpoint 62092811 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨387205138, 2415919104⟩, 28, [], 28⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387205138 2415919104 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 84849 (mod 524288): B = 390988306 (mod 2415919104), clock 28, endpoint 20899829 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨390988306, 2415919104⟩, 28, [], 28⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390988306 2415919104 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 84879 (mod 524288): B = 391126546 (mod 2415919104), clock 28, endpoint 20907218 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨391126546, 2415919104⟩, 28, [], 28⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391126546 2415919104 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 85335 (mod 524288): B = 393227794 (mod 2415919104), clock 28, endpoint 21019538 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨393227794, 2415919104⟩, 28, [], 28⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393227794 2415919104 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 85617 (mod 524288): B = 394527250 (mod 2415919104), clock 28, endpoint 63266996 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨394527250, 2415919104⟩, 28, [], 28⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394527250 2415919104 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 86539 (mod 524288): B = 398775826 (mod 2415919104), clock 28, endpoint 63948305 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨398775826, 2415919104⟩, 28, [], 28⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398775826 2415919104 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 86987 (mod 524288): B = 400840210 (mod 2415919104), clock 28, endpoint 64279352 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨400840210, 2415919104⟩, 28, [], 28⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400840210 2415919104 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 86999 (mod 524288): B = 400895506 (mod 2415919104), clock 28, endpoint 21429407 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨400895506, 2415919104⟩, 28, [], 28⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400895506 2415919104 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 87029 (mod 524288): B = 401033746 (mod 2415919104), clock 28, endpoint 21436796 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨401033746, 2415919104⟩, 28, [], 28⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401033746 2415919104 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 87111 (mod 524288): B = 401411602 (mod 2415919104), clock 28, endpoint 64370981 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨401411602, 2415919104⟩, 28, [], 28⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401411602 2415919104 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 87732 (mod 524288): B = 404273170 (mod 2415919104), clock 28, endpoint 21609956 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨404273170, 2415919104⟩, 28, [], 28⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404273170 2415919104 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 87789 (mod 524288): B = 404535826 (mod 2415919104), clock 28, endpoint 21623996 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨404535826, 2415919104⟩, 28, [], 28⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404535826 2415919104 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 88004 (mod 524288): B = 405526546 (mod 2415919104), clock 28, endpoint 7225652 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨405526546, 2415919104⟩, 28, [], 28⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405526546 2415919104 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 88151 (mod 524288): B = 406203922 (mod 2415919104), clock 28, endpoint 7237721 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨406203922, 2415919104⟩, 28, [], 28⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406203922 2415919104 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 88636 (mod 524288): B = 408438802 (mod 2415919104), clock 28, endpoint 21832625 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨408438802, 2415919104⟩, 28, [], 28⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408438802 2415919104 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 88719 (mod 524288): B = 408821266 (mod 2415919104), clock 28, endpoint 65559206 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨408821266, 2415919104⟩, 28, [], 28⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408821266 2415919104 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 88989 (mod 524288): B = 410065426 (mod 2415919104), clock 28, endpoint 21919574 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨410065426, 2415919104⟩, 28, [], 28⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410065426 2415919104 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 89169 (mod 524288): B = 410894866 (mod 2415919104), clock 28, endpoint 7321304 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨410894866, 2415919104⟩, 28, [], 28⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410894866 2415919104 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 89908 (mod 524288): B = 414300178 (mod 2415919104), clock 28, endpoint 66437813 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨414300178, 2415919104⟩, 28, [], 28⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414300178 2415919104 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 90375 (mod 524288): B = 416452114 (mod 2415919104), clock 28, endpoint 601046102 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨416452114, 2415919104⟩, 28, [], 28⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416452114 2415919104 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 90551 (mod 524288): B = 417263122 (mod 2415919104), clock 28, endpoint 200738864 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨417263122, 2415919104⟩, 28, [], 28⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417263122 2415919104 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 90635 (mod 524288): B = 417650194 (mod 2415919104), clock 28, endpoint 7441670 + 43046721 z. -/
def route252 : Chain :=
  ⟨⟨417650194, 2415919104⟩, 28, [], 28⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417650194 2415919104 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 90765 (mod 524288): B = 418249234 (mod 2415919104), clock 28, endpoint 7452344 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨418249234, 2415919104⟩, 28, [], 28⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418249234 2415919104 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 90987 (mod 524288): B = 419272210 (mod 2415919104), clock 28, endpoint 22411712 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨419272210, 2415919104⟩, 28, [], 28⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419272210 2415919104 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 91511 (mod 524288): B = 421686802 (mod 2415919104), clock 28, endpoint 202867031 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨421686802, 2415919104⟩, 28, [], 28⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421686802 2415919104 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 91755 (mod 524288): B = 422811154 (mod 2415919104), clock 28, endpoint 22600883 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨422811154, 2415919104⟩, 28, [], 28⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422811154 2415919104 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 92097 (mod 524288): B = 424387090 (mod 2415919104), clock 28, endpoint 22685123 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨424387090, 2415919104⟩, 28, [], 28⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424387090 2415919104 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 92119 (mod 524288): B = 424488466 (mod 2415919104), clock 28, endpoint 22690541 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨424488466, 2415919104⟩, 28, [], 28⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424488466 2415919104 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 92203 (mod 524288): B = 424875538 (mod 2415919104), clock 28, endpoint 22711232 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨424875538, 2415919104⟩, 28, [], 28⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424875538 2415919104 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 92476 (mod 524288): B = 426133522 (mod 2415919104), clock 28, endpoint 68335427 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨426133522, 2415919104⟩, 28, [], 28⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426133522 2415919104 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 92795 (mod 524288): B = 427603474 (mod 2415919104), clock 28, endpoint 22857050 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨427603474, 2415919104⟩, 28, [], 28⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427603474 2415919104 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 93327 (mod 524288): B = 430054930 (mod 2415919104), clock 28, endpoint 22988090 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨430054930, 2415919104⟩, 28, [], 28⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430054930 2415919104 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 93355 (mod 524288): B = 430183954 (mod 2415919104), clock 28, endpoint 7664996 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨430183954, 2415919104⟩, 28, [], 28⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430183954 2415919104 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 93764 (mod 524288): B = 432068626 (mod 2415919104), clock 28, endpoint 23095730 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨432068626, 2415919104⟩, 28, [], 28⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432068626 2415919104 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 93813 (mod 524288): B = 432294418 (mod 2415919104), clock 28, endpoint 23107799 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨432294418, 2415919104⟩, 28, [], 28⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432294418 2415919104 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 93860 (mod 524288): B = 432510994 (mod 2415919104), clock 28, endpoint 7706459 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨432510994, 2415919104⟩, 28, [], 28⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432510994 2415919104 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 94231 (mod 524288): B = 434220562 (mod 2415919104), clock 28, endpoint 23210759 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨434220562, 2415919104⟩, 28, [], 28⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434220562 2415919104 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 95164 (mod 524288): B = 438519826 (mod 2415919104), clock 28, endpoint 23440571 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨438519826, 2415919104⟩, 28, [], 28⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438519826 2415919104 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 95591 (mod 524288): B = 440487442 (mod 2415919104), clock 28, endpoint 23545748 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨440487442, 2415919104⟩, 28, [], 28⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440487442 2415919104 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 96043 (mod 524288): B = 442570258 (mod 2415919104), clock 28, endpoint 70971248 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨442570258, 2415919104⟩, 28, [], 28⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442570258 2415919104 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 96245 (mod 524288): B = 443501074 (mod 2415919104), clock 28, endpoint 71120513 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨443501074, 2415919104⟩, 28, [], 28⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443501074 2415919104 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 96316 (mod 524288): B = 443828242 (mod 2415919104), clock 28, endpoint 213518936 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨443828242, 2415919104⟩, 28, [], 28⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443828242 2415919104 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 96340 (mod 524288): B = 443938834 (mod 2415919104), clock 28, endpoint 71190713 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨443938834, 2415919104⟩, 28, [], 28⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443938834 2415919104 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 96373 (mod 524288): B = 444090898 (mod 2415919104), clock 28, endpoint 213645296 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨444090898, 2415919104⟩, 28, [], 28⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444090898 2415919104 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 96591 (mod 524288): B = 445095442 (mod 2415919104), clock 28, endpoint 2643563 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨445095442, 2415919104⟩, 28, [], 28⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445095442 2415919104 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 96617 (mod 524288): B = 445215250 (mod 2415919104), clock 28, endpoint 23798468 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨445215250, 2415919104⟩, 28, [], 28⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445215250 2415919104 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 97815 (mod 524288): B = 450735634 (mod 2415919104), clock 28, endpoint 72280658 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨450735634, 2415919104⟩, 28, [], 28⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450735634 2415919104 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 97831 (mod 524288): B = 450809362 (mod 2415919104), clock 28, endpoint 72292481 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨450809362, 2415919104⟩, 28, [], 28⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450809362 2415919104 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 97969 (mod 524288): B = 451445266 (mod 2415919104), clock 28, endpoint 24131486 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨451445266, 2415919104⟩, 28, [], 28⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451445266 2415919104 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 99207 (mod 524288): B = 457149970 (mod 2415919104), clock 28, endpoint 24436424 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨457149970, 2415919104⟩, 28, [], 28⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457149970 2415919104 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 100119 (mod 524288): B = 461352466 (mod 2415919104), clock 28, endpoint 24661064 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨461352466, 2415919104⟩, 28, [], 28⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461352466 2415919104 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 100139 (mod 524288): B = 461444626 (mod 2415919104), clock 28, endpoint 8221997 + 43046721 z. -/
def route282 : Chain :=
  ⟨⟨461444626, 2415919104⟩, 28, [], 28⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461444626 2415919104 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 100891 (mod 524288): B = 464909842 (mod 2415919104), clock 28, endpoint 2761247 + 14348907 z. -/
def route283 : Chain :=
  ⟨⟨464909842, 2415919104⟩, 28, [], 28⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464909842 2415919104 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 100939 (mod 524288): B = 465131026 (mod 2415919104), clock 28, endpoint 24863042 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨465131026, 2415919104⟩, 28, [], 28⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465131026 2415919104 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 101007 (mod 524288): B = 465444370 (mod 2415919104), clock 28, endpoint 223918121 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨465444370, 2415919104⟩, 28, [], 28⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465444370 2415919104 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 101023 (mod 524288): B = 465518098 (mod 2415919104), clock 28, endpoint 24883733 + 129140163 z. -/
def route286 : Chain :=
  ⟨⟨465518098, 2415919104⟩, 28, [], 28⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465518098 2415919104 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 101540 (mod 524288): B = 467900434 (mod 2415919104), clock 28, endpoint 75033236 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨467900434, 2415919104⟩, 28, [], 28⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467900434 2415919104 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 101795 (mod 524288): B = 469075474 (mod 2415919104), clock 28, endpoint 2785988 + 14348907 z. -/
def route288 : Chain :=
  ⟨⟨469075474, 2415919104⟩, 28, [], 28⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469075474 2415919104 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 101972 (mod 524288): B = 469891090 (mod 2415919104), clock 28, endpoint 75352457 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨469891090, 2415919104⟩, 28, [], 28⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469891090 2415919104 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 102528 (mod 524288): B = 472453138 (mod 2415919104), clock 28, endpoint 2806049 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨472453138, 2415919104⟩, 28, [], 28⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472453138 2415919104 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 102660 (mod 524288): B = 473061394 (mod 2415919104), clock 28, endpoint 25286951 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨473061394, 2415919104⟩, 28, [], 28⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473061394 2415919104 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 102737 (mod 524288): B = 473416210 (mod 2415919104), clock 28, endpoint 8435306 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨473416210, 2415919104⟩, 28, [], 28⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473416210 2415919104 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 102791 (mod 524288): B = 473665042 (mod 2415919104), clock 28, endpoint 75957653 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨473665042, 2415919104⟩, 28, [], 28⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473665042 2415919104 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 103040 (mod 524288): B = 474812434 (mod 2415919104), clock 28, endpoint 2820062 + 14348907 z. -/
def route294 : Chain :=
  ⟨⟨474812434, 2415919104⟩, 28, [], 28⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474812434 2415919104 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 103428 (mod 524288): B = 476600338 (mod 2415919104), clock 28, endpoint 76428362 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨476600338, 2415919104⟩, 28, [], 28⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476600338 2415919104 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 103556 (mod 524288): B = 477190162 (mod 2415919104), clock 28, endpoint 229568843 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨477190162, 2415919104⟩, 28, [], 28⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477190162 2415919104 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 104639 (mod 524288): B = 482180626 (mod 2415919104), clock 28, endpoint 25774409 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨482180626, 2415919104⟩, 28, [], 28⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482180626 2415919104 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 104668 (mod 524288): B = 482314258 (mod 2415919104), clock 28, endpoint 25781552 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨482314258, 2415919104⟩, 28, [], 28⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482314258 2415919104 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 105343 (mod 524288): B = 485424658 (mod 2415919104), clock 28, endpoint 8649272 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨485424658, 2415919104⟩, 28, [], 28⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485424658 2415919104 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 105392 (mod 524288): B = 485650450 (mod 2415919104), clock 28, endpoint 8653295 + 43046721 z. -/
def route300 : Chain :=
  ⟨⟨485650450, 2415919104⟩, 28, [], 28⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485650450 2415919104 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 105535 (mod 524288): B = 486309394 (mod 2415919104), clock 28, endpoint 233955965 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨486309394, 2415919104⟩, 28, [], 28⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486309394 2415919104 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 105607 (mod 524288): B = 486641170 (mod 2415919104), clock 28, endpoint 78038525 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨486641170, 2415919104⟩, 28, [], 28⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486641170 2415919104 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 106143 (mod 524288): B = 489111058 (mod 2415919104), clock 28, endpoint 26144867 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨489111058, 2415919104⟩, 28, [], 28⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489111058 2415919104 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 106523 (mod 524288): B = 490862098 (mod 2415919104), clock 28, endpoint 8746157 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨490862098, 2415919104⟩, 28, [], 28⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490862098 2415919104 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 106683 (mod 524288): B = 491599378 (mod 2415919104), clock 28, endpoint 26277878 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨491599378, 2415919104⟩, 28, [], 28⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491599378 2415919104 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 106887 (mod 524288): B = 492539410 (mod 2415919104), clock 28, endpoint 236953127 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨492539410, 2415919104⟩, 28, [], 28⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492539410 2415919104 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 106980 (mod 524288): B = 492967954 (mod 2415919104), clock 28, endpoint 8783678 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨492967954, 2415919104⟩, 28, [], 28⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492967954 2415919104 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 107152 (mod 524288): B = 493760530 (mod 2415919104), clock 28, endpoint 26393399 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨493760530, 2415919104⟩, 28, [], 28⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493760530 2415919104 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 107275 (mod 524288): B = 494327314 (mod 2415919104), clock 28, endpoint 26423696 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨494327314, 2415919104⟩, 28, [], 28⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494327314 2415919104 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 107599 (mod 524288): B = 495820306 (mod 2415919104), clock 28, endpoint 8834501 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨495820306, 2415919104⟩, 28, [], 28⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495820306 2415919104 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 107843 (mod 524288): B = 496944658 (mod 2415919104), clock 28, endpoint 8854535 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨496944658, 2415919104⟩, 28, [], 28⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496944658 2415919104 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 107951 (mod 524288): B = 497442322 (mod 2415919104), clock 28, endpoint 26590205 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨497442322, 2415919104⟩, 28, [], 28⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497442322 2415919104 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 108959 (mod 524288): B = 502087186 (mod 2415919104), clock 28, endpoint 8946164 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨502087186, 2415919104⟩, 28, [], 28⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502087186 2415919104 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 109175 (mod 524288): B = 503082514 (mod 2415919104), clock 28, endpoint 26891696 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨503082514, 2415919104⟩, 28, [], 28⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503082514 2415919104 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 109940 (mod 524288): B = 506607634 (mod 2415919104), clock 28, endpoint 27080126 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨506607634, 2415919104⟩, 28, [], 28⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506607634 2415919104 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 109969 (mod 524288): B = 506741266 (mod 2415919104), clock 28, endpoint 81261812 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨506741266, 2415919104⟩, 28, [], 28⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506741266 2415919104 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 110155 (mod 524288): B = 507598354 (mod 2415919104), clock 28, endpoint 81399251 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨507598354, 2415919104⟩, 28, [], 28⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507598354 2415919104 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 110225 (mod 524288): B = 507920914 (mod 2415919104), clock 28, endpoint 27150329 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨507920914, 2415919104⟩, 28, [], 28⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507920914 2415919104 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 110587 (mod 524288): B = 509589010 (mod 2415919104), clock 28, endpoint 27239492 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨509589010, 2415919104⟩, 28, [], 28⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509589010 2415919104 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 111248 (mod 524288): B = 512634898 (mod 2415919104), clock 28, endpoint 82206920 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨512634898, 2415919104⟩, 28, [], 28⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512634898 2415919104 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 111272 (mod 524288): B = 512745490 (mod 2415919104), clock 28, endpoint 9136073 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨512745490, 2415919104⟩, 28, [], 28⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512745490 2415919104 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 112004 (mod 524288): B = 516118546 (mod 2415919104), clock 28, endpoint 27588521 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨516118546, 2415919104⟩, 28, [], 28⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516118546 2415919104 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 112252 (mod 524288): B = 517261330 (mod 2415919104), clock 28, endpoint 3072179 + 14348907 z. -/
def route323 : Chain :=
  ⟨⟨517261330, 2415919104⟩, 28, [], 28⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517261330 2415919104 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 112479 (mod 524288): B = 518307346 (mod 2415919104), clock 28, endpoint 27705521 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨518307346, 2415919104⟩, 28, [], 28⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518307346 2415919104 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 113951 (mod 524288): B = 525090322 (mod 2415919104), clock 28, endpoint 9356033 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨525090322, 2415919104⟩, 28, [], 28⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525090322 2415919104 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 113983 (mod 524288): B = 525237778 (mod 2415919104), clock 28, endpoint 28075979 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨525237778, 2415919104⟩, 28, [], 28⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525237778 2415919104 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 114059 (mod 524288): B = 525587986 (mod 2415919104), clock 28, endpoint 28094699 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨525587986, 2415919104⟩, 28, [], 28⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525587986 2415919104 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 114143 (mod 524288): B = 525975058 (mod 2415919104), clock 28, endpoint 28115390 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨525975058, 2415919104⟩, 28, [], 28⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525975058 2415919104 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 114304 (mod 524288): B = 526716946 (mod 2415919104), clock 28, endpoint 3128339 + 14348907 z. -/
def route329 : Chain :=
  ⟨⟨526716946, 2415919104⟩, 28, [], 28⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526716946 2415919104 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 114876 (mod 524288): B = 529352722 (mod 2415919104), clock 28, endpoint 28295939 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨529352722, 2415919104⟩, 28, [], 28⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529352722 2415919104 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 115010 (mod 524288): B = 529970194 (mod 2415919104), clock 28, endpoint 9442982 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨529970194, 2415919104⟩, 28, [], 28⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529970194 2415919104 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 115068 (mod 524288): B = 530237458 (mod 2415919104), clock 28, endpoint 28343231 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨530237458, 2415919104⟩, 28, [], 28⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530237458 2415919104 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 115124 (mod 524288): B = 530495506 (mod 2415919104), clock 28, endpoint 9452342 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨530495506, 2415919104⟩, 28, [], 28⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530495506 2415919104 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 115332 (mod 524288): B = 531453970 (mod 2415919104), clock 28, endpoint 28408259 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨531453970, 2415919104⟩, 28, [], 28⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531453970 2415919104 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 115780 (mod 524288): B = 533518354 (mod 2415919104), clock 28, endpoint 28518608 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨533518354, 2415919104⟩, 28, [], 28⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533518354 2415919104 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 116063 (mod 524288): B = 534822418 (mod 2415919104), clock 28, endpoint 85764944 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨534822418, 2415919104⟩, 28, [], 28⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534822418 2415919104 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 117311 (mod 524288): B = 540573202 (mod 2415919104), clock 28, endpoint 28895717 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨540573202, 2415919104⟩, 28, [], 28⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540573202 2415919104 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 117975 (mod 524288): B = 543632914 (mod 2415919104), clock 28, endpoint 87177809 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨543632914, 2415919104⟩, 28, [], 28⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543632914 2415919104 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 119367 (mod 524288): B = 550047250 (mod 2415919104), clock 28, endpoint 9800714 + 43046721 z. -/
def route339 : Chain :=
  ⟨⟨550047250, 2415919104⟩, 28, [], 28⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550047250 2415919104 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 119473 (mod 524288): B = 550535698 (mod 2415919104), clock 28, endpoint 9809417 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨550535698, 2415919104⟩, 28, [], 28⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550535698 2415919104 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 119606 (mod 524288): B = 551148562 (mod 2415919104), clock 28, endpoint 3273446 + 14348907 z. -/
def route341 : Chain :=
  ⟨⟨551148562, 2415919104⟩, 28, [], 28⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551148562 2415919104 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 119987 (mod 524288): B = 552904210 (mod 2415919104), clock 28, endpoint 29554856 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨552904210, 2415919104⟩, 28, [], 28⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552904210 2415919104 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 120687 (mod 524288): B = 556129810 (mod 2415919104), clock 28, endpoint 89181830 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨556129810, 2415919104⟩, 28, [], 28⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556129810 2415919104 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 120843 (mod 524288): B = 556848658 (mod 2415919104), clock 28, endpoint 29765702 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨556848658, 2415919104⟩, 28, [], 28⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556848658 2415919104 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 121476 (mod 524288): B = 559765522 (mod 2415919104), clock 28, endpoint 9973874 + 43046721 z. -/
def route345 : Chain :=
  ⟨⟨559765522, 2415919104⟩, 28, [], 28⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559765522 2415919104 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 121995 (mod 524288): B = 562157074 (mod 2415919104), clock 28, endpoint 270445112 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨562157074, 2415919104⟩, 28, [], 28⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562157074 2415919104 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 122279 (mod 524288): B = 563465746 (mod 2415919104), clock 28, endpoint 30119411 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨563465746, 2415919104⟩, 28, [], 28⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563465746 2415919104 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 122513 (mod 524288): B = 564544018 (mod 2415919104), clock 28, endpoint 3353006 + 14348907 z. -/
def route348 : Chain :=
  ⟨⟨564544018, 2415919104⟩, 28, [], 28⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564544018 2415919104 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 122812 (mod 524288): B = 565921810 (mod 2415919104), clock 28, endpoint 10083566 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨565921810, 2415919104⟩, 28, [], 28⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565921810 2415919104 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 122993 (mod 524288): B = 566755858 (mod 2415919104), clock 28, endpoint 30295280 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨566755858, 2415919104⟩, 28, [], 28⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566755858 2415919104 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 123455 (mod 524288): B = 568884754 (mod 2415919104), clock 28, endpoint 10136360 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨568884754, 2415919104⟩, 28, [], 28⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568884754 2415919104 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 123855 (mod 524288): B = 570727954 (mod 2415919104), clock 28, endpoint 91522811 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨570727954, 2415919104⟩, 28, [], 28⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570727954 2415919104 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 124455 (mod 524288): B = 573492754 (mod 2415919104), clock 28, endpoint 91966178 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨573492754, 2415919104⟩, 28, [], 28⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573492754 2415919104 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 125007 (mod 524288): B = 576036370 (mod 2415919104), clock 28, endpoint 30791360 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨576036370, 2415919104⟩, 28, [], 28⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576036370 2415919104 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 125447 (mod 524288): B = 578063890 (mod 2415919104), clock 28, endpoint 30899738 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨578063890, 2415919104⟩, 28, [], 28⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578063890 2415919104 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 125471 (mod 524288): B = 578174482 (mod 2415919104), clock 28, endpoint 30905651 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨578174482, 2415919104⟩, 28, [], 28⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578174482 2415919104 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 125825 (mod 524288): B = 579805714 (mod 2415919104), clock 28, endpoint 10330949 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨579805714, 2415919104⟩, 28, [], 28⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579805714 2415919104 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 125876 (mod 524288): B = 580040722 (mod 2415919104), clock 28, endpoint 31005407 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨580040722, 2415919104⟩, 28, [], 28⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580040722 2415919104 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 126208 (mod 524288): B = 581570578 (mod 2415919104), clock 28, endpoint 10362395 + 43046721 z. -/
def route359 : Chain :=
  ⟨⟨581570578, 2415919104⟩, 28, [], 28⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581570578 2415919104 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 126351 (mod 524288): B = 582229522 (mod 2415919104), clock 28, endpoint 31122407 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨582229522, 2415919104⟩, 28, [], 28⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582229522 2415919104 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 126579 (mod 524288): B = 583280146 (mod 2415919104), clock 28, endpoint 31178567 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨583280146, 2415919104⟩, 28, [], 28⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583280146 2415919104 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 126644 (mod 524288): B = 583579666 (mod 2415919104), clock 28, endpoint 31194578 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨583579666, 2415919104⟩, 28, [], 28⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583579666 2415919104 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 126780 (mod 524288): B = 584206354 (mod 2415919104), clock 28, endpoint 31228076 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨584206354, 2415919104⟩, 28, [], 28⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584206354 2415919104 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 126795 (mod 524288): B = 584275474 (mod 2415919104), clock 28, endpoint 93695312 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨584275474, 2415919104⟩, 28, [], 28⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584275474 2415919104 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 126833 (mod 524288): B = 584450578 (mod 2415919104), clock 28, endpoint 93723392 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨584450578, 2415919104⟩, 28, [], 28⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584450578 2415919104 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 126837 (mod 524288): B = 584469010 (mod 2415919104), clock 28, endpoint 31242116 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨584469010, 2415919104⟩, 28, [], 28⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584469010 2415919104 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 126951 (mod 524288): B = 584994322 (mod 2415919104), clock 28, endpoint 31270196 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨584994322, 2415919104⟩, 28, [], 28⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584994322 2415919104 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 127243 (mod 524288): B = 586339858 (mod 2415919104), clock 28, endpoint 846237233 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨586339858, 2415919104⟩, 28, [], 28⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586339858 2415919104 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 129659 (mod 524288): B = 597472786 (mod 2415919104), clock 28, endpoint 95811653 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨597472786, 2415919104⟩, 28, [], 28⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597472786 2415919104 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 130119 (mod 524288): B = 599592466 (mod 2415919104), clock 28, endpoint 32050523 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨599592466, 2415919104⟩, 28, [], 28⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599592466 2415919104 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 130728 (mod 524288): B = 602398738 (mod 2415919104), clock 28, endpoint 10733510 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨602398738, 2415919104⟩, 28, [], 28⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602398738 2415919104 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 131115 (mod 524288): B = 604182034 (mod 2415919104), clock 28, endpoint 32295854 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨604182034, 2415919104⟩, 28, [], 28⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604182034 2415919104 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 131441 (mod 524288): B = 605684242 (mod 2415919104), clock 28, endpoint 32376152 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨605684242, 2415919104⟩, 28, [], 28⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605684242 2415919104 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 132137 (mod 524288): B = 608891410 (mod 2415919104), clock 28, endpoint 10849196 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨608891410, 2415919104⟩, 28, [], 28⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608891410 2415919104 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 132459 (mod 524288): B = 610375186 (mod 2415919104), clock 28, endpoint 32626901 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨610375186, 2415919104⟩, 28, [], 28⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610375186 2415919104 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 132687 (mod 524288): B = 611425810 (mod 2415919104), clock 28, endpoint 32683061 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨611425810, 2415919104⟩, 28, [], 28⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611425810 2415919104 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 132831 (mod 524288): B = 612089362 (mod 2415919104), clock 28, endpoint 32718530 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨612089362, 2415919104⟩, 28, [], 28⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612089362 2415919104 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 132903 (mod 524288): B = 612421138 (mod 2415919104), clock 28, endpoint 98208794 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨612421138, 2415919104⟩, 28, [], 28⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612421138 2415919104 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 132935 (mod 524288): B = 612568594 (mod 2415919104), clock 28, endpoint 10914716 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨612568594, 2415919104⟩, 28, [], 28⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612568594 2415919104 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 133655 (mod 524288): B = 615886354 (mod 2415919104), clock 28, endpoint 98764481 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨615886354, 2415919104⟩, 28, [], 28⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615886354 2415919104 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 134125 (mod 524288): B = 618052114 (mod 2415919104), clock 28, endpoint 33037262 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨618052114, 2415919104⟩, 28, [], 28⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618052114 2415919104 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 134353 (mod 524288): B = 619102738 (mod 2415919104), clock 28, endpoint 33093422 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨619102738, 2415919104⟩, 28, [], 28⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619102738 2415919104 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 134639 (mod 524288): B = 620420626 (mod 2415919104), clock 28, endpoint 33163868 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨620420626, 2415919104⟩, 28, [], 28⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620420626 2415919104 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 134711 (mod 524288): B = 620752402 (mod 2415919104), clock 28, endpoint 99544808 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨620752402, 2415919104⟩, 28, [], 28⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620752402 2415919104 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 135248 (mod 524288): B = 623226898 (mod 2415919104), clock 28, endpoint 11104625 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨623226898, 2415919104⟩, 28, [], 28⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623226898 2415919104 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 135281 (mod 524288): B = 623378962 (mod 2415919104), clock 28, endpoint 99966008 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨623378962, 2415919104⟩, 28, [], 28⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623378962 2415919104 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 135403 (mod 524288): B = 623941138 (mod 2415919104), clock 28, endpoint 100056161 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨623941138, 2415919104⟩, 28, [], 28⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623941138 2415919104 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 135647 (mod 524288): B = 625065490 (mod 2415919104), clock 28, endpoint 11137385 + 43046721 z. -/
def route388 : Chain :=
  ⟨⟨625065490, 2415919104⟩, 28, [], 28⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625065490 2415919104 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 135879 (mod 524288): B = 626134546 (mod 2415919104), clock 28, endpoint 33469301 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨626134546, 2415919104⟩, 28, [], 28⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626134546 2415919104 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 136053 (mod 524288): B = 626936338 (mod 2415919104), clock 28, endpoint 100536473 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨626936338, 2415919104⟩, 28, [], 28⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626936338 2415919104 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 136332 (mod 524288): B = 628221970 (mod 2415919104), clock 28, endpoint 33580880 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨628221970, 2415919104⟩, 28, [], 28⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628221970 2415919104 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 136354 (mod 524288): B = 628323346 (mod 2415919104), clock 28, endpoint 11195435 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨628323346, 2415919104⟩, 28, [], 28⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628323346 2415919104 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 136380 (mod 524288): B = 628443154 (mod 2415919104), clock 28, endpoint 11197568 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨628443154, 2415919104⟩, 28, [], 28⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628443154 2415919104 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 137345 (mod 524288): B = 632889874 (mod 2415919104), clock 28, endpoint 33830399 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨632889874, 2415919104⟩, 28, [], 28⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632889874 2415919104 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 137759 (mod 524288): B = 634797586 (mod 2415919104), clock 28, endpoint 3770264 + 14348907 z. -/
def route395 : Chain :=
  ⟨⟨634797586, 2415919104⟩, 28, [], 28⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634797586 2415919104 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 137969 (mod 524288): B = 635765266 (mod 2415919104), clock 28, endpoint 33984098 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨635765266, 2415919104⟩, 28, [], 28⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635765266 2415919104 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 138221 (mod 524288): B = 636926482 (mod 2415919104), clock 28, endpoint 102138509 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨636926482, 2415919104⟩, 28, [], 28⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636926482 2415919104 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 139031 (mod 524288): B = 640658962 (mod 2415919104), clock 28, endpoint 34245686 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨640658962, 2415919104⟩, 28, [], 28⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640658962 2415919104 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 139121 (mod 524288): B = 641073682 (mod 2415919104), clock 28, endpoint 308410679 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨641073682, 2415919104⟩, 28, [], 28⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641073682 2415919104 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 139239 (mod 524288): B = 641617426 (mod 2415919104), clock 28, endpoint 102890756 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨641617426, 2415919104⟩, 28, [], 28⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641617426 2415919104 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 139499 (mod 524288): B = 642815506 (mod 2415919104), clock 28, endpoint 11453654 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨642815506, 2415919104⟩, 28, [], 28⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642815506 2415919104 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 139507 (mod 524288): B = 642852370 (mod 2415919104), clock 28, endpoint 11454311 + 43046721 z. -/
def route402 : Chain :=
  ⟨⟨642852370, 2415919104⟩, 28, [], 28⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642852370 2415919104 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 140261 (mod 524288): B = 646326802 (mod 2415919104), clock 28, endpoint 34548653 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨646326802, 2415919104⟩, 28, [], 28⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646326802 2415919104 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 140439 (mod 524288): B = 647147026 (mod 2415919104), clock 28, endpoint 103777490 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨647147026, 2415919104⟩, 28, [], 28⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647147026 2415919104 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 140623 (mod 524288): B = 647994898 (mod 2415919104), clock 28, endpoint 11545940 + 43046721 z. -/
def route405 : Chain :=
  ⟨⟨647994898, 2415919104⟩, 28, [], 28⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647994898 2415919104 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 140753 (mod 524288): B = 648593938 (mod 2415919104), clock 28, endpoint 11556614 + 43046721 z. -/
def route406 : Chain :=
  ⟨⟨648593938, 2415919104⟩, 28, [], 28⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648593938 2415919104 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 141657 (mod 524288): B = 652759570 (mod 2415919104), clock 28, endpoint 11630837 + 43046721 z. -/
def route407 : Chain :=
  ⟨⟨652759570, 2415919104⟩, 28, [], 28⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652759570 2415919104 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 142599 (mod 524288): B = 657100306 (mod 2415919104), clock 28, endpoint 105373613 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨657100306, 2415919104⟩, 28, [], 28⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657100306 2415919104 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 142612 (mod 524288): B = 657160210 (mod 2415919104), clock 28, endpoint 35127740 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨657160210, 2415919104⟩, 28, [], 28⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657160210 2415919104 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 143551 (mod 524288): B = 661487122 (mod 2415919104), clock 28, endpoint 35359031 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨661487122, 2415919104⟩, 28, [], 28⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661487122 2415919104 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 143668 (mod 524288): B = 662026258 (mod 2415919104), clock 28, endpoint 35387849 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨662026258, 2415919104⟩, 28, [], 28⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662026258 2415919104 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 144052 (mod 524288): B = 663795730 (mod 2415919104), clock 28, endpoint 106447304 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨663795730, 2415919104⟩, 28, [], 28⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663795730 2415919104 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 144644 (mod 524288): B = 666523666 (mod 2415919104), clock 28, endpoint 106884758 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨666523666, 2415919104⟩, 28, [], 28⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666523666 2415919104 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 145180 (mod 524288): B = 668993554 (mod 2415919104), clock 28, endpoint 35760278 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨668993554, 2415919104⟩, 28, [], 28⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668993554 2415919104 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 145415 (mod 524288): B = 670076434 (mod 2415919104), clock 28, endpoint 107454485 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨670076434, 2415919104⟩, 28, [], 28⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 670076434 2415919104 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 146160 (mod 524288): B = 673509394 (mod 2415919104), clock 28, endpoint 36001667 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨673509394, 2415919104⟩, 28, [], 28⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673509394 2415919104 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 146695 (mod 524288): B = 675974674 (mod 2415919104), clock 28, endpoint 325201007 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨675974674, 2415919104⟩, 28, [], 28⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675974674 2415919104 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 147473 (mod 524288): B = 679559698 (mod 2415919104), clock 28, endpoint 36325079 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨679559698, 2415919104⟩, 28, [], 28⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679559698 2415919104 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 147635 (mod 524288): B = 680306194 (mod 2415919104), clock 28, endpoint 12121661 + 43046721 z. -/
def route419 : Chain :=
  ⟨⟨680306194, 2415919104⟩, 28, [], 28⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680306194 2415919104 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 148148 (mod 524288): B = 682670098 (mod 2415919104), clock 28, endpoint 12163781 + 43046721 z. -/
def route420 : Chain :=
  ⟨⟨682670098, 2415919104⟩, 28, [], 28⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682670098 2415919104 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 148167 (mod 524288): B = 682757650 (mod 2415919104), clock 28, endpoint 4055114 + 14348907 z. -/
def route421 : Chain :=
  ⟨⟨682757650, 2415919104⟩, 28, [], 28⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682757650 2415919104 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 148319 (mod 524288): B = 683458066 (mod 2415919104), clock 28, endpoint 12177821 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨683458066, 2415919104⟩, 28, [], 28⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683458066 2415919104 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 148348 (mod 524288): B = 683591698 (mod 2415919104), clock 28, endpoint 36540605 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨683591698, 2415919104⟩, 28, [], 28⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683591698 2415919104 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 149633 (mod 524288): B = 689512978 (mod 2415919104), clock 28, endpoint 4095236 + 14348907 z. -/
def route424 : Chain :=
  ⟨⟨689512978, 2415919104⟩, 28, [], 28⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689512978 2415919104 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 149639 (mod 524288): B = 689540626 (mod 2415919104), clock 28, endpoint 110575793 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨689540626, 2415919104⟩, 28, [], 28⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689540626 2415919104 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 150349 (mod 524288): B = 692812306 (mod 2415919104), clock 28, endpoint 1371611 + 4782969 z. -/
def route426 : Chain :=
  ⟨⟨692812306, 2415919104⟩, 28, [], 28⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692812306 2415919104 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 150404 (mod 524288): B = 693065746 (mod 2415919104), clock 28, endpoint 12349010 + 43046721 z. -/
def route427 : Chain :=
  ⟨⟨693065746, 2415919104⟩, 28, [], 28⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693065746 2415919104 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 150477 (mod 524288): B = 693402130 (mod 2415919104), clock 28, endpoint 12355004 + 43046721 z. -/
def route428 : Chain :=
  ⟨⟨693402130, 2415919104⟩, 28, [], 28⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693402130 2415919104 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 150537 (mod 524288): B = 693678610 (mod 2415919104), clock 28, endpoint 4119977 + 14348907 z. -/
def route429 : Chain :=
  ⟨⟨693678610, 2415919104⟩, 28, [], 28⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693678610 2415919104 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 151381 (mod 524288): B = 697567762 (mod 2415919104), clock 28, endpoint 12429227 + 43046721 z. -/
def route430 : Chain :=
  ⟨⟨697567762, 2415919104⟩, 28, [], 28⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697567762 2415919104 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 152383 (mod 524288): B = 702184978 (mod 2415919104), clock 28, endpoint 12511496 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨702184978, 2415919104⟩, 28, [], 28⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702184978 2415919104 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 152477 (mod 524288): B = 702618130 (mod 2415919104), clock 28, endpoint 37557641 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨702618130, 2415919104⟩, 28, [], 28⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702618130 2415919104 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 152516 (mod 524288): B = 702797842 (mod 2415919104), clock 28, endpoint 4174139 + 14348907 z. -/
def route433 : Chain :=
  ⟨⟨702797842, 2415919104⟩, 28, [], 28⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702797842 2415919104 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 152583 (mod 524288): B = 703106578 (mod 2415919104), clock 28, endpoint 37583750 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨703106578, 2415919104⟩, 28, [], 28⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703106578 2415919104 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 152651 (mod 524288): B = 703419922 (mod 2415919104), clock 28, endpoint 338404493 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨703419922, 2415919104⟩, 28, [], 28⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703419922 2415919104 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 152693 (mod 524288): B = 703613458 (mod 2415919104), clock 28, endpoint 112832534 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨703613458, 2415919104⟩, 28, [], 28⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703613458 2415919104 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 152727 (mod 524288): B = 703770130 (mod 2415919104), clock 28, endpoint 338572973 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨703770130, 2415919104⟩, 28, [], 28⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703770130 2415919104 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 152811 (mod 524288): B = 704157202 (mod 2415919104), clock 28, endpoint 338759192 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨704157202, 2415919104⟩, 28, [], 28⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704157202 2415919104 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 153856 (mod 524288): B = 708972562 (mod 2415919104), clock 28, endpoint 37897310 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨708972562, 2415919104⟩, 28, [], 28⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708972562 2415919104 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 153873 (mod 524288): B = 709050898 (mod 2415919104), clock 28, endpoint 12633833 + 43046721 z. -/
def route440 : Chain :=
  ⟨⟨709050898, 2415919104⟩, 28, [], 28⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709050898 2415919104 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 153924 (mod 524288): B = 709285906 (mod 2415919104), clock 28, endpoint 37914059 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨709285906, 2415919104⟩, 28, [], 28⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709285906 2415919104 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 153943 (mod 524288): B = 709373458 (mod 2415919104), clock 28, endpoint 37918739 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨709373458, 2415919104⟩, 28, [], 28⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709373458 2415919104 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 154191 (mod 524288): B = 710516242 (mod 2415919104), clock 28, endpoint 12659942 + 43046721 z. -/
def route443 : Chain :=
  ⟨⟨710516242, 2415919104⟩, 28, [], 28⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710516242 2415919104 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 154839 (mod 524288): B = 713502226 (mod 2415919104), clock 28, endpoint 343254935 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨713502226, 2415919104⟩, 28, [], 28⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713502226 2415919104 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 155057 (mod 524288): B = 714506770 (mod 2415919104), clock 28, endpoint 4243682 + 14348907 z. -/
def route445 : Chain :=
  ⟨⟨714506770, 2415919104⟩, 28, [], 28⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714506770 2415919104 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 155732 (mod 524288): B = 717617170 (mod 2415919104), clock 28, endpoint 38359397 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨717617170, 2415919104⟩, 28, [], 28⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717617170 2415919104 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 156683 (mod 524288): B = 721999378 (mod 2415919104), clock 28, endpoint 12864548 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨721999378, 2415919104⟩, 28, [], 28⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721999378 2415919104 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 156932 (mod 524288): B = 723146770 (mod 2415919104), clock 28, endpoint 347894777 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨723146770, 2415919104⟩, 28, [], 28⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723146770 2415919104 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 157404 (mod 524288): B = 725321746 (mod 2415919104), clock 28, endpoint 38771237 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨725321746, 2415919104⟩, 28, [], 28⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725321746 2415919104 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 157681 (mod 524288): B = 726598162 (mod 2415919104), clock 28, endpoint 38839466 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨726598162, 2415919104⟩, 28, [], 28⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726598162 2415919104 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 157711 (mod 524288): B = 726736402 (mod 2415919104), clock 28, endpoint 38846855 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨726736402, 2415919104⟩, 28, [], 28⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726736402 2415919104 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 157873 (mod 524288): B = 727482898 (mod 2415919104), clock 28, endpoint 38886758 + 129140163 z. -/
def route452 : Chain :=
  ⟨⟨727482898, 2415919104⟩, 28, [], 28⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727482898 2415919104 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 158605 (mod 524288): B = 730855954 (mod 2415919104), clock 28, endpoint 13022354 + 43046721 z. -/
def route453 : Chain :=
  ⟨⟨730855954, 2415919104⟩, 28, [], 28⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730855954 2415919104 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 158763 (mod 524288): B = 731584018 (mod 2415919104), clock 28, endpoint 117317936 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨731584018, 2415919104⟩, 28, [], 28⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731584018 2415919104 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 159071 (mod 524288): B = 733003282 (mod 2415919104), clock 28, endpoint 39181844 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨733003282, 2415919104⟩, 28, [], 28⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733003282 2415919104 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 159147 (mod 524288): B = 733353490 (mod 2415919104), clock 28, endpoint 39200564 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨733353490, 2415919104⟩, 28, [], 28⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733353490 2415919104 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 159876 (mod 524288): B = 736712722 (mod 2415919104), clock 28, endpoint 118140383 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨736712722, 2415919104⟩, 28, [], 28⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736712722 2415919104 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 159884 (mod 524288): B = 736749586 (mod 2415919104), clock 28, endpoint 118146296 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨736749586, 2415919104⟩, 28, [], 28⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736749586 2415919104 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 160343 (mod 524288): B = 738864658 (mod 2415919104), clock 28, endpoint 118485470 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨738864658, 2415919104⟩, 28, [], 28⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738864658 2415919104 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 161468 (mod 524288): B = 744048658 (mod 2415919104), clock 28, endpoint 39772262 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨744048658, 2415919104⟩, 28, [], 28⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744048658 2415919104 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 161855 (mod 524288): B = 745831954 (mod 2415919104), clock 28, endpoint 119602757 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨745831954, 2415919104⟩, 28, [], 28⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745831954 2415919104 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 161887 (mod 524288): B = 745979410 (mod 2415919104), clock 28, endpoint 13291823 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨745979410, 2415919104⟩, 28, [], 28⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745979410 2415919104 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 162315 (mod 524288): B = 747951634 (mod 2415919104), clock 28, endpoint 39980891 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨747951634, 2415919104⟩, 28, [], 28⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747951634 2415919104 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 162372 (mod 524288): B = 748214290 (mod 2415919104), clock 28, endpoint 39994931 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨748214290, 2415919104⟩, 28, [], 28⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748214290 2415919104 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 162855 (mod 524288): B = 750439954 (mod 2415919104), clock 28, endpoint 120341702 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨750439954, 2415919104⟩, 28, [], 28⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750439954 2415919104 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 163477 (mod 524288): B = 753306130 (mod 2415919104), clock 28, endpoint 40267109 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨753306130, 2415919104⟩, 28, [], 28⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753306130 2415919104 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 163644 (mod 524288): B = 754075666 (mod 2415919104), clock 28, endpoint 120924731 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨754075666, 2415919104⟩, 28, [], 28⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754075666 2415919104 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 163729 (mod 524288): B = 754467346 (mod 2415919104), clock 28, endpoint 4481021 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨754467346, 2415919104⟩, 28, [], 28⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754467346 2415919104 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 163752 (mod 524288): B = 754573330 (mod 2415919104), clock 28, endpoint 13444949 + 43046721 z. -/
def route469 : Chain :=
  ⟨⟨754573330, 2415919104⟩, 28, [], 28⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754573330 2415919104 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 163819 (mod 524288): B = 754882066 (mod 2415919104), clock 28, endpoint 40351349 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨754882066, 2415919104⟩, 28, [], 28⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754882066 2415919104 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 163980 (mod 524288): B = 755623954 (mod 2415919104), clock 28, endpoint 13463669 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨755623954, 2415919104⟩, 28, [], 28⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755623954 2415919104 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 164807 (mod 524288): B = 759434770 (mod 2415919104), clock 28, endpoint 40594709 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨759434770, 2415919104⟩, 28, [], 28⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759434770 2415919104 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 164948 (mod 524288): B = 760084498 (mod 2415919104), clock 28, endpoint 121888316 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨760084498, 2415919104⟩, 28, [], 28⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760084498 2415919104 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 164951 (mod 524288): B = 760098322 (mod 2415919104), clock 28, endpoint 40630178 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨760098322, 2415919104⟩, 28, [], 28⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760098322 2415919104 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 165284 (mod 524288): B = 761632786 (mod 2415919104), clock 28, endpoint 40712201 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨761632786, 2415919104⟩, 28, [], 28⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761632786 2415919104 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 165617 (mod 524288): B = 763167250 (mod 2415919104), clock 28, endpoint 13598075 + 43046721 z. -/
def route476 : Chain :=
  ⟨⟨763167250, 2415919104⟩, 28, [], 28⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763167250 2415919104 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 165969 (mod 524288): B = 764789266 (mod 2415919104), clock 28, endpoint 40880927 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨764789266, 2415919104⟩, 28, [], 28⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764789266 2415919104 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 166212 (mod 524288): B = 765909010 (mod 2415919104), clock 28, endpoint 122822345 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨765909010, 2415919104⟩, 28, [], 28⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765909010 2415919104 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 166431 (mod 524288): B = 766918162 (mod 2415919104), clock 28, endpoint 13664909 + 43046721 z. -/
def route479 : Chain :=
  ⟨⟨766918162, 2415919104⟩, 28, [], 28⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766918162 2415919104 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 166660 (mod 524288): B = 767973394 (mod 2415919104), clock 28, endpoint 123153392 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨767973394, 2415919104⟩, 28, [], 28⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767973394 2415919104 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 166733 (mod 524288): B = 768309778 (mod 2415919104), clock 28, endpoint 4563236 + 14348907 z. -/
def route481 : Chain :=
  ⟨⟨768309778, 2415919104⟩, 28, [], 28⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768309778 2415919104 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 166927 (mod 524288): B = 769203730 (mod 2415919104), clock 28, endpoint 123350690 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨769203730, 2415919104⟩, 28, [], 28⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769203730 2415919104 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 167405 (mod 524288): B = 771406354 (mod 2415919104), clock 28, endpoint 41234636 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨771406354, 2415919104⟩, 28, [], 28⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771406354 2415919104 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 167812 (mod 524288): B = 773281810 (mod 2415919104), clock 28, endpoint 41334887 + 129140163 z. -/
def route484 : Chain :=
  ⟨⟨773281810, 2415919104⟩, 28, [], 28⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773281810 2415919104 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 169585 (mod 524288): B = 781451794 (mod 2415919104), clock 28, endpoint 41771603 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨781451794, 2415919104⟩, 28, [], 28⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781451794 2415919104 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 169716 (mod 524288): B = 782055442 (mod 2415919104), clock 28, endpoint 4644875 + 14348907 z. -/
def route486 : Chain :=
  ⟨⟨782055442, 2415919104⟩, 28, [], 28⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782055442 2415919104 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 169767 (mod 524288): B = 782290450 (mod 2415919104), clock 28, endpoint 376347890 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨782290450, 2415919104⟩, 28, [], 28⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782290450 2415919104 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 169791 (mod 524288): B = 782401042 (mod 2415919104), clock 28, endpoint 41822345 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨782401042, 2415919104⟩, 28, [], 28⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782401042 2415919104 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 170708 (mod 524288): B = 786626578 (mod 2415919104), clock 28, endpoint 42048215 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨786626578, 2415919104⟩, 28, [], 28⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786626578 2415919104 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 171025 (mod 524288): B = 788087314 (mod 2415919104), clock 28, endpoint 126378893 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨788087314, 2415919104⟩, 28, [], 28⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788087314 2415919104 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 171684 (mod 524288): B = 791123986 (mod 2415919104), clock 28, endpoint 14096207 + 43046721 z. -/
def route491 : Chain :=
  ⟨⟨791123986, 2415919104⟩, 28, [], 28⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791123986 2415919104 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 171855 (mod 524288): B = 791911954 (mod 2415919104), clock 28, endpoint 14110247 + 43046721 z. -/
def route492 : Chain :=
  ⟨⟨791911954, 2415919104⟩, 28, [], 28⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791911954 2415919104 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 172149 (mod 524288): B = 793266706 (mod 2415919104), clock 28, endpoint 127209467 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨793266706, 2415919104⟩, 28, [], 28⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793266706 2415919104 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 172503 (mod 524288): B = 794897938 (mod 2415919104), clock 28, endpoint 42490352 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨794897938, 2415919104⟩, 28, [], 28⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794897938 2415919104 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 173218 (mod 524288): B = 798192658 (mod 2415919104), clock 28, endpoint 1580240 + 4782969 z. -/
def route495 : Chain :=
  ⟨⟨798192658, 2415919104⟩, 28, [], 28⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798192658 2415919104 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 173524 (mod 524288): B = 799602706 (mod 2415919104), clock 28, endpoint 42741839 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨799602706, 2415919104⟩, 28, [], 28⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799602706 2415919104 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 173981 (mod 524288): B = 801708562 (mod 2415919104), clock 28, endpoint 14284802 + 43046721 z. -/
def route497 : Chain :=
  ⟨⟨801708562, 2415919104⟩, 28, [], 28⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801708562 2415919104 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 174417 (mod 524288): B = 803717650 (mod 2415919104), clock 28, endpoint 42961799 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨803717650, 2415919104⟩, 28, [], 28⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803717650 2415919104 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 174567 (mod 524288): B = 804408850 (mod 2415919104), clock 28, endpoint 14332916 + 43046721 z. -/
def route499 : Chain :=
  ⟨⟨804408850, 2415919104⟩, 28, [], 28⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804408850 2415919104 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 174759 (mod 524288): B = 805293586 (mod 2415919104), clock 28, endpoint 43046039 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨805293586, 2415919104⟩, 28, [], 28⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805293586 2415919104 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 174885 (mod 524288): B = 805874194 (mod 2415919104), clock 28, endpoint 14359025 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨805874194, 2415919104⟩, 28, [], 28⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805874194 2415919104 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 175093 (mod 524288): B = 806832658 (mod 2415919104), clock 28, endpoint 43128308 + 129140163 z. -/
def route502 : Chain :=
  ⟨⟨806832658, 2415919104⟩, 28, [], 28⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806832658 2415919104 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 175121 (mod 524288): B = 806961682 (mod 2415919104), clock 28, endpoint 14378402 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨806961682, 2415919104⟩, 28, [], 28⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806961682 2415919104 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 175492 (mod 524288): B = 808671250 (mod 2415919104), clock 28, endpoint 43226588 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨808671250, 2415919104⟩, 28, [], 28⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808671250 2415919104 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 176107 (mod 524288): B = 811505170 (mod 2415919104), clock 28, endpoint 130134215 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨811505170, 2415919104⟩, 28, [], 28⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811505170 2415919104 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 176245 (mod 524288): B = 812141074 (mod 2415919104), clock 28, endpoint 14470688 + 43046721 z. -/
def route506 : Chain :=
  ⟨⟨812141074, 2415919104⟩, 28, [], 28⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812141074 2415919104 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 176839 (mod 524288): B = 814878226 (mod 2415919104), clock 28, endpoint 14519459 + 43046721 z. -/
def route507 : Chain :=
  ⟨⟨814878226, 2415919104⟩, 28, [], 28⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814878226 2415919104 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 177471 (mod 524288): B = 817790482 (mod 2415919104), clock 28, endpoint 43714046 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨817790482, 2415919104⟩, 28, [], 28⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817790482 2415919104 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 177792 (mod 524288): B = 819269650 (mod 2415919104), clock 28, endpoint 14597705 + 43046721 z. -/
def route509 : Chain :=
  ⟨⟨819269650, 2415919104⟩, 28, [], 28⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819269650 2415919104 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 178257 (mod 524288): B = 821412370 (mod 2415919104), clock 28, endpoint 131722949 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨821412370, 2415919104⟩, 28, [], 28⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821412370 2415919104 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 178305 (mod 524288): B = 821633554 (mod 2415919104), clock 28, endpoint 14639825 + 43046721 z. -/
def route511 : Chain :=
  ⟨⟨821633554, 2415919104⟩, 28, [], 28⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821633554 2415919104 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 178405 (mod 524288): B = 822094354 (mod 2415919104), clock 28, endpoint 43944104 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨822094354, 2415919104⟩, 28, [], 28⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822094354 2415919104 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 178953 (mod 524288): B = 824619538 (mod 2415919104), clock 28, endpoint 44079086 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨824619538, 2415919104⟩, 28, [], 28⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824619538 2415919104 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 178976 (mod 524288): B = 824725522 (mod 2415919104), clock 28, endpoint 4898306 + 14348907 z. -/
def route514 : Chain :=
  ⟨⟨824725522, 2415919104⟩, 28, [], 28⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824725522 2415919104 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 179137 (mod 524288): B = 825467410 (mod 2415919104), clock 28, endpoint 44124407 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨825467410, 2415919104⟩, 28, [], 28⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825467410 2415919104 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 179173 (mod 524288): B = 825633298 (mod 2415919104), clock 28, endpoint 44133275 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨825633298, 2415919104⟩, 28, [], 28⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825633298 2415919104 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 179185 (mod 524288): B = 825688594 (mod 2415919104), clock 28, endpoint 14712077 + 43046721 z. -/
def route517 : Chain :=
  ⟨⟨825688594, 2415919104⟩, 28, [], 28⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825688594 2415919104 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 179279 (mod 524288): B = 826121746 (mod 2415919104), clock 28, endpoint 44159384 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨826121746, 2415919104⟩, 28, [], 28⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826121746 2415919104 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 179332 (mod 524288): B = 826365970 (mod 2415919104), clock 28, endpoint 132517316 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨826365970, 2415919104⟩, 28, [], 28⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826365970 2415919104 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 179467 (mod 524288): B = 826988050 (mod 2415919104), clock 28, endpoint 132617072 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨826988050, 2415919104⟩, 28, [], 28⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826988050 2415919104 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 179495 (mod 524288): B = 827117074 (mod 2415919104), clock 28, endpoint 132637763 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨827117074, 2415919104⟩, 28, [], 28⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827117074 2415919104 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 180247 (mod 524288): B = 830582290 (mod 2415919104), clock 28, endpoint 133193450 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨830582290, 2415919104⟩, 28, [], 28⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830582290 2415919104 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 181311 (mod 524288): B = 835485202 (mod 2415919104), clock 28, endpoint 133979690 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨835485202, 2415919104⟩, 28, [], 28⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835485202 2415919104 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 182283 (mod 524288): B = 839964178 (mod 2415919104), clock 28, endpoint 134697944 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨839964178, 2415919104⟩, 28, [], 28⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839964178 2415919104 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 183216 (mod 524288): B = 844263442 (mod 2415919104), clock 28, endpoint 15043043 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨844263442, 2415919104⟩, 28, [], 28⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844263442 2415919104 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 183419 (mod 524288): B = 845198866 (mod 2415919104), clock 28, endpoint 45179129 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨845198866, 2415919104⟩, 28, [], 28⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845198866 2415919104 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 183428 (mod 524288): B = 845240338 (mod 2415919104), clock 28, endpoint 15060449 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨845240338, 2415919104⟩, 28, [], 28⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845240338 2415919104 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 183563 (mod 524288): B = 845862418 (mod 2415919104), clock 28, endpoint 406931384 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨845862418, 2415919104⟩, 28, [], 28⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845862418 2415919104 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 183663 (mod 524288): B = 846323218 (mod 2415919104), clock 28, endpoint 135717689 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨846323218, 2415919104⟩, 28, [], 28⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846323218 2415919104 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 183780 (mod 524288): B = 846862354 (mod 2415919104), clock 28, endpoint 45268049 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨846862354, 2415919104⟩, 28, [], 28⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846862354 2415919104 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 184027 (mod 524288): B = 848000530 (mod 2415919104), clock 28, endpoint 45328889 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨848000530, 2415919104⟩, 28, [], 28⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848000530 2415919104 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 184145 (mod 524288): B = 848544274 (mod 2415919104), clock 28, endpoint 136073864 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨848544274, 2415919104⟩, 28, [], 28⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848544274 2415919104 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 185223 (mod 524288): B = 853511698 (mod 2415919104), clock 28, endpoint 136870445 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨853511698, 2415919104⟩, 28, [], 28⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853511698 2415919104 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 185407 (mod 524288): B = 854359570 (mod 2415919104), clock 28, endpoint 15222935 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨854359570, 2415919104⟩, 28, [], 28⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854359570 2415919104 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 185908 (mod 524288): B = 856668178 (mod 2415919104), clock 28, endpoint 137376623 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨856668178, 2415919104⟩, 28, [], 28⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856668178 2415919104 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 186564 (mod 524288): B = 859691026 (mod 2415919104), clock 28, endpoint 1240752350 + 3486784401 z. -/
def route536 : Chain :=
  ⟨⟨859691026, 2415919104⟩, 28, [], 28⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859691026 2415919104 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 186975 (mod 524288): B = 861584914 (mod 2415919104), clock 28, endpoint 46055027 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨861584914, 2415919104⟩, 28, [], 28⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861584914 2415919104 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 187024 (mod 524288): B = 861810706 (mod 2415919104), clock 28, endpoint 46067096 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨861810706, 2415919104⟩, 28, [], 28⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861810706 2415919104 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 187260 (mod 524288): B = 862898194 (mod 2415919104), clock 28, endpoint 46125227 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨862898194, 2415919104⟩, 28, [], 28⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862898194 2415919104 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 187339 (mod 524288): B = 863262226 (mod 2415919104), clock 28, endpoint 46144685 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨863262226, 2415919104⟩, 28, [], 28⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863262226 2415919104 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 187396 (mod 524288): B = 863524882 (mod 2415919104), clock 28, endpoint 46158725 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨863524882, 2415919104⟩, 28, [], 28⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863524882 2415919104 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 187399 (mod 524288): B = 863538706 (mod 2415919104), clock 28, endpoint 138478391 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨863538706, 2415919104⟩, 28, [], 28⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863538706 2415919104 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 188214 (mod 524288): B = 867294226 (mod 2415919104), clock 28, endpoint 15453404 + 43046721 z. -/
def route543 : Chain :=
  ⟨⟨867294226, 2415919104⟩, 28, [], 28⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867294226 2415919104 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 188241 (mod 524288): B = 867418642 (mod 2415919104), clock 28, endpoint 15455621 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨867418642, 2415919104⟩, 28, [], 28⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867418642 2415919104 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 188836 (mod 524288): B = 870160402 (mod 2415919104), clock 28, endpoint 139540259 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨870160402, 2415919104⟩, 28, [], 28⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870160402 2415919104 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 188909 (mod 524288): B = 870496786 (mod 2415919104), clock 28, endpoint 15510467 + 43046721 z. -/
def route546 : Chain :=
  ⟨⟨870496786, 2415919104⟩, 28, [], 28⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870496786 2415919104 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 189367 (mod 524288): B = 872607250 (mod 2415919104), clock 28, endpoint 419797910 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨872607250, 2415919104⟩, 28, [], 28⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872607250 2415919104 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 189581 (mod 524288): B = 873593362 (mod 2415919104), clock 28, endpoint 46696925 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨873593362, 2415919104⟩, 28, [], 28⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873593362 2415919104 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 191153 (mod 524288): B = 880837138 (mod 2415919104), clock 28, endpoint 47084132 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨880837138, 2415919104⟩, 28, [], 28⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880837138 2415919104 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 191540 (mod 524288): B = 882620434 (mod 2415919104), clock 28, endpoint 141538367 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨882620434, 2415919104⟩, 28, [], 28⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882620434 2415919104 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 191711 (mod 524288): B = 883408402 (mod 2415919104), clock 28, endpoint 141664727 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨883408402, 2415919104⟩, 28, [], 28⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883408402 2415919104 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 192095 (mod 524288): B = 885177874 (mod 2415919104), clock 28, endpoint 47316161 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨885177874, 2415919104⟩, 28, [], 28⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885177874 2415919104 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 192199 (mod 524288): B = 885657106 (mod 2415919104), clock 28, endpoint 15780593 + 43046721 z. -/
def route553 : Chain :=
  ⟨⟨885657106, 2415919104⟩, 28, [], 28⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885657106 2415919104 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 192477 (mod 524288): B = 886938130 (mod 2415919104), clock 28, endpoint 47410253 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨886938130, 2415919104⟩, 28, [], 28⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886938130 2415919104 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 192932 (mod 524288): B = 889034770 (mod 2415919104), clock 28, endpoint 15840776 + 43046721 z. -/
def route555 : Chain :=
  ⟨⟨889034770, 2415919104⟩, 28, [], 28⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889034770 2415919104 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 193447 (mod 524288): B = 891407890 (mod 2415919104), clock 28, endpoint 47649179 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨891407890, 2415919104⟩, 28, [], 28⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891407890 2415919104 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 193519 (mod 524288): B = 891739666 (mod 2415919104), clock 28, endpoint 143000741 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨891739666, 2415919104⟩, 28, [], 28⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891739666 2415919104 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 193665 (mod 524288): B = 892412434 (mod 2415919104), clock 28, endpoint 15900959 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨892412434, 2415919104⟩, 28, [], 28⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892412434 2415919104 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 194207 (mod 524288): B = 894909970 (mod 2415919104), clock 28, endpoint 47836379 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨894909970, 2415919104⟩, 28, [], 28⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894909970 2415919104 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 194587 (mod 524288): B = 896661010 (mod 2415919104), clock 28, endpoint 5325554 + 14348907 z. -/
def route560 : Chain :=
  ⟨⟨896661010, 2415919104⟩, 28, [], 28⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896661010 2415919104 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 196015 (mod 524288): B = 903241234 (mod 2415919104), clock 28, endpoint 48281717 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨903241234, 2415919104⟩, 28, [], 28⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903241234 2415919104 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 196068 (mod 524288): B = 903485458 (mod 2415919104), clock 28, endpoint 144884315 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨903485458, 2415919104⟩, 28, [], 28⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903485458 2415919104 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 196079 (mod 524288): B = 903536146 (mod 2415919104), clock 28, endpoint 144892442 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨903536146, 2415919104⟩, 28, [], 28⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903536146 2415919104 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 196251 (mod 524288): B = 904328722 (mod 2415919104), clock 28, endpoint 48339848 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨904328722, 2415919104⟩, 28, [], 28⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904328722 2415919104 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 196263 (mod 524288): B = 904384018 (mod 2415919104), clock 28, endpoint 16114268 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨904384018, 2415919104⟩, 28, [], 28⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904384018 2415919104 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 196471 (mod 524288): B = 905342482 (mod 2415919104), clock 28, endpoint 48394037 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨905342482, 2415919104⟩, 28, [], 28⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905342482 2415919104 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 196548 (mod 524288): B = 905697298 (mod 2415919104), clock 28, endpoint 16137668 + 43046721 z. -/
def route567 : Chain :=
  ⟨⟨905697298, 2415919104⟩, 28, [], 28⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905697298 2415919104 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 196615 (mod 524288): B = 906006034 (mod 2415919104), clock 28, endpoint 48429506 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨906006034, 2415919104⟩, 28, [], 28⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906006034 2415919104 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 196996 (mod 524288): B = 907761682 (mod 2415919104), clock 28, endpoint 16174451 + 43046721 z. -/
def route569 : Chain :=
  ⟨⟨907761682, 2415919104⟩, 28, [], 28⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907761682 2415919104 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 197519 (mod 524288): B = 910171666 (mod 2415919104), clock 28, endpoint 48652175 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨910171666, 2415919104⟩, 28, [], 28⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910171666 2415919104 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 198507 (mod 524288): B = 914724370 (mod 2415919104), clock 28, endpoint 48895535 + 129140163 z. -/
def route571 : Chain :=
  ⟨⟨914724370, 2415919104⟩, 28, [], 28⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914724370 2415919104 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 198527 (mod 524288): B = 914816530 (mod 2415919104), clock 28, endpoint 16300154 + 43046721 z. -/
def route572 : Chain :=
  ⟨⟨914816530, 2415919104⟩, 28, [], 28⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914816530 2415919104 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 198727 (mod 524288): B = 915738130 (mod 2415919104), clock 28, endpoint 48949724 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨915738130, 2415919104⟩, 28, [], 28⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915738130 2415919104 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 198951 (mod 524288): B = 916770322 (mod 2415919104), clock 28, endpoint 147014696 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨916770322, 2415919104⟩, 28, [], 28⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916770322 2415919104 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 198975 (mod 524288): B = 916880914 (mod 2415919104), clock 28, endpoint 16336937 + 43046721 z. -/
def route575 : Chain :=
  ⟨⟨916880914, 2415919104⟩, 28, [], 28⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916880914 2415919104 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 199837 (mod 524288): B = 920853010 (mod 2415919104), clock 28, endpoint 147669401 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨920853010, 2415919104⟩, 28, [], 28⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920853010 2415919104 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 200564 (mod 524288): B = 924203026 (mod 2415919104), clock 28, endpoint 49402205 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨924203026, 2415919104⟩, 28, [], 28⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924203026 2415919104 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 200867 (mod 524288): B = 925599250 (mod 2415919104), clock 28, endpoint 5497427 + 14348907 z. -/
def route578 : Chain :=
  ⟨⟨925599250, 2415919104⟩, 28, [], 28⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925599250 2415919104 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 201455 (mod 524288): B = 928308754 (mod 2415919104), clock 28, endpoint 148865015 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨928308754, 2415919104⟩, 28, [], 28⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928308754 2415919104 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 201540 (mod 524288): B = 928700434 (mod 2415919104), clock 28, endpoint 16547537 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨928700434, 2415919104⟩, 28, [], 28⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928700434 2415919104 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 201551 (mod 524288): B = 928751122 (mod 2415919104), clock 28, endpoint 5516147 + 14348907 z. -/
def route581 : Chain :=
  ⟨⟨928751122, 2415919104⟩, 28, [], 28⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928751122 2415919104 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 201553 (mod 524288): B = 928760338 (mod 2415919104), clock 28, endpoint 446812301 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨928760338, 2415919104⟩, 28, [], 28⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928760338 2415919104 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 201972 (mod 524288): B = 930691090 (mod 2415919104), clock 28, endpoint 16583006 + 43046721 z. -/
def route583 : Chain :=
  ⟨⟨930691090, 2415919104⟩, 28, [], 28⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930691090 2415919104 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 202324 (mod 524288): B = 932313106 (mod 2415919104), clock 28, endpoint 49835720 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨932313106, 2415919104⟩, 28, [], 28⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932313106 2415919104 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 202689 (mod 524288): B = 933995026 (mod 2415919104), clock 28, endpoint 149776877 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨933995026, 2415919104⟩, 28, [], 28⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933995026 2415919104 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 202819 (mod 524288): B = 934594066 (mod 2415919104), clock 28, endpoint 16652549 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨934594066, 2415919104⟩, 28, [], 28⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934594066 2415919104 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 202922 (mod 524288): B = 935068690 (mod 2415919104), clock 28, endpoint 16661006 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨935068690, 2415919104⟩, 28, [], 28⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935068690 2415919104 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 203047 (mod 524288): B = 935644690 (mod 2415919104), clock 28, endpoint 16671269 + 43046721 z. -/
def route588 : Chain :=
  ⟨⟨935644690, 2415919104⟩, 28, [], 28⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935644690 2415919104 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 203323 (mod 524288): B = 936916498 (mod 2415919104), clock 28, endpoint 50081789 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨936916498, 2415919104⟩, 28, [], 28⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936916498 2415919104 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 203551 (mod 524288): B = 937967122 (mod 2415919104), clock 28, endpoint 50137949 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨937967122, 2415919104⟩, 28, [], 28⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 937967122 2415919104 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 203627 (mod 524288): B = 938317330 (mod 2415919104), clock 28, endpoint 50156669 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨938317330, 2415919104⟩, 28, [], 28⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938317330 2415919104 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 204273 (mod 524288): B = 941294098 (mod 2415919104), clock 28, endpoint 50315789 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨941294098, 2415919104⟩, 28, [], 28⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941294098 2415919104 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 204363 (mod 524288): B = 941708818 (mod 2415919104), clock 28, endpoint 151013870 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨941708818, 2415919104⟩, 28, [], 28⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941708818 2415919104 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 205127 (mod 524288): B = 945229330 (mod 2415919104), clock 28, endpoint 151578425 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨945229330, 2415919104⟩, 28, [], 28⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945229330 2415919104 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 205351 (mod 524288): B = 946261522 (mod 2415919104), clock 28, endpoint 455231846 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨946261522, 2415919104⟩, 28, [], 28⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946261522 2415919104 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 205851 (mod 524288): B = 948565522 (mod 2415919104), clock 28, endpoint 5633831 + 14348907 z. -/
def route596 : Chain :=
  ⟨⟨948565522, 2415919104⟩, 28, [], 28⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948565522 2415919104 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 206443 (mod 524288): B = 951293458 (mod 2415919104), clock 28, endpoint 16950098 + 43046721 z. -/
def route597 : Chain :=
  ⟨⟨951293458, 2415919104⟩, 28, [], 28⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951293458 2415919104 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 206449 (mod 524288): B = 951321106 (mod 2415919104), clock 28, endpoint 152555312 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨951321106, 2415919104⟩, 28, [], 28⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951321106 2415919104 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 206453 (mod 524288): B = 951339538 (mod 2415919104), clock 28, endpoint 50852756 + 129140163 z. -/
def route599 : Chain :=
  ⟨⟨951339538, 2415919104⟩, 28, [], 28⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951339538 2415919104 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 206785 (mod 524288): B = 952869394 (mod 2415919104), clock 28, endpoint 16978178 + 43046721 z. -/
def route600 : Chain :=
  ⟨⟨952869394, 2415919104⟩, 28, [], 28⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952869394 2415919104 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 207195 (mod 524288): B = 954758674 (mod 2415919104), clock 28, endpoint 5670614 + 14348907 z. -/
def route601 : Chain :=
  ⟨⟨954758674, 2415919104⟩, 28, [], 28⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954758674 2415919104 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 207927 (mod 524288): B = 958131730 (mod 2415919104), clock 28, endpoint 51215825 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨958131730, 2415919104⟩, 28, [], 28⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958131730 2415919104 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 208060 (mod 524288): B = 958744594 (mod 2415919104), clock 28, endpoint 51248585 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨958744594, 2415919104⟩, 28, [], 28⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958744594 2415919104 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 208080 (mod 524288): B = 958836754 (mod 2415919104), clock 28, endpoint 17084504 + 43046721 z. -/
def route604 : Chain :=
  ⟨⟨958836754, 2415919104⟩, 28, [], 28⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958836754 2415919104 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 209651 (mod 524288): B = 966075922 (mod 2415919104), clock 28, endpoint 17213492 + 43046721 z. -/
def route605 : Chain :=
  ⟨⟨966075922, 2415919104⟩, 28, [], 28⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966075922 2415919104 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 209717 (mod 524288): B = 966380050 (mod 2415919104), clock 28, endpoint 17218910 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨966380050, 2415919104⟩, 28, [], 28⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966380050 2415919104 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 209735 (mod 524288): B = 966462994 (mod 2415919104), clock 28, endpoint 51661163 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨966462994, 2415919104⟩, 28, [], 28⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966462994 2415919104 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 209963 (mod 524288): B = 967513618 (mod 2415919104), clock 28, endpoint 51717323 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨967513618, 2415919104⟩, 28, [], 28⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967513618 2415919104 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 211305 (mod 524288): B = 973697554 (mod 2415919104), clock 28, endpoint 17349293 + 43046721 z. -/
def route609 : Chain :=
  ⟨⟨973697554, 2415919104⟩, 28, [], 28⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973697554 2415919104 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 211383 (mod 524288): B = 974056978 (mod 2415919104), clock 28, endpoint 468603812 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨974056978, 2415919104⟩, 28, [], 28⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974056978 2415919104 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 211435 (mod 524288): B = 974296594 (mod 2415919104), clock 28, endpoint 17359967 + 43046721 z. -/
def route611 : Chain :=
  ⟨⟨974296594, 2415919104⟩, 28, [], 28⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974296594 2415919104 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 211543 (mod 524288): B = 974794258 (mod 2415919104), clock 28, endpoint 52106501 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨974794258, 2415919104⟩, 28, [], 28⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974794258 2415919104 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 211627 (mod 524288): B = 975181330 (mod 2415919104), clock 28, endpoint 52127192 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨975181330, 2415919104⟩, 28, [], 28⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 975181330 2415919104 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 211980 (mod 524288): B = 976807954 (mod 2415919104), clock 28, endpoint 52214141 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨976807954, 2415919104⟩, 28, [], 28⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976807954 2415919104 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 212561 (mod 524288): B = 979485202 (mod 2415919104), clock 28, endpoint 52357250 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨979485202, 2415919104⟩, 28, [], 28⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979485202 2415919104 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 213329 (mod 524288): B = 983024146 (mod 2415919104), clock 28, endpoint 52546421 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨983024146, 2415919104⟩, 28, [], 28⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983024146 2415919104 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 213547 (mod 524288): B = 984028690 (mod 2415919104), clock 28, endpoint 157800350 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨984028690, 2415919104⟩, 28, [], 28⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984028690 2415919104 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 213655 (mod 524288): B = 984526354 (mod 2415919104), clock 28, endpoint 52626719 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨984526354, 2415919104⟩, 28, [], 28⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984526354 2415919104 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 213997 (mod 524288): B = 986102290 (mod 2415919104), clock 28, endpoint 52710959 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨986102290, 2415919104⟩, 28, [], 28⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986102290 2415919104 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 214023 (mod 524288): B = 986222098 (mod 2415919104), clock 28, endpoint 158152088 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨986222098, 2415919104⟩, 28, [], 28⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986222098 2415919104 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 214225 (mod 524288): B = 987152914 (mod 2415919104), clock 28, endpoint 52767119 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨987152914, 2415919104⟩, 28, [], 28⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987152914 2415919104 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 214901 (mod 524288): B = 990267922 (mod 2415919104), clock 28, endpoint 52933628 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨990267922, 2415919104⟩, 28, [], 28⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990267922 2415919104 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 215669 (mod 524288): B = 993806866 (mod 2415919104), clock 28, endpoint 159368393 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨993806866, 2415919104⟩, 28, [], 28⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993806866 2415919104 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 215687 (mod 524288): B = 993889810 (mod 2415919104), clock 28, endpoint 159381695 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨993889810, 2415919104⟩, 28, [], 28⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993889810 2415919104 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 215772 (mod 524288): B = 994281490 (mod 2415919104), clock 28, endpoint 53148170 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨994281490, 2415919104⟩, 28, [], 28⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994281490 2415919104 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 215843 (mod 524288): B = 994608658 (mod 2415919104), clock 28, endpoint 5907296 + 14348907 z. -/
def route626 : Chain :=
  ⟨⟨994608658, 2415919104⟩, 28, [], 28⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994608658 2415919104 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 215844 (mod 524288): B = 994613266 (mod 2415919104), clock 28, endpoint 5907323 + 14348907 z. -/
def route627 : Chain :=
  ⟨⟨994613266, 2415919104⟩, 28, [], 28⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994613266 2415919104 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 216204 (mod 524288): B = 996272146 (mod 2415919104), clock 28, endpoint 53254577 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨996272146, 2415919104⟩, 28, [], 28⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996272146 2415919104 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 216477 (mod 524288): B = 997530130 (mod 2415919104), clock 28, endpoint 159965462 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨997530130, 2415919104⟩, 28, [], 28⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997530130 2415919104 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 216772 (mod 524288): B = 998889490 (mod 2415919104), clock 28, endpoint 5932721 + 14348907 z. -/
def route630 : Chain :=
  ⟨⟨998889490, 2415919104⟩, 28, [], 28⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998889490 2415919104 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 217404 (mod 524288): B = 1001801746 (mod 2415919104), clock 28, endpoint 53550155 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨1001801746, 2415919104⟩, 28, [], 28⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001801746 2415919104 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 218191 (mod 524288): B = 1005428242 (mod 2415919104), clock 28, endpoint 53744006 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨1005428242, 2415919104⟩, 28, [], 28⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005428242 2415919104 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 218327 (mod 524288): B = 1006054930 (mod 2415919104), clock 28, endpoint 53777504 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨1006054930, 2415919104⟩, 28, [], 28⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006054930 2415919104 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 218447 (mod 524288): B = 1006607890 (mod 2415919104), clock 28, endpoint 17935688 + 43046721 z. -/
def route634 : Chain :=
  ⟨⟨1006607890, 2415919104⟩, 28, [], 28⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006607890 2415919104 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 219981 (mod 524288): B = 1013676562 (mod 2415919104), clock 28, endpoint 2006849 + 4782969 z. -/
def route635 : Chain :=
  ⟨⟨1013676562, 2415919104⟩, 28, [], 28⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013676562 2415919104 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 220732 (mod 524288): B = 1017137170 (mod 2415919104), clock 28, endpoint 54369893 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨1017137170, 2415919104⟩, 28, [], 28⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017137170 2415919104 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 221371 (mod 524288): B = 1020081682 (mod 2415919104), clock 28, endpoint 18175763 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨1020081682, 2415919104⟩, 28, [], 28⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020081682 2415919104 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 222084 (mod 524288): B = 1023367186 (mod 2415919104), clock 28, endpoint 54702911 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨1023367186, 2415919104⟩, 28, [], 28⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023367186 2415919104 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 222228 (mod 524288): B = 1024030738 (mod 2415919104), clock 28, endpoint 54738380 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨1024030738, 2415919104⟩, 28, [], 28⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024030738 2415919104 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 222275 (mod 524288): B = 1024247314 (mod 2415919104), clock 28, endpoint 18249986 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨1024247314, 2415919104⟩, 28, [], 28⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024247314 2415919104 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 222491 (mod 524288): B = 1025242642 (mod 2415919104), clock 28, endpoint 54803162 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨1025242642, 2415919104⟩, 28, [], 28⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025242642 2415919104 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 222788 (mod 524288): B = 1026611218 (mod 2415919104), clock 28, endpoint 18292106 + 43046721 z. -/
def route642 : Chain :=
  ⟨⟨1026611218, 2415919104⟩, 28, [], 28⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026611218 2415919104 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 222955 (mod 524288): B = 1027380754 (mod 2415919104), clock 28, endpoint 54917453 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨1027380754, 2415919104⟩, 28, [], 28⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027380754 2415919104 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 223471 (mod 524288): B = 1029758482 (mod 2415919104), clock 28, endpoint 165133649 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨1029758482, 2415919104⟩, 28, [], 28⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029758482 2415919104 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 223607 (mod 524288): B = 1030385170 (mod 2415919104), clock 28, endpoint 55078049 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨1030385170, 2415919104⟩, 28, [], 28⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030385170 2415919104 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 223863 (mod 524288): B = 1031564818 (mod 2415919104), clock 28, endpoint 18380369 + 43046721 z. -/
def route646 : Chain :=
  ⟨⟨1031564818, 2415919104⟩, 28, [], 28⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031564818 2415919104 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 224017 (mod 524288): B = 1032274450 (mod 2415919104), clock 28, endpoint 18393014 + 43046721 z. -/
def route647 : Chain :=
  ⟨⟨1032274450, 2415919104⟩, 28, [], 28⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032274450 2415919104 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 224063 (mod 524288): B = 1032486418 (mod 2415919104), clock 28, endpoint 55190369 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨1032486418, 2415919104⟩, 28, [], 28⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032486418 2415919104 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 224207 (mod 524288): B = 1033149970 (mod 2415919104), clock 28, endpoint 55225838 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨1033149970, 2415919104⟩, 28, [], 28⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033149970 2415919104 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 224260 (mod 524288): B = 1033394194 (mod 2415919104), clock 28, endpoint 165716678 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨1033394194, 2415919104⟩, 28, [], 28⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033394194 2415919104 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 224279 (mod 524288): B = 1033481746 (mod 2415919104), clock 28, endpoint 165730718 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨1033481746, 2415919104⟩, 28, [], 28⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033481746 2415919104 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 225339 (mod 524288): B = 1038366226 (mod 2415919104), clock 28, endpoint 55504667 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨1038366226, 2415919104⟩, 28, [], 28⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038366226 2415919104 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 225545 (mod 524288): B = 1039315474 (mod 2415919104), clock 28, endpoint 55555409 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨1039315474, 2415919104⟩, 28, [], 28⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039315474 2415919104 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 225757 (mod 524288): B = 1040292370 (mod 2415919104), clock 28, endpoint 55607627 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨1040292370, 2415919104⟩, 28, [], 28⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040292370 2415919104 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 226081 (mod 524288): B = 1041785362 (mod 2415919104), clock 28, endpoint 6187493 + 14348907 z. -/
def route655 : Chain :=
  ⟨⟨1041785362, 2415919104⟩, 28, [], 28⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041785362 2415919104 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 226327 (mod 524288): B = 1042918930 (mod 2415919104), clock 28, endpoint 55748027 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨1042918930, 2415919104⟩, 28, [], 28⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042918930 2415919104 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 226767 (mod 524288): B = 1044946450 (mod 2415919104), clock 28, endpoint 502707647 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨1044946450, 2415919104⟩, 28, [], 28⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044946450 2415919104 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 226855 (mod 524288): B = 1045351954 (mod 2415919104), clock 28, endpoint 167634242 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨1045351954, 2415919104⟩, 28, [], 28⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045351954 2415919104 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 227147 (mod 524288): B = 1046697490 (mod 2415919104), clock 28, endpoint 55950005 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨1046697490, 2415919104⟩, 28, [], 28⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046697490 2415919104 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 227345 (mod 524288): B = 1047609874 (mod 2415919104), clock 28, endpoint 55998776 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨1047609874, 2415919104⟩, 28, [], 28⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047609874 2415919104 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 227467 (mod 524288): B = 1048172050 (mod 2415919104), clock 28, endpoint 168086477 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨1048172050, 2415919104⟩, 28, [], 28⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048172050 2415919104 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 227650 (mod 524288): B = 1049015314 (mod 2415919104), clock 28, endpoint 18691301 + 43046721 z. -/
def route662 : Chain :=
  ⟨⟨1049015314, 2415919104⟩, 28, [], 28⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049015314 2415919104 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 227679 (mod 524288): B = 1049148946 (mod 2415919104), clock 28, endpoint 56081045 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨1049148946, 2415919104⟩, 28, [], 28⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049148946 2415919104 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 227780 (mod 524288): B = 1049614354 (mod 2415919104), clock 28, endpoint 18701975 + 43046721 z. -/
def route664 : Chain :=
  ⟨⟨1049614354, 2415919104⟩, 28, [], 28⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049614354 2415919104 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 228060 (mod 524288): B = 1050904594 (mod 2415919104), clock 28, endpoint 6241655 + 14348907 z. -/
def route665 : Chain :=
  ⟨⟨1050904594, 2415919104⟩, 28, [], 28⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050904594 2415919104 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 228575 (mod 524288): B = 1053277714 (mod 2415919104), clock 28, endpoint 506715689 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨1053277714, 2415919104⟩, 28, [], 28⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053277714 2415919104 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 229012 (mod 524288): B = 1055291410 (mod 2415919104), clock 28, endpoint 56409383 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨1055291410, 2415919104⟩, 28, [], 28⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055291410 2415919104 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 230065 (mod 524288): B = 1060143634 (mod 2415919104), clock 28, endpoint 56668754 + 129140163 z. -/
def route668 : Chain :=
  ⟨⟨1060143634, 2415919104⟩, 28, [], 28⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060143634 2415919104 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 230315 (mod 524288): B = 1061295634 (mod 2415919104), clock 28, endpoint 56730332 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨1061295634, 2415919104⟩, 28, [], 28⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061295634 2415919104 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 230372 (mod 524288): B = 1061558290 (mod 2415919104), clock 28, endpoint 56744372 + 129140163 z. -/
def route670 : Chain :=
  ⟨⟨1061558290, 2415919104⟩, 28, [], 28⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061558290 2415919104 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 230383 (mod 524288): B = 1061608978 (mod 2415919104), clock 28, endpoint 510723731 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨1061608978, 2415919104⟩, 28, [], 28⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061608978 2415919104 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 230943 (mod 524288): B = 1064189458 (mod 2415919104), clock 28, endpoint 6320558 + 14348907 z. -/
def route672 : Chain :=
  ⟨⟨1064189458, 2415919104⟩, 28, [], 28⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064189458 2415919104 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 230987 (mod 524288): B = 1064392210 (mod 2415919104), clock 28, endpoint 170687567 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨1064392210, 2415919104⟩, 28, [], 28⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064392210 2415919104 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 233131 (mod 524288): B = 1074271762 (mod 2415919104), clock 28, endpoint 19141319 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨1074271762, 2415919104⟩, 28, [], 28⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074271762 2415919104 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 233255 (mod 524288): B = 1074843154 (mod 2415919104), clock 28, endpoint 57454499 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨1074843154, 2415919104⟩, 28, [], 28⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074843154 2415919104 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 233396 (mod 524288): B = 1075492882 (mod 2415919104), clock 28, endpoint 57489230 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨1075492882, 2415919104⟩, 28, [], 28⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075492882 2415919104 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 233483 (mod 524288): B = 1075893778 (mod 2415919104), clock 28, endpoint 57510659 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨1075893778, 2415919104⟩, 28, [], 28⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075893778 2415919104 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 234159 (mod 524288): B = 1079008786 (mod 2415919104), clock 28, endpoint 57677168 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨1079008786, 2415919104⟩, 28, [], 28⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079008786 2415919104 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 235215 (mod 524288): B = 1083874834 (mod 2415919104), clock 28, endpoint 57937277 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨1083874834, 2415919104⟩, 28, [], 28⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083874834 2415919104 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 235243 (mod 524288): B = 1084003858 (mod 2415919104), clock 28, endpoint 6438242 + 14348907 z. -/
def route680 : Chain :=
  ⟨⟨1084003858, 2415919104⟩, 28, [], 28⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084003858 2415919104 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 235595 (mod 524288): B = 1085625874 (mod 2415919104), clock 28, endpoint 58030877 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨1085625874, 2415919104⟩, 28, [], 28⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085625874 2415919104 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 235599 (mod 524288): B = 1085644306 (mod 2415919104), clock 28, endpoint 174095588 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨1085644306, 2415919104⟩, 28, [], 28⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085644306 2415919104 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 237012 (mod 524288): B = 1092155410 (mod 2415919104), clock 28, endpoint 58379906 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨1092155410, 2415919104⟩, 28, [], 28⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092155410 2415919104 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 237143 (mod 524288): B = 1092759058 (mod 2415919104), clock 28, endpoint 175236518 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨1092759058, 2415919104⟩, 28, [], 28⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092759058 2415919104 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 237175 (mod 524288): B = 1092906514 (mod 2415919104), clock 28, endpoint 525780497 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨1092906514, 2415919104⟩, 28, [], 28⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092906514 2415919104 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 237321 (mod 524288): B = 1093579282 (mod 2415919104), clock 28, endpoint 58456019 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨1093579282, 2415919104⟩, 28, [], 28⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093579282 2415919104 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 237627 (mod 524288): B = 1094989330 (mod 2415919104), clock 28, endpoint 175594169 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨1094989330, 2415919104⟩, 28, [], 28⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094989330 2415919104 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 238063 (mod 524288): B = 1096998418 (mod 2415919104), clock 28, endpoint 175916348 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨1096998418, 2415919104⟩, 28, [], 28⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096998418 2415919104 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 238303 (mod 524288): B = 1098104338 (mod 2415919104), clock 28, endpoint 176093696 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨1098104338, 2415919104⟩, 28, [], 28⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098104338 2415919104 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 238516 (mod 524288): B = 1099085842 (mod 2415919104), clock 28, endpoint 58750364 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨1099085842, 2415919104⟩, 28, [], 28⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099085842 2415919104 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 239127 (mod 524288): B = 1101901330 (mod 2415919104), clock 28, endpoint 530107760 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨1101901330, 2415919104⟩, 28, [], 28⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101901330 2415919104 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 239695 (mod 524288): B = 1104518674 (mod 2415919104), clock 28, endpoint 19680257 + 43046721 z. -/
def route692 : Chain :=
  ⟨⟨1104518674, 2415919104⟩, 28, [], 28⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104518674 2415919104 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 239959 (mod 524288): B = 1105735186 (mod 2415919104), clock 28, endpoint 177317390 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨1105735186, 2415919104⟩, 28, [], 28⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105735186 2415919104 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 240257 (mod 524288): B = 1107108370 (mod 2415919104), clock 28, endpoint 19726400 + 43046721 z. -/
def route694 : Chain :=
  ⟨⟨1107108370, 2415919104⟩, 28, [], 28⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107108370 2415919104 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 240864 (mod 524288): B = 1109905426 (mod 2415919104), clock 28, endpoint 59328713 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨1109905426, 2415919104⟩, 28, [], 28⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109905426 2415919104 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 241239 (mod 524288): B = 1111633426 (mod 2415919104), clock 28, endpoint 534789722 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨1111633426, 2415919104⟩, 28, [], 28⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111633426 2415919104 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 241332 (mod 524288): B = 1112061970 (mod 2415919104), clock 28, endpoint 19814663 + 43046721 z. -/
def route697 : Chain :=
  ⟨⟨1112061970, 2415919104⟩, 28, [], 28⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112061970 2415919104 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 241552 (mod 524288): B = 1113075730 (mod 2415919104), clock 28, endpoint 19832726 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨1113075730, 2415919104⟩, 28, [], 28⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113075730 2415919104 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 241828 (mod 524288): B = 1114347538 (mod 2415919104), clock 28, endpoint 19855388 + 43046721 z. -/
def route699 : Chain :=
  ⟨⟨1114347538, 2415919104⟩, 28, [], 28⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114347538 2415919104 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 241951 (mod 524288): B = 1114914322 (mod 2415919104), clock 28, endpoint 19865486 + 43046721 z. -/
def route700 : Chain :=
  ⟨⟨1114914322, 2415919104⟩, 28, [], 28⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114914322 2415919104 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 243275 (mod 524288): B = 1121015314 (mod 2415919104), clock 28, endpoint 539303204 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨1121015314, 2415919104⟩, 28, [], 28⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121015314 2415919104 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 244407 (mod 524288): B = 1126231570 (mod 2415919104), clock 28, endpoint 541812665 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨1126231570, 2415919104⟩, 28, [], 28⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126231570 2415919104 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 245156 (mod 524288): B = 1129682962 (mod 2415919104), clock 28, endpoint 60385898 + 129140163 z. -/
def route703 : Chain :=
  ⟨⟨1129682962, 2415919104⟩, 28, [], 28⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129682962 2415919104 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 245300 (mod 524288): B = 1130346514 (mod 2415919104), clock 28, endpoint 60421367 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1130346514, 2415919104⟩, 28, [], 28⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130346514 2415919104 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 245775 (mod 524288): B = 1132535314 (mod 2415919104), clock 28, endpoint 60538367 + 129140163 z. -/
def route705 : Chain :=
  ⟨⟨1132535314, 2415919104⟩, 28, [], 28⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132535314 2415919104 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 245803 (mod 524288): B = 1132664338 (mod 2415919104), clock 28, endpoint 20181755 + 43046721 z. -/
def route706 : Chain :=
  ⟨⟨1132664338, 2415919104⟩, 28, [], 28⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132664338 2415919104 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 246239 (mod 524288): B = 1134673426 (mod 2415919104), clock 28, endpoint 60652658 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1134673426, 2415919104⟩, 28, [], 28⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134673426 2415919104 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 246972 (mod 524288): B = 1138051090 (mod 2415919104), clock 28, endpoint 60833207 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨1138051090, 2415919104⟩, 28, [], 28⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138051090 2415919104 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 249028 (mod 524288): B = 1147525138 (mod 2415919104), clock 28, endpoint 20446544 + 43046721 z. -/
def route709 : Chain :=
  ⟨⟨1147525138, 2415919104⟩, 28, [], 28⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147525138 2415919104 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 249425 (mod 524288): B = 1149354514 (mod 2415919104), clock 28, endpoint 184312253 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨1149354514, 2415919104⟩, 28, [], 28⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149354514 2415919104 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 249476 (mod 524288): B = 1149589522 (mod 2415919104), clock 28, endpoint 20483327 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨1149589522, 2415919104⟩, 28, [], 28⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149589522 2415919104 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 249609 (mod 524288): B = 1150202386 (mod 2415919104), clock 28, endpoint 6831416 + 14348907 z. -/
def route712 : Chain :=
  ⟨⟨1150202386, 2415919104⟩, 28, [], 28⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150202386 2415919104 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 250257 (mod 524288): B = 1153188370 (mod 2415919104), clock 28, endpoint 20547452 + 43046721 z. -/
def route713 : Chain :=
  ⟨⟨1153188370, 2415919104⟩, 28, [], 28⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153188370 2415919104 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 250513 (mod 524288): B = 1154368018 (mod 2415919104), clock 28, endpoint 6856157 + 14348907 z. -/
def route714 : Chain :=
  ⟨⟨1154368018, 2415919104⟩, 28, [], 28⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154368018 2415919104 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 250519 (mod 524288): B = 1154395666 (mod 2415919104), clock 28, endpoint 185120660 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨1154395666, 2415919104⟩, 28, [], 28⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154395666 2415919104 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 250865 (mod 524288): B = 1155990034 (mod 2415919104), clock 28, endpoint 61792112 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨1155990034, 2415919104⟩, 28, [], 28⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155990034 2415919104 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 251227 (mod 524288): B = 1157658130 (mod 2415919104), clock 28, endpoint 20627093 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨1157658130, 2415919104⟩, 28, [], 28⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157658130 2415919104 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 251455 (mod 524288): B = 1158708754 (mod 2415919104), clock 28, endpoint 20645813 + 43046721 z. -/
def route718 : Chain :=
  ⟨⟨1158708754, 2415919104⟩, 28, [], 28⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158708754 2415919104 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 251871 (mod 524288): B = 1160625682 (mod 2415919104), clock 28, endpoint 1675077428 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨1160625682, 2415919104⟩, 28, [], 28⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160625682 2415919104 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 252327 (mod 524288): B = 1162726930 (mod 2415919104), clock 28, endpoint 186456674 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨1162726930, 2415919104⟩, 28, [], 28⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162726930 2415919104 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 253015 (mod 524288): B = 1165897234 (mod 2415919104), clock 28, endpoint 62321690 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨1165897234, 2415919104⟩, 28, [], 28⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165897234 2415919104 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 253045 (mod 524288): B = 1166035474 (mod 2415919104), clock 28, endpoint 62329079 + 129140163 z. -/
def route722 : Chain :=
  ⟨⟨1166035474, 2415919104⟩, 28, [], 28⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166035474 2415919104 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 253347 (mod 524288): B = 1167427090 (mod 2415919104), clock 28, endpoint 6933719 + 14348907 z. -/
def route723 : Chain :=
  ⟨⟨1167427090, 2415919104⟩, 28, [], 28⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167427090 2415919104 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 253719 (mod 524288): B = 1169141266 (mod 2415919104), clock 28, endpoint 20831699 + 43046721 z. -/
def route724 : Chain :=
  ⟨⟨1169141266, 2415919104⟩, 28, [], 28⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169141266 2415919104 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 254063 (mod 524288): B = 1170726418 (mod 2415919104), clock 28, endpoint 62579828 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨1170726418, 2415919104⟩, 28, [], 28⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170726418 2415919104 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 254516 (mod 524288): B = 1172813842 (mod 2415919104), clock 28, endpoint 188074226 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨1172813842, 2415919104⟩, 28, [], 28⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172813842 2415919104 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 254619 (mod 524288): B = 1173288466 (mod 2415919104), clock 28, endpoint 62716781 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨1173288466, 2415919104⟩, 28, [], 28⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173288466 2415919104 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 254672 (mod 524288): B = 1173532690 (mod 2415919104), clock 28, endpoint 20909945 + 43046721 z. -/
def route728 : Chain :=
  ⟨⟨1173532690, 2415919104⟩, 28, [], 28⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173532690 2415919104 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 254785 (mod 524288): B = 1174053394 (mod 2415919104), clock 28, endpoint 62757668 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨1174053394, 2415919104⟩, 28, [], 28⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174053394 2415919104 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 256089 (mod 524288): B = 1180062226 (mod 2415919104), clock 28, endpoint 21026288 + 43046721 z. -/
def route730 : Chain :=
  ⟨⟨1180062226, 2415919104⟩, 28, [], 28⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180062226 2415919104 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 256327 (mod 524288): B = 1181158930 (mod 2415919104), clock 28, endpoint 63137486 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨1181158930, 2415919104⟩, 28, [], 28⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181158930 2415919104 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 256555 (mod 524288): B = 1182209554 (mod 2415919104), clock 28, endpoint 63193646 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨1182209554, 2415919104⟩, 28, [], 28⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182209554 2415919104 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 256732 (mod 524288): B = 1183025170 (mod 2415919104), clock 28, endpoint 21079082 + 43046721 z. -/
def route733 : Chain :=
  ⟨⟨1183025170, 2415919104⟩, 28, [], 28⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183025170 2415919104 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 257063 (mod 524288): B = 1184550418 (mod 2415919104), clock 28, endpoint 189956321 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨1184550418, 2415919104⟩, 28, [], 28⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184550418 2415919104 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 257476 (mod 524288): B = 1186453522 (mod 2415919104), clock 28, endpoint 7046723 + 14348907 z. -/
def route735 : Chain :=
  ⟨⟨1186453522, 2415919104⟩, 28, [], 28⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186453522 2415919104 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 257759 (mod 524288): B = 1187757586 (mod 2415919104), clock 28, endpoint 190470629 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨1187757586, 2415919104⟩, 28, [], 28⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187757586 2415919104 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 258207 (mod 524288): B = 1189821970 (mod 2415919104), clock 28, endpoint 190801676 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨1189821970, 2415919104⟩, 28, [], 28⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189821970 2415919104 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 258239 (mod 524288): B = 1189969426 (mod 2415919104), clock 28, endpoint 21202814 + 43046721 z. -/
def route738 : Chain :=
  ⟨⟨1189969426, 2415919104⟩, 28, [], 28⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189969426 2415919104 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 258393 (mod 524288): B = 1190679058 (mod 2415919104), clock 28, endpoint 21215459 + 43046721 z. -/
def route739 : Chain :=
  ⟨⟨1190679058, 2415919104⟩, 28, [], 28⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190679058 2415919104 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 258516 (mod 524288): B = 1191245842 (mod 2415919104), clock 28, endpoint 21225557 + 43046721 z. -/
def route740 : Chain :=
  ⟨⟨1191245842, 2415919104⟩, 28, [], 28⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191245842 2415919104 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 259009 (mod 524288): B = 1193517586 (mod 2415919104), clock 28, endpoint 63798104 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨1193517586, 2415919104⟩, 28, [], 28⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193517586 2415919104 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 259234 (mod 524288): B = 1194554386 (mod 2415919104), clock 28, endpoint 7094837 + 14348907 z. -/
def route742 : Chain :=
  ⟨⟨1194554386, 2415919104⟩, 28, [], 28⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194554386 2415919104 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 259359 (mod 524288): B = 1195130386 (mod 2415919104), clock 28, endpoint 63884315 + 129140163 z. -/
def route743 : Chain :=
  ⟨⟨1195130386, 2415919104⟩, 28, [], 28⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195130386 2415919104 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 259371 (mod 524288): B = 1195185682 (mod 2415919104), clock 28, endpoint 21295757 + 43046721 z. -/
def route744 : Chain :=
  ⟨⟨1195185682, 2415919104⟩, 28, [], 28⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195185682 2415919104 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 259458 (mod 524288): B = 1195586578 (mod 2415919104), clock 28, endpoint 21302900 + 43046721 z. -/
def route745 : Chain :=
  ⟨⟨1195586578, 2415919104⟩, 28, [], 28⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195586578 2415919104 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 259799 (mod 524288): B = 1197157906 (mod 2415919104), clock 28, endpoint 63992693 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨1197157906, 2415919104⟩, 28, [], 28⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197157906 2415919104 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 260209 (mod 524288): B = 1199047186 (mod 2415919104), clock 28, endpoint 64093682 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨1199047186, 2415919104⟩, 28, [], 28⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199047186 2415919104 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 260228 (mod 524288): B = 1199134738 (mod 2415919104), clock 28, endpoint 64098362 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨1199134738, 2415919104⟩, 28, [], 28⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199134738 2415919104 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 260471 (mod 524288): B = 1200254482 (mod 2415919104), clock 28, endpoint 192474650 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨1200254482, 2415919104⟩, 28, [], 28⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200254482 2415919104 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 260996 (mod 524288): B = 1202673682 (mod 2415919104), clock 28, endpoint 64287533 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨1202673682, 2415919104⟩, 28, [], 28⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202673682 2415919104 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 261855 (mod 524288): B = 1206631954 (mod 2415919104), clock 28, endpoint 21499706 + 43046721 z. -/
def route751 : Chain :=
  ⟨⟨1206631954, 2415919104⟩, 28, [], 28⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206631954 2415919104 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 262023 (mod 524288): B = 1207406098 (mod 2415919104), clock 28, endpoint 193621493 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨1207406098, 2415919104⟩, 28, [], 28⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207406098 2415919104 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 262207 (mod 524288): B = 1208253970 (mod 2415919104), clock 28, endpoint 64585820 + 129140163 z. -/
def route753 : Chain :=
  ⟨⟨1208253970, 2415919104⟩, 28, [], 28⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208253970 2415919104 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 262540 (mod 524288): B = 1209788434 (mod 2415919104), clock 28, endpoint 64667843 + 129140163 z. -/
def route754 : Chain :=
  ⟨⟨1209788434, 2415919104⟩, 28, [], 28⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209788434 2415919104 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 262975 (mod 524288): B = 1211792914 (mod 2415919104), clock 28, endpoint 64774991 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨1211792914, 2415919104⟩, 28, [], 28⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211792914 2415919104 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 263537 (mod 524288): B = 1214382610 (mod 2415919104), clock 28, endpoint 64913420 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨1214382610, 2415919104⟩, 28, [], 28⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214382610 2415919104 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 263915 (mod 524288): B = 1216124434 (mod 2415919104), clock 28, endpoint 21668843 + 43046721 z. -/
def route757 : Chain :=
  ⟨⟨1216124434, 2415919104⟩, 28, [], 28⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216124434 2415919104 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 264167 (mod 524288): B = 1217285650 (mod 2415919104), clock 28, endpoint 65068598 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨1217285650, 2415919104⟩, 28, [], 28⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217285650 2415919104 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 264335 (mod 524288): B = 1218059794 (mod 2415919104), clock 28, endpoint 195329936 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨1218059794, 2415919104⟩, 28, [], 28⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218059794 2415919104 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 264471 (mod 524288): B = 1218686482 (mod 2415919104), clock 28, endpoint 65143478 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨1218686482, 2415919104⟩, 28, [], 28⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218686482 2415919104 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 264514 (mod 524288): B = 1218884626 (mod 2415919104), clock 28, endpoint 65154071 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨1218884626, 2415919104⟩, 28, [], 28⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218884626 2415919104 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 264687 (mod 524288): B = 1219681810 (mod 2415919104), clock 28, endpoint 195590045 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨1219681810, 2415919104⟩, 28, [], 28⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219681810 2415919104 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 265276 (mod 524288): B = 1222395922 (mod 2415919104), clock 28, endpoint 196025285 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨1222395922, 2415919104⟩, 28, [], 28⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222395922 2415919104 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 265876 (mod 524288): B = 1225160722 (mod 2415919104), clock 28, endpoint 196468652 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨1225160722, 2415919104⟩, 28, [], 28⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225160722 2415919104 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 265967 (mod 524288): B = 1225580050 (mod 2415919104), clock 28, endpoint 589607687 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨1225580050, 2415919104⟩, 28, [], 28⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225580050 2415919104 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 266213 (mod 524288): B = 1226713618 (mod 2415919104), clock 28, endpoint 65572559 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨1226713618, 2415919104⟩, 28, [], 28⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226713618 2415919104 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 266868 (mod 524288): B = 1229731858 (mod 2415919104), clock 28, endpoint 65733896 + 129140163 z. -/
def route767 : Chain :=
  ⟨⟨1229731858, 2415919104⟩, 28, [], 28⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229731858 2415919104 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 266907 (mod 524288): B = 1229911570 (mod 2415919104), clock 28, endpoint 7304834 + 14348907 z. -/
def route768 : Chain :=
  ⟨⟨1229911570, 2415919104⟩, 28, [], 28⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229911570 2415919104 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 267039 (mod 524288): B = 1230519826 (mod 2415919104), clock 28, endpoint 65776016 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨1230519826, 2415919104⟩, 28, [], 28⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230519826 2415919104 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 267153 (mod 524288): B = 1231045138 (mod 2415919104), clock 28, endpoint 592236866 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨1231045138, 2415919104⟩, 28, [], 28⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231045138 2415919104 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 267236 (mod 524288): B = 1231427602 (mod 2415919104), clock 28, endpoint 197473619 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨1231427602, 2415919104⟩, 28, [], 28⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231427602 2415919104 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 267639 (mod 524288): B = 1233284626 (mod 2415919104), clock 28, endpoint 65923805 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨1233284626, 2415919104⟩, 28, [], 28⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233284626 2415919104 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 268619 (mod 524288): B = 1237800466 (mod 2415919104), clock 28, endpoint 66165194 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨1237800466, 2415919104⟩, 28, [], 28⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237800466 2415919104 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 269095 (mod 524288): B = 1239993874 (mod 2415919104), clock 28, endpoint 22094147 + 43046721 z. -/
def route774 : Chain :=
  ⟨⟨1239993874, 2415919104⟩, 28, [], 28⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239993874 2415919104 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 269339 (mod 524288): B = 1241118226 (mod 2415919104), clock 28, endpoint 22114181 + 43046721 z. -/
def route775 : Chain :=
  ⟨⟨1241118226, 2415919104⟩, 28, [], 28⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241118226 2415919104 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 269967 (mod 524288): B = 1244012050 (mod 2415919104), clock 28, endpoint 199491680 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨1244012050, 2415919104⟩, 28, [], 28⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244012050 2415919104 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 269975 (mod 524288): B = 1244048914 (mod 2415919104), clock 28, endpoint 199497593 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨1244048914, 2415919104⟩, 28, [], 28⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244048914 2415919104 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 270409 (mod 524288): B = 1246048786 (mod 2415919104), clock 28, endpoint 2466893 + 4782969 z. -/
def route778 : Chain :=
  ⟨⟨1246048786, 2415919104⟩, 28, [], 28⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246048786 2415919104 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 271158 (mod 524288): B = 1249500178 (mod 2415919104), clock 28, endpoint 7421177 + 14348907 z. -/
def route779 : Chain :=
  ⟨⟨1249500178, 2415919104⟩, 28, [], 28⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249500178 2415919104 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 271233 (mod 524288): B = 1249845778 (mod 2415919104), clock 28, endpoint 66809063 + 129140163 z. -/
def route780 : Chain :=
  ⟨⟨1249845778, 2415919104⟩, 28, [], 28⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249845778 2415919104 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 271579 (mod 524288): B = 1251440146 (mod 2415919104), clock 28, endpoint 22298096 + 43046721 z. -/
def route781 : Chain :=
  ⟨⟨1251440146, 2415919104⟩, 28, [], 28⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251440146 2415919104 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 272092 (mod 524288): B = 1253804050 (mod 2415919104), clock 28, endpoint 22340216 + 43046721 z. -/
def route782 : Chain :=
  ⟨⟨1253804050, 2415919104⟩, 28, [], 28⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253804050 2415919104 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 272479 (mod 524288): B = 1255587346 (mod 2415919104), clock 28, endpoint 67115972 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨1255587346, 2415919104⟩, 28, [], 28⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255587346 2415919104 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 272949 (mod 524288): B = 1257753106 (mod 2415919104), clock 28, endpoint 67231739 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨1257753106, 2415919104⟩, 28, [], 28⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257753106 2415919104 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 273615 (mod 524288): B = 1260822034 (mod 2415919104), clock 28, endpoint 22465262 + 43046721 z. -/
def route785 : Chain :=
  ⟨⟨1260822034, 2415919104⟩, 28, [], 28⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260822034 2415919104 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 274071 (mod 524288): B = 1262923282 (mod 2415919104), clock 28, endpoint 22502702 + 43046721 z. -/
def route786 : Chain :=
  ⟨⟨1262923282, 2415919104⟩, 28, [], 28⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262923282 2415919104 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 274372 (mod 524288): B = 1264310290 (mod 2415919104), clock 28, endpoint 22527416 + 43046721 z. -/
def route787 : Chain :=
  ⟨⟨1264310290, 2415919104⟩, 28, [], 28⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1264310290 2415919104 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 274727 (mod 524288): B = 1265946130 (mod 2415919104), clock 28, endpoint 67669688 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨1265946130, 2415919104⟩, 28, [], 28⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265946130 2415919104 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 274850 (mod 524288): B = 1266512914 (mod 2415919104), clock 28, endpoint 22566662 + 43046721 z. -/
def route789 : Chain :=
  ⟨⟨1266512914, 2415919104⟩, 28, [], 28⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266512914 2415919104 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 274955 (mod 524288): B = 1266996754 (mod 2415919104), clock 28, endpoint 67725848 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨1266996754, 2415919104⟩, 28, [], 28⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266996754 2415919104 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 274975 (mod 524288): B = 1267088914 (mod 2415919104), clock 28, endpoint 22576925 + 43046721 z. -/
def route791 : Chain :=
  ⟨⟨1267088914, 2415919104⟩, 28, [], 28⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1267088914 2415919104 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 276392 (mod 524288): B = 1273618450 (mod 2415919104), clock 28, endpoint 22693268 + 43046721 z. -/
def route792 : Chain :=
  ⟨⟨1273618450, 2415919104⟩, 28, [], 28⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273618450 2415919104 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 276643 (mod 524288): B = 1274775058 (mod 2415919104), clock 28, endpoint 22713878 + 43046721 z. -/
def route793 : Chain :=
  ⟨⟨1274775058, 2415919104⟩, 28, [], 28⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274775058 2415919104 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 277871 (mod 524288): B = 1280433682 (mod 2415919104), clock 28, endpoint 205332308 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨1280433682, 2415919104⟩, 28, [], 28⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280433682 2415919104 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 278020 (mod 524288): B = 1281120274 (mod 2415919104), clock 28, endpoint 68480804 + 129140163 z. -/
def route795 : Chain :=
  ⟨⟨1281120274, 2415919104⟩, 28, [], 28⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281120274 2415919104 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 278281 (mod 524288): B = 1282322962 (mod 2415919104), clock 28, endpoint 22848365 + 43046721 z. -/
def route796 : Chain :=
  ⟨⟨1282322962, 2415919104⟩, 28, [], 28⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282322962 2415919104 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 278404 (mod 524288): B = 1282889746 (mod 2415919104), clock 28, endpoint 205726169 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨1282889746, 2415919104⟩, 28, [], 28⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282889746 2415919104 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 279733 (mod 524288): B = 1289013778 (mod 2415919104), clock 28, endpoint 68902742 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨1289013778, 2415919104⟩, 28, [], 28⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289013778 2415919104 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 279767 (mod 524288): B = 1289170450 (mod 2415919104), clock 28, endpoint 206733350 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨1289170450, 2415919104⟩, 28, [], 28⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289170450 2415919104 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 279796 (mod 524288): B = 1289304082 (mod 2415919104), clock 28, endpoint 22972754 + 43046721 z. -/
def route800 : Chain :=
  ⟨⟨1289304082, 2415919104⟩, 28, [], 28⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289304082 2415919104 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 280075 (mod 524288): B = 1290589714 (mod 2415919104), clock 28, endpoint 68986982 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨1290589714, 2415919104⟩, 28, [], 28⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290589714 2415919104 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 280260 (mod 524288): B = 1291442194 (mod 2415919104), clock 28, endpoint 23010851 + 43046721 z. -/
def route802 : Chain :=
  ⟨⟨1291442194, 2415919104⟩, 28, [], 28⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1291442194 2415919104 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 280383 (mod 524288): B = 1292008978 (mod 2415919104), clock 28, endpoint 207188543 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨1292008978, 2415919104⟩, 28, [], 28⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292008978 2415919104 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 280892 (mod 524288): B = 1294354450 (mod 2415919104), clock 28, endpoint 69188222 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨1294354450, 2415919104⟩, 28, [], 28⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294354450 2415919104 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 281927 (mod 524288): B = 1299123730 (mod 2415919104), clock 28, endpoint 208329473 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨1299123730, 2415919104⟩, 28, [], 28⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299123730 2415919104 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 281940 (mod 524288): B = 1299183634 (mod 2415919104), clock 28, endpoint 69446360 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨1299183634, 2415919104⟩, 28, [], 28⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299183634 2415919104 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 282500 (mod 524288): B = 1301764114 (mod 2415919104), clock 28, endpoint 23194766 + 43046721 z. -/
def route807 : Chain :=
  ⟨⟨1301764114, 2415919104⟩, 28, [], 28⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301764114 2415919104 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 282692 (mod 524288): B = 1302648850 (mod 2415919104), clock 28, endpoint 626684303 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨1302648850, 2415919104⟩, 28, [], 28⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302648850 2415919104 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 283087 (mod 524288): B = 1304469010 (mod 2415919104), clock 28, endpoint 209186651 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨1304469010, 2415919104⟩, 28, [], 28⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304469010 2415919104 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 283575 (mod 524288): B = 1306717714 (mod 2415919104), clock 28, endpoint 628641767 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨1306717714, 2415919104⟩, 28, [], 28⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306717714 2415919104 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 283991 (mod 524288): B = 1308634642 (mod 2415919104), clock 28, endpoint 209854658 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨1308634642, 2415919104⟩, 28, [], 28⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308634642 2415919104 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 284215 (mod 524288): B = 1309666834 (mod 2415919104), clock 28, endpoint 630060545 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨1309666834, 2415919104⟩, 28, [], 28⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309666834 2415919104 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 284459 (mod 524288): B = 1310791186 (mod 2415919104), clock 28, endpoint 70066829 + 129140163 z. -/
def route813 : Chain :=
  ⟨⟨1310791186, 2415919104⟩, 28, [], 28⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310791186 2415919104 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 284479 (mod 524288): B = 1310883346 (mod 2415919104), clock 28, endpoint 23357252 + 43046721 z. -/
def route814 : Chain :=
  ⟨⟨1310883346, 2415919104⟩, 28, [], 28⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310883346 2415919104 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 284743 (mod 524288): B = 1312099858 (mod 2415919104), clock 28, endpoint 210410345 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨1312099858, 2415919104⟩, 28, [], 28⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312099858 2415919104 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 285469 (mod 524288): B = 1315445266 (mod 2415919104), clock 28, endpoint 70315607 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨1315445266, 2415919104⟩, 28, [], 28⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315445266 2415919104 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 285583 (mod 524288): B = 1315970578 (mod 2415919104), clock 28, endpoint 70343687 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨1315970578, 2415919104⟩, 28, [], 28⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315970578 2415919104 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 286003 (mod 524288): B = 1317905938 (mod 2415919104), clock 28, endpoint 70447139 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨1317905938, 2415919104⟩, 28, [], 28⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317905938 2415919104 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 286023 (mod 524288): B = 1317998098 (mod 2415919104), clock 28, endpoint 634068587 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨1317998098, 2415919104⟩, 28, [], 28⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317998098 2415919104 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 286039 (mod 524288): B = 1318071826 (mod 2415919104), clock 28, endpoint 70456007 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨1318071826, 2415919104⟩, 28, [], 28⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318071826 2415919104 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 286849 (mod 524288): B = 1321804306 (mod 2415919104), clock 28, endpoint 23551841 + 43046721 z. -/
def route821 : Chain :=
  ⟨⟨1321804306, 2415919104⟩, 28, [], 28⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321804306 2415919104 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 286935 (mod 524288): B = 1322200594 (mod 2415919104), clock 28, endpoint 70676705 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨1322200594, 2415919104⟩, 28, [], 28⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322200594 2415919104 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 287191 (mod 524288): B = 1323380242 (mod 2415919104), clock 28, endpoint 23579921 + 43046721 z. -/
def route823 : Chain :=
  ⟨⟨1323380242, 2415919104⟩, 28, [], 28⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323380242 2415919104 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 287471 (mod 524288): B = 1324670482 (mod 2415919104), clock 28, endpoint 212426189 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨1324670482, 2415919104⟩, 28, [], 28⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324670482 2415919104 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 288543 (mod 524288): B = 1329610258 (mod 2415919104), clock 28, endpoint 23690927 + 43046721 z. -/
def route825 : Chain :=
  ⟨⟨1329610258, 2415919104⟩, 28, [], 28⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329610258 2415919104 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 289191 (mod 524288): B = 1332596242 (mod 2415919104), clock 28, endpoint 641091530 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨1332596242, 2415919104⟩, 28, [], 28⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332596242 2415919104 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 289195 (mod 524288): B = 1332614674 (mod 2415919104), clock 28, endpoint 213700133 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨1332614674, 2415919104⟩, 28, [], 28⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332614674 2415919104 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 289579 (mod 524288): B = 1334384146 (mod 2415919104), clock 28, endpoint 71327963 + 129140163 z. -/
def route828 : Chain :=
  ⟨⟨1334384146, 2415919104⟩, 28, [], 28⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334384146 2415919104 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 289777 (mod 524288): B = 1335296530 (mod 2415919104), clock 28, endpoint 71376734 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨1335296530, 2415919104⟩, 28, [], 28⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335296530 2415919104 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 291140 (mod 524288): B = 1341577234 (mod 2415919104), clock 28, endpoint 71712461 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨1341577234, 2415919104⟩, 28, [], 28⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341577234 2415919104 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 291691 (mod 524288): B = 1344116242 (mod 2415919104), clock 28, endpoint 71848181 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨1344116242, 2415919104⟩, 28, [], 28⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344116242 2415919104 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 291711 (mod 524288): B = 1344208402 (mod 2415919104), clock 28, endpoint 23951036 + 43046721 z. -/
def route832 : Chain :=
  ⟨⟨1344208402, 2415919104⟩, 28, [], 28⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344208402 2415919104 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 291892 (mod 524288): B = 1345042450 (mod 2415919104), clock 28, endpoint 71897690 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨1345042450, 2415919104⟩, 28, [], 28⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345042450 2415919104 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 292063 (mod 524288): B = 1345830418 (mod 2415919104), clock 28, endpoint 71939810 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨1345830418, 2415919104⟩, 28, [], 28⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345830418 2415919104 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 292079 (mod 524288): B = 1345904146 (mod 2415919104), clock 28, endpoint 215831252 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨1345904146, 2415919104⟩, 28, [], 28⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345904146 2415919104 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 292387 (mod 524288): B = 1347323410 (mod 2415919104), clock 28, endpoint 24006539 + 43046721 z. -/
def route836 : Chain :=
  ⟨⟨1347323410, 2415919104⟩, 28, [], 28⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347323410 2415919104 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 292807 (mod 524288): B = 1349258770 (mod 2415919104), clock 28, endpoint 5841968528 + 10460353203 z. -/
def route837 : Chain :=
  ⟨⟨1349258770, 2415919104⟩, 28, [], 28⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349258770 2415919104 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 293641 (mod 524288): B = 1353101842 (mod 2415919104), clock 28, endpoint 24109499 + 43046721 z. -/
def route838 : Chain :=
  ⟨⟨1353101842, 2415919104⟩, 28, [], 28⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353101842 2415919104 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 293699 (mod 524288): B = 1353369106 (mod 2415919104), clock 28, endpoint 72342782 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨1353369106, 2415919104⟩, 28, [], 28⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353369106 2415919104 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 293861 (mod 524288): B = 1354115602 (mod 2415919104), clock 28, endpoint 24127562 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨1354115602, 2415919104⟩, 28, [], 28⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354115602 2415919104 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 293871 (mod 524288): B = 1354161682 (mod 2415919104), clock 28, endpoint 72385148 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨1354161682, 2415919104⟩, 28, [], 28⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354161682 2415919104 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 294050 (mod 524288): B = 1354986514 (mod 2415919104), clock 28, endpoint 8047694 + 14348907 z. -/
def route842 : Chain :=
  ⟨⟨1354986514, 2415919104⟩, 28, [], 28⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354986514 2415919104 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 294468 (mod 524288): B = 1356912658 (mod 2415919104), clock 28, endpoint 72532199 + 129140163 z. -/
def route843 : Chain :=
  ⟨⟨1356912658, 2415919104⟩, 28, [], 28⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356912658 2415919104 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 294517 (mod 524288): B = 1357138450 (mod 2415919104), clock 28, endpoint 72544268 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨1357138450, 2415919104⟩, 28, [], 28⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357138450 2415919104 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 294528 (mod 524288): B = 1357189138 (mod 2415919104), clock 28, endpoint 24182327 + 43046721 z. -/
def route845 : Chain :=
  ⟨⟨1357189138, 2415919104⟩, 28, [], 28⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357189138 2415919104 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 294695 (mod 524288): B = 1357958674 (mod 2415919104), clock 28, endpoint 217764335 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨1357958674, 2415919104⟩, 28, [], 28⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357958674 2415919104 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 295307 (mod 524288): B = 1360778770 (mod 2415919104), clock 28, endpoint 72738857 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨1360778770, 2415919104⟩, 28, [], 28⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360778770 2415919104 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 295579 (mod 524288): B = 1362032146 (mod 2415919104), clock 28, endpoint 24268619 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨1362032146, 2415919104⟩, 28, [], 28⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362032146 2415919104 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 295991 (mod 524288): B = 1363930642 (mod 2415919104), clock 28, endpoint 72907337 + 129140163 z. -/
def route849 : Chain :=
  ⟨⟨1363930642, 2415919104⟩, 28, [], 28⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363930642 2415919104 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 297105 (mod 524288): B = 1369063954 (mod 2415919104), clock 28, endpoint 8131304 + 14348907 z. -/
def route850 : Chain :=
  ⟨⟨1369063954, 2415919104⟩, 28, [], 28⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369063954 2415919104 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 297799 (mod 524288): B = 1372261906 (mod 2415919104), clock 28, endpoint 73352675 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨1372261906, 2415919104⟩, 28, [], 28⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372261906 2415919104 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 297943 (mod 524288): B = 1372925458 (mod 2415919104), clock 28, endpoint 73388144 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨1372925458, 2415919104⟩, 28, [], 28⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372925458 2415919104 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 298171 (mod 524288): B = 1373976082 (mod 2415919104), clock 28, endpoint 73444304 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨1373976082, 2415919104⟩, 28, [], 28⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373976082 2415919104 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 298919 (mod 524288): B = 1377422866 (mod 2415919104), clock 28, endpoint 220885643 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨1377422866, 2415919104⟩, 28, [], 28⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377422866 2415919104 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 298971 (mod 524288): B = 1377662482 (mod 2415919104), clock 28, endpoint 73641356 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨1377662482, 2415919104⟩, 28, [], 28⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377662482 2415919104 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 299979 (mod 524288): B = 1382307346 (mod 2415919104), clock 28, endpoint 73889642 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨1382307346, 2415919104⟩, 28, [], 28⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382307346 2415919104 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 300503 (mod 524288): B = 1384721938 (mod 2415919104), clock 28, endpoint 666168401 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨1384721938, 2415919104⟩, 28, [], 28⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384721938 2415919104 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 300612 (mod 524288): B = 1385224210 (mod 2415919104), clock 28, endpoint 24681854 + 43046721 z. -/
def route858 : Chain :=
  ⟨⟨1385224210, 2415919104⟩, 28, [], 28⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385224210 2415919104 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 301035 (mod 524288): B = 1387173394 (mod 2415919104), clock 28, endpoint 74149751 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨1387173394, 2415919104⟩, 28, [], 28⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1387173394 2415919104 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 301948 (mod 524288): B = 1391380498 (mod 2415919104), clock 28, endpoint 24791546 + 43046721 z. -/
def route860 : Chain :=
  ⟨⟨1391380498, 2415919104⟩, 28, [], 28⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391380498 2415919104 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 302089 (mod 524288): B = 1392030226 (mod 2415919104), clock 28, endpoint 8267708 + 14348907 z. -/
def route861 : Chain :=
  ⟨⟨1392030226, 2415919104⟩, 28, [], 28⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392030226 2415919104 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 302396 (mod 524288): B = 1393444882 (mod 2415919104), clock 28, endpoint 24828329 + 43046721 z. -/
def route862 : Chain :=
  ⟨⟨1393444882, 2415919104⟩, 28, [], 28⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393444882 2415919104 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 302543 (mod 524288): B = 1394122258 (mod 2415919104), clock 28, endpoint 223563584 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨1394122258, 2415919104⟩, 28, [], 28⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394122258 2415919104 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 302567 (mod 524288): B = 1394232850 (mod 2415919104), clock 28, endpoint 24842369 + 43046721 z. -/
def route864 : Chain :=
  ⟨⟨1394232850, 2415919104⟩, 28, [], 28⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394232850 2415919104 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 302737 (mod 524288): B = 1395016210 (mod 2415919104), clock 28, endpoint 24856328 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨1395016210, 2415919104⟩, 28, [], 28⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395016210 2415919104 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 304041 (mod 524288): B = 1401025042 (mod 2415919104), clock 28, endpoint 24963392 + 43046721 z. -/
def route866 : Chain :=
  ⟨⟨1401025042, 2415919104⟩, 28, [], 28⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401025042 2415919104 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 304269 (mod 524288): B = 1402075666 (mod 2415919104), clock 28, endpoint 24982112 + 43046721 z. -/
def route867 : Chain :=
  ⟨⟨1402075666, 2415919104⟩, 28, [], 28⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402075666 2415919104 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 304564 (mod 524288): B = 1403435026 (mod 2415919104), clock 28, endpoint 75018998 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨1403435026, 2415919104⟩, 28, [], 28⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1403435026 2415919104 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 305314 (mod 524288): B = 1406891026 (mod 2415919104), clock 28, endpoint 8355971 + 14348907 z. -/
def route869 : Chain :=
  ⟨⟨1406891026, 2415919104⟩, 28, [], 28⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406891026 2415919104 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 305345 (mod 524288): B = 1407033874 (mod 2415919104), clock 28, endpoint 75211370 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨1407033874, 2415919104⟩, 28, [], 28⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407033874 2415919104 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 305474 (mod 524288): B = 1407628306 (mod 2415919104), clock 28, endpoint 25081049 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨1407628306, 2415919104⟩, 28, [], 28⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407628306 2415919104 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 305931 (mod 524288): B = 1409734162 (mod 2415919104), clock 28, endpoint 226067132 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨1409734162, 2415919104⟩, 28, [], 28⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409734162 2415919104 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 306207 (mod 524288): B = 1411005970 (mod 2415919104), clock 28, endpoint 25141232 + 43046721 z. -/
def route873 : Chain :=
  ⟨⟨1411005970, 2415919104⟩, 28, [], 28⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411005970 2415919104 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 306639 (mod 524288): B = 1412996626 (mod 2415919104), clock 28, endpoint 25176701 + 43046721 z. -/
def route874 : Chain :=
  ⟨⟨1412996626, 2415919104⟩, 28, [], 28⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412996626 2415919104 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 306855 (mod 524288): B = 1413991954 (mod 2415919104), clock 28, endpoint 75583307 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨1413991954, 2415919104⟩, 28, [], 28⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413991954 2415919104 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 307083 (mod 524288): B = 1415042578 (mod 2415919104), clock 28, endpoint 226918397 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨1415042578, 2415919104⟩, 28, [], 28⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415042578 2415919104 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 307979 (mod 524288): B = 1419171346 (mod 2415919104), clock 28, endpoint 75860165 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨1419171346, 2415919104⟩, 28, [], 28⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419171346 2415919104 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 308081 (mod 524288): B = 1419641362 (mod 2415919104), clock 28, endpoint 227655866 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨1419641362, 2415919104⟩, 28, [], 28⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419641362 2415919104 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 308919 (mod 524288): B = 1423502866 (mod 2415919104), clock 28, endpoint 228275102 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨1423502866, 2415919104⟩, 28, [], 28⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423502866 2415919104 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 309195 (mod 524288): B = 1424774674 (mod 2415919104), clock 28, endpoint 228479051 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨1424774674, 2415919104⟩, 28, [], 28⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424774674 2415919104 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 310023 (mod 524288): B = 1428590098 (mod 2415919104), clock 28, endpoint 229090898 + 387420489 z. -/
def route881 : Chain :=
  ⟨⟨1428590098, 2415919104⟩, 28, [], 28⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428590098 2415919104 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 310459 (mod 524288): B = 1430599186 (mod 2415919104), clock 28, endpoint 229413080 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨1430599186, 2415919104⟩, 28, [], 28⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430599186 2415919104 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 310939 (mod 524288): B = 1432811026 (mod 2415919104), clock 28, endpoint 25529753 + 43046721 z. -/
def route883 : Chain :=
  ⟨⟨1432811026, 2415919104⟩, 28, [], 28⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432811026 2415919104 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 311057 (mod 524288): B = 1433354770 (mod 2415919104), clock 28, endpoint 76618325 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨1433354770, 2415919104⟩, 28, [], 28⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433354770 2415919104 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 311843 (mod 524288): B = 1436976658 (mod 2415919104), clock 28, endpoint 25603976 + 43046721 z. -/
def route885 : Chain :=
  ⟨⟨1436976658, 2415919104⟩, 28, [], 28⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436976658 2415919104 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 312487 (mod 524288): B = 1439944210 (mod 2415919104), clock 28, endpoint 2078204951 + 3486784401 z. -/
def route886 : Chain :=
  ⟨⟨1439944210, 2415919104⟩, 28, [], 28⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439944210 2415919104 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 312576 (mod 524288): B = 1440354322 (mod 2415919104), clock 28, endpoint 25664159 + 43046721 z. -/
def route887 : Chain :=
  ⟨⟨1440354322, 2415919104⟩, 28, [], 28⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440354322 2415919104 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 312951 (mod 524288): B = 1442082322 (mod 2415919104), clock 28, endpoint 231254534 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨1442082322, 2415919104⟩, 28, [], 28⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442082322 2415919104 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 312976 (mod 524288): B = 1442197522 (mod 2415919104), clock 28, endpoint 77091002 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨1442197522, 2415919104⟩, 28, [], 28⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442197522 2415919104 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 313256 (mod 524288): B = 1443487762 (mod 2415919104), clock 28, endpoint 77159972 + 129140163 z. -/
def route890 : Chain :=
  ⟨⟨1443487762, 2415919104⟩, 28, [], 28⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443487762 2415919104 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 313507 (mod 524288): B = 1444644370 (mod 2415919104), clock 28, endpoint 2860067 + 4782969 z. -/
def route891 : Chain :=
  ⟨⟨1444644370, 2415919104⟩, 28, [], 28⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444644370 2415919104 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 313631 (mod 524288): B = 1445215762 (mod 2415919104), clock 28, endpoint 77252339 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨1445215762, 2415919104⟩, 28, [], 28⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445215762 2415919104 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 313695 (mod 524288): B = 1445510674 (mod 2415919104), clock 28, endpoint 231804308 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨1445510674, 2415919104⟩, 28, [], 28⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445510674 2415919104 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 313775 (mod 524288): B = 1445879314 (mod 2415919104), clock 28, endpoint 77287808 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨1445879314, 2415919104⟩, 28, [], 28⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445879314 2415919104 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 314335 (mod 524288): B = 1448459794 (mod 2415919104), clock 28, endpoint 25808582 + 43046721 z. -/
def route895 : Chain :=
  ⟨⟨1448459794, 2415919104⟩, 28, [], 28⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448459794 2415919104 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 314964 (mod 524288): B = 1451358226 (mod 2415919104), clock 28, endpoint 77580677 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨1451358226, 2415919104⟩, 28, [], 28⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451358226 2415919104 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 315649 (mod 524288): B = 1454514706 (mod 2415919104), clock 28, endpoint 8638823 + 14348907 z. -/
def route897 : Chain :=
  ⟨⟨1454514706, 2415919104⟩, 28, [], 28⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454514706 2415919104 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 316597 (mod 524288): B = 1458883090 (mod 2415919104), clock 28, endpoint 233948729 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨1458883090, 2415919104⟩, 28, [], 28⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458883090 2415919104 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 316835 (mod 524288): B = 1459979794 (mod 2415919104), clock 28, endpoint 26013845 + 43046721 z. -/
def route899 : Chain :=
  ⟨⟨1459979794, 2415919104⟩, 28, [], 28⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459979794 2415919104 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 317047 (mod 524288): B = 1460956690 (mod 2415919104), clock 28, endpoint 26031251 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨1460956690, 2415919104⟩, 28, [], 28⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460956690 2415919104 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 317263 (mod 524288): B = 1461952018 (mod 2415919104), clock 28, endpoint 78146957 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨1461952018, 2415919104⟩, 28, [], 28⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1461952018 2415919104 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 317324 (mod 524288): B = 1462233106 (mod 2415919104), clock 28, endpoint 26053994 + 43046721 z. -/
def route902 : Chain :=
  ⟨⟨1462233106, 2415919104⟩, 28, [], 28⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462233106 2415919104 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 317679 (mod 524288): B = 1463868946 (mod 2415919104), clock 28, endpoint 234748268 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨1463868946, 2415919104⟩, 28, [], 28⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463868946 2415919104 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 318375 (mod 524288): B = 1467076114 (mod 2415919104), clock 28, endpoint 235262576 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨1467076114, 2415919104⟩, 28, [], 28⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467076114 2415919104 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 318823 (mod 524288): B = 1469140498 (mod 2415919104), clock 28, endpoint 235593623 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨1469140498, 2415919104⟩, 28, [], 28⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469140498 2415919104 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 319264 (mod 524288): B = 1471172626 (mod 2415919104), clock 28, endpoint 8737760 + 14348907 z. -/
def route906 : Chain :=
  ⟨⟨1471172626, 2415919104⟩, 28, [], 28⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1471172626 2415919104 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 319568 (mod 524288): B = 1472573458 (mod 2415919104), clock 28, endpoint 78714713 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨1472573458, 2415919104⟩, 28, [], 28⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472573458 2415919104 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 319975 (mod 524288): B = 1474448914 (mod 2415919104), clock 28, endpoint 78814964 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨1474448914, 2415919104⟩, 28, [], 28⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474448914 2415919104 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 320260 (mod 524288): B = 1475762194 (mod 2415919104), clock 28, endpoint 236655488 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨1475762194, 2415919104⟩, 28, [], 28⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475762194 2415919104 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 320669 (mod 524288): B = 1477646866 (mod 2415919104), clock 28, endpoint 236957717 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨1477646866, 2415919104⟩, 28, [], 28⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477646866 2415919104 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 321751 (mod 524288): B = 1482632722 (mod 2415919104), clock 28, endpoint 237757256 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨1482632722, 2415919104⟩, 28, [], 28⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482632722 2415919104 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 322471 (mod 524288): B = 1485950482 (mod 2415919104), clock 28, endpoint 26476589 + 43046721 z. -/
def route912 : Chain :=
  ⟨⟨1485950482, 2415919104⟩, 28, [], 28⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485950482 2415919104 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 323345 (mod 524288): B = 1489977874 (mod 2415919104), clock 28, endpoint 8849450 + 14348907 z. -/
def route913 : Chain :=
  ⟨⟨1489977874, 2415919104⟩, 28, [], 28⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489977874 2415919104 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 323697 (mod 524288): B = 1491599890 (mod 2415919104), clock 28, endpoint 79731749 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨1491599890, 2415919104⟩, 28, [], 28⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491599890 2415919104 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 323727 (mod 524288): B = 1491738130 (mod 2415919104), clock 28, endpoint 79739138 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨1491738130, 2415919104⟩, 28, [], 28⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491738130 2415919104 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 324039 (mod 524288): B = 1493175826 (mod 2415919104), clock 28, endpoint 79815989 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨1493175826, 2415919104⟩, 28, [], 28⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493175826 2415919104 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 325163 (mod 524288): B = 1498355218 (mod 2415919104), clock 28, endpoint 80092847 + 129140163 z. -/
def route917 : Chain :=
  ⟨⟨1498355218, 2415919104⟩, 28, [], 28⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1498355218 2415919104 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 325892 (mod 524288): B = 1501714450 (mod 2415919104), clock 28, endpoint 240817232 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨1501714450, 2415919104⟩, 28, [], 28⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501714450 2415919104 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 326059 (mod 524288): B = 1502483986 (mod 2415919104), clock 28, endpoint 722821907 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨1502483986, 2415919104⟩, 28, [], 28⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502483986 2415919104 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 326580 (mod 524288): B = 1504884754 (mod 2415919104), clock 28, endpoint 80441876 + 129140163 z. -/
def route920 : Chain :=
  ⟨⟨1504884754, 2415919104⟩, 28, [], 28⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504884754 2415919104 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 326852 (mod 524288): B = 1506138130 (mod 2415919104), clock 28, endpoint 26836292 + 43046721 z. -/
def route921 : Chain :=
  ⟨⟨1506138130, 2415919104⟩, 28, [], 28⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506138130 2415919104 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 327655 (mod 524288): B = 1509838354 (mod 2415919104), clock 28, endpoint 80706665 + 129140163 z. -/
def route922 : Chain :=
  ⟨⟨1509838354, 2415919104⟩, 28, [], 28⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509838354 2415919104 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 327903 (mod 524288): B = 1510981138 (mod 2415919104), clock 28, endpoint 26922584 + 43046721 z. -/
def route923 : Chain :=
  ⟨⟨1510981138, 2415919104⟩, 28, [], 28⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510981138 2415919104 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 328017 (mod 524288): B = 1511506450 (mod 2415919104), clock 28, endpoint 26931944 + 43046721 z. -/
def route924 : Chain :=
  ⟨⟨1511506450, 2415919104⟩, 28, [], 28⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511506450 2415919104 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 328427 (mod 524288): B = 1513395730 (mod 2415919104), clock 28, endpoint 8988536 + 14348907 z. -/
def route925 : Chain :=
  ⟨⟨1513395730, 2415919104⟩, 28, [], 28⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513395730 2415919104 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 328775 (mod 524288): B = 1514999314 (mod 2415919104), clock 28, endpoint 242947613 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨1514999314, 2415919104⟩, 28, [], 28⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514999314 2415919104 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 328868 (mod 524288): B = 1515427858 (mod 2415919104), clock 28, endpoint 81005447 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨1515427858, 2415919104⟩, 28, [], 28⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515427858 2415919104 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 329540 (mod 524288): B = 1518524434 (mod 2415919104), clock 28, endpoint 27056990 + 43046721 z. -/
def route928 : Chain :=
  ⟨⟨1518524434, 2415919104⟩, 28, [], 28⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518524434 2415919104 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 329711 (mod 524288): B = 1519312402 (mod 2415919104), clock 28, endpoint 27071030 + 43046721 z. -/
def route929 : Chain :=
  ⟨⟨1519312402, 2415919104⟩, 28, [], 28⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519312402 2415919104 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 330823 (mod 524288): B = 1524436498 (mod 2415919104), clock 28, endpoint 81486992 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨1524436498, 2415919104⟩, 28, [], 28⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524436498 2415919104 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 330847 (mod 524288): B = 1524547090 (mod 2415919104), clock 28, endpoint 81492905 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨1524547090, 2415919104⟩, 28, [], 28⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524547090 2415919104 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 330967 (mod 524288): B = 1525100050 (mod 2415919104), clock 28, endpoint 81522461 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨1525100050, 2415919104⟩, 28, [], 28⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525100050 2415919104 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 332496 (mod 524288): B = 1532145682 (mod 2415919104), clock 28, endpoint 27299693 + 43046721 z. -/
def route933 : Chain :=
  ⟨⟨1532145682, 2415919104⟩, 28, [], 28⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532145682 2415919104 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 332879 (mod 524288): B = 1533910546 (mod 2415919104), clock 28, endpoint 27331139 + 43046721 z. -/
def route934 : Chain :=
  ⟨⟨1533910546, 2415919104⟩, 28, [], 28⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533910546 2415919104 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 333079 (mod 524288): B = 1534832146 (mod 2415919104), clock 28, endpoint 82042679 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨1534832146, 2415919104⟩, 28, [], 28⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534832146 2415919104 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 333212 (mod 524288): B = 1535445010 (mod 2415919104), clock 28, endpoint 82075439 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨1535445010, 2415919104⟩, 28, [], 28⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535445010 2415919104 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 333535 (mod 524288): B = 1536933394 (mod 2415919104), clock 28, endpoint 82154999 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨1536933394, 2415919104⟩, 28, [], 28⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536933394 2415919104 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 333679 (mod 524288): B = 1537596946 (mod 2415919104), clock 28, endpoint 82190468 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨1537596946, 2415919104⟩, 28, [], 28⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1537596946 2415919104 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 333975 (mod 524288): B = 1538960914 (mod 2415919104), clock 28, endpoint 740370395 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨1538960914, 2415919104⟩, 28, [], 28⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538960914 2415919104 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 334211 (mod 524288): B = 1540048402 (mod 2415919104), clock 28, endpoint 82321508 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨1540048402, 2415919104⟩, 28, [], 28⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540048402 2415919104 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 334363 (mod 524288): B = 1540748818 (mod 2415919104), clock 28, endpoint 9150995 + 14348907 z. -/
def route941 : Chain :=
  ⟨⟨1540748818, 2415919104⟩, 28, [], 28⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540748818 2415919104 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 334646 (mod 524288): B = 1542052882 (mod 2415919104), clock 28, endpoint 27476219 + 43046721 z. -/
def route942 : Chain :=
  ⟨⟨1542052882, 2415919104⟩, 28, [], 28⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542052882 2415919104 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 335039 (mod 524288): B = 1543863826 (mod 2415919104), clock 28, endpoint 82525457 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨1543863826, 2415919104⟩, 28, [], 28⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543863826 2415919104 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 335787 (mod 524288): B = 1547310610 (mod 2415919104), clock 28, endpoint 248129102 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨1547310610, 2415919104⟩, 28, [], 28⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547310610 2415919104 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 335903 (mod 524288): B = 1547845138 (mod 2415919104), clock 28, endpoint 9193142 + 14348907 z. -/
def route945 : Chain :=
  ⟨⟨1547845138, 2415919104⟩, 28, [], 28⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547845138 2415919104 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 336847 (mod 524288): B = 1552195090 (mod 2415919104), clock 28, endpoint 82970795 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨1552195090, 2415919104⟩, 28, [], 28⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552195090 2415919104 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 337179 (mod 524288): B = 1553724946 (mod 2415919104), clock 28, endpoint 27684191 + 43046721 z. -/
def route947 : Chain :=
  ⟨⟨1553724946, 2415919104⟩, 28, [], 28⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553724946 2415919104 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 337297 (mod 524288): B = 1554268690 (mod 2415919104), clock 28, endpoint 83081639 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨1554268690, 2415919104⟩, 28, [], 28⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554268690 2415919104 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 338151 (mod 524288): B = 1558203922 (mod 2415919104), clock 28, endpoint 9254666 + 14348907 z. -/
def route949 : Chain :=
  ⟨⟨1558203922, 2415919104⟩, 28, [], 28⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558203922 2415919104 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 339012 (mod 524288): B = 1562171410 (mod 2415919104), clock 28, endpoint 250512203 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨1562171410, 2415919104⟩, 28, [], 28⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562171410 2415919104 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 339435 (mod 524288): B = 1564120594 (mod 2415919104), clock 28, endpoint 27869420 + 43046721 z. -/
def route951 : Chain :=
  ⟨⟨1564120594, 2415919104⟩, 28, [], 28⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564120594 2415919104 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 339479 (mod 524288): B = 1564323346 (mod 2415919104), clock 28, endpoint 250857290 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨1564323346, 2415919104⟩, 28, [], 28⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564323346 2415919104 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 339787 (mod 524288): B = 1565742610 (mod 2415919104), clock 28, endpoint 83694962 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨1565742610, 2415919104⟩, 28, [], 28⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565742610 2415919104 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 340233 (mod 524288): B = 1567797778 (mod 2415919104), clock 28, endpoint 27934940 + 43046721 z. -/
def route954 : Chain :=
  ⟨⟨1567797778, 2415919104⟩, 28, [], 28⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567797778 2415919104 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 340643 (mod 524288): B = 1569687058 (mod 2415919104), clock 28, endpoint 9322868 + 14348907 z. -/
def route955 : Chain :=
  ⟨⟨1569687058, 2415919104⟩, 28, [], 28⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569687058 2415919104 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 340813 (mod 524288): B = 1570470418 (mod 2415919104), clock 28, endpoint 9327521 + 14348907 z. -/
def route956 : Chain :=
  ⟨⟨1570470418, 2415919104⟩, 28, [], 28⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570470418 2415919104 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 341072 (mod 524288): B = 1571663890 (mod 2415919104), clock 28, endpoint 28003826 + 43046721 z. -/
def route957 : Chain :=
  ⟨⟨1571663890, 2415919104⟩, 28, [], 28⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571663890 2415919104 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 341156 (mod 524288): B = 1572050962 (mod 2415919104), clock 28, endpoint 9336908 + 14348907 z. -/
def route958 : Chain :=
  ⟨⟨1572050962, 2415919104⟩, 28, [], 28⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1572050962 2415919104 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 341186 (mod 524288): B = 1572189202 (mod 2415919104), clock 28, endpoint 28013186 + 43046721 z. -/
def route959 : Chain :=
  ⟨⟨1572189202, 2415919104⟩, 28, [], 28⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1572189202 2415919104 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 342895 (mod 524288): B = 1580064274 (mod 2415919104), clock 28, endpoint 253381529 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨1580064274, 2415919104⟩, 28, [], 28⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580064274 2415919104 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 343135 (mod 524288): B = 1581170194 (mod 2415919104), clock 28, endpoint 9391070 + 14348907 z. -/
def route961 : Chain :=
  ⟨⟨1581170194, 2415919104⟩, 28, [], 28⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581170194 2415919104 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 343165 (mod 524288): B = 1581308434 (mod 2415919104), clock 28, endpoint 28175672 + 43046721 z. -/
def route962 : Chain :=
  ⟨⟨1581308434, 2415919104⟩, 28, [], 28⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581308434 2415919104 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 343723 (mod 524288): B = 1583879698 (mod 2415919104), clock 28, endpoint 84664460 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨1583879698, 2415919104⟩, 28, [], 28⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1583879698 2415919104 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 344084 (mod 524288): B = 1585543186 (mod 2415919104), clock 28, endpoint 254260136 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨1585543186, 2415919104⟩, 28, [], 28⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585543186 2415919104 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 344151 (mod 524288): B = 1585851922 (mod 2415919104), clock 28, endpoint 2288786807 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨1585851922, 2415919104⟩, 28, [], 28⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585851922 2415919104 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 344321 (mod 524288): B = 1586635282 (mod 2415919104), clock 28, endpoint 28270586 + 43046721 z. -/
def route966 : Chain :=
  ⟨⟨1586635282, 2415919104⟩, 28, [], 28⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586635282 2415919104 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 344455 (mod 524288): B = 1587252754 (mod 2415919104), clock 28, endpoint 254534285 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨1587252754, 2415919104⟩, 28, [], 28⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587252754 2415919104 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 344753 (mod 524288): B = 1588625938 (mod 2415919104), clock 28, endpoint 28306055 + 43046721 z. -/
def route968 : Chain :=
  ⟨⟨1588625938, 2415919104⟩, 28, [], 28⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588625938 2415919104 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 344892 (mod 524288): B = 1589266450 (mod 2415919104), clock 28, endpoint 254857205 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨1589266450, 2415919104⟩, 28, [], 28⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589266450 2415919104 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 345201 (mod 524288): B = 1590690322 (mod 2415919104), clock 28, endpoint 28342838 + 43046721 z. -/
def route970 : Chain :=
  ⟨⟨1590690322, 2415919104⟩, 28, [], 28⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590690322 2415919104 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 345295 (mod 524288): B = 1591123474 (mod 2415919104), clock 28, endpoint 85051667 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨1591123474, 2415919104⟩, 28, [], 28⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591123474 2415919104 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 345583 (mod 524288): B = 1592450578 (mod 2415919104), clock 28, endpoint 766103447 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨1592450578, 2415919104⟩, 28, [], 28⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592450578 2415919104 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 345895 (mod 524288): B = 1593888274 (mod 2415919104), clock 28, endpoint 85199456 + 129140163 z. -/
def route973 : Chain :=
  ⟨⟨1593888274, 2415919104⟩, 28, [], 28⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593888274 2415919104 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 346063 (mod 524288): B = 1594662418 (mod 2415919104), clock 28, endpoint 255722510 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨1594662418, 2415919104⟩, 28, [], 28⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594662418 2415919104 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 346332 (mod 524288): B = 1595901970 (mod 2415919104), clock 28, endpoint 85307096 + 129140163 z. -/
def route975 : Chain :=
  ⟨⟨1595901970, 2415919104⟩, 28, [], 28⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595901970 2415919104 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 346435 (mod 524288): B = 1596376594 (mod 2415919104), clock 28, endpoint 85332467 + 129140163 z. -/
def route976 : Chain :=
  ⟨⟨1596376594, 2415919104⟩, 28, [], 28⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596376594 2415919104 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 346752 (mod 524288): B = 1597837330 (mod 2415919104), clock 28, endpoint 85410551 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨1597837330, 2415919104⟩, 28, [], 28⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597837330 2415919104 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 346948 (mod 524288): B = 1598740498 (mod 2415919104), clock 28, endpoint 85458827 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨1598740498, 2415919104⟩, 28, [], 28⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598740498 2415919104 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 347327 (mod 524288): B = 1600486930 (mod 2415919104), clock 28, endpoint 256656539 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨1600486930, 2415919104⟩, 28, [], 28⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600486930 2415919104 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 347777 (mod 524288): B = 1602560530 (mod 2415919104), clock 28, endpoint 9518114 + 14348907 z. -/
def route980 : Chain :=
  ⟨⟨1602560530, 2415919104⟩, 28, [], 28⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602560530 2415919104 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 348027 (mod 524288): B = 1603712530 (mod 2415919104), clock 28, endpoint 28574867 + 43046721 z. -/
def route981 : Chain :=
  ⟨⟨1603712530, 2415919104⟩, 28, [], 28⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603712530 2415919104 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 348375 (mod 524288): B = 1605316114 (mod 2415919104), clock 28, endpoint 257430953 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨1605316114, 2415919104⟩, 28, [], 28⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605316114 2415919104 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 348816 (mod 524288): B = 1607348242 (mod 2415919104), clock 28, endpoint 85918943 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨1607348242, 2415919104⟩, 28, [], 28⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607348242 2415919104 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 349159 (mod 524288): B = 1608928786 (mod 2415919104), clock 28, endpoint 28667810 + 43046721 z. -/
def route984 : Chain :=
  ⟨⟨1608928786, 2415919104⟩, 28, [], 28⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1608928786 2415919104 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 349355 (mod 524288): B = 1609831954 (mod 2415919104), clock 28, endpoint 2323396082 + 3486784401 z. -/
def route985 : Chain :=
  ⟨⟨1609831954, 2415919104⟩, 28, [], 28⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609831954 2415919104 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 349585 (mod 524288): B = 1610891794 (mod 2415919104), clock 28, endpoint 9567596 + 14348907 z. -/
def route986 : Chain :=
  ⟨⟨1610891794, 2415919104⟩, 28, [], 28⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610891794 2415919104 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 349777 (mod 524288): B = 1611776530 (mod 2415919104), clock 28, endpoint 86155652 + 129140163 z. -/
def route987 : Chain :=
  ⟨⟨1611776530, 2415919104⟩, 28, [], 28⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611776530 2415919104 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 349940 (mod 524288): B = 1612527634 (mod 2415919104), clock 28, endpoint 28731935 + 43046721 z. -/
def route988 : Chain :=
  ⟨⟨1612527634, 2415919104⟩, 28, [], 28⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612527634 2415919104 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 350039 (mod 524288): B = 1612983826 (mod 2415919104), clock 28, endpoint 258660560 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨1612983826, 2415919104⟩, 28, [], 28⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612983826 2415919104 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 350348 (mod 524288): B = 1614407698 (mod 2415919104), clock 28, endpoint 28765433 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨1614407698, 2415919104⟩, 28, [], 28⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614407698 2415919104 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 351623 (mod 524288): B = 1620282898 (mod 2415919104), clock 28, endpoint 86610350 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨1620282898, 2415919104⟩, 28, [], 28⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620282898 2415919104 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 352017 (mod 524288): B = 1622098450 (mod 2415919104), clock 28, endpoint 28902467 + 43046721 z. -/
def route992 : Chain :=
  ⟨⟨1622098450, 2415919104⟩, 28, [], 28⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622098450 2415919104 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 352413 (mod 524288): B = 1623923218 (mod 2415919104), clock 28, endpoint 86804939 + 129140163 z. -/
def route993 : Chain :=
  ⟨⟨1623923218, 2415919104⟩, 28, [], 28⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623923218 2415919104 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 352543 (mod 524288): B = 1624522258 (mod 2415919104), clock 28, endpoint 86836961 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨1624522258, 2415919104⟩, 28, [], 28⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1624522258 2415919104 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 352679 (mod 524288): B = 1625148946 (mod 2415919104), clock 28, endpoint 86870459 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨1625148946, 2415919104⟩, 28, [], 28⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625148946 2415919104 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 352799 (mod 524288): B = 1625701906 (mod 2415919104), clock 28, endpoint 28966673 + 43046721 z. -/
def route996 : Chain :=
  ⟨⟨1625701906, 2415919104⟩, 28, [], 28⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625701906 2415919104 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 353503 (mod 524288): B = 1628945938 (mod 2415919104), clock 28, endpoint 261220268 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨1628945938, 2415919104⟩, 28, [], 28⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628945938 2415919104 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 354216 (mod 524288): B = 1632231442 (mod 2415919104), clock 28, endpoint 29083016 + 43046721 z. -/
def route998 : Chain :=
  ⟨⟨1632231442, 2415919104⟩, 28, [], 28⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632231442 2415919104 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 354628 (mod 524288): B = 1634129938 (mod 2415919104), clock 28, endpoint 87350528 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨1634129938, 2415919104⟩, 28, [], 28⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634129938 2415919104 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 355243 (mod 524288): B = 1636963858 (mod 2415919104), clock 28, endpoint 262506035 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨1636963858, 2415919104⟩, 28, [], 28⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1636963858 2415919104 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 355311 (mod 524288): B = 1637277202 (mod 2415919104), clock 28, endpoint 262556282 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨1637277202, 2415919104⟩, 28, [], 28⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637277202 2415919104 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 355552 (mod 524288): B = 1638387730 (mod 2415919104), clock 28, endpoint 29192708 + 43046721 z. -/
def route1002 : Chain :=
  ⟨⟨1638387730, 2415919104⟩, 28, [], 28⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638387730 2415919104 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 355691 (mod 524288): B = 1639028242 (mod 2415919104), clock 28, endpoint 262837082 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨1639028242, 2415919104⟩, 28, [], 28⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639028242 2415919104 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 355703 (mod 524288): B = 1639083538 (mod 2415919104), clock 28, endpoint 87615317 + 129140163 z. -/
def route1004 : Chain :=
  ⟨⟨1639083538, 2415919104⟩, 28, [], 28⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639083538 2415919104 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 356132 (mod 524288): B = 1641060370 (mod 2415919104), clock 28, endpoint 9746777 + 14348907 z. -/
def route1005 : Chain :=
  ⟨⟨1641060370, 2415919104⟩, 28, [], 28⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641060370 2415919104 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 356843 (mod 524288): B = 1644336658 (mod 2415919104), clock 28, endpoint 87896117 + 129140163 z. -/
def route1006 : Chain :=
  ⟨⟨1644336658, 2415919104⟩, 28, [], 28⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644336658 2415919104 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 357727 (mod 524288): B = 1648410130 (mod 2415919104), clock 28, endpoint 264341576 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨1648410130, 2415919104⟩, 28, [], 28⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648410130 2415919104 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 358468 (mod 524288): B = 1651824658 (mod 2415919104), clock 28, endpoint 264889136 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨1651824658, 2415919104⟩, 28, [], 28⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651824658 2415919104 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 358559 (mod 524288): B = 1652243986 (mod 2415919104), clock 28, endpoint 88318793 + 129140163 z. -/
def route1009 : Chain :=
  ⟨⟨1652243986, 2415919104⟩, 28, [], 28⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652243986 2415919104 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 358663 (mod 524288): B = 1652723218 (mod 2415919104), clock 28, endpoint 29448137 + 43046721 z. -/
def route1010 : Chain :=
  ⟨⟨1652723218, 2415919104⟩, 28, [], 28⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652723218 2415919104 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 358747 (mod 524288): B = 1653110290 (mod 2415919104), clock 28, endpoint 9818345 + 14348907 z. -/
def route1011 : Chain :=
  ⟨⟨1653110290, 2415919104⟩, 28, [], 28⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653110290 2415919104 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 359040 (mod 524288): B = 1654460434 (mod 2415919104), clock 28, endpoint 9826364 + 14348907 z. -/
def route1012 : Chain :=
  ⟨⟨1654460434, 2415919104⟩, 28, [], 28⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654460434 2415919104 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 359339 (mod 524288): B = 1655838226 (mod 2415919104), clock 28, endpoint 29503640 + 43046721 z. -/
def route1013 : Chain :=
  ⟨⟨1655838226, 2415919104⟩, 28, [], 28⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655838226 2415919104 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 359739 (mod 524288): B = 1657681426 (mod 2415919104), clock 28, endpoint 88609445 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨1657681426, 2415919104⟩, 28, [], 28⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657681426 2415919104 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 359775 (mod 524288): B = 1657847314 (mod 2415919104), clock 28, endpoint 88618313 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨1657847314, 2415919104⟩, 28, [], 28⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657847314 2415919104 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 360072 (mod 524288): B = 1659215890 (mod 2415919104), clock 28, endpoint 29563823 + 43046721 z. -/
def route1016 : Chain :=
  ⟨⟨1659215890, 2415919104⟩, 28, [], 28⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659215890 2415919104 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 360129 (mod 524288): B = 1659478546 (mod 2415919104), clock 28, endpoint 29568503 + 43046721 z. -/
def route1017 : Chain :=
  ⟨⟨1659478546, 2415919104⟩, 28, [], 28⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659478546 2415919104 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 360367 (mod 524288): B = 1660575250 (mod 2415919104), clock 28, endpoint 88764131 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨1660575250, 2415919104⟩, 28, [], 28⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660575250 2415919104 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 360565 (mod 524288): B = 1661487634 (mod 2415919104), clock 28, endpoint 88812902 + 129140163 z. -/
def route1019 : Chain :=
  ⟨⟨1661487634, 2415919104⟩, 28, [], 28⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661487634 2415919104 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 360927 (mod 524288): B = 1663155730 (mod 2415919104), clock 28, endpoint 29634023 + 43046721 z. -/
def route1020 : Chain :=
  ⟨⟨1663155730, 2415919104⟩, 28, [], 28⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663155730 2415919104 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 361119 (mod 524288): B = 1664040466 (mod 2415919104), clock 28, endpoint 800544242 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨1664040466, 2415919104⟩, 28, [], 28⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664040466 2415919104 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 361147 (mod 524288): B = 1664169490 (mod 2415919104), clock 28, endpoint 29652086 + 43046721 z. -/
def route1022 : Chain :=
  ⟨⟨1664169490, 2415919104⟩, 28, [], 28⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664169490 2415919104 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 361489 (mod 524288): B = 1665745426 (mod 2415919104), clock 28, endpoint 29680166 + 43046721 z. -/
def route1023 : Chain :=
  ⟨⟨1665745426, 2415919104⟩, 28, [], 28⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665745426 2415919104 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 361660 (mod 524288): B = 1666533394 (mod 2415919104), clock 28, endpoint 29694206 + 43046721 z. -/
def route1024 : Chain :=
  ⟨⟨1666533394, 2415919104⟩, 28, [], 28⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666533394 2415919104 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 362555 (mod 524288): B = 1670657554 (mod 2415919104), clock 28, endpoint 89303069 + 129140163 z. -/
def route1025 : Chain :=
  ⟨⟨1670657554, 2415919104⟩, 28, [], 28⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670657554 2415919104 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 362564 (mod 524288): B = 1670699026 (mod 2415919104), clock 28, endpoint 29768429 + 43046721 z. -/
def route1026 : Chain :=
  ⟨⟨1670699026, 2415919104⟩, 28, [], 28⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670699026 2415919104 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 362951 (mod 524288): B = 1672482322 (mod 2415919104), clock 28, endpoint 89400611 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨1672482322, 2415919104⟩, 28, [], 28⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672482322 2415919104 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 364523 (mod 524288): B = 1679726098 (mod 2415919104), clock 28, endpoint 89787818 + 129140163 z. -/
def route1028 : Chain :=
  ⟨⟨1679726098, 2415919104⟩, 28, [], 28⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679726098 2415919104 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 364673 (mod 524288): B = 1680417298 (mod 2415919104), clock 28, endpoint 29941589 + 43046721 z. -/
def route1029 : Chain :=
  ⟨⟨1680417298, 2415919104⟩, 28, [], 28⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680417298 2415919104 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 364724 (mod 524288): B = 1680652306 (mod 2415919104), clock 28, endpoint 89837327 + 129140163 z. -/
def route1030 : Chain :=
  ⟨⟨1680652306, 2415919104⟩, 28, [], 28⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680652306 2415919104 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 365276 (mod 524288): B = 1683195922 (mod 2415919104), clock 28, endpoint 29991098 + 43046721 z. -/
def route1031 : Chain :=
  ⟨⟨1683195922, 2415919104⟩, 28, [], 28⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683195922 2415919104 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 365577 (mod 524288): B = 1684582930 (mod 2415919104), clock 28, endpoint 30015812 + 43046721 z. -/
def route1032 : Chain :=
  ⟨⟨1684582930, 2415919104⟩, 28, [], 28⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684582930 2415919104 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 365628 (mod 524288): B = 1684817938 (mod 2415919104), clock 28, endpoint 90059996 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨1684817938, 2415919104⟩, 28, [], 28⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684817938 2415919104 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 365685 (mod 524288): B = 1685080594 (mod 2415919104), clock 28, endpoint 90074036 + 129140163 z. -/
def route1034 : Chain :=
  ⟨⟨1685080594, 2415919104⟩, 28, [], 28⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685080594 2415919104 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 365981 (mod 524288): B = 1686444562 (mod 2415919104), clock 28, endpoint 811322507 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨1686444562, 2415919104⟩, 28, [], 28⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686444562 2415919104 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 366475 (mod 524288): B = 1688720914 (mod 2415919104), clock 28, endpoint 90268625 + 129140163 z. -/
def route1036 : Chain :=
  ⟨⟨1688720914, 2415919104⟩, 28, [], 28⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688720914 2415919104 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 366673 (mod 524288): B = 1689633298 (mod 2415919104), clock 28, endpoint 90317396 + 129140163 z. -/
def route1037 : Chain :=
  ⟨⟨1689633298, 2415919104⟩, 28, [], 28⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689633298 2415919104 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 367087 (mod 524288): B = 1691541010 (mod 2415919104), clock 28, endpoint 271258109 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨1691541010, 2415919104⟩, 28, [], 28⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691541010 2415919104 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 367588 (mod 524288): B = 1693849618 (mod 2415919104), clock 28, endpoint 90542774 + 129140163 z. -/
def route1039 : Chain :=
  ⟨⟨1693849618, 2415919104⟩, 28, [], 28⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693849618 2415919104 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 367748 (mod 524288): B = 1694586898 (mod 2415919104), clock 28, endpoint 90582185 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨1694586898, 2415919104⟩, 28, [], 28⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694586898 2415919104 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 367881 (mod 524288): B = 1695199762 (mod 2415919104), clock 28, endpoint 90614945 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨1695199762, 2415919104⟩, 28, [], 28⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695199762 2415919104 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 368435 (mod 524288): B = 1697752594 (mod 2415919104), clock 28, endpoint 90751403 + 129140163 z. -/
def route1042 : Chain :=
  ⟨⟨1697752594, 2415919104⟩, 28, [], 28⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697752594 2415919104 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 369315 (mod 524288): B = 1701807634 (mod 2415919104), clock 28, endpoint 30322721 + 43046721 z. -/
def route1043 : Chain :=
  ⟨⟨1701807634, 2415919104⟩, 28, [], 28⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701807634 2415919104 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 369535 (mod 524288): B = 1702821394 (mod 2415919104), clock 28, endpoint 30340784 + 43046721 z. -/
def route1044 : Chain :=
  ⟨⟨1702821394, 2415919104⟩, 28, [], 28⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702821394 2415919104 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 369567 (mod 524288): B = 1702968850 (mod 2415919104), clock 28, endpoint 91030232 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨1702968850, 2415919104⟩, 28, [], 28⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702968850 2415919104 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 369727 (mod 524288): B = 1703706130 (mod 2415919104), clock 28, endpoint 91069643 + 129140163 z. -/
def route1046 : Chain :=
  ⟨⟨1703706130, 2415919104⟩, 28, [], 28⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703706130 2415919104 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 369828 (mod 524288): B = 1704171538 (mod 2415919104), clock 28, endpoint 30364841 + 43046721 z. -/
def route1047 : Chain :=
  ⟨⟨1704171538, 2415919104⟩, 28, [], 28⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704171538 2415919104 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 369951 (mod 524288): B = 1704738322 (mod 2415919104), clock 28, endpoint 273374453 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨1704738322, 2415919104⟩, 28, [], 28⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704738322 2415919104 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 369963 (mod 524288): B = 1704793618 (mod 2415919104), clock 28, endpoint 91127774 + 129140163 z. -/
def route1049 : Chain :=
  ⟨⟨1704793618, 2415919104⟩, 28, [], 28⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704793618 2415919104 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 369986 (mod 524288): B = 1704899602 (mod 2415919104), clock 28, endpoint 10125938 + 14348907 z. -/
def route1050 : Chain :=
  ⟨⟨1704899602, 2415919104⟩, 28, [], 28⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704899602 2415919104 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 370268 (mod 524288): B = 1706199058 (mod 2415919104), clock 28, endpoint 30400967 + 43046721 z. -/
def route1051 : Chain :=
  ⟨⟨1706199058, 2415919104⟩, 28, [], 28⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706199058 2415919104 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 371099 (mod 524288): B = 1710028306 (mod 2415919104), clock 28, endpoint 30469196 + 43046721 z. -/
def route1052 : Chain :=
  ⟨⟨1710028306, 2415919104⟩, 28, [], 28⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710028306 2415919104 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 371508 (mod 524288): B = 1711912978 (mod 2415919104), clock 28, endpoint 91508330 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨1711912978, 2415919104⟩, 28, [], 28⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711912978 2415919104 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 371807 (mod 524288): B = 1713290770 (mod 2415919104), clock 28, endpoint 30527327 + 43046721 z. -/
def route1054 : Chain :=
  ⟨⟨1713290770, 2415919104⟩, 28, [], 28⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713290770 2415919104 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 371840 (mod 524288): B = 1713442834 (mod 2415919104), clock 28, endpoint 30530036 + 43046721 z. -/
def route1055 : Chain :=
  ⟨⟨1713442834, 2415919104⟩, 28, [], 28⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713442834 2415919104 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 372459 (mod 524288): B = 1716295186 (mod 2415919104), clock 28, endpoint 30580859 + 43046721 z. -/
def route1056 : Chain :=
  ⟨⟨1716295186, 2415919104⟩, 28, [], 28⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716295186 2415919104 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 372868 (mod 524288): B = 1718179858 (mod 2415919104), clock 28, endpoint 91843319 + 129140163 z. -/
def route1057 : Chain :=
  ⟨⟨1718179858, 2415919104⟩, 28, [], 28⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718179858 2415919104 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 373021 (mod 524288): B = 1718884882 (mod 2415919104), clock 28, endpoint 30627002 + 43046721 z. -/
def route1058 : Chain :=
  ⟨⟨1718884882, 2415919104⟩, 28, [], 28⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718884882 2415919104 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 373172 (mod 524288): B = 1719580690 (mod 2415919104), clock 28, endpoint 91918199 + 129140163 z. -/
def route1059 : Chain :=
  ⟨⟨1719580690, 2415919104⟩, 28, [], 28⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719580690 2415919104 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 373188 (mod 524288): B = 1719654418 (mod 2415919104), clock 28, endpoint 91922141 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨1719654418, 2415919104⟩, 28, [], 28⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719654418 2415919104 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 374047 (mod 524288): B = 1723612690 (mod 2415919104), clock 28, endpoint 30711242 + 43046721 z. -/
def route1061 : Chain :=
  ⟨⟨1723612690, 2415919104⟩, 28, [], 28⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723612690 2415919104 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 374239 (mod 524288): B = 1724497426 (mod 2415919104), clock 28, endpoint 829629155 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨1724497426, 2415919104⟩, 28, [], 28⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724497426 2415919104 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 374247 (mod 524288): B = 1724534290 (mod 2415919104), clock 28, endpoint 92182988 + 129140163 z. -/
def route1063 : Chain :=
  ⟨⟨1724534290, 2415919104⟩, 28, [], 28⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724534290 2415919104 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 374429 (mod 524288): B = 1725372946 (mod 2415919104), clock 28, endpoint 92227817 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨1725372946, 2415919104⟩, 28, [], 28⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725372946 2415919104 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 374847 (mod 524288): B = 1727299090 (mod 2415919104), clock 28, endpoint 92330777 + 129140163 z. -/
def route1065 : Chain :=
  ⟨⟨1727299090, 2415919104⟩, 28, [], 28⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727299090 2415919104 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 374951 (mod 524288): B = 1727778322 (mod 2415919104), clock 28, endpoint 30785465 + 43046721 z. -/
def route1066 : Chain :=
  ⟨⟨1727778322, 2415919104⟩, 28, [], 28⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727778322 2415919104 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 375684 (mod 524288): B = 1731155986 (mod 2415919104), clock 28, endpoint 30845648 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨1731155986, 2415919104⟩, 28, [], 28⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731155986 2415919104 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 375789 (mod 524288): B = 1731639826 (mod 2415919104), clock 28, endpoint 92562806 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨1731639826, 2415919104⟩, 28, [], 28⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731639826 2415919104 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 376132 (mod 524288): B = 1733220370 (mod 2415919104), clock 28, endpoint 30882431 + 43046721 z. -/
def route1069 : Chain :=
  ⟨⟨1733220370, 2415919104⟩, 28, [], 28⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733220370 2415919104 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 376279 (mod 524288): B = 1733897746 (mod 2415919104), clock 28, endpoint 278050502 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨1733897746, 2415919104⟩, 28, [], 28⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733897746 2415919104 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 377012 (mod 524288): B = 1737275410 (mod 2415919104), clock 28, endpoint 278592149 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨1737275410, 2415919104⟩, 28, [], 28⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737275410 2415919104 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 377479 (mod 524288): B = 1739427346 (mod 2415919104), clock 28, endpoint 278937236 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨1739427346, 2415919104⟩, 28, [], 28⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739427346 2415919104 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 377663 (mod 524288): B = 1740275218 (mod 2415919104), clock 28, endpoint 31008134 + 43046721 z. -/
def route1073 : Chain :=
  ⟨⟨1740275218, 2415919104⟩, 28, [], 28⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740275218 2415919104 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 378257 (mod 524288): B = 1743012370 (mod 2415919104), clock 28, endpoint 31056905 + 43046721 z. -/
def route1074 : Chain :=
  ⟨⟨1743012370, 2415919104⟩, 28, [], 28⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743012370 2415919104 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 378748 (mod 524288): B = 1745274898 (mod 2415919104), clock 28, endpoint 93291653 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨1745274898, 2415919104⟩, 28, [], 28⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745274898 2415919104 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 378995 (mod 524288): B = 1746413074 (mod 2415919104), clock 28, endpoint 93352493 + 129140163 z. -/
def route1076 : Chain :=
  ⟨⟨1746413074, 2415919104⟩, 28, [], 28⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746413074 2415919104 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 379300 (mod 524288): B = 1747818514 (mod 2415919104), clock 28, endpoint 31142540 + 43046721 z. -/
def route1077 : Chain :=
  ⟨⟨1747818514, 2415919104⟩, 28, [], 28⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747818514 2415919104 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 379345 (mod 524288): B = 1748025874 (mod 2415919104), clock 28, endpoint 93438704 + 129140163 z. -/
def route1078 : Chain :=
  ⟨⟨1748025874, 2415919104⟩, 28, [], 28⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748025874 2415919104 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 379652 (mod 524288): B = 1749440530 (mod 2415919104), clock 28, endpoint 93514322 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨1749440530, 2415919104⟩, 28, [], 28⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749440530 2415919104 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 380375 (mod 524288): B = 1752772114 (mod 2415919104), clock 28, endpoint 31230803 + 43046721 z. -/
def route1080 : Chain :=
  ⟨⟨1752772114, 2415919104⟩, 28, [], 28⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752772114 2415919104 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 383420 (mod 524288): B = 1766803474 (mod 2415919104), clock 28, endpoint 94442438 + 129140163 z. -/
def route1081 : Chain :=
  ⟨⟨1766803474, 2415919104⟩, 28, [], 28⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766803474 2415919104 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 383439 (mod 524288): B = 1766891026 (mod 2415919104), clock 28, endpoint 94447118 + 129140163 z. -/
def route1082 : Chain :=
  ⟨⟨1766891026, 2415919104⟩, 28, [], 28⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766891026 2415919104 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 383820 (mod 524288): B = 1768646674 (mod 2415919104), clock 28, endpoint 31513655 + 43046721 z. -/
def route1083 : Chain :=
  ⟨⟨1768646674, 2415919104⟩, 28, [], 28⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768646674 2415919104 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 384207 (mod 524288): B = 1770429970 (mod 2415919104), clock 28, endpoint 94636289 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨1770429970, 2415919104⟩, 28, [], 28⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770429970 2415919104 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 384263 (mod 524288): B = 1770688018 (mod 2415919104), clock 28, endpoint 283950245 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨1770688018, 2415919104⟩, 28, [], 28⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770688018 2415919104 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 384484 (mod 524288): B = 1771706386 (mod 2415919104), clock 28, endpoint 94704518 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨1771706386, 2415919104⟩, 28, [], 28⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771706386 2415919104 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 385161 (mod 524288): B = 1774826002 (mod 2415919104), clock 28, endpoint 31623758 + 43046721 z. -/
def route1087 : Chain :=
  ⟨⟨1774826002, 2415919104⟩, 28, [], 28⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774826002 2415919104 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 385167 (mod 524288): B = 1774853650 (mod 2415919104), clock 28, endpoint 284618252 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨1774853650, 2415919104⟩, 28, [], 28⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774853650 2415919104 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 385921 (mod 524288): B = 1778328082 (mod 2415919104), clock 28, endpoint 31686158 + 43046721 z. -/
def route1089 : Chain :=
  ⟨⟨1778328082, 2415919104⟩, 28, [], 28⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778328082 2415919104 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 386027 (mod 524288): B = 1778816530 (mod 2415919104), clock 28, endpoint 31694861 + 43046721 z. -/
def route1090 : Chain :=
  ⟨⟨1778816530, 2415919104⟩, 28, [], 28⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778816530 2415919104 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 386075 (mod 524288): B = 1779037714 (mod 2415919104), clock 28, endpoint 31698803 + 43046721 z. -/
def route1091 : Chain :=
  ⟨⟨1779037714, 2415919104⟩, 28, [], 28⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1779037714 2415919104 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 387167 (mod 524288): B = 1784069650 (mod 2415919104), clock 28, endpoint 31788461 + 43046721 z. -/
def route1092 : Chain :=
  ⟨⟨1784069650, 2415919104⟩, 28, [], 28⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784069650 2415919104 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 387367 (mod 524288): B = 1784991250 (mod 2415919104), clock 28, endpoint 95414645 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨1784991250, 2415919104⟩, 28, [], 28⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784991250 2415919104 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 387697 (mod 524288): B = 1786511890 (mod 2415919104), clock 28, endpoint 286487786 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨1786511890, 2415919104⟩, 28, [], 28⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786511890 2415919104 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 387949 (mod 524288): B = 1787673106 (mod 2415919104), clock 28, endpoint 31852667 + 43046721 z. -/
def route1095 : Chain :=
  ⟨⟨1787673106, 2415919104⟩, 28, [], 28⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787673106 2415919104 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 388043 (mod 524288): B = 1788106258 (mod 2415919104), clock 28, endpoint 95581154 + 129140163 z. -/
def route1096 : Chain :=
  ⟨⟨1788106258, 2415919104⟩, 28, [], 28⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788106258 2415919104 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 388177 (mod 524288): B = 1788723730 (mod 2415919104), clock 28, endpoint 31871387 + 43046721 z. -/
def route1097 : Chain :=
  ⟨⟨1788723730, 2415919104⟩, 28, [], 28⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788723730 2415919104 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 388487 (mod 524288): B = 1790152210 (mod 2415919104), clock 28, endpoint 287071553 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨1790152210, 2415919104⟩, 28, [], 28⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790152210 2415919104 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 388519 (mod 524288): B = 1790299666 (mod 2415919104), clock 28, endpoint 31899467 + 43046721 z. -/
def route1099 : Chain :=
  ⟨⟨1790299666, 2415919104⟩, 28, [], 28⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790299666 2415919104 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 388868 (mod 524288): B = 1791907858 (mod 2415919104), clock 28, endpoint 287353091 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨1791907858, 2415919104⟩, 28, [], 28⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791907858 2415919104 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 388935 (mod 524288): B = 1792216594 (mod 2415919104), clock 28, endpoint 2586623402 + 3486784401 z. -/
def route1101 : Chain :=
  ⟨⟨1792216594, 2415919104⟩, 28, [], 28⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792216594 2415919104 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 389547 (mod 524288): B = 1795036690 (mod 2415919104), clock 28, endpoint 95951612 + 129140163 z. -/
def route1102 : Chain :=
  ⟨⟨1795036690, 2415919104⟩, 28, [], 28⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795036690 2415919104 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 389595 (mod 524288): B = 1795257874 (mod 2415919104), clock 28, endpoint 95963435 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨1795257874, 2415919104⟩, 28, [], 28⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795257874 2415919104 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 390400 (mod 524288): B = 1798967314 (mod 2415919104), clock 28, endpoint 32053907 + 43046721 z. -/
def route1104 : Chain :=
  ⟨⟨1798967314, 2415919104⟩, 28, [], 28⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798967314 2415919104 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 390801 (mod 524288): B = 1800815122 (mod 2415919104), clock 28, endpoint 10695611 + 14348907 z. -/
def route1105 : Chain :=
  ⟨⟨1800815122, 2415919104⟩, 28, [], 28⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800815122 2415919104 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 391003 (mod 524288): B = 1801745938 (mod 2415919104), clock 28, endpoint 32103416 + 43046721 z. -/
def route1106 : Chain :=
  ⟨⟨1801745938, 2415919104⟩, 28, [], 28⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801745938 2415919104 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 391036 (mod 524288): B = 1801898002 (mod 2415919104), clock 28, endpoint 288955127 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨1801898002, 2415919104⟩, 28, [], 28⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801898002 2415919104 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 392159 (mod 524288): B = 1807072786 (mod 2415919104), clock 28, endpoint 32198330 + 43046721 z. -/
def route1108 : Chain :=
  ⟨⟨1807072786, 2415919104⟩, 28, [], 28⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807072786 2415919104 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 392400 (mod 524288): B = 1808183314 (mod 2415919104), clock 28, endpoint 96654350 + 129140163 z. -/
def route1109 : Chain :=
  ⟨⟨1808183314, 2415919104⟩, 28, [], 28⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808183314 2415919104 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 392465 (mod 524288): B = 1808482834 (mod 2415919104), clock 28, endpoint 96670361 + 129140163 z. -/
def route1110 : Chain :=
  ⟨⟨1808482834, 2415919104⟩, 28, [], 28⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808482834 2415919104 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 392487 (mod 524288): B = 1808584210 (mod 2415919104), clock 28, endpoint 96675779 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨1808584210, 2415919104⟩, 28, [], 28⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808584210 2415919104 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 392693 (mod 524288): B = 1809533458 (mod 2415919104), clock 28, endpoint 290179559 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨1809533458, 2415919104⟩, 28, [], 28⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809533458 2415919104 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 393153 (mod 524288): B = 1811653138 (mod 2415919104), clock 28, endpoint 32279942 + 43046721 z. -/
def route1113 : Chain :=
  ⟨⟨1811653138, 2415919104⟩, 28, [], 28⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811653138 2415919104 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 394151 (mod 524288): B = 1816251922 (mod 2415919104), clock 28, endpoint 97085648 + 129140163 z. -/
def route1114 : Chain :=
  ⟨⟨1816251922, 2415919104⟩, 28, [], 28⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816251922 2415919104 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 394805 (mod 524288): B = 1819265554 (mod 2415919104), clock 28, endpoint 291740213 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨1819265554, 2415919104⟩, 28, [], 28⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819265554 2415919104 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 394823 (mod 524288): B = 1819348498 (mod 2415919104), clock 28, endpoint 291753515 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨1819348498, 2415919104⟩, 28, [], 28⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819348498 2415919104 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 395531 (mod 524288): B = 1822610962 (mod 2415919104), clock 28, endpoint 32475188 + 43046721 z. -/
def route1117 : Chain :=
  ⟨⟨1822610962, 2415919104⟩, 28, [], 28⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822610962 2415919104 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 395789 (mod 524288): B = 1823799826 (mod 2415919104), clock 28, endpoint 32496371 + 43046721 z. -/
def route1118 : Chain :=
  ⟨⟨1823799826, 2415919104⟩, 28, [], 28⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823799826 2415919104 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 395808 (mod 524288): B = 1823887378 (mod 2415919104), clock 28, endpoint 32497931 + 43046721 z. -/
def route1119 : Chain :=
  ⟨⟨1823887378, 2415919104⟩, 28, [], 28⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823887378 2415919104 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 396788 (mod 524288): B = 1828403218 (mod 2415919104), clock 28, endpoint 10859465 + 14348907 z. -/
def route1120 : Chain :=
  ⟨⟨1828403218, 2415919104⟩, 28, [], 28⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828403218 2415919104 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 396940 (mod 524288): B = 1829103634 (mod 2415919104), clock 28, endpoint 32590874 + 43046721 z. -/
def route1121 : Chain :=
  ⟨⟨1829103634, 2415919104⟩, 28, [], 28⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829103634 2415919104 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 396996 (mod 524288): B = 1829361682 (mod 2415919104), clock 28, endpoint 32595473 + 43046721 z. -/
def route1122 : Chain :=
  ⟨⟨1829361682, 2415919104⟩, 28, [], 28⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829361682 2415919104 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 397453 (mod 524288): B = 1831467538 (mod 2415919104), clock 28, endpoint 32632994 + 43046721 z. -/
def route1123 : Chain :=
  ⟨⟨1831467538, 2415919104⟩, 28, [], 28⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1831467538 2415919104 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 398015 (mod 524288): B = 1834057234 (mod 2415919104), clock 28, endpoint 32679137 + 43046721 z. -/
def route1124 : Chain :=
  ⟨⟨1834057234, 2415919104⟩, 28, [], 28⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834057234 2415919104 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 398325 (mod 524288): B = 1835485714 (mod 2415919104), clock 28, endpoint 294341303 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨1835485714, 2415919104⟩, 28, [], 28⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835485714 2415919104 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 398487 (mod 524288): B = 1836232210 (mod 2415919104), clock 28, endpoint 294461012 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨1836232210, 2415919104⟩, 28, [], 28⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836232210 2415919104 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 399523 (mod 524288): B = 1841006098 (mod 2415919104), clock 28, endpoint 10934318 + 14348907 z. -/
def route1127 : Chain :=
  ⟨⟨1841006098, 2415919104⟩, 28, [], 28⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841006098 2415919104 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 400413 (mod 524288): B = 1845107218 (mod 2415919104), clock 28, endpoint 98628074 + 129140163 z. -/
def route1128 : Chain :=
  ⟨⟨1845107218, 2415919104⟩, 28, [], 28⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845107218 2415919104 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 401220 (mod 524288): B = 1848825874 (mod 2415919104), clock 28, endpoint 98826851 + 129140163 z. -/
def route1129 : Chain :=
  ⟨⟨1848825874, 2415919104⟩, 28, [], 28⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848825874 2415919104 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 402065 (mod 524288): B = 1852719634 (mod 2415919104), clock 28, endpoint 11003888 + 14348907 z. -/
def route1130 : Chain :=
  ⟨⟨1852719634, 2415919104⟩, 28, [], 28⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852719634 2415919104 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 402163 (mod 524288): B = 1853171218 (mod 2415919104), clock 28, endpoint 11006570 + 14348907 z. -/
def route1131 : Chain :=
  ⟨⟨1853171218, 2415919104⟩, 28, [], 28⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853171218 2415919104 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 403028 (mod 524288): B = 1857157138 (mod 2415919104), clock 28, endpoint 99272189 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨1857157138, 2415919104⟩, 28, [], 28⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857157138 2415919104 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 403343 (mod 524288): B = 1858608658 (mod 2415919104), clock 28, endpoint 99349778 + 129140163 z. -/
def route1133 : Chain :=
  ⟨⟨1858608658, 2415919104⟩, 28, [], 28⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858608658 2415919104 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 403415 (mod 524288): B = 1858940434 (mod 2415919104), clock 28, endpoint 298102538 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨1858940434, 2415919104⟩, 28, [], 28⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858940434 2415919104 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 403691 (mod 524288): B = 1860212242 (mod 2415919104), clock 28, endpoint 33145166 + 43046721 z. -/
def route1135 : Chain :=
  ⟨⟨1860212242, 2415919104⟩, 28, [], 28⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860212242 2415919104 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 403724 (mod 524288): B = 1860364306 (mod 2415919104), clock 28, endpoint 33147875 + 43046721 z. -/
def route1136 : Chain :=
  ⟨⟨1860364306, 2415919104⟩, 28, [], 28⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860364306 2415919104 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 403796 (mod 524288): B = 1860696082 (mod 2415919104), clock 28, endpoint 298384076 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨1860696082, 2415919104⟩, 28, [], 28⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860696082 2415919104 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 404123 (mod 524288): B = 1862202898 (mod 2415919104), clock 28, endpoint 33180635 + 43046721 z. -/
def route1138 : Chain :=
  ⟨⟨1862202898, 2415919104⟩, 28, [], 28⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862202898 2415919104 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 404231 (mod 524288): B = 1862700562 (mod 2415919104), clock 28, endpoint 298705517 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨1862700562, 2415919104⟩, 28, [], 28⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862700562 2415919104 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 404465 (mod 524288): B = 1863778834 (mod 2415919104), clock 28, endpoint 33208715 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨1863778834, 2415919104⟩, 28, [], 28⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863778834 2415919104 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 404532 (mod 524288): B = 1864087570 (mod 2415919104), clock 28, endpoint 99642647 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨1864087570, 2415919104⟩, 28, [], 28⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864087570 2415919104 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 404703 (mod 524288): B = 1864875538 (mod 2415919104), clock 28, endpoint 99684767 + 129140163 z. -/
def route1142 : Chain :=
  ⟨⟨1864875538, 2415919104⟩, 28, [], 28⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864875538 2415919104 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 404803 (mod 524288): B = 1865336338 (mod 2415919104), clock 28, endpoint 99709400 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨1865336338, 2415919104⟩, 28, [], 28⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865336338 2415919104 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 404817 (mod 524288): B = 1865400850 (mod 2415919104), clock 28, endpoint 99712847 + 129140163 z. -/
def route1144 : Chain :=
  ⟨⟨1865400850, 2415919104⟩, 28, [], 28⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865400850 2415919104 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 405988 (mod 524288): B = 1870796818 (mod 2415919104), clock 28, endpoint 33333761 + 43046721 z. -/
def route1145 : Chain :=
  ⟨⟨1870796818, 2415919104⟩, 28, [], 28⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870796818 2415919104 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 406511 (mod 524288): B = 1873206802 (mod 2415919104), clock 28, endpoint 100130105 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨1873206802, 2415919104⟩, 28, [], 28⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873206802 2415919104 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 406603 (mod 524288): B = 1873630738 (mod 2415919104), clock 28, endpoint 300458297 + 387420489 z. -/
def route1147 : Chain :=
  ⟨⟨1873630738, 2415919104⟩, 28, [], 28⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873630738 2415919104 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 407967 (mod 524288): B = 1879916050 (mod 2415919104), clock 28, endpoint 33496247 + 43046721 z. -/
def route1148 : Chain :=
  ⟨⟨1879916050, 2415919104⟩, 28, [], 28⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879916050 2415919104 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 408081 (mod 524288): B = 1880441362 (mod 2415919104), clock 28, endpoint 33505607 + 43046721 z. -/
def route1149 : Chain :=
  ⟨⟨1880441362, 2415919104⟩, 28, [], 28⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880441362 2415919104 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 408433 (mod 524288): B = 1882063378 (mod 2415919104), clock 28, endpoint 100603523 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨1882063378, 2415919104⟩, 28, [], 28⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882063378 2415919104 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 408814 (mod 524288): B = 1883819026 (mod 2415919104), clock 28, endpoint 33565790 + 43046721 z. -/
def route1151 : Chain :=
  ⟨⟨1883819026, 2415919104⟩, 28, [], 28⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883819026 2415919104 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 410276 (mod 524288): B = 1890555922 (mod 2415919104), clock 28, endpoint 101057483 + 129140163 z. -/
def route1152 : Chain :=
  ⟨⟨1890555922, 2415919104⟩, 28, [], 28⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890555922 2415919104 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 411115 (mod 524288): B = 1894422034 (mod 2415919104), clock 28, endpoint 101264141 + 129140163 z. -/
def route1153 : Chain :=
  ⟨⟨1894422034, 2415919104⟩, 28, [], 28⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894422034 2415919104 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 411179 (mod 524288): B = 1894716946 (mod 2415919104), clock 28, endpoint 303839714 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨1894716946, 2415919104⟩, 28, [], 28⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894716946 2415919104 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 411259 (mod 524288): B = 1895085586 (mod 2415919104), clock 28, endpoint 101299610 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨1895085586, 2415919104⟩, 28, [], 28⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895085586 2415919104 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 411819 (mod 524288): B = 1897666066 (mod 2415919104), clock 28, endpoint 33812516 + 43046721 z. -/
def route1156 : Chain :=
  ⟨⟨1897666066, 2415919104⟩, 28, [], 28⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897666066 2415919104 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 412235 (mod 524288): B = 1899582994 (mod 2415919104), clock 28, endpoint 304620041 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨1899582994, 2415919104⟩, 28, [], 28⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899582994 2415919104 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 412340 (mod 524288): B = 1900066834 (mod 2415919104), clock 28, endpoint 33855293 + 43046721 z. -/
def route1158 : Chain :=
  ⟨⟨1900066834, 2415919104⟩, 28, [], 28⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1900066834 2415919104 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 413133 (mod 524288): B = 1903720978 (mod 2415919104), clock 28, endpoint 11306801 + 14348907 z. -/
def route1159 : Chain :=
  ⟨⟨1903720978, 2415919104⟩, 28, [], 28⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903720978 2415919104 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 413159 (mod 524288): B = 1903840786 (mod 2415919104), clock 28, endpoint 101767610 + 129140163 z. -/
def route1160 : Chain :=
  ⟨⟨1903840786, 2415919104⟩, 28, [], 28⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903840786 2415919104 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 413426 (mod 524288): B = 1905071122 (mod 2415919104), clock 28, endpoint 11314820 + 14348907 z. -/
def route1161 : Chain :=
  ⟨⟨1905071122, 2415919104⟩, 28, [], 28⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905071122 2415919104 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 413904 (mod 524288): B = 1907273746 (mod 2415919104), clock 28, endpoint 33983705 + 43046721 z. -/
def route1162 : Chain :=
  ⟨⟨1907273746, 2415919104⟩, 28, [], 28⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907273746 2415919104 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 414119 (mod 524288): B = 1908264466 (mod 2415919104), clock 28, endpoint 306012215 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨1908264466, 2415919104⟩, 28, [], 28⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908264466 2415919104 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 414447 (mod 524288): B = 1909775890 (mod 2415919104), clock 28, endpoint 918763766 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨1909775890, 2415919104⟩, 28, [], 28⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909775890 2415919104 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 414731 (mod 524288): B = 1911084562 (mod 2415919104), clock 28, endpoint 102154817 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨1911084562, 2415919104⟩, 28, [], 28⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911084562 2415919104 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 415264 (mod 524288): B = 1913540626 (mod 2415919104), clock 28, endpoint 34095368 + 43046721 z. -/
def route1166 : Chain :=
  ⟨⟨1913540626, 2415919104⟩, 28, [], 28⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913540626 2415919104 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 415623 (mod 524288): B = 1915194898 (mod 2415919104), clock 28, endpoint 2764112303 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨1915194898, 2415919104⟩, 28, [], 28⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915194898 2415919104 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 416529 (mod 524288): B = 1919369746 (mod 2415919104), clock 28, endpoint 11399744 + 14348907 z. -/
def route1168 : Chain :=
  ⟨⟨1919369746, 2415919104⟩, 28, [], 28⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919369746 2415919104 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 416681 (mod 524288): B = 1920070162 (mod 2415919104), clock 28, endpoint 34211711 + 43046721 z. -/
def route1169 : Chain :=
  ⟨⟨1920070162, 2415919104⟩, 28, [], 28⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920070162 2415919104 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 417091 (mod 524288): B = 1921959442 (mod 2415919104), clock 28, endpoint 11415125 + 14348907 z. -/
def route1170 : Chain :=
  ⟨⟨1921959442, 2415919104⟩, 28, [], 28⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921959442 2415919104 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 417105 (mod 524288): B = 1922023954 (mod 2415919104), clock 28, endpoint 308218709 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨1922023954, 2415919104⟩, 28, [], 28⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922023954 2415919104 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 417301 (mod 524288): B = 1922927122 (mod 2415919104), clock 28, endpoint 102787847 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨1922927122, 2415919104⟩, 28, [], 28⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922927122 2415919104 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 417335 (mod 524288): B = 1923083794 (mod 2415919104), clock 28, endpoint 308388665 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨1923083794, 2415919104⟩, 28, [], 28⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923083794 2415919104 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 417439 (mod 524288): B = 1923563026 (mod 2415919104), clock 28, endpoint 308465516 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨1923563026, 2415919104⟩, 28, [], 28⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923563026 2415919104 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 418043 (mod 524288): B = 1926346258 (mod 2415919104), clock 28, endpoint 102970613 + 129140163 z. -/
def route1175 : Chain :=
  ⟨⟨1926346258, 2415919104⟩, 28, [], 28⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926346258 2415919104 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 418728 (mod 524288): B = 1929502738 (mod 2415919104), clock 28, endpoint 11459927 + 14348907 z. -/
def route1176 : Chain :=
  ⟨⟨1929502738, 2415919104⟩, 28, [], 28⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929502738 2415919104 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 419175 (mod 524288): B = 1931562514 (mod 2415919104), clock 28, endpoint 103249442 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨1931562514, 2415919104⟩, 28, [], 28⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931562514 2415919104 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 419247 (mod 524288): B = 1931894290 (mod 2415919104), clock 28, endpoint 309801530 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨1931894290, 2415919104⟩, 28, [], 28⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931894290 2415919104 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 420375 (mod 524288): B = 1937092114 (mod 2415919104), clock 28, endpoint 931905182 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨1937092114, 2415919104⟩, 28, [], 28⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937092114 2415919104 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 420535 (mod 524288): B = 1937829394 (mod 2415919104), clock 28, endpoint 103584431 + 129140163 z. -/
def route1180 : Chain :=
  ⟨⟨1937829394, 2415919104⟩, 28, [], 28⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937829394 2415919104 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 421131 (mod 524288): B = 1940575762 (mod 2415919104), clock 28, endpoint 311193704 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨1940575762, 2415919104⟩, 28, [], 28⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940575762 2415919104 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 421543 (mod 524288): B = 1942474258 (mod 2415919104), clock 28, endpoint 34610906 + 43046721 z. -/
def route1182 : Chain :=
  ⟨⟨1942474258, 2415919104⟩, 28, [], 28⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942474258 2415919104 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 421553 (mod 524288): B = 1942520338 (mod 2415919104), clock 28, endpoint 103835180 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨1942520338, 2415919104⟩, 28, [], 28⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942520338 2415919104 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 421772 (mod 524288): B = 1943529490 (mod 2415919104), clock 28, endpoint 103889123 + 129140163 z. -/
def route1184 : Chain :=
  ⟨⟨1943529490, 2415919104⟩, 28, [], 28⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943529490 2415919104 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 421820 (mod 524288): B = 1943750674 (mod 2415919104), clock 28, endpoint 34633649 + 43046721 z. -/
def route1185 : Chain :=
  ⟨⟨1943750674, 2415919104⟩, 28, [], 28⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943750674 2415919104 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 422263 (mod 524288): B = 1945792018 (mod 2415919104), clock 28, endpoint 312030191 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨1945792018, 2415919104⟩, 28, [], 28⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945792018 2415919104 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 422871 (mod 524288): B = 1948593682 (mod 2415919104), clock 28, endpoint 312479471 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨1948593682, 2415919104⟩, 28, [], 28⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948593682 2415919104 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 423775 (mod 524288): B = 1952759314 (mod 2415919104), clock 28, endpoint 313147478 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨1952759314, 2415919104⟩, 28, [], 28⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952759314 2415919104 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 424577 (mod 524288): B = 1956454930 (mod 2415919104), clock 28, endpoint 104580038 + 129140163 z. -/
def route1189 : Chain :=
  ⟨⟨1956454930, 2415919104⟩, 28, [], 28⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956454930 2415919104 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 424911 (mod 524288): B = 1957994002 (mod 2415919104), clock 28, endpoint 104662307 + 129140163 z. -/
def route1190 : Chain :=
  ⟨⟨1957994002, 2415919104⟩, 28, [], 28⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957994002 2415919104 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 425340 (mod 524288): B = 1959970834 (mod 2415919104), clock 28, endpoint 104767976 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨1959970834, 2415919104⟩, 28, [], 28⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959970834 2415919104 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 425355 (mod 524288): B = 1960039954 (mod 2415919104), clock 28, endpoint 314315012 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨1960039954, 2415919104⟩, 28, [], 28⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960039954 2415919104 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 425387 (mod 524288): B = 1960187410 (mod 2415919104), clock 28, endpoint 34926518 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨1960187410, 2415919104⟩, 28, [], 28⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960187410 2415919104 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 425892 (mod 524288): B = 1962514450 (mod 2415919104), clock 28, endpoint 34967981 + 43046721 z. -/
def route1194 : Chain :=
  ⟨⟨1962514450, 2415919104⟩, 28, [], 28⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962514450 2415919104 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 426043 (mod 524288): B = 1963210258 (mod 2415919104), clock 28, endpoint 104941136 + 129140163 z. -/
def route1195 : Chain :=
  ⟨⟨1963210258, 2415919104⟩, 28, [], 28⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963210258 2415919104 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 426225 (mod 524288): B = 1964048914 (mod 2415919104), clock 28, endpoint 104985965 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨1964048914, 2415919104⟩, 28, [], 28⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964048914 2415919104 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 426244 (mod 524288): B = 1964136466 (mod 2415919104), clock 28, endpoint 104990645 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨1964136466, 2415919104⟩, 28, [], 28⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964136466 2415919104 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 426577 (mod 524288): B = 1965670930 (mod 2415919104), clock 28, endpoint 105072668 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨1965670930, 2415919104⟩, 28, [], 28⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965670930 2415919104 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 426967 (mod 524288): B = 1967468050 (mod 2415919104), clock 28, endpoint 35056244 + 43046721 z. -/
def route1199 : Chain :=
  ⟨⟨1967468050, 2415919104⟩, 28, [], 28⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967468050 2415919104 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 427757 (mod 524288): B = 1971108370 (mod 2415919104), clock 28, endpoint 35121107 + 43046721 z. -/
def route1200 : Chain :=
  ⟨⟨1971108370, 2415919104⟩, 28, [], 28⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971108370 2415919104 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 427851 (mod 524288): B = 1971541522 (mod 2415919104), clock 28, endpoint 105386474 + 129140163 z. -/
def route1201 : Chain :=
  ⟨⟨1971541522, 2415919104⟩, 28, [], 28⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971541522 2415919104 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 427855 (mod 524288): B = 1971559954 (mod 2415919104), clock 28, endpoint 316162379 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨1971559954, 2415919104⟩, 28, [], 28⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971559954 2415919104 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 427915 (mod 524288): B = 1971836434 (mod 2415919104), clock 28, endpoint 316206713 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨1971836434, 2415919104⟩, 28, [], 28⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971836434 2415919104 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 428052 (mod 524288): B = 1972467730 (mod 2415919104), clock 28, endpoint 105435983 + 129140163 z. -/
def route1204 : Chain :=
  ⟨⟨1972467730, 2415919104⟩, 28, [], 28⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972467730 2415919104 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 428331 (mod 524288): B = 1973753362 (mod 2415919104), clock 28, endpoint 105504707 + 129140163 z. -/
def route1205 : Chain :=
  ⟨⟨1973753362, 2415919104⟩, 28, [], 28⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973753362 2415919104 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 428612 (mod 524288): B = 1975048210 (mod 2415919104), clock 28, endpoint 35191307 + 43046721 z. -/
def route1206 : Chain :=
  ⟨⟨1975048210, 2415919104⟩, 28, [], 28⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975048210 2415919104 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 428679 (mod 524288): B = 1975356946 (mod 2415919104), clock 28, endpoint 105590423 + 129140163 z. -/
def route1207 : Chain :=
  ⟨⟨1975356946, 2415919104⟩, 28, [], 28⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975356946 2415919104 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 429469 (mod 524288): B = 1978997266 (mod 2415919104), clock 28, endpoint 105785012 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨1978997266, 2415919104⟩, 28, [], 28⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978997266 2415919104 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 430363 (mod 524288): B = 1983116818 (mod 2415919104), clock 28, endpoint 35335073 + 43046721 z. -/
def route1209 : Chain :=
  ⟨⟨1983116818, 2415919104⟩, 28, [], 28⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983116818 2415919104 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 430567 (mod 524288): B = 1984056850 (mod 2415919104), clock 28, endpoint 318166400 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨1984056850, 2415919104⟩, 28, [], 28⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984056850 2415919104 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 430855 (mod 524288): B = 1985383954 (mod 2415919104), clock 28, endpoint 318379214 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨1985383954, 2415919104⟩, 28, [], 28⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985383954 2415919104 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 431019 (mod 524288): B = 1986139666 (mod 2415919104), clock 28, endpoint 106166801 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨1986139666, 2415919104⟩, 28, [], 28⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986139666 2415919104 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 431312 (mod 524288): B = 1987489810 (mod 2415919104), clock 28, endpoint 106238972 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨1987489810, 2415919104⟩, 28, [], 28⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987489810 2415919104 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 431951 (mod 524288): B = 1990434322 (mod 2415919104), clock 28, endpoint 35465456 + 43046721 z. -/
def route1214 : Chain :=
  ⟨⟨1990434322, 2415919104⟩, 28, [], 28⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990434322 2415919104 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 432229 (mod 524288): B = 1991715346 (mod 2415919104), clock 28, endpoint 106464842 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨1991715346, 2415919104⟩, 28, [], 28⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991715346 2415919104 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 432263 (mod 524288): B = 1991872018 (mod 2415919104), clock 28, endpoint 319419650 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨1991872018, 2415919104⟩, 28, [], 28⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991872018 2415919104 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 432501 (mod 524288): B = 1992968722 (mod 2415919104), clock 28, endpoint 319595519 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨1992968722, 2415919104⟩, 28, [], 28⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992968722 2415919104 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 433291 (mod 524288): B = 1996609042 (mod 2415919104), clock 28, endpoint 320179286 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨1996609042, 2415919104⟩, 28, [], 28⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996609042 2415919104 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 433387 (mod 524288): B = 1997051410 (mod 2415919104), clock 28, endpoint 11861120 + 14348907 z. -/
def route1219 : Chain :=
  ⟨⟨1997051410, 2415919104⟩, 28, [], 28⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997051410 2415919104 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 433571 (mod 524288): B = 1997899282 (mod 2415919104), clock 28, endpoint 35598467 + 43046721 z. -/
def route1220 : Chain :=
  ⟨⟨1997899282, 2415919104⟩, 28, [], 28⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997899282 2415919104 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 433588 (mod 524288): B = 1997977618 (mod 2415919104), clock 28, endpoint 35599862 + 43046721 z. -/
def route1221 : Chain :=
  ⟨⟨1997977618, 2415919104⟩, 28, [], 28⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997977618 2415919104 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 433841 (mod 524288): B = 1999143442 (mod 2415919104), clock 28, endpoint 320585708 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨1999143442, 2415919104⟩, 28, [], 28⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999143442 2415919104 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 434339 (mod 524288): B = 2001438226 (mod 2415919104), clock 28, endpoint 11887175 + 14348907 z. -/
def route1223 : Chain :=
  ⟨⟨2001438226, 2415919104⟩, 28, [], 28⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001438226 2415919104 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 434340 (mod 524288): B = 2001442834 (mod 2415919104), clock 28, endpoint 11887202 + 14348907 z. -/
def route1224 : Chain :=
  ⟨⟨2001442834, 2415919104⟩, 28, [], 28⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001442834 2415919104 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 434663 (mod 524288): B = 2002931218 (mod 2415919104), clock 28, endpoint 35688125 + 43046721 z. -/
def route1225 : Chain :=
  ⟨⟨2002931218, 2415919104⟩, 28, [], 28⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002931218 2415919104 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 434855 (mod 524288): B = 2003815954 (mod 2415919104), clock 28, endpoint 964004996 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨2003815954, 2415919104⟩, 28, [], 28⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003815954 2415919104 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 436691 (mod 524288): B = 2012276242 (mod 2415919104), clock 28, endpoint 35854634 + 43046721 z. -/
def route1227 : Chain :=
  ⟨⟨2012276242, 2415919104⟩, 28, [], 28⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012276242 2415919104 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 436895 (mod 524288): B = 2013216274 (mod 2415919104), clock 28, endpoint 322842449 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨2013216274, 2415919104⟩, 28, [], 28⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013216274 2415919104 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 437103 (mod 524288): B = 2014174738 (mod 2415919104), clock 28, endpoint 322996148 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨2014174738, 2415919104⟩, 28, [], 28⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014174738 2415919104 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 437205 (mod 524288): B = 2014644754 (mod 2415919104), clock 28, endpoint 107690507 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨2014644754, 2415919104⟩, 28, [], 28⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014644754 2415919104 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 437713 (mod 524288): B = 2016985618 (mod 2415919104), clock 28, endpoint 107815637 + 129140163 z. -/
def route1231 : Chain :=
  ⟨⟨2016985618, 2415919104⟩, 28, [], 28⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016985618 2415919104 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 437896 (mod 524288): B = 2017828882 (mod 2415919104), clock 28, endpoint 35953571 + 43046721 z. -/
def route1232 : Chain :=
  ⟨⟨2017828882, 2415919104⟩, 28, [], 28⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017828882 2415919104 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 438133 (mod 524288): B = 2018920978 (mod 2415919104), clock 28, endpoint 323757263 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨2018920978, 2415919104⟩, 28, [], 28⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018920978 2415919104 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 438299 (mod 524288): B = 2019685906 (mod 2415919104), clock 28, endpoint 107959979 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨2019685906, 2415919104⟩, 28, [], 28⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019685906 2415919104 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 438460 (mod 524288): B = 2020427794 (mod 2415919104), clock 28, endpoint 107999633 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨2020427794, 2415919104⟩, 28, [], 28⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020427794 2415919104 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 438685 (mod 524288): B = 2021464594 (mod 2415919104), clock 28, endpoint 324165161 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨2021464594, 2415919104⟩, 28, [], 28⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021464594 2415919104 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 438916 (mod 524288): B = 2022529042 (mod 2415919104), clock 28, endpoint 108111953 + 129140163 z. -/
def route1237 : Chain :=
  ⟨⟨2022529042, 2415919104⟩, 28, [], 28⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022529042 2415919104 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 439364 (mod 524288): B = 2024593426 (mod 2415919104), clock 28, endpoint 108222302 + 129140163 z. -/
def route1238 : Chain :=
  ⟨⟨2024593426, 2415919104⟩, 28, [], 28⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2024593426 2415919104 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 439745 (mod 524288): B = 2026349074 (mod 2415919104), clock 28, endpoint 36105383 + 43046721 z. -/
def route1239 : Chain :=
  ⟨⟨2026349074, 2415919104⟩, 28, [], 28⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026349074 2415919104 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 440132 (mod 524288): B = 2028132370 (mod 2415919104), clock 28, endpoint 108411473 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨2028132370, 2415919104⟩, 28, [], 28⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028132370 2415919104 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 440619 (mod 524288): B = 2030376466 (mod 2415919104), clock 28, endpoint 12059048 + 14348907 z. -/
def route1241 : Chain :=
  ⟨⟨2030376466, 2415919104⟩, 28, [], 28⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030376466 2415919104 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 440630 (mod 524288): B = 2030427154 (mod 2415919104), clock 28, endpoint 36178046 + 43046721 z. -/
def route1242 : Chain :=
  ⟨⟨2030427154, 2415919104⟩, 28, [], 28⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030427154 2415919104 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 440895 (mod 524288): B = 2031648274 (mod 2415919104), clock 28, endpoint 108599411 + 129140163 z. -/
def route1243 : Chain :=
  ⟨⟨2031648274, 2415919104⟩, 28, [], 28⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031648274 2415919104 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 440991 (mod 524288): B = 2032090642 (mod 2415919104), clock 28, endpoint 36207686 + 43046721 z. -/
def route1244 : Chain :=
  ⟨⟨2032090642, 2415919104⟩, 28, [], 28⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032090642 2415919104 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 441572 (mod 524288): B = 2034767890 (mod 2415919104), clock 28, endpoint 12085130 + 14348907 z. -/
def route1245 : Chain :=
  ⟨⟨2034767890, 2415919104⟩, 28, [], 28⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034767890 2415919104 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 441805 (mod 524288): B = 2035841554 (mod 2415919104), clock 28, endpoint 36274520 + 43046721 z. -/
def route1246 : Chain :=
  ⟨⟨2035841554, 2415919104⟩, 28, [], 28⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035841554 2415919104 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 442769 (mod 524288): B = 2040283666 (mod 2415919104), clock 28, endpoint 12117890 + 14348907 z. -/
def route1247 : Chain :=
  ⟨⟨2040283666, 2415919104⟩, 28, [], 28⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040283666 2415919104 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 443100 (mod 524288): B = 2041808914 (mod 2415919104), clock 28, endpoint 36380846 + 43046721 z. -/
def route1248 : Chain :=
  ⟨⟨2041808914, 2415919104⟩, 28, [], 28⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2041808914 2415919104 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 444388 (mod 524288): B = 2047744018 (mod 2415919104), clock 28, endpoint 109459790 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨2047744018, 2415919104⟩, 28, [], 28⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047744018 2415919104 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 444397 (mod 524288): B = 2047785490 (mod 2415919104), clock 28, endpoint 109462007 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨2047785490, 2415919104⟩, 28, [], 28⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047785490 2415919104 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 445012 (mod 524288): B = 2050619410 (mod 2415919104), clock 28, endpoint 328840472 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨2050619410, 2415919104⟩, 28, [], 28⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050619410 2415919104 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 445263 (mod 524288): B = 2051776018 (mod 2415919104), clock 28, endpoint 987077846 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨2051776018, 2415919104⟩, 28, [], 28⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051776018 2415919104 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 445271 (mod 524288): B = 2051812882 (mod 2415919104), clock 28, endpoint 109677287 + 129140163 z. -/
def route1253 : Chain :=
  ⟨⟨2051812882, 2415919104⟩, 28, [], 28⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051812882 2415919104 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 445763 (mod 524288): B = 2054080018 (mod 2415919104), clock 28, endpoint 36599492 + 43046721 z. -/
def route1254 : Chain :=
  ⟨⟨2054080018, 2415919104⟩, 28, [], 28⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054080018 2415919104 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 445844 (mod 524288): B = 2054453266 (mod 2415919104), clock 28, endpoint 109818425 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨2054453266, 2415919104⟩, 28, [], 28⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054453266 2415919104 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 446175 (mod 524288): B = 2055978514 (mod 2415919104), clock 28, endpoint 109899956 + 129140163 z. -/
def route1256 : Chain :=
  ⟨⟨2055978514, 2415919104⟩, 28, [], 28⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055978514 2415919104 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 446195 (mod 524288): B = 2056070674 (mod 2415919104), clock 28, endpoint 36634961 + 43046721 z. -/
def route1257 : Chain :=
  ⟨⟨2056070674, 2415919104⟩, 28, [], 28⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056070674 2415919104 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 446529 (mod 524288): B = 2057609746 (mod 2415919104), clock 28, endpoint 36662384 + 43046721 z. -/
def route1258 : Chain :=
  ⟨⟨2057609746, 2415919104⟩, 28, [], 28⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2057609746 2415919104 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 446643 (mod 524288): B = 2058135058 (mod 2415919104), clock 28, endpoint 36671744 + 43046721 z. -/
def route1259 : Chain :=
  ⟨⟨2058135058, 2415919104⟩, 28, [], 28⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058135058 2415919104 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 447547 (mod 524288): B = 2062300690 (mod 2415919104), clock 28, endpoint 36745967 + 43046721 z. -/
def route1260 : Chain :=
  ⟨⟨2062300690, 2415919104⟩, 28, [], 28⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062300690 2415919104 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 448866 (mod 524288): B = 2068378642 (mod 2415919104), clock 28, endpoint 36854264 + 43046721 z. -/
def route1261 : Chain :=
  ⟨⟨2068378642, 2415919104⟩, 28, [], 28⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068378642 2415919104 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 449031 (mod 524288): B = 2069138962 (mod 2415919104), clock 28, endpoint 110603432 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨2069138962, 2415919104⟩, 28, [], 28⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069138962 2415919104 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 449935 (mod 524288): B = 2073304594 (mod 2415919104), clock 28, endpoint 110826101 + 129140163 z. -/
def route1263 : Chain :=
  ⟨⟨2073304594, 2415919104⟩, 28, [], 28⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073304594 2415919104 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 450001 (mod 524288): B = 2073608722 (mod 2415919104), clock 28, endpoint 12315818 + 14348907 z. -/
def route1264 : Chain :=
  ⟨⟨2073608722, 2415919104⟩, 28, [], 28⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073608722 2415919104 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 450015 (mod 524288): B = 2073673234 (mod 2415919104), clock 28, endpoint 332537420 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨2073673234, 2415919104⟩, 28, [], 28⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073673234 2415919104 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 450027 (mod 524288): B = 2073728530 (mod 2415919104), clock 28, endpoint 110848763 + 129140163 z. -/
def route1266 : Chain :=
  ⟨⟨2073728530, 2415919104⟩, 28, [], 28⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073728530 2415919104 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 450283 (mod 524288): B = 2074908178 (mod 2415919104), clock 28, endpoint 36970607 + 43046721 z. -/
def route1267 : Chain :=
  ⟨⟨2074908178, 2415919104⟩, 28, [], 28⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074908178 2415919104 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 450587 (mod 524288): B = 2076309010 (mod 2415919104), clock 28, endpoint 12331856 + 14348907 z. -/
def route1268 : Chain :=
  ⟨⟨2076309010, 2415919104⟩, 28, [], 28⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076309010 2415919104 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 450748 (mod 524288): B = 2077050898 (mod 2415919104), clock 28, endpoint 333079067 + 387420489 z. -/
def route1269 : Chain :=
  ⟨⟨2077050898, 2415919104⟩, 28, [], 28⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077050898 2415919104 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 450833 (mod 524288): B = 2077442578 (mod 2415919104), clock 28, endpoint 111047294 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨2077442578, 2415919104⟩, 28, [], 28⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077442578 2415919104 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 450905 (mod 524288): B = 2077774354 (mod 2415919104), clock 28, endpoint 12340559 + 14348907 z. -/
def route1271 : Chain :=
  ⟨⟨2077774354, 2415919104⟩, 28, [], 28⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077774354 2415919104 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 450987 (mod 524288): B = 2078152210 (mod 2415919104), clock 28, endpoint 333255674 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨2078152210, 2415919104⟩, 28, [], 28⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078152210 2415919104 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 451295 (mod 524288): B = 2079571474 (mod 2415919104), clock 28, endpoint 111161090 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨2079571474, 2415919104⟩, 28, [], 28⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079571474 2415919104 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 451382 (mod 524288): B = 2079972370 (mod 2415919104), clock 28, endpoint 37060841 + 43046721 z. -/
def route1274 : Chain :=
  ⟨⟨2079972370, 2415919104⟩, 28, [], 28⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079972370 2415919104 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 451615 (mod 524288): B = 2081046034 (mod 2415919104), clock 28, endpoint 111239912 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨2081046034, 2415919104⟩, 28, [], 28⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081046034 2415919104 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 451778 (mod 524288): B = 2081797138 (mod 2415919104), clock 28, endpoint 111280061 + 129140163 z. -/
def route1276 : Chain :=
  ⟨⟨2081797138, 2415919104⟩, 28, [], 28⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081797138 2415919104 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 452433 (mod 524288): B = 2084815378 (mod 2415919104), clock 28, endpoint 37147133 + 43046721 z. -/
def route1277 : Chain :=
  ⟨⟨2084815378, 2415919104⟩, 28, [], 28⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084815378 2415919104 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 452775 (mod 524288): B = 2086391314 (mod 2415919104), clock 28, endpoint 37175213 + 43046721 z. -/
def route1278 : Chain :=
  ⟨⟨2086391314, 2415919104⟩, 28, [], 28⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086391314 2415919104 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 453545 (mod 524288): B = 2089939474 (mod 2415919104), clock 28, endpoint 111715301 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨2089939474, 2415919104⟩, 28, [], 28⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089939474 2415919104 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 453749 (mod 524288): B = 2090879506 (mod 2415919104), clock 28, endpoint 111765548 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨2090879506, 2415919104⟩, 28, [], 28⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090879506 2415919104 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 454111 (mod 524288): B = 2092547602 (mod 2415919104), clock 28, endpoint 37284905 + 43046721 z. -/
def route1281 : Chain :=
  ⟨⟨2092547602, 2415919104⟩, 28, [], 28⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092547602 2415919104 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 454545 (mod 524288): B = 2094547474 (mod 2415919104), clock 28, endpoint 12440180 + 14348907 z. -/
def route1282 : Chain :=
  ⟨⟨2094547474, 2415919104⟩, 28, [], 28⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094547474 2415919104 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 454852 (mod 524288): B = 2095962130 (mod 2415919104), clock 28, endpoint 37345745 + 43046721 z. -/
def route1283 : Chain :=
  ⟨⟨2095962130, 2415919104⟩, 28, [], 28⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2095962130 2415919104 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 454907 (mod 524288): B = 2096215570 (mod 2415919104), clock 28, endpoint 336152342 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨2096215570, 2415919104⟩, 28, [], 28⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096215570 2415919104 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 455211 (mod 524288): B = 2097616402 (mod 2415919104), clock 28, endpoint 336376982 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨2097616402, 2415919104⟩, 28, [], 28⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097616402 2415919104 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 455307 (mod 524288): B = 2098058770 (mod 2415919104), clock 28, endpoint 336447920 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨2098058770, 2415919104⟩, 28, [], 28⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098058770 2415919104 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 455899 (mod 524288): B = 2100786706 (mod 2415919104), clock 28, endpoint 112295126 + 129140163 z. -/
def route1287 : Chain :=
  ⟨⟨2100786706, 2415919104⟩, 28, [], 28⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100786706 2415919104 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 456043 (mod 524288): B = 2101450258 (mod 2415919104), clock 28, endpoint 112330595 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨2101450258, 2415919104⟩, 28, [], 28⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101450258 2415919104 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 456271 (mod 524288): B = 2102500882 (mod 2415919104), clock 28, endpoint 112386755 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨2102500882, 2415919104⟩, 28, [], 28⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102500882 2415919104 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 457143 (mod 524288): B = 2106519058 (mod 2415919104), clock 28, endpoint 337804625 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨2106519058, 2415919104⟩, 28, [], 28⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106519058 2415919104 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 457259 (mod 524288): B = 2107053586 (mod 2415919104), clock 28, endpoint 112630115 + 129140163 z. -/
def route1291 : Chain :=
  ⟨⟨2107053586, 2415919104⟩, 28, [], 28⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107053586 2415919104 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 457300 (mod 524288): B = 2107242514 (mod 2415919104), clock 28, endpoint 1013761919 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨2107242514, 2415919104⟩, 28, [], 28⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107242514 2415919104 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 457540 (mod 524288): B = 2108348434 (mod 2415919104), clock 28, endpoint 338097989 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨2108348434, 2415919104⟩, 28, [], 28⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108348434 2415919104 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 458391 (mod 524288): B = 2112269842 (mod 2415919104), clock 28, endpoint 112908944 + 129140163 z. -/
def route1294 : Chain :=
  ⟨⟨2112269842, 2415919104⟩, 28, [], 28⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112269842 2415919104 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 458411 (mod 524288): B = 2112362002 (mod 2415919104), clock 28, endpoint 37637957 + 43046721 z. -/
def route1295 : Chain :=
  ⟨⟨2112362002, 2415919104⟩, 28, [], 28⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112362002 2415919104 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 458603 (mod 524288): B = 2113246738 (mod 2415919104), clock 28, endpoint 1016650460 + 1162261467 z. -/
def route1296 : Chain :=
  ⟨⟨2113246738, 2415919104⟩, 28, [], 28⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113246738 2415919104 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 459303 (mod 524288): B = 2116472338 (mod 2415919104), clock 28, endpoint 339400748 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨2116472338, 2415919104⟩, 28, [], 28⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116472338 2415919104 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 459553 (mod 524288): B = 2117624338 (mod 2415919104), clock 28, endpoint 12577241 + 14348907 z. -/
def route1298 : Chain :=
  ⟨⟨2117624338, 2415919104⟩, 28, [], 28⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117624338 2415919104 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 459857 (mod 524288): B = 2119025170 (mod 2415919104), clock 28, endpoint 113270042 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨2119025170, 2415919104⟩, 28, [], 28⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119025170 2415919104 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 460343 (mod 524288): B = 2121264658 (mod 2415919104), clock 28, endpoint 113389751 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨2121264658, 2415919104⟩, 28, [], 28⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121264658 2415919104 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 460932 (mod 524288): B = 2123978770 (mod 2415919104), clock 28, endpoint 113534831 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨2123978770, 2415919104⟩, 28, [], 28⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123978770 2415919104 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 461123 (mod 524288): B = 2124858898 (mod 2415919104), clock 28, endpoint 37860626 + 43046721 z. -/
def route1302 : Chain :=
  ⟨⟨2124858898, 2415919104⟩, 28, [], 28⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124858898 2415919104 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 461181 (mod 524288): B = 2125126162 (mod 2415919104), clock 28, endpoint 113596163 + 129140163 z. -/
def route1303 : Chain :=
  ⟨⟨2125126162, 2415919104⟩, 28, [], 28⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125126162 2415919104 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 461636 (mod 524288): B = 2127222802 (mod 2415919104), clock 28, endpoint 37902746 + 43046721 z. -/
def route1304 : Chain :=
  ⟨⟨2127222802, 2415919104⟩, 28, [], 28⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127222802 2415919104 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 462204 (mod 524288): B = 2129840146 (mod 2415919104), clock 28, endpoint 341544431 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨2129840146, 2415919104⟩, 28, [], 28⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2129840146 2415919104 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 462219 (mod 524288): B = 2129909266 (mod 2415919104), clock 28, endpoint 1024666544 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨2129909266, 2415919104⟩, 28, [], 28⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2129909266 2415919104 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 462911 (mod 524288): B = 2133098002 (mod 2415919104), clock 28, endpoint 114022289 + 129140163 z. -/
def route1307 : Chain :=
  ⟨⟨2133098002, 2415919104⟩, 28, [], 28⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133098002 2415919104 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 463121 (mod 524288): B = 2134065682 (mod 2415919104), clock 28, endpoint 12674891 + 14348907 z. -/
def route1308 : Chain :=
  ⟨⟨2134065682, 2415919104⟩, 28, [], 28⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134065682 2415919104 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 463489 (mod 524288): B = 2135761426 (mod 2415919104), clock 28, endpoint 114164660 + 129140163 z. -/
def route1309 : Chain :=
  ⟨⟨2135761426, 2415919104⟩, 28, [], 28⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135761426 2415919104 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 463511 (mod 524288): B = 2135862802 (mod 2415919104), clock 28, endpoint 114170078 + 129140163 z. -/
def route1310 : Chain :=
  ⟨⟨2135862802, 2415919104⟩, 28, [], 28⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135862802 2415919104 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 463709 (mod 524288): B = 2136775186 (mod 2415919104), clock 28, endpoint 114218849 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨2136775186, 2415919104⟩, 28, [], 28⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136775186 2415919104 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 463727 (mod 524288): B = 2136858130 (mod 2415919104), clock 28, endpoint 342669845 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨2136858130, 2415919104⟩, 28, [], 28⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136858130 2415919104 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 464577 (mod 524288): B = 2140774930 (mod 2415919104), clock 28, endpoint 114432650 + 129140163 z. -/
def route1313 : Chain :=
  ⟨⟨2140774930, 2415919104⟩, 28, [], 28⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140774930 2415919104 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 464625 (mod 524288): B = 2140996114 (mod 2415919104), clock 28, endpoint 38148158 + 43046721 z. -/
def route1314 : Chain :=
  ⟨⟨2140996114, 2415919104⟩, 28, [], 28⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140996114 2415919104 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 464916 (mod 524288): B = 2142337042 (mod 2415919104), clock 28, endpoint 343548452 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨2142337042, 2415919104⟩, 28, [], 28⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142337042 2415919104 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 465175 (mod 524288): B = 2143530514 (mod 2415919104), clock 28, endpoint 114579947 + 129140163 z. -/
def route1316 : Chain :=
  ⟨⟨2143530514, 2415919104⟩, 28, [], 28⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143530514 2415919104 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 465319 (mod 524288): B = 2144194066 (mod 2415919104), clock 28, endpoint 114615416 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨2144194066, 2415919104⟩, 28, [], 28⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144194066 2415919104 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 465553 (mod 524288): B = 2145272338 (mod 2415919104), clock 28, endpoint 38224352 + 43046721 z. -/
def route1318 : Chain :=
  ⟨⟨2145272338, 2415919104⟩, 28, [], 28⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145272338 2415919104 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 465773 (mod 524288): B = 2146286098 (mod 2415919104), clock 28, endpoint 38242415 + 43046721 z. -/
def route1319 : Chain :=
  ⟨⟨2146286098, 2415919104⟩, 28, [], 28⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146286098 2415919104 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 465995 (mod 524288): B = 2147309074 (mod 2415919104), clock 28, endpoint 114781925 + 129140163 z. -/
def route1320 : Chain :=
  ⟨⟨2147309074, 2415919104⟩, 28, [], 28⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147309074 2415919104 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 466376 (mod 524288): B = 2149064722 (mod 2415919104), clock 28, endpoint 38291924 + 43046721 z. -/
def route1321 : Chain :=
  ⟨⟨2149064722, 2415919104⟩, 28, [], 28⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149064722 2415919104 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 466527 (mod 524288): B = 2149760530 (mod 2415919104), clock 28, endpoint 114912965 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨2149760530, 2415919104⟩, 28, [], 28⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149760530 2415919104 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 466547 (mod 524288): B = 2149852690 (mod 2415919104), clock 28, endpoint 38305964 + 43046721 z. -/
def route1323 : Chain :=
  ⟨⟨2149852690, 2415919104⟩, 28, [], 28⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149852690 2415919104 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 467028 (mod 524288): B = 2152069138 (mod 2415919104), clock 28, endpoint 345109106 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨2152069138, 2415919104⟩, 28, [], 28⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152069138 2415919104 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 467051 (mod 524288): B = 2152175122 (mod 2415919104), clock 28, endpoint 115042034 + 129140163 z. -/
def route1325 : Chain :=
  ⟨⟨2152175122, 2415919104⟩, 28, [], 28⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152175122 2415919104 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 467231 (mod 524288): B = 2153004562 (mod 2415919104), clock 28, endpoint 38362124 + 43046721 z. -/
def route1326 : Chain :=
  ⟨⟨2153004562, 2415919104⟩, 28, [], 28⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153004562 2415919104 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 467394 (mod 524288): B = 2153755666 (mod 2415919104), clock 28, endpoint 38375507 + 43046721 z. -/
def route1327 : Chain :=
  ⟨⟨2153755666, 2415919104⟩, 28, [], 28⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153755666 2415919104 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 467435 (mod 524288): B = 2153944594 (mod 2415919104), clock 28, endpoint 345409859 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨2153944594, 2415919104⟩, 28, [], 28⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153944594 2415919104 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 468145 (mod 524288): B = 2157216274 (mod 2415919104), clock 28, endpoint 115311503 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨2157216274, 2415919104⟩, 28, [], 28⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157216274 2415919104 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 468559 (mod 524288): B = 2159123986 (mod 2415919104), clock 28, endpoint 346240433 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨2159123986, 2415919104⟩, 28, [], 28⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159123986 2415919104 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 468644 (mod 524288): B = 2159515666 (mod 2415919104), clock 28, endpoint 115434416 + 129140163 z. -/
def route1331 : Chain :=
  ⟨⟨2159515666, 2415919104⟩, 28, [], 28⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159515666 2415919104 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 468827 (mod 524288): B = 2160358930 (mod 2415919104), clock 28, endpoint 38493164 + 43046721 z. -/
def route1332 : Chain :=
  ⟨⟨2160358930, 2415919104⟩, 28, [], 28⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160358930 2415919104 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 469007 (mod 524288): B = 2161188370 (mod 2415919104), clock 28, endpoint 346571480 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨2161188370, 2415919104⟩, 28, [], 28⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161188370 2415919104 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 469291 (mod 524288): B = 2162497042 (mod 2415919104), clock 28, endpoint 38531261 + 43046721 z. -/
def route1334 : Chain :=
  ⟨⟨2162497042, 2415919104⟩, 28, [], 28⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162497042 2415919104 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 469899 (mod 524288): B = 2165298706 (mod 2415919104), clock 28, endpoint 347230619 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨2165298706, 2415919104⟩, 28, [], 28⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165298706 2415919104 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 470485 (mod 524288): B = 2167998994 (mod 2415919104), clock 28, endpoint 115887881 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨2167998994, 2415919104⟩, 28, [], 28⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167998994 2415919104 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 471199 (mod 524288): B = 2171289106 (mod 2415919104), clock 28, endpoint 116063750 + 129140163 z. -/
def route1337 : Chain :=
  ⟨⟨2171289106, 2415919104⟩, 28, [], 28⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171289106 2415919104 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 471531 (mod 524288): B = 2172818962 (mod 2415919104), clock 28, endpoint 38715176 + 43046721 z. -/
def route1338 : Chain :=
  ⟨⟨2172818962, 2415919104⟩, 28, [], 28⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172818962 2415919104 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 471723 (mod 524288): B = 2173703698 (mod 2415919104), clock 28, endpoint 1045735373 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨2173703698, 2415919104⟩, 28, [], 28⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2173703698 2415919104 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 473463 (mod 524288): B = 2181721618 (mod 2415919104), clock 28, endpoint 116621408 + 129140163 z. -/
def route1340 : Chain :=
  ⟨⟨2181721618, 2415919104⟩, 28, [], 28⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181721618 2415919104 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 474764 (mod 524288): B = 2187716626 (mod 2415919104), clock 28, endpoint 38980622 + 43046721 z. -/
def route1341 : Chain :=
  ⟨⟨2187716626, 2415919104⟩, 28, [], 28⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2187716626 2415919104 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 475547 (mod 524288): B = 2191324690 (mod 2415919104), clock 28, endpoint 117134729 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨2191324690, 2415919104⟩, 28, [], 28⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191324690 2415919104 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 476015 (mod 524288): B = 2193481234 (mod 2415919104), clock 28, endpoint 1055250038 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨2193481234, 2415919104⟩, 28, [], 28⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193481234 2415919104 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 476061 (mod 524288): B = 2193693202 (mod 2415919104), clock 28, endpoint 117261335 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨2193693202, 2415919104⟩, 28, [], 28⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193693202 2415919104 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 476247 (mod 524288): B = 2194550290 (mod 2415919104), clock 28, endpoint 351921449 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨2194550290, 2415919104⟩, 28, [], 28⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194550290 2415919104 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 477639 (mod 524288): B = 2200964626 (mod 2415919104), clock 28, endpoint 39216674 + 43046721 z. -/
def route1346 : Chain :=
  ⟨⟨2200964626, 2415919104⟩, 28, [], 28⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200964626 2415919104 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 477668 (mod 524288): B = 2201098258 (mod 2415919104), clock 28, endpoint 117657164 + 129140163 z. -/
def route1347 : Chain :=
  ⟨⟨2201098258, 2415919104⟩, 28, [], 28⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201098258 2415919104 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 478268 (mod 524288): B = 2203863058 (mod 2415919104), clock 28, endpoint 117804953 + 129140163 z. -/
def route1348 : Chain :=
  ⟨⟨2203863058, 2415919104⟩, 28, [], 28⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203863058 2415919104 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 478637 (mod 524288): B = 2205563410 (mod 2415919104), clock 28, endpoint 117895844 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨2205563410, 2415919104⟩, 28, [], 28⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205563410 2415919104 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 478673 (mod 524288): B = 2205729298 (mod 2415919104), clock 28, endpoint 39301571 + 43046721 z. -/
def route1350 : Chain :=
  ⟨⟨2205729298, 2415919104⟩, 28, [], 28⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205729298 2415919104 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 478773 (mod 524288): B = 2206190098 (mod 2415919104), clock 28, endpoint 117929342 + 129140163 z. -/
def route1351 : Chain :=
  ⟨⟨2206190098, 2415919104⟩, 28, [], 28⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206190098 2415919104 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 478807 (mod 524288): B = 2206346770 (mod 2415919104), clock 28, endpoint 353813150 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨2206346770, 2415919104⟩, 28, [], 28⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206346770 2415919104 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 479105 (mod 524288): B = 2207719954 (mod 2415919104), clock 28, endpoint 39337040 + 43046721 z. -/
def route1353 : Chain :=
  ⟨⟨2207719954, 2415919104⟩, 28, [], 28⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207719954 2415919104 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 479325 (mod 524288): B = 2208733714 (mod 2415919104), clock 28, endpoint 39355103 + 43046721 z. -/
def route1354 : Chain :=
  ⟨⟨2208733714, 2415919104⟩, 28, [], 28⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208733714 2415919104 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 479647 (mod 524288): B = 2210217490 (mod 2415919104), clock 28, endpoint 118144622 + 129140163 z. -/
def route1355 : Chain :=
  ⟨⟨2210217490, 2415919104⟩, 28, [], 28⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210217490 2415919104 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 480009 (mod 524288): B = 2211885586 (mod 2415919104), clock 28, endpoint 39411263 + 43046721 z. -/
def route1356 : Chain :=
  ⟨⟨2211885586, 2415919104⟩, 28, [], 28⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211885586 2415919104 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 480415 (mod 524288): B = 2213756434 (mod 2415919104), clock 28, endpoint 355001375 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨2213756434, 2415919104⟩, 28, [], 28⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213756434 2415919104 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 480932 (mod 524288): B = 2216138770 (mod 2415919104), clock 28, endpoint 13162349 + 14348907 z. -/
def route1358 : Chain :=
  ⟨⟨2216138770, 2415919104⟩, 28, [], 28⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216138770 2415919104 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 481261 (mod 524288): B = 2217654802 (mod 2415919104), clock 28, endpoint 355626524 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨2217654802, 2415919104⟩, 28, [], 28⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217654802 2415919104 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 481265 (mod 524288): B = 2217673234 (mod 2415919104), clock 28, endpoint 118543160 + 129140163 z. -/
def route1360 : Chain :=
  ⟨⟨2217673234, 2415919104⟩, 28, [], 28⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217673234 2415919104 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 481947 (mod 524288): B = 2220815890 (mod 2415919104), clock 28, endpoint 39570383 + 43046721 z. -/
def route1361 : Chain :=
  ⟨⟨2220815890, 2415919104⟩, 28, [], 28⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220815890 2415919104 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 481975 (mod 524288): B = 2220944914 (mod 2415919104), clock 28, endpoint 356154131 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨2220944914, 2415919104⟩, 28, [], 28⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220944914 2415919104 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 482129 (mod 524288): B = 2221654546 (mod 2415919104), clock 28, endpoint 13195109 + 14348907 z. -/
def route1363 : Chain :=
  ⟨⟨2221654546, 2415919104⟩, 28, [], 28⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221654546 2415919104 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 482313 (mod 524288): B = 2222502418 (mod 2415919104), clock 28, endpoint 39600434 + 43046721 z. -/
def route1364 : Chain :=
  ⟨⟨2222502418, 2415919104⟩, 28, [], 28⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222502418 2415919104 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 482959 (mod 524288): B = 2225479186 (mod 2415919104), clock 28, endpoint 118960418 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨2225479186, 2415919104⟩, 28, [], 28⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225479186 2415919104 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 483780 (mod 524288): B = 2229262354 (mod 2415919104), clock 28, endpoint 357487931 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨2229262354, 2415919104⟩, 28, [], 28⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229262354 2415919104 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 484183 (mod 524288): B = 2231119378 (mod 2415919104), clock 28, endpoint 119261909 + 129140163 z. -/
def route1367 : Chain :=
  ⟨⟨2231119378, 2415919104⟩, 28, [], 28⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231119378 2415919104 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 484480 (mod 524288): B = 2232487954 (mod 2415919104), clock 28, endpoint 39778355 + 43046721 z. -/
def route1368 : Chain :=
  ⟨⟨2232487954, 2415919104⟩, 28, [], 28⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232487954 2415919104 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 484651 (mod 524288): B = 2233275922 (mod 2415919104), clock 28, endpoint 39792395 + 43046721 z. -/
def route1369 : Chain :=
  ⟨⟨2233275922, 2415919104⟩, 28, [], 28⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233275922 2415919104 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 484887 (mod 524288): B = 2234363410 (mod 2415919104), clock 28, endpoint 358305941 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨2234363410, 2415919104⟩, 28, [], 28⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234363410 2415919104 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 485538 (mod 524288): B = 2237363218 (mod 2415919104), clock 28, endpoint 39865223 + 43046721 z. -/
def route1371 : Chain :=
  ⟨⟨2237363218, 2415919104⟩, 28, [], 28⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237363218 2415919104 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 485652 (mod 524288): B = 2237888530 (mod 2415919104), clock 28, endpoint 119623745 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨2237888530, 2415919104⟩, 28, [], 28⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237888530 2415919104 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 485794 (mod 524288): B = 2238542866 (mod 2415919104), clock 28, endpoint 13295414 + 14348907 z. -/
def route1373 : Chain :=
  ⟨⟨2238542866, 2415919104⟩, 28, [], 28⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238542866 2415919104 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 485899 (mod 524288): B = 2239026706 (mod 2415919104), clock 28, endpoint 119684585 + 129140163 z. -/
def route1374 : Chain :=
  ⟨⟨2239026706, 2415919104⟩, 28, [], 28⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239026706 2415919104 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 485905 (mod 524288): B = 2239054354 (mod 2415919104), clock 28, endpoint 39895355 + 43046721 z. -/
def route1375 : Chain :=
  ⟨⟨2239054354, 2415919104⟩, 28, [], 28⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239054354 2415919104 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 485975 (mod 524288): B = 2239376914 (mod 2415919104), clock 28, endpoint 119703305 + 129140163 z. -/
def route1376 : Chain :=
  ⟨⟨2239376914, 2415919104⟩, 28, [], 28⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239376914 2415919104 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 486638 (mod 524288): B = 2242432018 (mod 2415919104), clock 28, endpoint 39955538 + 43046721 z. -/
def route1377 : Chain :=
  ⟨⟨2242432018, 2415919104⟩, 28, [], 28⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242432018 2415919104 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 487040 (mod 524288): B = 2244284434 (mod 2415919104), clock 28, endpoint 13329515 + 14348907 z. -/
def route1378 : Chain :=
  ⟨⟨2244284434, 2415919104⟩, 28, [], 28⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244284434 2415919104 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 487764 (mod 524288): B = 2247620626 (mod 2415919104), clock 28, endpoint 120143963 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨2247620626, 2415919104⟩, 28, [], 28⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2247620626 2415919104 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 487876 (mod 524288): B = 2248136722 (mod 2415919104), clock 28, endpoint 40057184 + 43046721 z. -/
def route1380 : Chain :=
  ⟨⟨2248136722, 2415919104⟩, 28, [], 28⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248136722 2415919104 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 488349 (mod 524288): B = 2250316306 (mod 2415919104), clock 28, endpoint 360864173 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨2250316306, 2415919104⟩, 28, [], 28⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250316306 2415919104 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 488391 (mod 524288): B = 2250509842 (mod 2415919104), clock 28, endpoint 120298403 + 129140163 z. -/
def route1382 : Chain :=
  ⟨⟨2250509842, 2415919104⟩, 28, [], 28⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250509842 2415919104 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 489643 (mod 524288): B = 2256279058 (mod 2415919104), clock 28, endpoint 40202264 + 43046721 z. -/
def route1383 : Chain :=
  ⟨⟨2256279058, 2415919104⟩, 28, [], 28⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256279058 2415919104 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 490055 (mod 524288): B = 2258177554 (mod 2415919104), clock 28, endpoint 120708272 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨2258177554, 2415919104⟩, 28, [], 28⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2258177554 2415919104 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 490637 (mod 524288): B = 2260859410 (mod 2415919104), clock 28, endpoint 40283876 + 43046721 z. -/
def route1385 : Chain :=
  ⟨⟨2260859410, 2415919104⟩, 28, [], 28⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260859410 2415919104 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 490959 (mod 524288): B = 2262343186 (mod 2415919104), clock 28, endpoint 120930941 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨2262343186, 2415919104⟩, 28, [], 28⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262343186 2415919104 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 491037 (mod 524288): B = 2262702610 (mod 2415919104), clock 28, endpoint 120950153 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨2262702610, 2415919104⟩, 28, [], 28⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262702610 2415919104 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 491207 (mod 524288): B = 2263485970 (mod 2415919104), clock 28, endpoint 40330676 + 43046721 z. -/
def route1388 : Chain :=
  ⟨⟨2263485970, 2415919104⟩, 28, [], 28⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263485970 2415919104 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 491793 (mod 524288): B = 2266186258 (mod 2415919104), clock 28, endpoint 40378790 + 43046721 z. -/
def route1389 : Chain :=
  ⟨⟨2266186258, 2415919104⟩, 28, [], 28⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266186258 2415919104 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 492175 (mod 524288): B = 2267946514 (mod 2415919104), clock 28, endpoint 363691379 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨2267946514, 2415919104⟩, 28, [], 28⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267946514 2415919104 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 492596 (mod 524288): B = 2269886482 (mod 2415919104), clock 28, endpoint 121334159 + 129140163 z. -/
def route1391 : Chain :=
  ⟨⟨2269886482, 2415919104⟩, 28, [], 28⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269886482 2415919104 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 493364 (mod 524288): B = 2273425426 (mod 2415919104), clock 28, endpoint 364569986 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨2273425426, 2415919104⟩, 28, [], 28⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273425426 2415919104 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 493492 (mod 524288): B = 2274015250 (mod 2415919104), clock 28, endpoint 1093993715 + 1162261467 z. -/
def route1393 : Chain :=
  ⟨⟨2274015250, 2415919104⟩, 28, [], 28⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274015250 2415919104 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 493500 (mod 524288): B = 2274052114 (mod 2415919104), clock 28, endpoint 121556828 + 129140163 z. -/
def route1394 : Chain :=
  ⟨⟨2274052114, 2415919104⟩, 28, [], 28⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274052114 2415919104 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 493553 (mod 524288): B = 2274296338 (mod 2415919104), clock 28, endpoint 364709648 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨2274296338, 2415919104⟩, 28, [], 28⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274296338 2415919104 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 493939 (mod 524288): B = 2276075026 (mod 2415919104), clock 28, endpoint 121664960 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨2276075026, 2415919104⟩, 28, [], 28⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276075026 2415919104 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 494033 (mod 524288): B = 2276508178 (mod 2415919104), clock 28, endpoint 40562705 + 43046721 z. -/
def route1397 : Chain :=
  ⟨⟨2276508178, 2415919104⟩, 28, [], 28⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276508178 2415919104 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 494396 (mod 524288): B = 2278180882 (mod 2415919104), clock 28, endpoint 1095997736 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨2278180882, 2415919104⟩, 28, [], 28⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278180882 2415919104 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 494505 (mod 524288): B = 2278683154 (mod 2415919104), clock 28, endpoint 40601459 + 43046721 z. -/
def route1399 : Chain :=
  ⟨⟨2278683154, 2415919104⟩, 28, [], 28⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278683154 2415919104 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 494604 (mod 524288): B = 2279139346 (mod 2415919104), clock 28, endpoint 121828760 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨2279139346, 2415919104⟩, 28, [], 28⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279139346 2415919104 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 496079 (mod 524288): B = 2285936146 (mod 2415919104), clock 28, endpoint 122192075 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨2285936146, 2415919104⟩, 28, [], 28⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285936146 2415919104 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 496523 (mod 524288): B = 2287982098 (mod 2415919104), clock 28, endpoint 366904316 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨2287982098, 2415919104⟩, 28, [], 28⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2287982098 2415919104 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 496565 (mod 524288): B = 2288175634 (mod 2415919104), clock 28, endpoint 122311784 + 129140163 z. -/
def route1403 : Chain :=
  ⟨⟨2288175634, 2415919104⟩, 28, [], 28⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288175634 2415919104 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 497803 (mod 524288): B = 2293880338 (mod 2415919104), clock 28, endpoint 1103550500 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨2293880338, 2415919104⟩, 28, [], 28⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293880338 2415919104 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 498230 (mod 524288): B = 2295847954 (mod 2415919104), clock 28, endpoint 13635767 + 14348907 z. -/
def route1405 : Chain :=
  ⟨⟨2295847954, 2415919104⟩, 28, [], 28⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295847954 2415919104 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 498647 (mod 524288): B = 2297769490 (mod 2415919104), clock 28, endpoint 122824613 + 129140163 z. -/
def route1406 : Chain :=
  ⟨⟨2297769490, 2415919104⟩, 28, [], 28⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297769490 2415919104 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 498677 (mod 524288): B = 2297907730 (mod 2415919104), clock 28, endpoint 122832002 + 129140163 z. -/
def route1407 : Chain :=
  ⟨⟨2297907730, 2415919104⟩, 28, [], 28⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297907730 2415919104 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 498769 (mod 524288): B = 2298331666 (mod 2415919104), clock 28, endpoint 122854664 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨2298331666, 2415919104⟩, 28, [], 28⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298331666 2415919104 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 498875 (mod 524288): B = 2298820114 (mod 2415919104), clock 28, endpoint 122880773 + 129140163 z. -/
def route1409 : Chain :=
  ⟨⟨2298820114, 2415919104⟩, 28, [], 28⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298820114 2415919104 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 498895 (mod 524288): B = 2298912274 (mod 2415919104), clock 28, endpoint 40961900 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨2298912274, 2415919104⟩, 28, [], 28⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298912274 2415919104 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 499076 (mod 524288): B = 2299746322 (mod 2415919104), clock 28, endpoint 122930282 + 129140163 z. -/
def route1411 : Chain :=
  ⟨⟨2299746322, 2415919104⟩, 28, [], 28⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2299746322 2415919104 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 501055 (mod 524288): B = 2308865554 (mod 2415919104), clock 28, endpoint 123417740 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨2308865554, 2415919104⟩, 28, [], 28⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308865554 2415919104 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 501188 (mod 524288): B = 2309478418 (mod 2415919104), clock 28, endpoint 1111054502 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨2309478418, 2415919104⟩, 28, [], 28⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309478418 2415919104 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 501367 (mod 524288): B = 2310303250 (mod 2415919104), clock 28, endpoint 123494591 + 129140163 z. -/
def route1414 : Chain :=
  ⟨⟨2310303250, 2415919104⟩, 28, [], 28⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310303250 2415919104 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 501436 (mod 524288): B = 2310621202 (mod 2415919104), clock 28, endpoint 41170529 + 43046721 z. -/
def route1415 : Chain :=
  ⟨⟨2310621202, 2415919104⟩, 28, [], 28⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310621202 2415919104 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 501644 (mod 524288): B = 2311579666 (mod 2415919104), clock 28, endpoint 123562820 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨2311579666, 2415919104⟩, 28, [], 28⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311579666 2415919104 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 501940 (mod 524288): B = 2312943634 (mod 2415919104), clock 28, endpoint 123635729 + 129140163 z. -/
def route1417 : Chain :=
  ⟨⟨2312943634, 2415919104⟩, 28, [], 28⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312943634 2415919104 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 502187 (mod 524288): B = 2314081810 (mod 2415919104), clock 28, endpoint 123696569 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨2314081810, 2415919104⟩, 28, [], 28⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314081810 2415919104 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 503391 (mod 524288): B = 2319629842 (mod 2415919104), clock 28, endpoint 371979398 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨2319629842, 2415919104⟩, 28, [], 28⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319629842 2415919104 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 503716 (mod 524288): B = 2321127442 (mod 2415919104), clock 28, endpoint 41357729 + 43046721 z. -/
def route1420 : Chain :=
  ⟨⟨2321127442, 2415919104⟩, 28, [], 28⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321127442 2415919104 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 503887 (mod 524288): B = 2321915410 (mod 2415919104), clock 28, endpoint 41371769 + 43046721 z. -/
def route1421 : Chain :=
  ⟨⟨2321915410, 2415919104⟩, 28, [], 28⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321915410 2415919104 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 505009 (mod 524288): B = 2327085586 (mod 2415919104), clock 28, endpoint 373175012 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨2327085586, 2415919104⟩, 28, [], 28⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327085586 2415919104 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 505268 (mod 524288): B = 2328279058 (mod 2415919104), clock 28, endpoint 124455467 + 129140163 z. -/
def route1423 : Chain :=
  ⟨⟨2328279058, 2415919104⟩, 28, [], 28⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328279058 2415919104 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 505451 (mod 524288): B = 2329122322 (mod 2415919104), clock 28, endpoint 41500181 + 43046721 z. -/
def route1424 : Chain :=
  ⟨⟨2329122322, 2415919104⟩, 28, [], 28⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2329122322 2415919104 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 505860 (mod 524288): B = 2331006994 (mod 2415919104), clock 28, endpoint 124601285 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨2331006994, 2415919104⟩, 28, [], 28⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331006994 2415919104 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 506517 (mod 524288): B = 2334034450 (mod 2415919104), clock 28, endpoint 124763114 + 129140163 z. -/
def route1426 : Chain :=
  ⟨⟨2334034450, 2415919104⟩, 28, [], 28⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2334034450 2415919104 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 506791 (mod 524288): B = 2335297042 (mod 2415919104), clock 28, endpoint 124830605 + 129140163 z. -/
def route1427 : Chain :=
  ⟨⟨2335297042, 2415919104⟩, 28, [], 28⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335297042 2415919104 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 506811 (mod 524288): B = 2335389202 (mod 2415919104), clock 28, endpoint 41611844 + 43046721 z. -/
def route1428 : Chain :=
  ⟨⟨2335389202, 2415919104⟩, 28, [], 28⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335389202 2415919104 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 506903 (mod 524288): B = 2335813138 (mod 2415919104), clock 28, endpoint 374574575 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨2335813138, 2415919104⟩, 28, [], 28⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335813138 2415919104 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 507153 (mod 524288): B = 2336965138 (mod 2415919104), clock 28, endpoint 41639924 + 43046721 z. -/
def route1430 : Chain :=
  ⟨⟨2336965138, 2415919104⟩, 28, [], 28⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336965138 2415919104 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 507373 (mod 524288): B = 2337978898 (mod 2415919104), clock 28, endpoint 41657987 + 43046721 z. -/
def route1431 : Chain :=
  ⟨⟨2337978898, 2415919104⟩, 28, [], 28⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337978898 2415919104 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 507524 (mod 524288): B = 2338674706 (mod 2415919104), clock 28, endpoint 125011154 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨2338674706, 2415919104⟩, 28, [], 28⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338674706 2415919104 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 507655 (mod 524288): B = 2339278354 (mod 2415919104), clock 28, endpoint 375130262 + 387420489 z. -/
def route1433 : Chain :=
  ⟨⟨2339278354, 2415919104⟩, 28, [], 28⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339278354 2415919104 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 507911 (mod 524288): B = 2340458002 (mod 2415919104), clock 28, endpoint 375319433 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨2340458002, 2415919104⟩, 28, [], 28⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340458002 2415919104 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 508815 (mod 524288): B = 2344623634 (mod 2415919104), clock 28, endpoint 375987440 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨2344623634, 2415919104⟩, 28, [], 28⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344623634 2415919104 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 509503 (mod 524288): B = 2347793938 (mod 2415919104), clock 28, endpoint 125498612 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨2347793938, 2415919104⟩, 28, [], 28⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347793938 2415919104 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 509604 (mod 524288): B = 2348259346 (mod 2415919104), clock 28, endpoint 41841164 + 43046721 z. -/
def route1437 : Chain :=
  ⟨⟨2348259346, 2415919104⟩, 28, [], 28⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348259346 2415919104 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 510103 (mod 524288): B = 2350558738 (mod 2415919104), clock 28, endpoint 125646401 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨2350558738, 2415919104⟩, 28, [], 28⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350558738 2415919104 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 510631 (mod 524288): B = 2352991762 (mod 2415919104), clock 28, endpoint 377329367 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨2352991762, 2415919104⟩, 28, [], 28⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352991762 2415919104 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 510883 (mod 524288): B = 2354152978 (mod 2415919104), clock 28, endpoint 41946176 + 43046721 z. -/
def route1440 : Chain :=
  ⟨⟨2354152978, 2415919104⟩, 28, [], 28⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354152978 2415919104 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 511364 (mod 524288): B = 2356369426 (mod 2415919104), clock 28, endpoint 377871014 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨2356369426, 2415919104⟩, 28, [], 28⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356369426 2415919104 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 511412 (mod 524288): B = 2356590610 (mod 2415919104), clock 28, endpoint 41989610 + 43046721 z. -/
def route1442 : Chain :=
  ⟨⟨2356590610, 2415919104⟩, 28, [], 28⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356590610 2415919104 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 511831 (mod 524288): B = 2358521362 (mod 2415919104), clock 28, endpoint 378216101 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨2358521362, 2415919104⟩, 28, [], 28⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358521362 2415919104 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 511911 (mod 524288): B = 2358890002 (mod 2415919104), clock 28, endpoint 126091739 + 129140163 z. -/
def route1444 : Chain :=
  ⟨⟨2358890002, 2415919104⟩, 28, [], 28⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358890002 2415919104 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 512272 (mod 524288): B = 2360553490 (mod 2415919104), clock 28, endpoint 126180659 + 129140163 z. -/
def route1445 : Chain :=
  ⟨⟨2360553490, 2415919104⟩, 28, [], 28⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360553490 2415919104 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 513111 (mod 524288): B = 2364419602 (mod 2415919104), clock 28, endpoint 1137485855 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨2364419602, 2415919104⟩, 28, [], 28⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364419602 2415919104 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 513343 (mod 524288): B = 2365488658 (mod 2415919104), clock 28, endpoint 379333388 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨2365488658, 2415919104⟩, 28, [], 28⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365488658 2415919104 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 514466 (mod 524288): B = 2370663442 (mod 2415919104), clock 28, endpoint 42240359 + 43046721 z. -/
def route1448 : Chain :=
  ⟨⟨2370663442, 2415919104⟩, 28, [], 28⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370663442 2415919104 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 514515 (mod 524288): B = 2370889234 (mod 2415919104), clock 28, endpoint 42244382 + 43046721 z. -/
def route1449 : Chain :=
  ⟨⟨2370889234, 2415919104⟩, 28, [], 28⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370889234 2415919104 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 514661 (mod 524288): B = 2371562002 (mod 2415919104), clock 28, endpoint 126769106 + 129140163 z. -/
def route1450 : Chain :=
  ⟨⟨2371562002, 2415919104⟩, 28, [], 28⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2371562002 2415919104 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 514727 (mod 524288): B = 2371866130 (mod 2415919104), clock 28, endpoint 42261788 + 43046721 z. -/
def route1451 : Chain :=
  ⟨⟨2371866130, 2415919104⟩, 28, [], 28⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2371866130 2415919104 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 514923 (mod 524288): B = 2372769298 (mod 2415919104), clock 28, endpoint 380500922 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨2372769298, 2415919104⟩, 28, [], 28⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372769298 2415919104 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 514943 (mod 524288): B = 2372861458 (mod 2415919104), clock 28, endpoint 126838568 + 129140163 z. -/
def route1453 : Chain :=
  ⟨⟨2372861458, 2415919104⟩, 28, [], 28⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372861458 2415919104 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 515118 (mod 524288): B = 2373667858 (mod 2415919104), clock 28, endpoint 42293891 + 43046721 z. -/
def route1454 : Chain :=
  ⟨⟨2373667858, 2415919104⟩, 28, [], 28⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373667858 2415919104 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 515407 (mod 524288): B = 2374999570 (mod 2415919104), clock 28, endpoint 126952859 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨2374999570, 2415919104⟩, 28, [], 28⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374999570 2415919104 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 515637 (mod 524288): B = 2376059410 (mod 2415919104), clock 28, endpoint 381028529 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨2376059410, 2415919104⟩, 28, [], 28⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376059410 2415919104 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 516580 (mod 524288): B = 2380404754 (mod 2415919104), clock 28, endpoint 127241786 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨2380404754, 2415919104⟩, 28, [], 28⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380404754 2415919104 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 517569 (mod 524288): B = 2384962066 (mod 2415919104), clock 28, endpoint 42495131 + 43046721 z. -/
def route1458 : Chain :=
  ⟨⟨2384962066, 2415919104⟩, 28, [], 28⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384962066 2415919104 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 517749 (mod 524288): B = 2385791506 (mod 2415919104), clock 28, endpoint 382589183 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨2385791506, 2415919104⟩, 28, [], 28⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385791506 2415919104 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 517791 (mod 524288): B = 2385985042 (mod 2415919104), clock 28, endpoint 127540073 + 129140163 z. -/
def route1460 : Chain :=
  ⟨⟨2385985042, 2415919104⟩, 28, [], 28⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385985042 2415919104 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 518323 (mod 524288): B = 2388436498 (mod 2415919104), clock 28, endpoint 127671113 + 129140163 z. -/
def route1461 : Chain :=
  ⟨⟨2388436498, 2415919104⟩, 28, [], 28⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388436498 2415919104 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 518352 (mod 524288): B = 2388570130 (mod 2415919104), clock 28, endpoint 127678256 + 129140163 z. -/
def route1462 : Chain :=
  ⟨⟨2388570130, 2415919104⟩, 28, [], 28⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388570130 2415919104 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 518559 (mod 524288): B = 2389523986 (mod 2415919104), clock 28, endpoint 127729244 + 129140163 z. -/
def route1463 : Chain :=
  ⟨⟨2389523986, 2415919104⟩, 28, [], 28⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389523986 2415919104 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 518676 (mod 524288): B = 2390063122 (mod 2415919104), clock 28, endpoint 127758062 + 129140163 z. -/
def route1464 : Chain :=
  ⟨⟨2390063122, 2415919104⟩, 28, [], 28⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390063122 2415919104 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 518695 (mod 524288): B = 2390150674 (mod 2415919104), clock 28, endpoint 127762742 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨2390150674, 2415919104⟩, 28, [], 28⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390150674 2415919104 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 519007 (mod 524288): B = 2391588370 (mod 2415919104), clock 28, endpoint 127839593 + 129140163 z. -/
def route1466 : Chain :=
  ⟨⟨2391588370, 2415919104⟩, 28, [], 28⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391588370 2415919104 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 519223 (mod 524288): B = 2392583698 (mod 2415919104), clock 28, endpoint 383678390 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨2392583698, 2415919104⟩, 28, [], 28⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392583698 2415919104 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 519284 (mod 524288): B = 2392864786 (mod 2415919104), clock 28, endpoint 127907822 + 129140163 z. -/
def route1468 : Chain :=
  ⟨⟨2392864786, 2415919104⟩, 28, [], 28⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392864786 2415919104 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 519307 (mod 524288): B = 2392970770 (mod 2415919104), clock 28, endpoint 383740460 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨2392970770, 2415919104⟩, 28, [], 28⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392970770 2415919104 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 519513 (mod 524288): B = 2393920018 (mod 2415919104), clock 28, endpoint 42654743 + 43046721 z. -/
def route1470 : Chain :=
  ⟨⟨2393920018, 2415919104⟩, 28, [], 28⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393920018 2415919104 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 519599 (mod 524288): B = 2394316306 (mod 2415919104), clock 28, endpoint 127985411 + 129140163 z. -/
def route1471 : Chain :=
  ⟨⟨2394316306, 2415919104⟩, 28, [], 28⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394316306 2415919104 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 519919 (mod 524288): B = 2395790866 (mod 2415919104), clock 28, endpoint 384192695 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨2395790866, 2415919104⟩, 28, [], 28⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395790866 2415919104 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 519943 (mod 524288): B = 2395901458 (mod 2415919104), clock 28, endpoint 1152631289 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨2395901458, 2415919104⟩, 28, [], 28⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395901458 2415919104 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 520055 (mod 524288): B = 2396417554 (mod 2415919104), clock 28, endpoint 128097731 + 129140163 z. -/
def route1474 : Chain :=
  ⟨⟨2396417554, 2415919104⟩, 28, [], 28⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396417554 2415919104 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 520159 (mod 524288): B = 2396896786 (mod 2415919104), clock 28, endpoint 42707783 + 43046721 z. -/
def route1475 : Chain :=
  ⟨⟨2396896786, 2415919104⟩, 28, [], 28⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396896786 2415919104 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 520379 (mod 524288): B = 2397910546 (mod 2415919104), clock 28, endpoint 42725846 + 43046721 z. -/
def route1476 : Chain :=
  ⟨⟨2397910546, 2415919104⟩, 28, [], 28⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397910546 2415919104 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 521031 (mod 524288): B = 2400914962 (mod 2415919104), clock 28, endpoint 385014404 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨2400914962, 2415919104⟩, 28, [], 28⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400914962 2415919104 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 521073 (mod 524288): B = 2401108498 (mod 2415919104), clock 28, endpoint 128348480 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨2401108498, 2415919104⟩, 28, [], 28⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401108498 2415919104 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 521259 (mod 524288): B = 2401965586 (mod 2415919104), clock 28, endpoint 385182884 + 387420489 z. -/
def route1479 : Chain :=
  ⟨⟨2401965586, 2415919104⟩, 28, [], 28⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401965586 2415919104 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 521344 (mod 524288): B = 2402357266 (mod 2415919104), clock 28, endpoint 128415233 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨2402357266, 2415919104⟩, 28, [], 28⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402357266 2415919104 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 521783 (mod 524288): B = 2404380178 (mod 2415919104), clock 28, endpoint 385570091 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨2404380178, 2415919104⟩, 28, [], 28⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404380178 2415919104 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 522243 (mod 524288): B = 2406499858 (mod 2415919104), clock 28, endpoint 128636669 + 129140163 z. -/
def route1482 : Chain :=
  ⟨⟨2406499858, 2415919104⟩, 28, [], 28⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406499858 2415919104 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 522653 (mod 524288): B = 2408389138 (mod 2415919104), clock 28, endpoint 128737658 + 129140163 z. -/
def route1483 : Chain :=
  ⟨⟨2408389138, 2415919104⟩, 28, [], 28⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408389138 2415919104 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 522839 (mod 524288): B = 2409246226 (mod 2415919104), clock 28, endpoint 386350418 + 387420489 z. -/
def route1484 : Chain :=
  ⟨⟨2409246226, 2415919104⟩, 28, [], 28⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409246226 2415919104 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 522847 (mod 524288): B = 2409283090 (mod 2415919104), clock 28, endpoint 386356331 + 387420489 z. -/
def route1485 : Chain :=
  ⟨⟨2409283090, 2415919104⟩, 28, [], 28⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409283090 2415919104 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 522871 (mod 524288): B = 2409393682 (mod 2415919104), clock 28, endpoint 42930452 + 43046721 z. -/
def route1486 : Chain :=
  ⟨⟨2409393682, 2415919104⟩, 28, [], 28⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409393682 2415919104 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 523547 (mod 524288): B = 2412508690 (mod 2415919104), clock 28, endpoint 42985955 + 43046721 z. -/
def route1487 : Chain :=
  ⟨⟨2412508690, 2415919104⟩, 28, [], 28⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412508690 2415919104 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 523591 (mod 524288): B = 2412711442 (mod 2415919104), clock 28, endpoint 386906105 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨2412711442, 2415919104⟩, 28, [], 28⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412711442 2415919104 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 523915 (mod 524288): B = 2414204434 (mod 2415919104), clock 28, endpoint 387145523 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨2414204434, 2415919104⟩, 28, [], 28⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2414204434 2415919104 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 524215 (mod 524288): B = 2415586834 (mod 2415919104), clock 28, endpoint 1162101620 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨2415586834, 2415919104⟩, 28, [], 28⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415586834 2415919104 :=
  path (face J) hinv route1490 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth19
