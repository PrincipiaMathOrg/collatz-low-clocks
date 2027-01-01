import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 19: 1469 of 1469 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(through UnifiedMergedRow8Depth18 n-1a7a7d931a); these are minimal
equal-clock merged classes at depth 19, excluding largest subclasses:
n = 170, 189, 346, 1058, 1239, 1379, 1655, 1938, 2149, 2333, 2398, 2542, 2627, 2830, 3389, 3607, 3610, 3719, 4042, 4090, 5117, 5589, 5751, 5957, 6034, 6309, 6450, 6747, 7011, 7111, 7518, 7587, 7622, 8139, 9341, 9390, 9622, 9842, 9994, 11054, 11250, 11621, 12059, 12158, 12235, 12338, 12427, 12614, 13751, 14042, 14166, 14245, 14317, 14599, 14727, 14731, 14965, 15050, 15069, 15274, 15282, 15427, 15434, 16007, 16021, 16167, 16613, 17242, 17895, 18165, 19018, 19350, 19354, 19399, 21333, 22237, 22909, 22974, 23867, 25386, 26290, 26461, 27070, 27491, 27619, 27847, 28251, 28554, 28951, 29127, 29782, 30578, 30951, 32010, 32170, 32254, 32791, 33374, 33463, 33594, 33815, 33946, 34075, 34443, 34909, 34966, 35331, 35566, 35877, 35925, 36082, 36261, 36314, 36739, 38019, 38075, 38775, 38806, 38903, 39197, 39427, 39611, 39778, 39942, 39997, 40901, 40925, 41957, 42490, 42866, 42902, 43197, 43931, 44173, 44747, 44925, 44954, 45130, 45374, 46365, 46429, 46862, 46907, 46933, 47373, 47751, 47799, 48306, 50482, 50853, 52093, 52146, 53131, 53213, 53310, 53367, 53758, 53831, 53874, 53966, 54427, 56317, 56419, 57050, 57954, 58759, 58778, 58826, 59101, 59314, 59901, 60421, 60757, 60791, 61827, 61835, 61861, 62011, 62026, 62045, 62254, 62266, 62717, 62846, 63230, 63491, 63629, 63671, 64658, 64829, 65034, 65422, 65790, 65946, 66162, 66878, 67299, 67703, 67725, 67925, 68154, 68279, 68650, 68707, 68878, 69095, 69383, 70238, 70757, 70962, 71146, 71302, 71978, 72323, 72346, 72570, 72958, 73053, 73110, 73706, 74325, 74443, 75685, 77038, 77714, 78682, 78846, 79066, 79235, 79550, 80410, 80645, 80731, 80874, 81098, 81102, 81358, 81762, 82389, 82758, 82853, 83014, 83227, 83331, 83575, 83590, 84422, 85061, 86499, 87365, 87730, 87866, 87902, 88069, 88183, 88957, 89253, 89477, 89846, 90302, 90683, 90978, 91149, 91966, 92165, 92474, 93118, 93610, 94155, 94670, 94765, 94898, 95069, 95162, 95794, 96710, 97027, 97086, 97150, 97245, 97454, 97559, 97818, 98453, 98542, 98750, 98909, 99163, 99446, 99797, 99966, 100094, 100119, 100594, 101206, 101834, 101902, 102077, 102426, 102535, 102715, 103111, 103610, 103863, 104195, 104202, 104405, 104637, 104666, 104842, 105002, 105518, 106051, 106077, 107069, 107099, 107463, 107511, 107798, 107962, 108010, 108014, 108846, 108950, 109381, 109829, 110071, 110266, 110347, 110574, 111650, 111805, 112567, 112766, 112899, 113415, 113543, 114231, 114582, 115858, 116355, 116618, 117051, 117725, 117742, 117966, 118039, 118490, 118557, 118918, 119109, 120517, 121347, 122083, 122439, 122627, 122653, 123333, 123466, 123630, 123762, 123774, 123850, 124043, 125134, 125658, 126347, 127173, 127266, 127637, 127991, 128854, 128995, 129546, 129723, 129975, 130565, 130858, 130947, 131139, 131397, 131762, 132983, 133091, 133726, 134071, 134429, 134493, 134550, 134698, 134970, 135431, 135479, 135674, 137386, 137477, 138298, 138427, 138531, 138941, 139066, 139405, 139575, 140091, 140402, 141070, 141349, 141486, 141573, 141661, 141710, 141870, 142010, 142557, 143399, 143591, 144173, 144878, 144922, 145291, 145431, 146173, 146901, 147227, 147378, 147398, 147693, 149298, 149374, 149450, 149630, 149850, 150261, 150373, 151043, 151210, 151739, 151834, 152726, 153170, 153189, 153355, 153486, 153570, 153573, 153813, 154226, 154298, 154311, 155019, 155578, 156827, 157029, 157239, 157866, 158013, 158413, 158523, 158910, 158917, 160306, 160535, 161155, 161786, 162247, 163198, 163274, 164501, 164555, 164778, 165095, 165447, 165466, 165530, 166115, 166243, 166414, 166459, 166778, 167509, 167722, 167726, 168455, 168558, 169202, 169469, 169798, 169918, 169982, 170301, 170442, 170446, 170487, 171133, 171205, 171555, 171566, 172413, 173093, 173255, 174085, 174542, 175139, 175198, 176109, 176474, 177082, 177138, 177470, 178450, 178525, 178693, 179099, 179213, 180379, 180402, 180707, 182039, 182043, 182086, 182151, 182437, 183685, 184154, 185214, 185531, 185750, 186571, 186682, 187127, 187149, 187330, 188131, 188555, 188773, 188957, 190181, 190205, 190354, 190498, 191402, 191642, 191991, 192311, 193159, 193621, 194141, 194309, 194634, 195043, 195166, 195303, 195994, 196061, 196634, 197319, 197579, 197693, 197973, 198021, 198106, 198597, 198613, 199082, 199515, 200989, 201018, 201061, 201074, 201274, 201783, 202330, 202334, 202493, 202590, 202631, 203589, 203781, 204427, 204590, 205255, 205338, 206851, 207069, 207317, 207534, 207547, 207623, 208518, 208549, 208645, 210250, 210563, 210758, 210915, 211390, 211858, 211895, 212007, 212210, 212221, 212293, 212901, 213178, 213198, 213342, 213882, 213938, 214010, 214766, 215013, 215523, 215898, 215902, 216890, 217925, 218381, 218501, 218629, 219390, 221251, 221258, 221495, 221498, 221626, 222333, 223363, 223493, 225330, 226298, 226338, 226842, 226887, 227165, 227222, 227271, 227306, 227309, 227459, 227483, 228453, 228821, 228914, 228938, 229490, 229691, 229955, 230085, 230795, 230826, 232190, 232219, 232342, 232894, 232967, 234093, 234566, 234587, 234851, 235194, 236090, 236518, 236850, 236925, 237090, 237150, 237411, 237914, 237962, 237963, 238139, 238405, 238866, 239922, 240106, 241155, 241162, 241853, 241863, 242066, 242379, 242890, 243198, 243467, 243738, 243866, 244082, 245082, 245431, 245717, 245845, 246366, 246918, 247114, 247363, 248178, 248411, 249306, 249859, 250286, 250298, 250635, 250821, 251206, 251459, 252045, 252101, 252189, 252477, 252842, 252871, 252890, 252909, 252997, 253189, 254723, 255026, 255331, 255706, 256055, 256154, 256259, 256629, 256743, 257005, 257165, 257253, 257533, 257591, 257605, 257982, 258133, 258198, 258875, 259941, 260010, 260323, 260378, 260682, 260701, 260773, 261143, 261767, 262357, 263109, 263174, 263447, 263774, 264174, 264234, 264326, 264973, 265138, 265274, 265335, 266315, 266695, 269054, 270330, 270866, 271922, 272006, 272093, 272666, 272682, 272771, 273061, 273101, 273399, 273650, 273863, 273901, 274030, 274034, 274645, 274830, 275083, 275270, 275677, 275898, 276222, 276867, 276970, 276974, 277770, 278030, 278698, 279450, 279758, 280263, 280506, 280615, 280677, 280970, 281429, 281946, 281957, 282502, 282618, 282698, 283613, 284138, 284202, 284571, 285126, 285463, 286685, 287150, 287982, 288626, 289866, 290550, 290557, 290686, 290986, 291006, 291678, 291895, 292158, 292965, 293062, 293486, 293510, 293893, 294090, 295191, 295415, 295774, 295802, 296357, 296395, 296509, 296826, 296874, 296973, 297147, 297563, 297582, 297674, 297675, 297731, 297827, 298054, 298098, 299063, 299634, 299818, 300101, 300186, 300490, 300766, 301102, 301242, 301565, 301789, 301949, 302078, 302165, 302475, 302602, 302910, 303506, 304197, 304695, 305143, 305470, 305533, 305797, 306551, 306606, 306630, 307141, 307479, 308197, 308402, 308606, 308794, 309379, 309550, 309574, 310347, 310702, 310826, 311422, 311678, 311730, 311901, 312474, 313838, 314362, 314453, 314467, 314638, 315069, 316599, 316699, 317093, 317431, 317838, 318149, 318525, 318598, 318685, 318814, 318979, 319067, 319331, 319429, 320005, 320485, 321006, 321070, 321291, 321483, 321851, 321862, 322597, 323002, 323482, 323511, 323698, 324101, 325461, 325658, 325701, 326682, 326730, 327098, 327607, 327637, 328661, 329246, 329283, 329381, 330727, 330958, 331645, 331718, 331979, 332343, 332359, 332538, 332842, 333362, 334295, 334371, 334517, 335018, 335341, 335707, 335770, 336503, 336682, 336686, 336997, 337749, 338270, 338615, 338891, 338942, 339075, 339162, 339470, 339850, 339971, 340389, 341383, 342366, 342410, 342987, 343301, 343527, 343850, 344199, 344218, 344469, 344583, 344754, 344823, 344842, 345274, 345341, 345498, 346011, 346197, 346381, 346862, 347139, 347477, 347694, 347787, 347877, 348005, 348039, 348414, 348541, 349118, 349158, 349285, 349578, 350534, 351173, 351549, 351813, 352318, 352510, 352677, 353883, 354535, 355165, 355498, 356199, 356330, 357510, 357661, 358493, 358519, 358550, 358787, 358862, 360221, 360426, 361093, 361125, 361563, 361659, 362181, 362395, 362405, 362458, 362622, 363526, 363789, 364090, 364103, 364122, 364286, 364379, 364727, 365402, 365410, 365894, 366998, 367259, 367389, 367613, 368126, 369262, 369326, 369710, 369719, 370107, 370610, 372202, 372222, 372266, 372619, 373447, 373507, 373550, 373623, 374275, 374450, 374714, 374918, 376011, 376714, 376718, 377138, 377157, 377490, 377493, 377531, 377550, 377714, 378310, 378426, 379014, 379122, 379278, 379434, 379671, 379783, 380125, 380330, 380343, 380366, 380391, 380718, 380997, 381029, 381077, 381191, 381246, 381710, 382021, 383194, 383643, 383726, 383946, 384370, 384631, 384773, 385342, 386022, 386446, 387109, 388034, 388349, 388375, 389050, 389259, 389623, 389626, 390290, 390603, 390717, 390795, 390962, 391038, 391357, 391517, 392037, 392071, 392675, 393198, 394007, 394525, 394679, 395067, 395482, 395786, 397294, 397618, 398091, 398327, 399131, 399415, 399559, 400058, 400739, 401298, 401413, 401925, 402274, 402445, 402661, 402962, 403133, 403607, 403911, 403959, 404315, 404530, 404663, 404922, 405210, 405957, 406023, 406642, 407242, 407474, 408074, 408382, 408906, 409070, 409134, 409527, 409530, 409981, 410186, 410365, 410866, 411469, 412910, 413582, 414046, 414114, 414487, 414790, 415322, 416061, 416298, 416302, 416803, 416965, 417006, 417051, 417222, 417373, 417795, 418061, 418930, 419006, 419463, 419482, 420526, 420811, 421213, 421461, 421927, 422327, 422334, 422755, 423739, 423834, 423901, 423998, 424110, 424439, 424567, 425015, 425813, 426730, 426822, 426982, 427154, 427838, 427862, 427978, 428421, 428766, 429079, 429187, 429851, 429914, 430411, 430846, 430874, 431154, 431418, 431914, 431934, 432483, 432654, 432853, 433687, 433834, 433891, 434797, 435466, 435813, 435965, 436389, 436430, 437725, 437794, 438166, 438270, 438667, 438762, 438810, 438834, 440085, 440266, 440741, 440789, 440826, 440899, 443902, 444218, 444381, 444771, 444842, 444942, 444995, 445187, 445765, 445822, 445987, 446322, 446519, 446693, 446821, 447639, 447766, 448187, 448263, 448325, 448823, 449789, 449994, 450238, 450522, 450821, 450951, 451203, 451293, 451783, 451981, 453166, 453367, 454237, 455717, 456957, 456973, 459078, 459290, 459770, 460106, 461269, 461635, 461723, 462211, 462910, 462989, 463543, 463675, 463843, 464071, 464247, 464938, 465655, 466245, 466758, 468666, 468709, 468782, 470219, 470578, 470682, 471190, 471687, 471922, 471934, 472163, 472198, 472334, 472661, 472967, 473294, 473733, 474381, 474698, 474806, 475630, 476166, 476183, 477470, 477917, 478477, 478618, 479463, 479626, 480094, 480279, 480597, 480907, 481149, 481214, 481902, 482046, 482851, 483019, 483054, 483447, 483546, 483559, 483834, 483975, 485382, 485573, 485597, 485859, 486626, 486797, 487022, 487115, 487367, 487589, 488686, 488837, 489146, 489150, 489611, 489626, 489962, 490250, 490958, 491275, 491494, 491605, 491834, 492187, 492594, 493637, 494554, 494573, 494595, 494938, 495022, 495306, 495525, 495734, 496581, 496765, 497046, 497731, 498474, 498522, 498725, 498782, 499003, 499207, 499542, 499595, 499762, 499826, 500142, 500963, 501598, 501733, 501741, 501783, 501806, 502797, 502923, 503387, 503462, 503614, 503986, 506039, 506053, 506533, 507011, 507773, 508103, 508741, 508811, 509699, 509866, 510135, 510341, 511395, 511495, 511835, 511971, 512067, 512434, 512951, 513338, 513421, 513450, 513607, 513690, 513821, 515058, 515070, 515429, 515453, 515669, 516494, 516963, 517341, 518078, 518426, 518450, 519031, 520391, 520405, 520762, 520891, 521386, 521626, 522279, 522555, 523605, 523954, 524214 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 1469 classes together are
1469/524288 of row parameter, pairwise disjoint, disjoint from
depth <= 18 classes and from vadymshvydun's landed largest row-8
class `n = 0 (mod 4)`; the 0 further depth-19 minimal
classes n = none (mod 524288) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth19
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 170 (mod 524288): B = 25087762 (mod 77309411328), clock 33, endpoint 125723 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨25087762, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25087762 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 189 (mod 524288): B = 27889426 (mod 77309411328), clock 33, endpoint 139763 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨27889426, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27889426 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 346 (mod 524288): B = 51040018 (mod 77309411328), clock 33, endpoint 767333 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨51040018, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51040018 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1058 (mod 524288): B = 156028690 (mod 77309411328), clock 33, endpoint 86879 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨156028690, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156028690 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1239 (mod 524288): B = 182718226 (mod 77309411328), clock 33, endpoint 305219 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨182718226, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182718226 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1379 (mod 524288): B = 203362066 (mod 77309411328), clock 33, endpoint 9171974 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨203362066, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203362066 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1655 (mod 524288): B = 244059922 (mod 77309411328), clock 33, endpoint 11007515 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨244059922, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244059922 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1938 (mod 524288): B = 285789970 (mod 77309411328), clock 33, endpoint 1432181 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨285789970, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285789970 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2149 (mod 524288): B = 316903186 (mod 77309411328), clock 33, endpoint 1588097 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨316903186, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316903186 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2333 (mod 524288): B = 344035090 (mod 77309411328), clock 33, endpoint 574688 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨344035090, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344035090 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2398 (mod 524288): B = 353619730 (mod 77309411328), clock 33, endpoint 590699 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨353619730, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353619730 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2542 (mod 524288): B = 374853394 (mod 77309411328), clock 33, endpoint 626168 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨374853394, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374853394 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2627 (mod 524288): B = 387387154 (mod 77309411328), clock 33, endpoint 5823938 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨387387154, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387387154 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2830 (mod 524288): B = 417320722 (mod 77309411328), clock 33, endpoint 508190456 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨417320722, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417320722 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3389 (mod 524288): B = 499748626 (mod 77309411328), clock 33, endpoint 834797 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨499748626, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499748626 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3607 (mod 524288): B = 531894034 (mod 77309411328), clock 33, endpoint 7996439 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨531894034, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531894034 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3610 (mod 524288): B = 532336402 (mod 77309411328), clock 33, endpoint 8003090 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨532336402, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532336402 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3719 (mod 524288): B = 548409106 (mod 77309411328), clock 33, endpoint 2748242 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨548409106, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548409106 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4042 (mod 524288): B = 596037394 (mod 77309411328), clock 33, endpoint 2986922 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨596037394, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596037394 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4090 (mod 524288): B = 603115282 (mod 77309411328), clock 33, endpoint 3022391 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨603115282, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603115282 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5117 (mod 524288): B = 754552594 (mod 77309411328), clock 33, endpoint 3781289 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨754552594, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754552594 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5589 (mod 524288): B = 824151826 (mod 77309411328), clock 33, endpoint 12390212 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨824151826, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824151826 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5751 (mod 524288): B = 848039698 (mod 77309411328), clock 33, endpoint 114744053 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨848039698, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848039698 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5957 (mod 524288): B = 878415634 (mod 77309411328), clock 33, endpoint 13206008 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨878415634, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878415634 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6034 (mod 524288): B = 889769746 (mod 77309411328), clock 33, endpoint 495434 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨889769746, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889769746 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6309 (mod 524288): B = 930320146 (mod 77309411328), clock 33, endpoint 13986335 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨930320146, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930320146 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6450 (mod 524288): B = 951111442 (mod 77309411328), clock 33, endpoint 42896729 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨951111442, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951111442 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6747 (mod 524288): B = 994905874 (mod 77309411328), clock 33, endpoint 1211542049 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨994905874, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994905874 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7011 (mod 524288): B = 1033834258 (mod 77309411328), clock 33, endpoint 5180852 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨1033834258, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033834258 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7111 (mod 524288): B = 1048579858 (mod 77309411328), clock 33, endpoint 15764240 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨1048579858, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048579858 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7518 (mod 524288): B = 1108594450 (mod 77309411328), clock 33, endpoint 1851833 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨1108594450, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108594450 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7587 (mod 524288): B = 1118768914 (mod 77309411328), clock 33, endpoint 16819454 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨1118768914, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118768914 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7622 (mod 524288): B = 1123929874 (mod 77309411328), clock 33, endpoint 625817 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨1123929874, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123929874 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8139 (mod 524288): B = 1200164626 (mod 77309411328), clock 33, endpoint 18043148 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨1200164626, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200164626 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 9341 (mod 524288): B = 1377406738 (mod 77309411328), clock 33, endpoint 6902597 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨1377406738, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377406738 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9390 (mod 524288): B = 1384632082 (mod 77309411328), clock 33, endpoint 562043144 + 31381059609 z. -/
def route35 : Chain :=
  ⟨⟨1384632082, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384632082 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9622 (mod 524288): B = 1418841874 (mod 77309411328), clock 33, endpoint 21330722 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨1418841874, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418841874 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9842 (mod 524288): B = 1451282194 (mod 77309411328), clock 33, endpoint 196365809 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨1451282194, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451282194 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9994 (mod 524288): B = 1473695506 (mod 77309411328), clock 33, endpoint 22155383 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨1473695506, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473695506 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 11054 (mod 524288): B = 1629998866 (mod 77309411328), clock 33, endpoint 8168411 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨1629998866, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629998866 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 11250 (mod 524288): B = 1658900242 (mod 77309411328), clock 33, endpoint 24939731 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨1658900242, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658900242 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 11621 (mod 524288): B = 1713606418 (mod 77309411328), clock 33, endpoint 25762178 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨1713606418, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713606418 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12059 (mod 524288): B = 1778192146 (mod 77309411328), clock 33, endpoint 721795097 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨1778192146, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778192146 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12158 (mod 524288): B = 1792790290 (mod 77309411328), clock 33, endpoint 8984207 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨1792790290, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792790290 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 12235 (mod 524288): B = 1804144402 (mod 77309411328), clock 33, endpoint 81369947 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨1804144402, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804144402 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 12338 (mod 524288): B = 1819332370 (mod 77309411328), clock 33, endpoint 9117218 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨1819332370, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819332370 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 12427 (mod 524288): B = 1832455954 (mod 77309411328), clock 33, endpoint 247940534 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨1832455954, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832455954 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 12614 (mod 524288): B = 1860030226 (mod 77309411328), clock 33, endpoint 1035686 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨1860030226, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860030226 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 13751 (mod 524288): B = 2027687698 (mod 77309411328), clock 33, endpoint 91452125 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨2027687698, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027687698 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14042 (mod 524288): B = 2070597394 (mod 77309411328), clock 33, endpoint 10376381 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨2070597394, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070597394 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 14166 (mod 524288): B = 2088881938 (mod 77309411328), clock 33, endpoint 3489338 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨2088881938, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088881938 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 14245 (mod 524288): B = 2100530962 (mod 77309411328), clock 33, endpoint 3508796 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨2100530962, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100530962 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14317 (mod 524288): B = 2111147794 (mod 77309411328), clock 33, endpoint 10579592 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨2111147794, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111147794 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14599 (mod 524288): B = 2152730386 (mod 77309411328), clock 33, endpoint 32363921 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨2152730386, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152730386 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 14727 (mod 524288): B = 2171604754 (mod 77309411328), clock 33, endpoint 10882559 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨2171604754, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171604754 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 14731 (mod 524288): B = 2172194578 (mod 77309411328), clock 33, endpoint 97969628 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨2172194578, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172194578 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 14965 (mod 524288): B = 2206699282 (mod 77309411328), clock 33, endpoint 11058428 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨2206699282, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206699282 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 15050 (mod 524288): B = 2219233042 (mod 77309411328), clock 33, endpoint 11121239 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨2219233042, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219233042 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 15069 (mod 524288): B = 2222034706 (mod 77309411328), clock 33, endpoint 11135279 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨2222034706, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222034706 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 15274 (mod 524288): B = 2252263186 (mod 77309411328), clock 33, endpoint 33860288 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨2252263186, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252263186 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 15282 (mod 524288): B = 2253442834 (mod 77309411328), clock 33, endpoint 3764225 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨2253442834, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253442834 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 15427 (mod 524288): B = 2274823954 (mod 77309411328), clock 33, endpoint 34199462 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨2274823954, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274823954 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 15434 (mod 524288): B = 2275856146 (mod 77309411328), clock 33, endpoint 3801665 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨2275856146, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275856146 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 16007 (mod 524288): B = 2360348434 (mod 77309411328), clock 33, endpoint 35485229 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨2360348434, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360348434 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 16021 (mod 524288): B = 2362412818 (mod 77309411328), clock 33, endpoint 11838755 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨2362412818, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362412818 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 16167 (mod 524288): B = 2383941394 (mod 77309411328), clock 33, endpoint 3982214 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨2383941394, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383941394 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 16613 (mod 524288): B = 2449706770 (mod 77309411328), clock 33, endpoint 36828632 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨2449706770, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449706770 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 17242 (mod 524288): B = 2542456594 (mod 77309411328), clock 33, endpoint 4247003 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨2542456594, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542456594 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 17895 (mod 524288): B = 2638745362 (mod 77309411328), clock 33, endpoint 13223540 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨2638745362, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638745362 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 18165 (mod 524288): B = 2678558482 (mod 77309411328), clock 33, endpoint 4474352 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨2678558482, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2678558482 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 19018 (mod 524288): B = 2804338450 (mod 77309411328), clock 33, endpoint 14053376 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨2804338450, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804338450 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 19350 (mod 524288): B = 2853293842 (mod 77309411328), clock 33, endpoint 14298707 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨2853293842, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853293842 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 19354 (mod 524288): B = 2853883666 (mod 77309411328), clock 33, endpoint 4767221 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨2853883666, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853883666 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 19399 (mod 524288): B = 2860519186 (mod 77309411328), clock 33, endpoint 129014228 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨2860519186, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860519186 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 21333 (mod 524288): B = 3145699090 (mod 77309411328), clock 33, endpoint 5254679 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨3145699090, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145699090 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 22237 (mod 524288): B = 3278999314 (mod 77309411328), clock 33, endpoint 5477348 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨3278999314, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3278999314 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 22909 (mod 524288): B = 3378089746 (mod 77309411328), clock 33, endpoint 16928615 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨3378089746, 77309411328⟩, 33, [], 33⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378089746 77309411328 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 22974 (mod 524288): B = 3387674386 (mod 77309411328), clock 33, endpoint 16976648 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨3387674386, 77309411328⟩, 33, [], 33⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3387674386 77309411328 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 23867 (mod 524288): B = 3519352594 (mod 77309411328), clock 33, endpoint 1428558464 + 31381059609 z. -/
def route78 : Chain :=
  ⟨⟨3519352594, 77309411328⟩, 33, [], 33⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519352594 77309411328 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 25386 (mod 524288): B = 3743338258 (mod 77309411328), clock 33, endpoint 6252995 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨3743338258, 77309411328⟩, 33, [], 33⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3743338258 77309411328 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 26290 (mod 524288): B = 3876638482 (mod 77309411328), clock 33, endpoint 6475664 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨3876638482, 77309411328⟩, 33, [], 33⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3876638482 77309411328 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 26461 (mod 524288): B = 3901853458 (mod 77309411328), clock 33, endpoint 6517784 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨3901853458, 77309411328⟩, 33, [], 33⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3901853458 77309411328 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 27070 (mod 524288): B = 3991654162 (mod 77309411328), clock 33, endpoint 2222597 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨3991654162, 77309411328⟩, 33, [], 33⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3991654162 77309411328 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 27491 (mod 524288): B = 4053733138 (mod 77309411328), clock 33, endpoint 60943394 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨4053733138, 77309411328⟩, 33, [], 33⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053733138 77309411328 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 27619 (mod 524288): B = 4072607506 (mod 77309411328), clock 33, endpoint 20409050 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨4072607506, 77309411328⟩, 33, [], 33⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072607506 77309411328 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 27847 (mod 524288): B = 4106227474 (mod 77309411328), clock 33, endpoint 20577530 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨4106227474, 77309411328⟩, 33, [], 33⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106227474 77309411328 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 28251 (mod 524288): B = 4165799698 (mod 77309411328), clock 33, endpoint 1690961123 + 31381059609 z. -/
def route86 : Chain :=
  ⟨⟨4165799698, 77309411328⟩, 33, [], 33⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4165799698 77309411328 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 28554 (mod 524288): B = 4210478866 (mod 77309411328), clock 33, endpoint 7033322 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨4210478866, 77309411328⟩, 33, [], 33⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210478866 77309411328 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 28951 (mod 524288): B = 4269018898 (mod 77309411328), clock 33, endpoint 21393326 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨4269018898, 77309411328⟩, 33, [], 33⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4269018898 77309411328 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 29127 (mod 524288): B = 4294971154 (mod 77309411328), clock 33, endpoint 64570142 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨4294971154, 77309411328⟩, 33, [], 33⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294971154 77309411328 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 29782 (mod 524288): B = 4391554834 (mod 77309411328), clock 33, endpoint 2445266 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨4391554834, 77309411328⟩, 33, [], 33⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391554834 77309411328 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 30578 (mod 524288): B = 4508929810 (mod 77309411328), clock 33, endpoint 22595591 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨4508929810, 77309411328⟩, 33, [], 33⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508929810 77309411328 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 30951 (mod 524288): B = 4563930898 (mod 77309411328), clock 33, endpoint 7623740 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨4563930898, 77309411328⟩, 33, [], 33⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4563930898 77309411328 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 32010 (mod 524288): B = 4720086802 (mod 77309411328), clock 33, endpoint 70961285 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨4720086802, 77309411328⟩, 33, [], 33⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720086802 77309411328 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 32170 (mod 524288): B = 4743679762 (mod 77309411328), clock 33, endpoint 7923998 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨4743679762, 77309411328⟩, 33, [], 33⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743679762 77309411328 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 32254 (mod 524288): B = 4756066066 (mod 77309411328), clock 33, endpoint 7944689 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨4756066066, 77309411328⟩, 33, [], 33⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4756066066 77309411328 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 32791 (mod 524288): B = 4835249938 (mod 77309411328), clock 33, endpoint 218077901 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨4835249938, 77309411328⟩, 33, [], 33⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4835249938 77309411328 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 33374 (mod 524288): B = 4921216786 (mod 77309411328), clock 33, endpoint 24661685 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨4921216786, 77309411328⟩, 33, [], 33⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921216786 77309411328 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 33463 (mod 524288): B = 4934340370 (mod 77309411328), clock 33, endpoint 74182349 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨4934340370, 77309411328⟩, 33, [], 33⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934340370 77309411328 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 33594 (mod 524288): B = 4953657106 (mod 77309411328), clock 33, endpoint 24824252 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨4953657106, 77309411328⟩, 33, [], 33⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4953657106 77309411328 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 33815 (mod 524288): B = 4986244882 (mod 77309411328), clock 33, endpoint 74962676 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨4986244882, 77309411328⟩, 33, [], 33⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986244882 77309411328 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 33946 (mod 524288): B = 5005561618 (mod 77309411328), clock 33, endpoint 25084361 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨5005561618, 77309411328⟩, 33, [], 33⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005561618 77309411328 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 34075 (mod 524288): B = 5024583442 (mod 77309411328), clock 33, endpoint 679851479 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨5024583442, 77309411328⟩, 33, [], 33⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024583442 77309411328 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 34443 (mod 524288): B = 5078847250 (mod 77309411328), clock 33, endpoint 76354850 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨5078847250, 77309411328⟩, 33, [], 33⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078847250 77309411328 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 34909 (mod 524288): B = 5147561746 (mod 77309411328), clock 33, endpoint 8598656 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨5147561746, 77309411328⟩, 33, [], 33⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147561746 77309411328 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 34966 (mod 524288): B = 5155966738 (mod 77309411328), clock 33, endpoint 8612696 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨5155966738, 77309411328⟩, 33, [], 33⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5155966738 77309411328 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 35331 (mod 524288): B = 5209788178 (mod 77309411328), clock 33, endpoint 78323402 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨5209788178, 77309411328⟩, 33, [], 33⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209788178 77309411328 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 35566 (mod 524288): B = 5244440338 (mod 77309411328), clock 33, endpoint 8760485 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨5244440338, 77309411328⟩, 33, [], 33⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244440338 77309411328 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 35877 (mod 524288): B = 5290299154 (mod 77309411328), clock 33, endpoint 26511266 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨5290299154, 77309411328⟩, 33, [], 33⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290299154 77309411328 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 35925 (mod 524288): B = 5297377042 (mod 77309411328), clock 33, endpoint 26546735 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨5297377042, 77309411328⟩, 33, [], 33⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5297377042 77309411328 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 36082 (mod 524288): B = 5320527634 (mod 77309411328), clock 33, endpoint 79988249 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨5320527634, 77309411328⟩, 33, [], 33⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5320527634 77309411328 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 36261 (mod 524288): B = 5346922258 (mod 77309411328), clock 33, endpoint 8931674 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨5346922258, 77309411328⟩, 33, [], 33⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346922258 77309411328 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 36314 (mod 524288): B = 5354737426 (mod 77309411328), clock 33, endpoint 26834186 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨5354737426, 77309411328⟩, 33, [], 33⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354737426 77309411328 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 36739 (mod 524288): B = 5417406226 (mod 77309411328), clock 33, endpoint 81444710 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨5417406226, 77309411328⟩, 33, [], 33⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5417406226 77309411328 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 38019 (mod 524288): B = 5606149906 (mod 77309411328), clock 33, endpoint 2275621067 + 31381059609 z. -/
def route114 : Chain :=
  ⟨⟨5606149906, 77309411328⟩, 33, [], 33⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606149906 77309411328 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 38075 (mod 524288): B = 5614407442 (mod 77309411328), clock 33, endpoint 253219214 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨5614407442, 77309411328⟩, 33, [], 33⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614407442 77309411328 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 38775 (mod 524288): B = 5717626642 (mod 77309411328), clock 33, endpoint 85958192 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨5717626642, 77309411328⟩, 33, [], 33⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717626642 77309411328 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 38806 (mod 524288): B = 5722197778 (mod 77309411328), clock 33, endpoint 28675640 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨5722197778, 77309411328⟩, 33, [], 33⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722197778 77309411328 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 38903 (mod 524288): B = 5736501010 (mod 77309411328), clock 33, endpoint 28747316 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨5736501010, 77309411328⟩, 33, [], 33⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5736501010 77309411328 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 39197 (mod 524288): B = 5779853074 (mod 77309411328), clock 33, endpoint 28964567 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨5779853074, 77309411328⟩, 33, [], 33⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5779853074 77309411328 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 39427 (mod 524288): B = 5813767954 (mod 77309411328), clock 33, endpoint 262210709 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨5813767954, 77309411328⟩, 33, [], 33⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813767954 77309411328 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 39611 (mod 524288): B = 5840899858 (mod 77309411328), clock 33, endpoint 263434403 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨5840899858, 77309411328⟩, 33, [], 33⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5840899858 77309411328 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 39778 (mod 524288): B = 5865525010 (mod 77309411328), clock 33, endpoint 29393894 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨5865525010, 77309411328⟩, 33, [], 33⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865525010 77309411328 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 39942 (mod 524288): B = 5889707794 (mod 77309411328), clock 33, endpoint 9838361 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨5889707794, 77309411328⟩, 33, [], 33⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889707794 77309411328 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 39997 (mod 524288): B = 5897817874 (mod 77309411328), clock 33, endpoint 29555723 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨5897817874, 77309411328⟩, 33, [], 33⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897817874 77309411328 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 40901 (mod 524288): B = 6031118098 (mod 77309411328), clock 33, endpoint 30223730 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨6031118098, 77309411328⟩, 33, [], 33⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6031118098 77309411328 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 40925 (mod 524288): B = 6034657042 (mod 77309411328), clock 33, endpoint 90724394 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨6034657042, 77309411328⟩, 33, [], 33⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034657042 77309411328 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 41957 (mod 524288): B = 6186831634 (mod 77309411328), clock 33, endpoint 31004057 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨6186831634, 77309411328⟩, 33, [], 33⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6186831634 77309411328 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 42490 (mod 524288): B = 6265425682 (mod 77309411328), clock 33, endpoint 31397915 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨6265425682, 77309411328⟩, 33, [], 33⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265425682 77309411328 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 42866 (mod 524288): B = 6320869138 (mod 77309411328), clock 33, endpoint 95027276 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨6320869138, 77309411328⟩, 33, [], 33⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6320869138 77309411328 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 42902 (mod 524288): B = 6326177554 (mod 77309411328), clock 33, endpoint 3522485 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨6326177554, 77309411328⟩, 33, [], 33⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326177554 77309411328 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 43197 (mod 524288): B = 6369677074 (mod 77309411328), clock 33, endpoint 10640117 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨6369677074, 77309411328⟩, 33, [], 33⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6369677074 77309411328 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 43931 (mod 524288): B = 6477909778 (mod 77309411328), clock 33, endpoint 2629481582 + 31381059609 z. -/
def route132 : Chain :=
  ⟨⟨6477909778, 77309411328⟩, 33, [], 33⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6477909778 77309411328 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 44173 (mod 524288): B = 6513594130 (mod 77309411328), clock 33, endpoint 32641562 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨6513594130, 77309411328⟩, 33, [], 33⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6513594130 77309411328 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 44747 (mod 524288): B = 6598233874 (mod 77309411328), clock 33, endpoint 99197147 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨6598233874, 77309411328⟩, 33, [], 33⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6598233874 77309411328 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 44925 (mod 524288): B = 6624481042 (mod 77309411328), clock 33, endpoint 33197249 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨6624481042, 77309411328⟩, 33, [], 33⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6624481042 77309411328 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 44954 (mod 524288): B = 6628757266 (mod 77309411328), clock 33, endpoint 33218678 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨6628757266, 77309411328⟩, 33, [], 33⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6628757266 77309411328 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 45130 (mod 524288): B = 6654709522 (mod 77309411328), clock 33, endpoint 100046198 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨6654709522, 77309411328⟩, 33, [], 33⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654709522 77309411328 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 45374 (mod 524288): B = 6690688786 (mod 77309411328), clock 33, endpoint 11176346 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨6690688786, 77309411328⟩, 33, [], 33⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6690688786 77309411328 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 46365 (mod 524288): B = 6836817682 (mod 77309411328), clock 33, endpoint 11420444 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨6836817682, 77309411328⟩, 33, [], 33⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6836817682 77309411328 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 46429 (mod 524288): B = 6846254866 (mod 77309411328), clock 33, endpoint 308777609 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨6846254866, 77309411328⟩, 33, [], 33⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6846254866 77309411328 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 46862 (mod 524288): B = 6910103314 (mod 77309411328), clock 33, endpoint 103885760 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨6910103314, 77309411328⟩, 33, [], 33⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910103314 77309411328 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 46907 (mod 524288): B = 6916738834 (mod 77309411328), clock 33, endpoint 935869646 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨6916738834, 77309411328⟩, 33, [], 33⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6916738834 77309411328 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 46933 (mod 524288): B = 6920572690 (mod 77309411328), clock 33, endpoint 34681052 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨6920572690, 77309411328⟩, 33, [], 33⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6920572690 77309411328 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 47373 (mod 524288): B = 6985453330 (mod 77309411328), clock 33, endpoint 3889577 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨6985453330, 77309411328⟩, 33, [], 33⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6985453330 77309411328 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 47751 (mod 524288): B = 7041191698 (mod 77309411328), clock 33, endpoint 35285510 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨7041191698, 77309411328⟩, 33, [], 33⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041191698 77309411328 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 47799 (mod 524288): B = 7048269586 (mod 77309411328), clock 33, endpoint 35320979 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨7048269586, 77309411328⟩, 33, [], 33⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048269586 77309411328 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 48306 (mod 524288): B = 7123029778 (mod 77309411328), clock 33, endpoint 11898542 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨7123029778, 77309411328⟩, 33, [], 33⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123029778 77309411328 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 50482 (mod 524288): B = 7443894034 (mod 77309411328), clock 33, endpoint 37303571 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨7443894034, 77309411328⟩, 33, [], 33⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443894034 77309411328 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 50853 (mod 524288): B = 7498600210 (mod 77309411328), clock 33, endpoint 37577720 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨7498600210, 77309411328⟩, 33, [], 33⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498600210 77309411328 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 52093 (mod 524288): B = 7681445650 (mod 77309411328), clock 33, endpoint 12831338 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨7681445650, 77309411328⟩, 33, [], 33⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7681445650 77309411328 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 52146 (mod 524288): B = 7689260818 (mod 77309411328), clock 33, endpoint 38533178 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨7689260818, 77309411328⟩, 33, [], 33⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7689260818 77309411328 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 53131 (mod 524288): B = 7834504978 (mod 77309411328), clock 33, endpoint 3180144098 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨7834504978, 77309411328⟩, 33, [], 33⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834504978 77309411328 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 53213 (mod 524288): B = 7846596370 (mod 77309411328), clock 33, endpoint 353894690 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨7846596370, 77309411328⟩, 33, [], 33⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846596370 77309411328 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 53310 (mod 524288): B = 7860899602 (mod 77309411328), clock 33, endpoint 4377035 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨7860899602, 77309411328⟩, 33, [], 33⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860899602 77309411328 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 53367 (mod 524288): B = 7869304594 (mod 77309411328), clock 33, endpoint 118306289 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨7869304594, 77309411328⟩, 33, [], 33⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7869304594 77309411328 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 53758 (mod 524288): B = 7926959890 (mod 77309411328), clock 33, endpoint 4413818 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨7926959890, 77309411328⟩, 33, [], 33⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926959890 77309411328 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 53831 (mod 524288): B = 7937724178 (mod 77309411328), clock 33, endpoint 39778301 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨7937724178, 77309411328⟩, 33, [], 33⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937724178 77309411328 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 53874 (mod 524288): B = 7944064786 (mod 77309411328), clock 33, endpoint 119430227 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨7944064786, 77309411328⟩, 33, [], 33⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944064786 77309411328 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 53966 (mod 524288): B = 7957630738 (mod 77309411328), clock 33, endpoint 13292687 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨7957630738, 77309411328⟩, 33, [], 33⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7957630738 77309411328 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 54427 (mod 524288): B = 8025607954 (mod 77309411328), clock 33, endpoint 9773147054 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨8025607954, 77309411328⟩, 33, [], 33⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8025607954 77309411328 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 56317 (mod 524288): B = 8304299794 (mod 77309411328), clock 33, endpoint 13871774 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨8304299794, 77309411328⟩, 33, [], 33⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304299794 77309411328 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 56419 (mod 524288): B = 8319340306 (mod 77309411328), clock 33, endpoint 41690693 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨8319340306, 77309411328⟩, 33, [], 33⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8319340306 77309411328 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 57050 (mod 524288): B = 8412385042 (mod 77309411328), clock 33, endpoint 14052323 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨8412385042, 77309411328⟩, 33, [], 33⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8412385042 77309411328 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 57954 (mod 524288): B = 8545685266 (mod 77309411328), clock 33, endpoint 14274992 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨8545685266, 77309411328⟩, 33, [], 33⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545685266 77309411328 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 58759 (mod 524288): B = 8664387346 (mod 77309411328), clock 33, endpoint 43419827 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨8664387346, 77309411328⟩, 33, [], 33⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8664387346 77309411328 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 58778 (mod 524288): B = 8667189010 (mod 77309411328), clock 33, endpoint 43433867 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨8667189010, 77309411328⟩, 33, [], 33⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8667189010 77309411328 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 58826 (mod 524288): B = 8674266898 (mod 77309411328), clock 33, endpoint 43469336 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨8674266898, 77309411328⟩, 33, [], 33⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674266898 77309411328 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 59101 (mod 524288): B = 8714817298 (mod 77309411328), clock 33, endpoint 43672547 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨8714817298, 77309411328⟩, 33, [], 33⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8714817298 77309411328 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 59314 (mod 524288): B = 8746225426 (mod 77309411328), clock 33, endpoint 14609981 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨8746225426, 77309411328⟩, 33, [], 33⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746225426 77309411328 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 59901 (mod 524288): B = 8832782098 (mod 77309411328), clock 33, endpoint 44263703 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨8832782098, 77309411328⟩, 33, [], 33⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832782098 77309411328 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 60421 (mod 524288): B = 8909459218 (mod 77309411328), clock 33, endpoint 401831588 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨8909459218, 77309411328⟩, 33, [], 33⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909459218 77309411328 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 60757 (mod 524288): B = 8959004434 (mod 77309411328), clock 33, endpoint 44896241 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨8959004434, 77309411328⟩, 33, [], 33⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959004434 77309411328 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 60791 (mod 524288): B = 8964017938 (mod 77309411328), clock 33, endpoint 134764094 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨8964017938, 77309411328⟩, 33, [], 33⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964017938 77309411328 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 61827 (mod 524288): B = 9116782354 (mod 77309411328), clock 33, endpoint 411182210 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨9116782354, 77309411328⟩, 33, [], 33⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116782354 77309411328 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 61835 (mod 524288): B = 9117962002 (mod 77309411328), clock 33, endpoint 1233706241 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨9117962002, 77309411328⟩, 33, [], 33⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9117962002 77309411328 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 61861 (mod 524288): B = 9121795858 (mod 77309411328), clock 33, endpoint 45712037 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨9121795858, 77309411328⟩, 33, [], 33⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9121795858 77309411328 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 62011 (mod 524288): B = 9143914258 (mod 77309411328), clock 33, endpoint 412405904 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨9143914258, 77309411328⟩, 33, [], 33⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9143914258 77309411328 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 62026 (mod 524288): B = 9146126098 (mod 77309411328), clock 33, endpoint 15277988 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨9146126098, 77309411328⟩, 33, [], 33⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9146126098 77309411328 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 62045 (mod 524288): B = 9148927762 (mod 77309411328), clock 33, endpoint 15282668 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨9148927762, 77309411328⟩, 33, [], 33⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148927762 77309411328 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 62254 (mod 524288): B = 9179746066 (mod 77309411328), clock 33, endpoint 15334148 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨9179746066, 77309411328⟩, 33, [], 33⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179746066 77309411328 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 62266 (mod 524288): B = 9181515538 (mod 77309411328), clock 33, endpoint 138033929 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨9181515538, 77309411328⟩, 33, [], 33⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181515538 77309411328 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 62717 (mod 524288): B = 9248018194 (mod 77309411328), clock 33, endpoint 46344575 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨9248018194, 77309411328⟩, 33, [], 33⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9248018194 77309411328 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 62846 (mod 524288): B = 9267040018 (mod 77309411328), clock 33, endpoint 139319696 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨9267040018, 77309411328⟩, 33, [], 33⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9267040018 77309411328 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 63230 (mod 524288): B = 9323663122 (mod 77309411328), clock 33, endpoint 46723655 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨9323663122, 77309411328⟩, 33, [], 33⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9323663122 77309411328 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 63491 (mod 524288): B = 9362149138 (mod 77309411328), clock 33, endpoint 422248664 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨9362149138, 77309411328⟩, 33, [], 33⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362149138 77309411328 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 63629 (mod 524288): B = 9382498066 (mod 77309411328), clock 33, endpoint 47018495 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨9382498066, 77309411328⟩, 33, [], 33⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9382498066 77309411328 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 63671 (mod 524288): B = 9388691218 (mod 77309411328), clock 33, endpoint 141148586 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨9388691218, 77309411328⟩, 33, [], 33⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9388691218 77309411328 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 64658 (mod 524288): B = 9534230290 (mod 77309411328), clock 33, endpoint 47778869 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨9534230290, 77309411328⟩, 33, [], 33⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534230290 77309411328 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 64829 (mod 524288): B = 9559445266 (mod 77309411328), clock 33, endpoint 47905229 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨9559445266, 77309411328⟩, 33, [], 33⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559445266 77309411328 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 65034 (mod 524288): B = 9589673746 (mod 77309411328), clock 33, endpoint 144170138 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨9589673746, 77309411328⟩, 33, [], 33⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9589673746 77309411328 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 65422 (mod 524288): B = 9646886674 (mod 77309411328), clock 33, endpoint 16114475 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨9646886674, 77309411328⟩, 33, [], 33⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646886674 77309411328 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 65790 (mod 524288): B = 9701150482 (mod 77309411328), clock 33, endpoint 48615356 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨9701150482, 77309411328⟩, 33, [], 33⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9701150482 77309411328 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 65946 (mod 524288): B = 9724153618 (mod 77309411328), clock 33, endpoint 16243544 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨9724153618, 77309411328⟩, 33, [], 33⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9724153618 77309411328 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 66162 (mod 524288): B = 9756004114 (mod 77309411328), clock 33, endpoint 440012189 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨9756004114, 77309411328⟩, 33, [], 33⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9756004114 77309411328 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 66878 (mod 524288): B = 9861582610 (mod 77309411328), clock 33, endpoint 5491037 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨9861582610, 77309411328⟩, 33, [], 33⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9861582610 77309411328 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 67299 (mod 524288): B = 9923661586 (mod 77309411328), clock 33, endpoint 149191274 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨9923661586, 77309411328⟩, 33, [], 33⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9923661586 77309411328 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 67703 (mod 524288): B = 9983233810 (mod 77309411328), clock 33, endpoint 50028959 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨9983233810, 77309411328⟩, 33, [], 33⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9983233810 77309411328 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 67725 (mod 524288): B = 9986477842 (mod 77309411328), clock 33, endpoint 5560580 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨9986477842, 77309411328⟩, 33, [], 33⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9986477842 77309411328 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 67925 (mod 524288): B = 10015969042 (mod 77309411328), clock 33, endpoint 16731002 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨10015969042, 77309411328⟩, 33, [], 33⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10015969042 77309411328 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 68154 (mod 524288): B = 10049736466 (mod 77309411328), clock 33, endpoint 453260009 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨10049736466, 77309411328⟩, 33, [], 33⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10049736466 77309411328 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 68279 (mod 524288): B = 10068168466 (mod 77309411328), clock 33, endpoint 151363775 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨10068168466, 77309411328⟩, 33, [], 33⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10068168466 77309411328 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 68650 (mod 524288): B = 10122874642 (mod 77309411328), clock 33, endpoint 1369676000 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨10122874642, 77309411328⟩, 33, [], 33⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10122874642 77309411328 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 68707 (mod 524288): B = 10131279634 (mod 77309411328), clock 33, endpoint 152312582 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨10131279634, 77309411328⟩, 33, [], 33⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10131279634 77309411328 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 68878 (mod 524288): B = 10156494610 (mod 77309411328), clock 33, endpoint 152691662 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨10156494610, 77309411328⟩, 33, [], 33⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10156494610 77309411328 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 69095 (mod 524288): B = 10188492562 (mod 77309411328), clock 33, endpoint 17019191 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨10188492562, 77309411328⟩, 33, [], 33⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10188492562 77309411328 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 69383 (mod 524288): B = 10230959890 (mod 77309411328), clock 33, endpoint 12458704223 + 94143178827 z. -/
def route206 : Chain :=
  ⟨⟨10230959890, 77309411328⟩, 33, [], 33⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10230959890 77309411328 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 70238 (mod 524288): B = 10357034770 (mod 77309411328), clock 33, endpoint 155706563 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨10357034770, 77309411328⟩, 33, [], 33⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10357034770 77309411328 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 70757 (mod 524288): B = 10433564434 (mod 77309411328), clock 33, endpoint 52285700 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨10433564434, 77309411328⟩, 33, [], 33⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10433564434 77309411328 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 70962 (mod 524288): B = 10463792914 (mod 77309411328), clock 33, endpoint 157311551 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨10463792914, 77309411328⟩, 33, [], 33⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10463792914 77309411328 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 71146 (mod 524288): B = 10490924818 (mod 77309411328), clock 33, endpoint 52573151 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨10490924818, 77309411328⟩, 33, [], 33⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10490924818 77309411328 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 71302 (mod 524288): B = 10513927954 (mod 77309411328), clock 33, endpoint 17562809 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨10513927954, 77309411328⟩, 33, [], 33⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10513927954 77309411328 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 71978 (mod 524288): B = 10613608210 (mod 77309411328), clock 33, endpoint 17729318 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨10613608210, 77309411328⟩, 33, [], 33⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10613608210 77309411328 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 72323 (mod 524288): B = 10664480530 (mod 77309411328), clock 33, endpoint 12986621966 + 94143178827 z. -/
def route213 : Chain :=
  ⟨⟨10664480530, 77309411328⟩, 33, [], 33⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10664480530 77309411328 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 72346 (mod 524288): B = 10667872018 (mod 77309411328), clock 33, endpoint 53459885 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨10667872018, 77309411328⟩, 33, [], 33⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10667872018 77309411328 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 72570 (mod 524288): B = 10700902162 (mod 77309411328), clock 33, endpoint 160876226 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨10700902162, 77309411328⟩, 33, [], 33⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10700902162 77309411328 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 72958 (mod 524288): B = 10758115090 (mod 77309411328), clock 33, endpoint 17970707 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨10758115090, 77309411328⟩, 33, [], 33⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10758115090 77309411328 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 73053 (mod 524288): B = 10772123410 (mod 77309411328), clock 33, endpoint 17994107 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨10772123410, 77309411328⟩, 33, [], 33⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10772123410 77309411328 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 73110 (mod 524288): B = 10780528402 (mod 77309411328), clock 33, endpoint 18008147 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨10780528402, 77309411328⟩, 33, [], 33⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10780528402 77309411328 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 73706 (mod 524288): B = 10868412178 (mod 77309411328), clock 33, endpoint 54464852 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨10868412178, 77309411328⟩, 33, [], 33⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10868412178 77309411328 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 74325 (mod 524288): B = 10959687442 (mod 77309411328), clock 33, endpoint 54922259 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨10959687442, 77309411328⟩, 33, [], 33⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10959687442 77309411328 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 74443 (mod 524288): B = 10977087250 (mod 77309411328), clock 33, endpoint 495085088 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨10977087250, 77309411328⟩, 33, [], 33⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10977087250 77309411328 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 75685 (mod 524288): B = 11160227602 (mod 77309411328), clock 33, endpoint 55927226 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨11160227602, 77309411328⟩, 33, [], 33⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11160227602 77309411328 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 77038 (mod 524288): B = 11359735570 (mod 77309411328), clock 33, endpoint 18975674 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨11359735570, 77309411328⟩, 33, [], 33⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11359735570 77309411328 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 77714 (mod 524288): B = 11459415826 (mod 77309411328), clock 33, endpoint 19142183 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨11459415826, 77309411328⟩, 33, [], 33⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11459415826 77309411328 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 78682 (mod 524288): B = 11602153234 (mod 77309411328), clock 33, endpoint 58141847 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨11602153234, 77309411328⟩, 33, [], 33⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11602153234 77309411328 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 78846 (mod 524288): B = 11626336018 (mod 77309411328), clock 33, endpoint 19421012 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨11626336018, 77309411328⟩, 33, [], 33⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11626336018 77309411328 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 79066 (mod 524288): B = 11658776338 (mod 77309411328), clock 33, endpoint 19475201 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨11658776338, 77309411328⟩, 33, [], 33⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11658776338 77309411328 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 79235 (mod 524288): B = 11683696402 (mod 77309411328), clock 33, endpoint 526954349 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨11683696402, 77309411328⟩, 33, [], 33⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11683696402 77309411328 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 79550 (mod 524288): B = 11730145042 (mod 77309411328), clock 33, endpoint 6531473 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨11730145042, 77309411328⟩, 33, [], 33⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11730145042 77309411328 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 80410 (mod 524288): B = 11856957202 (mod 77309411328), clock 33, endpoint 1604306108 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨11856957202, 77309411328⟩, 33, [], 33⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11856957202 77309411328 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 80645 (mod 524288): B = 11891609362 (mod 77309411328), clock 33, endpoint 536331572 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨11891609362, 77309411328⟩, 33, [], 33⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11891609362 77309411328 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 80731 (mod 524288): B = 11904290578 (mod 77309411328), clock 33, endpoint 536903516 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨11904290578, 77309411328⟩, 33, [], 33⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11904290578 77309411328 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 80874 (mod 524288): B = 11925376786 (mod 77309411328), clock 33, endpoint 19920539 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨11925376786, 77309411328⟩, 33, [], 33⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11925376786 77309411328 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 81098 (mod 524288): B = 11958406930 (mod 77309411328), clock 33, endpoint 59927141 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨11958406930, 77309411328⟩, 33, [], 33⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11958406930 77309411328 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 81102 (mod 524288): B = 11958996754 (mod 77309411328), clock 33, endpoint 19976699 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨11958996754, 77309411328⟩, 33, [], 33⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11958996754 77309411328 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 81358 (mod 524288): B = 11996745490 (mod 77309411328), clock 33, endpoint 6679919 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨11996745490, 77309411328⟩, 33, [], 33⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11996745490 77309411328 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 81762 (mod 524288): B = 12056317714 (mod 77309411328), clock 33, endpoint 60417800 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨12056317714, 77309411328⟩, 33, [], 33⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12056317714 77309411328 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 82389 (mod 524288): B = 12148772626 (mod 77309411328), clock 33, endpoint 1643790206 + 10460353203 z. -/
def route238 : Chain :=
  ⟨⟨12148772626, 77309411328⟩, 33, [], 33⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12148772626 77309411328 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 82758 (mod 524288): B = 12203183890 (mod 77309411328), clock 33, endpoint 6794867 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨12203183890, 77309411328⟩, 33, [], 33⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12203183890 77309411328 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 82853 (mod 524288): B = 12217192210 (mod 77309411328), clock 33, endpoint 20407997 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨12217192210, 77309411328⟩, 33, [], 33⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12217192210 77309411328 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 83014 (mod 524288): B = 12240932626 (mod 77309411328), clock 33, endpoint 2271962 + 14348907 z. -/
def route241 : Chain :=
  ⟨⟨12240932626, 77309411328⟩, 33, [], 33⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12240932626 77309411328 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 83227 (mod 524288): B = 12272340754 (mod 77309411328), clock 33, endpoint 4981528775 + 31381059609 z. -/
def route242 : Chain :=
  ⟨⟨12272340754, 77309411328⟩, 33, [], 33⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12272340754 77309411328 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 83331 (mod 524288): B = 12287676178 (mod 77309411328), clock 33, endpoint 1662584555 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨12287676178, 77309411328⟩, 33, [], 33⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12287676178 77309411328 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 83575 (mod 524288): B = 12323655442 (mod 77309411328), clock 33, endpoint 185272526 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨12323655442, 77309411328⟩, 33, [], 33⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12323655442 77309411328 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 83590 (mod 524288): B = 12325867282 (mod 77309411328), clock 33, endpoint 61768595 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨12325867282, 77309411328⟩, 33, [], 33⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12325867282 77309411328 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 84422 (mod 524288): B = 12448550674 (mod 77309411328), clock 33, endpoint 20794466 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨12448550674, 77309411328⟩, 33, [], 33⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12448550674 77309411328 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 85061 (mod 524288): B = 12542775058 (mod 77309411328), clock 33, endpoint 565700240 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨12542775058, 77309411328⟩, 33, [], 33⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12542775058 77309411328 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 86499 (mod 524288): B = 12754816786 (mod 77309411328), clock 33, endpoint 191754560 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨12754816786, 77309411328⟩, 33, [], 33⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12754816786 77309411328 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 87365 (mod 524288): B = 12882513682 (mod 77309411328), clock 33, endpoint 1743069071 + 10460353203 z. -/
def route249 : Chain :=
  ⟨⟨12882513682, 77309411328⟩, 33, [], 33⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12882513682 77309411328 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 87730 (mod 524288): B = 12936335122 (mod 77309411328), clock 33, endpoint 64827830 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨12936335122, 77309411328⟩, 33, [], 33⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12936335122 77309411328 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 87866 (mod 524288): B = 12956389138 (mod 77309411328), clock 33, endpoint 194784977 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨12956389138, 77309411328⟩, 33, [], 33⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12956389138 77309411328 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 87902 (mod 524288): B = 12961697554 (mod 77309411328), clock 33, endpoint 21651644 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨12961697554, 77309411328⟩, 33, [], 33⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12961697554 77309411328 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 88069 (mod 524288): B = 12986322706 (mod 77309411328), clock 33, endpoint 195234995 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨12986322706, 77309411328⟩, 33, [], 33⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12986322706 77309411328 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 88183 (mod 524288): B = 13003132690 (mod 77309411328), clock 33, endpoint 195487715 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨13003132690, 77309411328⟩, 33, [], 33⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13003132690 77309411328 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 88957 (mod 524288): B = 13117263634 (mod 77309411328), clock 33, endpoint 65734517 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨13117263634, 77309411328⟩, 33, [], 33⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13117263634 77309411328 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 89253 (mod 524288): B = 13160910610 (mod 77309411328), clock 33, endpoint 65953244 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨13160910610, 77309411328⟩, 33, [], 33⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13160910610 77309411328 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 89477 (mod 524288): B = 13193940754 (mod 77309411328), clock 33, endpoint 198356303 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨13193940754, 77309411328⟩, 33, [], 33⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13193940754 77309411328 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 89846 (mod 524288): B = 13248352018 (mod 77309411328), clock 33, endpoint 22130480 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨13248352018, 77309411328⟩, 33, [], 33⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13248352018 77309411328 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 90302 (mod 524288): B = 13315591954 (mod 77309411328), clock 33, endpoint 22242800 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨13315591954, 77309411328⟩, 33, [], 33⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13315591954 77309411328 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 90683 (mod 524288): B = 13371772690 (mod 77309411328), clock 33, endpoint 603089426 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨13371772690, 77309411328⟩, 33, [], 33⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13371772690 77309411328 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 90978 (mod 524288): B = 13415272210 (mod 77309411328), clock 33, endpoint 22409309 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨13415272210, 77309411328⟩, 33, [], 33⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13415272210 77309411328 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 91149 (mod 524288): B = 13440487186 (mod 77309411328), clock 33, endpoint 22451429 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨13440487186, 77309411328⟩, 33, [], 33⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13440487186 77309411328 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 91966 (mod 524288): B = 13560958738 (mod 77309411328), clock 33, endpoint 22652669 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨13560958738, 77309411328⟩, 33, [], 33⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13560958738 77309411328 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 92165 (mod 524288): B = 13590302482 (mod 77309411328), clock 33, endpoint 612945488 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨13590302482, 77309411328⟩, 33, [], 33⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13590302482 77309411328 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 92474 (mod 524288): B = 13635866386 (mod 77309411328), clock 33, endpoint 205000166 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨13635866386, 77309411328⟩, 33, [], 33⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13635866386 77309411328 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 93118 (mod 524288): B = 13730828050 (mod 77309411328), clock 33, endpoint 7645475 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨13730828050, 77309411328⟩, 33, [], 33⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13730828050 77309411328 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 93610 (mod 524288): B = 13803376402 (mod 77309411328), clock 33, endpoint 69172832 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨13803376402, 77309411328⟩, 33, [], 33⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13803376402 77309411328 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 94155 (mod 524288): B = 13883739922 (mod 77309411328), clock 33, endpoint 208726670 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨13883739922, 77309411328⟩, 33, [], 33⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13883739922 77309411328 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 94670 (mod 524288): B = 13959679762 (mod 77309411328), clock 33, endpoint 209868347 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨13959679762, 77309411328⟩, 33, [], 33⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13959679762 77309411328 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 94765 (mod 524288): B = 13973688082 (mod 77309411328), clock 33, endpoint 23342105 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨13973688082, 77309411328⟩, 33, [], 33⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13973688082 77309411328 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 94898 (mod 524288): B = 13993299730 (mod 77309411328), clock 33, endpoint 23374865 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨13993299730, 77309411328⟩, 33, [], 33⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13993299730 77309411328 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 95069 (mod 524288): B = 14018514706 (mod 77309411328), clock 33, endpoint 23416985 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨14018514706, 77309411328⟩, 33, [], 33⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14018514706 77309411328 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 95162 (mod 524288): B = 14032228114 (mod 77309411328), clock 33, endpoint 632877077 + 3486784401 z. -/
def route273 : Chain :=
  ⟨⟨14032228114, 77309411328⟩, 33, [], 33⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14032228114 77309411328 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 95794 (mod 524288): B = 14125420306 (mod 77309411328), clock 33, endpoint 212360069 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨14125420306, 77309411328⟩, 33, [], 33⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14125420306 77309411328 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 96710 (mod 524288): B = 14260490002 (mod 77309411328), clock 33, endpoint 71463566 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨14260490002, 77309411328⟩, 33, [], 33⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14260490002 77309411328 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 97027 (mod 524288): B = 14307233554 (mod 77309411328), clock 33, endpoint 5807522549 + 31381059609 z. -/
def route276 : Chain :=
  ⟨⟨14307233554, 77309411328⟩, 33, [], 33⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14307233554 77309411328 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 97086 (mod 524288): B = 14315933458 (mod 77309411328), clock 33, endpoint 23913803 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨14315933458, 77309411328⟩, 33, [], 33⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14315933458 77309411328 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 97150 (mod 524288): B = 14325370642 (mod 77309411328), clock 33, endpoint 646098302 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨14325370642, 77309411328⟩, 33, [], 33⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14325370642 77309411328 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 97245 (mod 524288): B = 14339378962 (mod 77309411328), clock 33, endpoint 71858900 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨14339378962, 77309411328⟩, 33, [], 33⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14339378962 77309411328 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 97454 (mod 524288): B = 14370197266 (mod 77309411328), clock 33, endpoint 72013340 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨14370197266, 77309411328⟩, 33, [], 33⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14370197266 77309411328 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 97559 (mod 524288): B = 14385680146 (mod 77309411328), clock 33, endpoint 72090929 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨14385680146, 77309411328⟩, 33, [], 33⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14385680146 77309411328 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 97818 (mod 524288): B = 14423871250 (mod 77309411328), clock 33, endpoint 216846947 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨14423871250, 77309411328⟩, 33, [], 33⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14423871250 77309411328 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 98453 (mod 524288): B = 14517505810 (mod 77309411328), clock 33, endpoint 72751547 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨14517505810, 77309411328⟩, 33, [], 33⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14517505810 77309411328 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 98542 (mod 524288): B = 14530629394 (mod 77309411328), clock 33, endpoint 8090813 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨14530629394, 77309411328⟩, 33, [], 33⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14530629394 77309411328 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 98750 (mod 524288): B = 14561300242 (mod 77309411328), clock 33, endpoint 24323672 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨14561300242, 77309411328⟩, 33, [], 33⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14561300242 77309411328 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 98909 (mod 524288): B = 14584745746 (mod 77309411328), clock 33, endpoint 73088507 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨14584745746, 77309411328⟩, 33, [], 33⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14584745746 77309411328 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 99163 (mod 524288): B = 14622199570 (mod 77309411328), clock 33, endpoint 17806116053 + 94143178827 z. -/
def route287 : Chain :=
  ⟨⟨14622199570, 77309411328⟩, 33, [], 33⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14622199570 77309411328 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 99446 (mod 524288): B = 14663929618 (mod 77309411328), clock 33, endpoint 8165036 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨14663929618, 77309411328⟩, 33, [], 33⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14663929618 77309411328 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 99797 (mod 524288): B = 14715686674 (mod 77309411328), clock 33, endpoint 221234069 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨14715686674, 77309411328⟩, 33, [], 33⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14715686674 77309411328 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 99966 (mod 524288): B = 14740606738 (mod 77309411328), clock 33, endpoint 73869572 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨14740606738, 77309411328⟩, 33, [], 33⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14740606738 77309411328 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 100094 (mod 524288): B = 14759481106 (mod 77309411328), clock 33, endpoint 221892473 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨14759481106, 77309411328⟩, 33, [], 33⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14759481106 77309411328 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 100119 (mod 524288): B = 14763167506 (mod 77309411328), clock 33, endpoint 665843672 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨14763167506, 77309411328⟩, 33, [], 33⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14763167506 77309411328 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 100594 (mod 524288): B = 14833209106 (mod 77309411328), clock 33, endpoint 74333630 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨14833209106, 77309411328⟩, 33, [], 33⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14833209106 77309411328 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 101206 (mod 524288): B = 14923452178 (mod 77309411328), clock 33, endpoint 24928622 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨14923452178, 77309411328⟩, 33, [], 33⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14923452178 77309411328 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 101834 (mod 524288): B = 15016054546 (mod 77309411328), clock 33, endpoint 25083308 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨15016054546, 77309411328⟩, 33, [], 33⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15016054546 77309411328 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 101902 (mod 524288): B = 15026081554 (mod 77309411328), clock 33, endpoint 225900515 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨15026081554, 77309411328⟩, 33, [], 33⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15026081554 77309411328 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 102077 (mod 524288): B = 15051886354 (mod 77309411328), clock 33, endpoint 75429488 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨15051886354, 77309411328⟩, 33, [], 33⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15051886354 77309411328 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 102426 (mod 524288): B = 15103348498 (mod 77309411328), clock 33, endpoint 227062136 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨15103348498, 77309411328⟩, 33, [], 33⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15103348498 77309411328 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 102535 (mod 524288): B = 15119421202 (mod 77309411328), clock 33, endpoint 75767924 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨15119421202, 77309411328⟩, 33, [], 33⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15119421202 77309411328 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 102715 (mod 524288): B = 15145963282 (mod 77309411328), clock 33, endpoint 2049325211 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨15145963282, 77309411328⟩, 33, [], 33⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15145963282 77309411328 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 103111 (mod 524288): B = 15204355858 (mod 77309411328), clock 33, endpoint 228580670 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨15204355858, 77309411328⟩, 33, [], 33⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15204355858 77309411328 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 103610 (mod 524288): B = 15277936402 (mod 77309411328), clock 33, endpoint 76562291 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨15277936402, 77309411328⟩, 33, [], 33⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15277936402 77309411328 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 103863 (mod 524288): B = 15315242770 (mod 77309411328), clock 33, endpoint 2072229581 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨15315242770, 77309411328⟩, 33, [], 33⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15315242770 77309411328 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 104195 (mod 524288): B = 15364198162 (mod 77309411328), clock 33, endpoint 2078853491 + 10460353203 z. -/
def route304 : Chain :=
  ⟨⟨15364198162, 77309411328⟩, 33, [], 33⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15364198162 77309411328 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 104202 (mod 524288): B = 15365230354 (mod 77309411328), clock 33, endpoint 230999240 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨15365230354, 77309411328⟩, 33, [], 33⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15365230354 77309411328 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 104405 (mod 524288): B = 15395163922 (mod 77309411328), clock 33, endpoint 231449258 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨15395163922, 77309411328⟩, 33, [], 33⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15395163922 77309411328 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 104637 (mod 524288): B = 15429373714 (mod 77309411328), clock 33, endpoint 77321189 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨15429373714, 77309411328⟩, 33, [], 33⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15429373714 77309411328 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 104666 (mod 524288): B = 15433649938 (mod 77309411328), clock 33, endpoint 77342618 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨15433649938, 77309411328⟩, 33, [], 33⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15433649938 77309411328 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 104842 (mod 524288): B = 15459602194 (mod 77309411328), clock 33, endpoint 232418018 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨15459602194, 77309411328⟩, 33, [], 33⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15459602194 77309411328 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 105002 (mod 524288): B = 15483195154 (mod 77309411328), clock 33, endpoint 25863635 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨15483195154, 77309411328⟩, 33, [], 33⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15483195154 77309411328 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 105518 (mod 524288): B = 15559282450 (mod 77309411328), clock 33, endpoint 2105249393 + 10460353203 z. -/
def route311 : Chain :=
  ⟨⟨15559282450, 77309411328⟩, 33, [], 33⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15559282450 77309411328 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 106051 (mod 524288): B = 15637876498 (mod 77309411328), clock 33, endpoint 235098173 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨15637876498, 77309411328⟩, 33, [], 33⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15637876498 77309411328 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 106077 (mod 524288): B = 15641710354 (mod 77309411328), clock 33, endpoint 26128424 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨15641710354, 77309411328⟩, 33, [], 33⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15641710354 77309411328 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 107069 (mod 524288): B = 15787986706 (mod 77309411328), clock 33, endpoint 237354914 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨15787986706, 77309411328⟩, 33, [], 33⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15787986706 77309411328 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 107099 (mod 524288): B = 15792410386 (mod 77309411328), clock 33, endpoint 2136792764 + 10460353203 z. -/
def route315 : Chain :=
  ⟨⟨15792410386, 77309411328⟩, 33, [], 33⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15792410386 77309411328 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 107463 (mod 524288): B = 15846084370 (mod 77309411328), clock 33, endpoint 79409450 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨15846084370, 77309411328⟩, 33, [], 33⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15846084370 77309411328 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 107511 (mod 524288): B = 15853162258 (mod 77309411328), clock 33, endpoint 79444919 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨15853162258, 77309411328⟩, 33, [], 33⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15853162258 77309411328 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 107798 (mod 524288): B = 15895482130 (mod 77309411328), clock 33, endpoint 26552333 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨15895482130, 77309411328⟩, 33, [], 33⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15895482130 77309411328 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 107962 (mod 524288): B = 15919664914 (mod 77309411328), clock 33, endpoint 718003649 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨15919664914, 77309411328⟩, 33, [], 33⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15919664914 77309411328 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 108010 (mod 524288): B = 15926742802 (mod 77309411328), clock 33, endpoint 239440961 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨15926742802, 77309411328⟩, 33, [], 33⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15926742802 77309411328 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 108014 (mod 524288): B = 15927332626 (mod 77309411328), clock 33, endpoint 79816610 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨15927332626, 77309411328⟩, 33, [], 33⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15927332626 77309411328 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 108846 (mod 524288): B = 16050016018 (mod 77309411328), clock 33, endpoint 26810471 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨16050016018, 77309411328⟩, 33, [], 33⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16050016018 77309411328 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 108950 (mod 524288): B = 16065351442 (mod 77309411328), clock 33, endpoint 8945363 + 43046721 z. -/
def route323 : Chain :=
  ⟨⟨16065351442, 77309411328⟩, 33, [], 33⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16065351442 77309411328 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 109381 (mod 524288): B = 16128904978 (mod 77309411328), clock 33, endpoint 242480243 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨16128904978, 77309411328⟩, 33, [], 33⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16128904978 77309411328 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 109829 (mod 524288): B = 16194965266 (mod 77309411328), clock 33, endpoint 730420157 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨16194965266, 77309411328⟩, 33, [], 33⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16194965266 77309411328 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 110071 (mod 524288): B = 16230649618 (mod 77309411328), clock 33, endpoint 732029582 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨16230649618, 77309411328⟩, 33, [], 33⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16230649618 77309411328 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 110266 (mod 524288): B = 16259403538 (mod 77309411328), clock 33, endpoint 2199979298 + 10460353203 z. -/
def route327 : Chain :=
  ⟨⟨16259403538, 77309411328⟩, 33, [], 33⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16259403538 77309411328 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 110347 (mod 524288): B = 16271347474 (mod 77309411328), clock 33, endpoint 733865123 + 3486784401 z. -/
def route328 : Chain :=
  ⟨⟨16271347474, 77309411328⟩, 33, [], 33⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16271347474 77309411328 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 110574 (mod 524288): B = 16304819986 (mod 77309411328), clock 33, endpoint 81708311 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨16304819986, 77309411328⟩, 33, [], 33⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16304819986 77309411328 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 111650 (mod 524288): B = 16463482642 (mod 77309411328), clock 33, endpoint 27501140 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨16463482642, 77309411328⟩, 33, [], 33⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16463482642 77309411328 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 111805 (mod 524288): B = 16486338322 (mod 77309411328), clock 33, endpoint 27539318 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨16486338322, 77309411328⟩, 33, [], 33⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16486338322 77309411328 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 112567 (mod 524288): B = 16598699794 (mod 77309411328), clock 33, endpoint 748629263 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨16598699794, 77309411328⟩, 33, [], 33⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16598699794 77309411328 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 112766 (mod 524288): B = 16628043538 (mod 77309411328), clock 33, endpoint 27776027 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨16628043538, 77309411328⟩, 33, [], 33⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16628043538 77309411328 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 112899 (mod 524288): B = 16647655186 (mod 77309411328), clock 33, endpoint 750837233 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨16647655186, 77309411328⟩, 33, [], 33⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16647655186 77309411328 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 113415 (mod 524288): B = 16723742482 (mod 77309411328), clock 33, endpoint 251422967 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨16723742482, 77309411328⟩, 33, [], 33⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16723742482 77309411328 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 113543 (mod 524288): B = 16742616850 (mod 77309411328), clock 33, endpoint 83902241 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨16742616850, 77309411328⟩, 33, [], 33⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16742616850 77309411328 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 114231 (mod 524288): B = 16844066578 (mod 77309411328), clock 33, endpoint 759695717 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨16844066578, 77309411328⟩, 33, [], 33⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16844066578 77309411328 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 114582 (mod 524288): B = 16895823634 (mod 77309411328), clock 33, endpoint 28223336 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨16895823634, 77309411328⟩, 33, [], 33⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16895823634 77309411328 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 115858 (mod 524288): B = 17083977490 (mod 77309411328), clock 33, endpoint 28537634 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨17083977490, 77309411328⟩, 33, [], 33⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17083977490 77309411328 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 116355 (mod 524288): B = 17157263122 (mod 77309411328), clock 33, endpoint 257940470 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨17157263122, 77309411328⟩, 33, [], 33⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17157263122 77309411328 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 116618 (mod 524288): B = 17196044050 (mod 77309411328), clock 33, endpoint 28724834 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨17196044050, 77309411328⟩, 33, [], 33⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17196044050 77309411328 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 117051 (mod 524288): B = 17259892498 (mod 77309411328), clock 33, endpoint 2335350494 + 10460353203 z. -/
def route342 : Chain :=
  ⟨⟨17259892498, 77309411328⟩, 33, [], 33⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17259892498 77309411328 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 117725 (mod 524288): B = 17359277842 (mod 77309411328), clock 33, endpoint 260977538 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨17359277842, 77309411328⟩, 33, [], 33⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17359277842 77309411328 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 117742 (mod 524288): B = 17361784594 (mod 77309411328), clock 33, endpoint 29001692 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨17361784594, 77309411328⟩, 33, [], 33⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17361784594 77309411328 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 117966 (mod 524288): B = 17394814738 (mod 77309411328), clock 33, endpoint 87170600 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨17394814738, 77309411328⟩, 33, [], 33⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17394814738 77309411328 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 118039 (mod 524288): B = 17405579026 (mod 77309411328), clock 33, endpoint 261673625 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨17405579026, 77309411328⟩, 33, [], 33⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17405579026 77309411328 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 118490 (mod 524288): B = 17472081682 (mod 77309411328), clock 33, endpoint 87557807 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨17472081682, 77309411328⟩, 33, [], 33⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17472081682 77309411328 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 118557 (mod 524288): B = 17481961234 (mod 77309411328), clock 33, endpoint 87607316 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨17481961234, 77309411328⟩, 33, [], 33⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17481961234 77309411328 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 118918 (mod 524288): B = 17535192850 (mod 77309411328), clock 33, endpoint 9763787 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨17535192850, 77309411328⟩, 33, [], 33⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17535192850 77309411328 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 119109 (mod 524288): B = 17563356946 (mod 77309411328), clock 33, endpoint 88015214 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨17563356946, 77309411328⟩, 33, [], 33⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17563356946 77309411328 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 120517 (mod 524288): B = 17770974994 (mod 77309411328), clock 33, endpoint 89055650 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨17770974994, 77309411328⟩, 33, [], 33⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17770974994 77309411328 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 121347 (mod 524288): B = 17893363474 (mod 77309411328), clock 33, endpoint 269006924 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨17893363474, 77309411328⟩, 33, [], 33⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17893363474 77309411328 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 122083 (mod 524288): B = 18001891090 (mod 77309411328), clock 33, endpoint 21921719816 + 94143178827 z. -/
def route353 : Chain :=
  ⟨⟨18001891090, 77309411328⟩, 33, [], 33⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18001891090 77309411328 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 122439 (mod 524288): B = 18054385426 (mod 77309411328), clock 33, endpoint 90475904 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨18054385426, 77309411328⟩, 33, [], 33⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18054385426 77309411328 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 122627 (mod 524288): B = 18082107154 (mod 77309411328), clock 33, endpoint 2446600283 + 10460353203 z. -/
def route355 : Chain :=
  ⟨⟨18082107154, 77309411328⟩, 33, [], 33⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18082107154 77309411328 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 122653 (mod 524288): B = 18085941010 (mod 77309411328), clock 33, endpoint 271902116 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨18085941010, 77309411328⟩, 33, [], 33⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18085941010 77309411328 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 123333 (mod 524288): B = 18186211090 (mod 77309411328), clock 33, endpoint 91136522 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨18186211090, 77309411328⟩, 33, [], 33⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18186211090 77309411328 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 123466 (mod 524288): B = 18205822738 (mod 77309411328), clock 33, endpoint 91234802 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨18205822738, 77309411328⟩, 33, [], 33⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18205822738 77309411328 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 123630 (mod 524288): B = 18230005522 (mod 77309411328), clock 33, endpoint 30451997 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨18230005522, 77309411328⟩, 33, [], 33⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18230005522 77309411328 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 123762 (mod 524288): B = 18249469714 (mod 77309411328), clock 33, endpoint 823081763 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨18249469714, 77309411328⟩, 33, [], 33⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18249469714 77309411328 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 123774 (mod 524288): B = 18251239186 (mod 77309411328), clock 33, endpoint 30487466 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨18251239186, 77309411328⟩, 33, [], 33⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18251239186 77309411328 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 123850 (mod 524288): B = 18262445842 (mod 77309411328), clock 33, endpoint 30506186 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨18262445842, 77309411328⟩, 33, [], 33⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18262445842 77309411328 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 124043 (mod 524288): B = 18290904850 (mod 77309411328), clock 33, endpoint 22273664978 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨18290904850, 77309411328⟩, 33, [], 33⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18290904850 77309411328 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 125134 (mod 524288): B = 18451779346 (mod 77309411328), clock 33, endpoint 30822455 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨18451779346, 77309411328⟩, 33, [], 33⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18451779346 77309411328 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 125658 (mod 524288): B = 18529046290 (mod 77309411328), clock 33, endpoint 30951524 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨18529046290, 77309411328⟩, 33, [], 33⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18529046290 77309411328 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 126347 (mod 524288): B = 18630643474 (mod 77309411328), clock 33, endpoint 840273338 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨18630643474, 77309411328⟩, 33, [], 33⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18630643474 77309411328 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 127173 (mod 524288): B = 18752442130 (mod 77309411328), clock 33, endpoint 2537299991 + 10460353203 z. -/
def route367 : Chain :=
  ⟨⟨18752442130, 77309411328⟩, 33, [], 33⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18752442130 77309411328 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 127266 (mod 524288): B = 18766155538 (mod 77309411328), clock 33, endpoint 10449200 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨18766155538, 77309411328⟩, 33, [], 33⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18766155538 77309411328 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 127637 (mod 524288): B = 18820861714 (mod 77309411328), clock 33, endpoint 31438982 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨18820861714, 77309411328⟩, 33, [], 33⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18820861714 77309411328 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 127991 (mod 524288): B = 18873061138 (mod 77309411328), clock 33, endpoint 283735595 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨18873061138, 77309411328⟩, 33, [], 33⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18873061138 77309411328 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 128854 (mod 524288): B = 19000315666 (mod 77309411328), clock 33, endpoint 10579583 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨19000315666, 77309411328⟩, 33, [], 33⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19000315666 77309411328 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 128995 (mod 524288): B = 19021106962 (mod 77309411328), clock 33, endpoint 857883899 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨19021106962, 77309411328⟩, 33, [], 33⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19021106962 77309411328 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 129546 (mod 524288): B = 19102355218 (mod 77309411328), clock 33, endpoint 95727593 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨19102355218, 77309411328⟩, 33, [], 33⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19102355218 77309411328 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 129723 (mod 524288): B = 19128454930 (mod 77309411328), clock 33, endpoint 2588176415 + 10460353203 z. -/
def route374 : Chain :=
  ⟨⟨19128454930, 77309411328⟩, 33, [], 33⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19128454930 77309411328 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 129975 (mod 524288): B = 19165613842 (mod 77309411328), clock 33, endpoint 864401402 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨19165613842, 77309411328⟩, 33, [], 33⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19165613842 77309411328 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 130565 (mod 524288): B = 19252612882 (mod 77309411328), clock 33, endpoint 7814926838 + 31381059609 z. -/
def route376 : Chain :=
  ⟨⟨19252612882, 77309411328⟩, 33, [], 33⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19252612882 77309411328 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 130858 (mod 524288): B = 19295817490 (mod 77309411328), clock 33, endpoint 96697091 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨19295817490, 77309411328⟩, 33, [], 33⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19295817490 77309411328 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 130947 (mod 524288): B = 19308941074 (mod 77309411328), clock 33, endpoint 290288567 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨19308941074, 77309411328⟩, 33, [], 33⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19308941074 77309411328 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 131139 (mod 524288): B = 19337252626 (mod 77309411328), clock 33, endpoint 872142599 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨19337252626, 77309411328⟩, 33, [], 33⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19337252626 77309411328 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 131397 (mod 524288): B = 19375296274 (mod 77309411328), clock 33, endpoint 291286145 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨19375296274, 77309411328⟩, 33, [], 33⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19375296274 77309411328 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 131762 (mod 524288): B = 19429117714 (mod 77309411328), clock 33, endpoint 97365098 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨19429117714, 77309411328⟩, 33, [], 33⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19429117714 77309411328 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 132983 (mod 524288): B = 19609161490 (mod 77309411328), clock 33, endpoint 294802049 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨19609161490, 77309411328⟩, 33, [], 33⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19609161490 77309411328 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 133091 (mod 524288): B = 19625086738 (mod 77309411328), clock 33, endpoint 2655373205 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨19625086738, 77309411328⟩, 33, [], 33⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19625086738 77309411328 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 133726 (mod 524288): B = 19718721298 (mod 77309411328), clock 33, endpoint 32938796 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨19718721298, 77309411328⟩, 33, [], 33⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19718721298 77309411328 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 134071 (mod 524288): B = 19769593618 (mod 77309411328), clock 33, endpoint 2674925714 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨19769593618, 77309411328⟩, 33, [], 33⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19769593618 77309411328 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 134429 (mod 524288): B = 19822382866 (mod 77309411328), clock 33, endpoint 33111956 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨19822382866, 77309411328⟩, 33, [], 33⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19822382866 77309411328 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 134493 (mod 524288): B = 19831820050 (mod 77309411328), clock 33, endpoint 99383159 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨19831820050, 77309411328⟩, 33, [], 33⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19831820050 77309411328 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 134550 (mod 524288): B = 19840225042 (mod 77309411328), clock 33, endpoint 99425279 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨19840225042, 77309411328⟩, 33, [], 33⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19840225042 77309411328 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 134698 (mod 524288): B = 19862048530 (mod 77309411328), clock 33, endpoint 298603928 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨19862048530, 77309411328⟩, 33, [], 33⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19862048530 77309411328 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 134970 (mod 524288): B = 19902156562 (mod 77309411328), clock 33, endpoint 897620717 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨19902156562, 77309411328⟩, 33, [], 33⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19902156562 77309411328 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 135431 (mod 524288): B = 19970133778 (mod 77309411328), clock 33, endpoint 300228869 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨19970133778, 77309411328⟩, 33, [], 33⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19970133778 77309411328 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 135479 (mod 524288): B = 19977211666 (mod 77309411328), clock 33, endpoint 300335276 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨19977211666, 77309411328⟩, 33, [], 33⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19977211666 77309411328 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 135674 (mod 524288): B = 20005965586 (mod 77309411328), clock 33, endpoint 902302679 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨20005965586, 77309411328⟩, 33, [], 33⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20005965586 77309411328 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 137386 (mod 524288): B = 20258410258 (mod 77309411328), clock 33, endpoint 101520929 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨20258410258, 77309411328⟩, 33, [], 33⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20258410258 77309411328 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 137477 (mod 524288): B = 20271828754 (mod 77309411328), clock 33, endpoint 304764518 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨20271828754, 77309411328⟩, 33, [], 33⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20271828754 77309411328 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 138298 (mod 524288): B = 20392890130 (mod 77309411328), clock 33, endpoint 919753625 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨20392890130, 77309411328⟩, 33, [], 33⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20392890130 77309411328 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 138427 (mod 524288): B = 20411911954 (mod 77309411328), clock 33, endpoint 920611541 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨20411911954, 77309411328⟩, 33, [], 33⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20411911954 77309411328 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 138531 (mod 524288): B = 20427247378 (mod 77309411328), clock 33, endpoint 34122341 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨20427247378, 77309411328⟩, 33, [], 33⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20427247378 77309411328 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 138941 (mod 524288): B = 20487704338 (mod 77309411328), clock 33, endpoint 308009972 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨20487704338, 77309411328⟩, 33, [], 33⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20487704338 77309411328 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 139066 (mod 524288): B = 20506136338 (mod 77309411328), clock 33, endpoint 2774583659 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨20506136338, 77309411328⟩, 33, [], 33⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20506136338 77309411328 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 139405 (mod 524288): B = 20556123922 (mod 77309411328), clock 33, endpoint 34337621 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨20556123922, 77309411328⟩, 33, [], 33⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20556123922 77309411328 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 139575 (mod 524288): B = 20581191442 (mod 77309411328), clock 33, endpoint 928246331 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨20581191442, 77309411328⟩, 33, [], 33⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20581191442 77309411328 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 140091 (mod 524288): B = 20657278738 (mod 77309411328), clock 33, endpoint 931677995 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨20657278738, 77309411328⟩, 33, [], 33⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20657278738 77309411328 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 140402 (mod 524288): B = 20703137554 (mod 77309411328), clock 33, endpoint 103749590 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨20703137554, 77309411328⟩, 33, [], 33⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20703137554 77309411328 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 141070 (mod 524288): B = 20801638162 (mod 77309411328), clock 33, endpoint 312729617 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨20801638162, 77309411328⟩, 33, [], 33⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20801638162 77309411328 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 141349 (mod 524288): B = 20842778386 (mod 77309411328), clock 33, endpoint 313348115 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨20842778386, 77309411328⟩, 33, [], 33⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20842778386 77309411328 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 141486 (mod 524288): B = 20862979858 (mod 77309411328), clock 33, endpoint 104550608 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨20862979858, 77309411328⟩, 33, [], 33⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20862979858 77309411328 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 141573 (mod 524288): B = 20875808530 (mod 77309411328), clock 33, endpoint 941534057 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨20875808530, 77309411328⟩, 33, [], 33⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20875808530 77309411328 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 141661 (mod 524288): B = 20888784658 (mod 77309411328), clock 33, endpoint 34893308 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨20888784658, 77309411328⟩, 33, [], 33⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20888784658 77309411328 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 141710 (mod 524288): B = 20896010002 (mod 77309411328), clock 33, endpoint 314148395 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨20896010002, 77309411328⟩, 33, [], 33⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20896010002 77309411328 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 141870 (mod 524288): B = 20919602962 (mod 77309411328), clock 33, endpoint 34944788 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨20919602962, 77309411328⟩, 33, [], 33⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20919602962 77309411328 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 142010 (mod 524288): B = 20940246802 (mod 77309411328), clock 33, endpoint 104937815 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨20940246802, 77309411328⟩, 33, [], 33⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20940246802 77309411328 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 142557 (mod 524288): B = 21020905234 (mod 77309411328), clock 33, endpoint 316026056 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨21020905234, 77309411328⟩, 33, [], 33⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21020905234 77309411328 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 143399 (mod 524288): B = 21145063186 (mod 77309411328), clock 33, endpoint 105964211 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨21145063186, 77309411328⟩, 33, [], 33⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21145063186 77309411328 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 143591 (mod 524288): B = 21173374738 (mod 77309411328), clock 33, endpoint 35368697 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨21173374738, 77309411328⟩, 33, [], 33⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21173374738 77309411328 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 144173 (mod 524288): B = 21259194130 (mod 77309411328), clock 33, endpoint 11837351 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨21259194130, 77309411328⟩, 33, [], 33⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21259194130 77309411328 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 144878 (mod 524288): B = 21363150610 (mod 77309411328), clock 33, endpoint 321171338 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨21363150610, 77309411328⟩, 33, [], 33⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21363150610 77309411328 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 144922 (mod 524288): B = 21369638674 (mod 77309411328), clock 33, endpoint 963806627 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨21369638674, 77309411328⟩, 33, [], 33⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21369638674 77309411328 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 145291 (mod 524288): B = 21424049938 (mod 77309411328), clock 33, endpoint 2898781994 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨21424049938, 77309411328⟩, 33, [], 33⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21424049938 77309411328 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 145431 (mod 524288): B = 21444693778 (mod 77309411328), clock 33, endpoint 322397246 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨21444693778, 77309411328⟩, 33, [], 33⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21444693778 77309411328 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 146173 (mod 524288): B = 21554106130 (mod 77309411328), clock 33, endpoint 2916379262 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨21554106130, 77309411328⟩, 33, [], 33⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21554106130 77309411328 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 146901 (mod 524288): B = 21661454098 (mod 77309411328), clock 33, endpoint 976967993 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨21661454098, 77309411328⟩, 33, [], 33⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21661454098 77309411328 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 147227 (mod 524288): B = 21709524754 (mod 77309411328), clock 33, endpoint 2937408176 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨21709524754, 77309411328⟩, 33, [], 33⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21709524754 77309411328 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 147378 (mod 524288): B = 21731790610 (mod 77309411328), clock 33, endpoint 36301493 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨21731790610, 77309411328⟩, 33, [], 33⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21731790610 77309411328 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 147398 (mod 524288): B = 21734739730 (mod 77309411328), clock 33, endpoint 12102140 + 43046721 z. -/
def route425 : Chain :=
  ⟨⟨21734739730, 77309411328⟩, 33, [], 33⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21734739730 77309411328 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 147693 (mod 524288): B = 21778239250 (mod 77309411328), clock 33, endpoint 36379082 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨21778239250, 77309411328⟩, 33, [], 33⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21778239250 77309411328 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 149298 (mod 524288): B = 22014906130 (mod 77309411328), clock 33, endpoint 110323253 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨22014906130, 77309411328⟩, 33, [], 33⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22014906130 77309411328 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 149374 (mod 524288): B = 22026112786 (mod 77309411328), clock 33, endpoint 110379413 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨22026112786, 77309411328⟩, 33, [], 33⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22026112786 77309411328 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 149450 (mod 524288): B = 22037319442 (mod 77309411328), clock 33, endpoint 110435573 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨22037319442, 77309411328⟩, 33, [], 33⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22037319442 77309411328 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 149630 (mod 524288): B = 22063861522 (mod 77309411328), clock 33, endpoint 110568584 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨22063861522, 77309411328⟩, 33, [], 33⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22063861522 77309411328 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 149850 (mod 524288): B = 22096301842 (mod 77309411328), clock 33, endpoint 996580361 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨22096301842, 77309411328⟩, 33, [], 33⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22096301842 77309411328 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 150261 (mod 524288): B = 22156906258 (mod 77309411328), clock 33, endpoint 37011620 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨22156906258, 77309411328⟩, 33, [], 33⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22156906258 77309411328 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 150373 (mod 524288): B = 22173421330 (mod 77309411328), clock 33, endpoint 111117620 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨22173421330, 77309411328⟩, 33, [], 33⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22173421330 77309411328 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 151043 (mod 524288): B = 22272216850 (mod 77309411328), clock 33, endpoint 1004514419 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨22272216850, 77309411328⟩, 33, [], 33⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22272216850 77309411328 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 151210 (mod 524288): B = 22296842002 (mod 77309411328), clock 33, endpoint 111736118 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨22296842002, 77309411328⟩, 33, [], 33⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22296842002 77309411328 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 151739 (mod 524288): B = 22374846226 (mod 77309411328), clock 33, endpoint 336381059 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨22374846226, 77309411328⟩, 33, [], 33⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22374846226 77309411328 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 151834 (mod 524288): B = 22388854546 (mod 77309411328), clock 33, endpoint 336591659 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨22388854546, 77309411328⟩, 33, [], 33⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22388854546 77309411328 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 152726 (mod 524288): B = 22520385298 (mod 77309411328), clock 33, endpoint 37618787 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨22520385298, 77309411328⟩, 33, [], 33⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22520385298 77309411328 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 153170 (mod 524288): B = 22585855762 (mod 77309411328), clock 33, endpoint 113184452 + 387420489 z. -/
def route439 : Chain :=
  ⟨⟨22585855762, 77309411328⟩, 33, [], 33⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22585855762 77309411328 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 153189 (mod 524288): B = 22588657426 (mod 77309411328), clock 33, endpoint 113198492 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨22588657426, 77309411328⟩, 33, [], 33⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22588657426 77309411328 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 153355 (mod 524288): B = 22613135122 (mod 77309411328), clock 33, endpoint 1019890406 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨22613135122, 77309411328⟩, 33, [], 33⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22613135122 77309411328 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 153486 (mod 524288): B = 22632451858 (mod 77309411328), clock 33, endpoint 37805987 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨22632451858, 77309411328⟩, 33, [], 33⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22632451858 77309411328 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 153570 (mod 524288): B = 22644838162 (mod 77309411328), clock 33, endpoint 113480030 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨22644838162, 77309411328⟩, 33, [], 33⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22644838162 77309411328 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 153573 (mod 524288): B = 22645280530 (mod 77309411328), clock 33, endpoint 37827416 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨22645280530, 77309411328⟩, 33, [], 33⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22645280530 77309411328 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 153813 (mod 524288): B = 22680669970 (mod 77309411328), clock 33, endpoint 340978781 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨22680669970, 77309411328⟩, 33, [], 33⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22680669970 77309411328 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 154226 (mod 524288): B = 22741569298 (mod 77309411328), clock 33, endpoint 113964779 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨22741569298, 77309411328⟩, 33, [], 33⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22741569298 77309411328 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 154298 (mod 524288): B = 22752186130 (mod 77309411328), clock 33, endpoint 342053948 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨22752186130, 77309411328⟩, 33, [], 33⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22752186130 77309411328 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 154311 (mod 524288): B = 22754103058 (mod 77309411328), clock 33, endpoint 342082766 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨22754103058, 77309411328⟩, 33, [], 33⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22754103058 77309411328 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 155019 (mod 524288): B = 22858501906 (mod 77309411328), clock 33, endpoint 1030956860 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨22858501906, 77309411328⟩, 33, [], 33⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22858501906 77309411328 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 155578 (mod 524288): B = 22940929810 (mod 77309411328), clock 33, endpoint 1034674499 + 3486784401 z. -/
def route450 : Chain :=
  ⟨⟨22940929810, 77309411328⟩, 33, [], 33⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22940929810 77309411328 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 156827 (mod 524288): B = 23125102354 (mod 77309411328), clock 33, endpoint 28160486669 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨23125102354, 77309411328⟩, 33, [], 33⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23125102354 77309411328 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 157029 (mod 524288): B = 23154888466 (mod 77309411328), clock 33, endpoint 3132973181 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨23154888466, 77309411328⟩, 33, [], 33⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23154888466 77309411328 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 157239 (mod 524288): B = 23185854226 (mod 77309411328), clock 33, endpoint 1045721000 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨23185854226, 77309411328⟩, 33, [], 33⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23185854226 77309411328 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 157866 (mod 524288): B = 23278309138 (mod 77309411328), clock 33, endpoint 349963625 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨23278309138, 77309411328⟩, 33, [], 33⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23278309138 77309411328 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 158013 (mod 524288): B = 23299985170 (mod 77309411328), clock 33, endpoint 116763167 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨23299985170, 77309411328⟩, 33, [], 33⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23299985170 77309411328 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 158413 (mod 524288): B = 23358967570 (mod 77309411328), clock 33, endpoint 39019583 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨23358967570, 77309411328⟩, 33, [], 33⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23358967570 77309411328 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 158523 (mod 524288): B = 23375187730 (mod 77309411328), clock 33, endpoint 28465026986 + 94143178827 z. -/
def route457 : Chain :=
  ⟨⟨23375187730, 77309411328⟩, 33, [], 33⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23375187730 77309411328 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 158910 (mod 524288): B = 23432253202 (mod 77309411328), clock 33, endpoint 39142001 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨23432253202, 77309411328⟩, 33, [], 33⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23432253202 77309411328 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 158917 (mod 524288): B = 23433285394 (mod 77309411328), clock 33, endpoint 117431174 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨23433285394, 77309411328⟩, 33, [], 33⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23433285394 77309411328 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 160306 (mod 524288): B = 23638101778 (mod 77309411328), clock 33, endpoint 118457570 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨23638101778, 77309411328⟩, 33, [], 33⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23638101778 77309411328 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 160535 (mod 524288): B = 23671869202 (mod 77309411328), clock 33, endpoint 1067641094 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨23671869202, 77309411328⟩, 33, [], 33⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23671869202 77309411328 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 161155 (mod 524288): B = 23763291922 (mod 77309411328), clock 33, endpoint 357254804 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨23763291922, 77309411328⟩, 33, [], 33⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23763291922 77309411328 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 161786 (mod 524288): B = 23856336658 (mod 77309411328), clock 33, endpoint 358653629 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨23856336658, 77309411328⟩, 33, [], 33⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23856336658 77309411328 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 162247 (mod 524288): B = 23924313874 (mod 77309411328), clock 33, endpoint 119891864 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨23924313874, 77309411328⟩, 33, [], 33⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23924313874 77309411328 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 163198 (mod 524288): B = 24064544530 (mod 77309411328), clock 33, endpoint 120594602 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨24064544530, 77309411328⟩, 33, [], 33⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24064544530 77309411328 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 163274 (mod 524288): B = 24075751186 (mod 77309411328), clock 33, endpoint 120650762 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨24075751186, 77309411328⟩, 33, [], 33⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24075751186 77309411328 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 164501 (mod 524288): B = 24256679698 (mod 77309411328), clock 33, endpoint 121557449 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨24256679698, 77309411328⟩, 33, [], 33⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24256679698 77309411328 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 164555 (mod 524288): B = 24264642322 (mod 77309411328), clock 33, endpoint 3283128470 + 10460353203 z. -/
def route468 : Chain :=
  ⟨⟨24264642322, 77309411328⟩, 33, [], 33⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24264642322 77309411328 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 164778 (mod 524288): B = 24297525010 (mod 77309411328), clock 33, endpoint 1095859226 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨24297525010, 77309411328⟩, 33, [], 33⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24297525010 77309411328 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 165095 (mod 524288): B = 24344268562 (mod 77309411328), clock 33, endpoint 13555154 + 43046721 z. -/
def route470 : Chain :=
  ⟨⟨24344268562, 77309411328⟩, 33, [], 33⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24344268562 77309411328 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 165447 (mod 524288): B = 24396173074 (mod 77309411328), clock 33, endpoint 40752164 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨24396173074, 77309411328⟩, 33, [], 33⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24396173074 77309411328 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 165466 (mod 524288): B = 24398974738 (mod 77309411328), clock 33, endpoint 40756844 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨24398974738, 77309411328⟩, 33, [], 33⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24398974738 77309411328 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 165530 (mod 524288): B = 24408411922 (mod 77309411328), clock 33, endpoint 1100860409 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨24408411922, 77309411328⟩, 33, [], 33⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24408411922 77309411328 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 166115 (mod 524288): B = 24494673682 (mod 77309411328), clock 33, endpoint 368250320 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨24494673682, 77309411328⟩, 33, [], 33⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24494673682 77309411328 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 166243 (mod 524288): B = 24513548050 (mod 77309411328), clock 33, endpoint 122844692 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨24513548050, 77309411328⟩, 33, [], 33⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24513548050 77309411328 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 166414 (mod 524288): B = 24538763026 (mod 77309411328), clock 33, endpoint 122971052 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨24538763026, 77309411328⟩, 33, [], 33⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24538763026 77309411328 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 166459 (mod 524288): B = 24545398546 (mod 77309411328), clock 33, endpoint 3321116201 + 10460353203 z. -/
def route477 : Chain :=
  ⟨⟨24545398546, 77309411328⟩, 33, [], 33⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24545398546 77309411328 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 166778 (mod 524288): B = 24592437010 (mod 77309411328), clock 33, endpoint 369720083 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨24592437010, 77309411328⟩, 33, [], 33⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24592437010 77309411328 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 167509 (mod 524288): B = 24700227346 (mod 77309411328), clock 33, endpoint 1114021775 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨24700227346, 77309411328⟩, 33, [], 33⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24700227346 77309411328 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 167722 (mod 524288): B = 24731635474 (mod 77309411328), clock 33, endpoint 371812781 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨24731635474, 77309411328⟩, 33, [], 33⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24731635474 77309411328 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 167726 (mod 524288): B = 24732225298 (mod 77309411328), clock 33, endpoint 123940550 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨24732225298, 77309411328⟩, 33, [], 33⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24732225298 77309411328 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 168455 (mod 524288): B = 24839720722 (mod 77309411328), clock 33, endpoint 373437722 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨24839720722, 77309411328⟩, 33, [], 33⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24839720722 77309411328 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 168558 (mod 524288): B = 24854908690 (mod 77309411328), clock 33, endpoint 41518451 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨24854908690, 77309411328⟩, 33, [], 33⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24854908690 77309411328 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 169202 (mod 524288): B = 24949870354 (mod 77309411328), clock 33, endpoint 125031233 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨24949870354, 77309411328⟩, 33, [], 33⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24949870354 77309411328 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 169469 (mod 524288): B = 24989241106 (mod 77309411328), clock 33, endpoint 10143511031 + 31381059609 z. -/
def route485 : Chain :=
  ⟨⟨24989241106, 77309411328⟩, 33, [], 33⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24989241106 77309411328 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 169798 (mod 524288): B = 25037754130 (mod 77309411328), clock 33, endpoint 41823884 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨25037754130, 77309411328⟩, 33, [], 33⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25037754130 77309411328 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 169918 (mod 524288): B = 25055448850 (mod 77309411328), clock 33, endpoint 41853440 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨25055448850, 77309411328⟩, 33, [], 33⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25055448850 77309411328 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 169982 (mod 524288): B = 25064886034 (mod 77309411328), clock 33, endpoint 1130468501 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨25064886034, 77309411328⟩, 33, [], 33⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25064886034 77309411328 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 170301 (mod 524288): B = 25111924498 (mod 77309411328), clock 33, endpoint 377530004 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨25111924498, 77309411328⟩, 33, [], 33⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25111924498 77309411328 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 170442 (mod 524288): B = 25132715794 (mod 77309411328), clock 33, endpoint 41982509 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨25132715794, 77309411328⟩, 33, [], 33⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25132715794 77309411328 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 170446 (mod 524288): B = 25133305618 (mod 77309411328), clock 33, endpoint 125950484 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨25133305618, 77309411328⟩, 33, [], 33⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25133305618 77309411328 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 170487 (mod 524288): B = 25139351314 (mod 77309411328), clock 33, endpoint 1133827004 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨25139351314, 77309411328⟩, 33, [], 33⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25139351314 77309411328 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 171133 (mod 524288): B = 25234607890 (mod 77309411328), clock 33, endpoint 126458138 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨25234607890, 77309411328⟩, 33, [], 33⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25234607890 77309411328 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 171205 (mod 524288): B = 25245224722 (mod 77309411328), clock 33, endpoint 379534025 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨25245224722, 77309411328⟩, 33, [], 33⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25245224722 77309411328 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 171555 (mod 524288): B = 25296834322 (mod 77309411328), clock 33, endpoint 42256658 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨25296834322, 77309411328⟩, 33, [], 33⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25296834322 77309411328 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 171566 (mod 524288): B = 25298456338 (mod 77309411328), clock 33, endpoint 380334305 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨25298456338, 77309411328⟩, 33, [], 33⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25298456338 77309411328 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 172413 (mod 524288): B = 25423351570 (mod 77309411328), clock 33, endpoint 382211966 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨25423351570, 77309411328⟩, 33, [], 33⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25423351570 77309411328 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 173093 (mod 524288): B = 25523621650 (mod 77309411328), clock 33, endpoint 127906472 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨25523621650, 77309411328⟩, 33, [], 33⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25523621650 77309411328 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 173255 (mod 524288): B = 25547509522 (mod 77309411328), clock 33, endpoint 128026181 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨25547509522, 77309411328⟩, 33, [], 33⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25547509522 77309411328 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 174085 (mod 524288): B = 25669898002 (mod 77309411328), clock 33, endpoint 385918517 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨25669898002, 77309411328⟩, 33, [], 33⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25669898002 77309411328 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 174542 (mod 524288): B = 25737285394 (mod 77309411328), clock 33, endpoint 14330801 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨25737285394, 77309411328⟩, 33, [], 33⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25737285394 77309411328 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 175139 (mod 524288): B = 25825316626 (mod 77309411328), clock 33, endpoint 129418355 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨25825316626, 77309411328⟩, 33, [], 33⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25825316626 77309411328 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 175198 (mod 524288): B = 25834016530 (mod 77309411328), clock 33, endpoint 43153985 + 129140163 z. -/
def route503 : Chain :=
  ⟨⟨25834016530, 77309411328⟩, 33, [], 33⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25834016530 77309411328 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 176109 (mod 524288): B = 25968348946 (mod 77309411328), clock 33, endpoint 130135133 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨25968348946, 77309411328⟩, 33, [], 33⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25968348946 77309411328 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 176474 (mod 524288): B = 26022170386 (mod 77309411328), clock 33, endpoint 43468283 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨26022170386, 77309411328⟩, 33, [], 33⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26022170386 77309411328 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 177082 (mod 524288): B = 26111823634 (mod 77309411328), clock 33, endpoint 392562380 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨26111823634, 77309411328⟩, 33, [], 33⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26111823634 77309411328 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 177138 (mod 524288): B = 26120081170 (mod 77309411328), clock 33, endpoint 392686523 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨26120081170, 77309411328⟩, 33, [], 33⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26120081170 77309411328 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 177470 (mod 524288): B = 26169036562 (mod 77309411328), clock 33, endpoint 43713614 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨26169036562, 77309411328⟩, 33, [], 33⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26169036562 77309411328 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 178450 (mod 524288): B = 26313543442 (mod 77309411328), clock 33, endpoint 131865005 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨26313543442, 77309411328⟩, 33, [], 33⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26313543442 77309411328 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 178525 (mod 524288): B = 26324602642 (mod 77309411328), clock 33, endpoint 131920427 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨26324602642, 77309411328⟩, 33, [], 33⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26324602642 77309411328 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 178693 (mod 524288): B = 26349375250 (mod 77309411328), clock 33, endpoint 396133706 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨26349375250, 77309411328⟩, 33, [], 33⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26349375250 77309411328 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 179099 (mod 524288): B = 26409242386 (mod 77309411328), clock 33, endpoint 3573303671 + 10460353203 z. -/
def route512 : Chain :=
  ⟨⟨26409242386, 77309411328⟩, 33, [], 33⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26409242386 77309411328 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 179213 (mod 524288): B = 26426052370 (mod 77309411328), clock 33, endpoint 44142941 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨26426052370, 77309411328⟩, 33, [], 33⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26426052370 77309411328 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 180379 (mod 524288): B = 26597986066 (mod 77309411328), clock 33, endpoint 32389574780 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨26597986066, 77309411328⟩, 33, [], 33⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26597986066 77309411328 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 180402 (mod 524288): B = 26601377554 (mod 77309411328), clock 33, endpoint 44435810 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨26601377554, 77309411328⟩, 33, [], 33⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26601377554 77309411328 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 180707 (mod 524288): B = 26646351634 (mod 77309411328), clock 33, endpoint 400598417 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨26646351634, 77309411328⟩, 33, [], 33⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26646351634 77309411328 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 182039 (mod 524288): B = 26842763026 (mod 77309411328), clock 33, endpoint 403551245 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨26842763026, 77309411328⟩, 33, [], 33⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26842763026 77309411328 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 182043 (mod 524288): B = 26843352850 (mod 77309411328), clock 33, endpoint 10896123017 + 31381059609 z. -/
def route518 : Chain :=
  ⟨⟨26843352850, 77309411328⟩, 33, [], 33⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26843352850 77309411328 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 182086 (mod 524288): B = 26849693458 (mod 77309411328), clock 33, endpoint 4983401 + 14348907 z. -/
def route519 : Chain :=
  ⟨⟨26849693458, 77309411328⟩, 33, [], 33⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26849693458 77309411328 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 182151 (mod 524288): B = 26859278098 (mod 77309411328), clock 33, endpoint 134599844 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨26859278098, 77309411328⟩, 33, [], 33⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26859278098 77309411328 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 182437 (mod 524288): B = 26901450514 (mod 77309411328), clock 33, endpoint 1213300640 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨26901450514, 77309411328⟩, 33, [], 33⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26901450514 77309411328 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 183685 (mod 524288): B = 27085475602 (mod 77309411328), clock 33, endpoint 407200160 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨27085475602, 77309411328⟩, 33, [], 33⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27085475602 77309411328 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 184154 (mod 524288): B = 27154632466 (mod 77309411328), clock 33, endpoint 408239858 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨27154632466, 77309411328⟩, 33, [], 33⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27154632466 77309411328 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 185214 (mod 524288): B = 27310935826 (mod 77309411328), clock 33, endpoint 136863236 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨27310935826, 77309411328⟩, 33, [], 33⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27310935826 77309411328 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 185531 (mod 524288): B = 27357679378 (mod 77309411328), clock 33, endpoint 3701631980 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨27357679378, 77309411328⟩, 33, [], 33⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27357679378 77309411328 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 185750 (mod 524288): B = 27389972242 (mod 77309411328), clock 33, endpoint 45753104 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨27389972242, 77309411328⟩, 33, [], 33⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27389972242 77309411328 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 186571 (mod 524288): B = 27511033618 (mod 77309411328), clock 33, endpoint 413597954 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨27511033618, 77309411328⟩, 33, [], 33⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27511033618 77309411328 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 186682 (mod 524288): B = 27527401234 (mod 77309411328), clock 33, endpoint 413844023 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨27527401234, 77309411328⟩, 33, [], 33⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27527401234 77309411328 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 187127 (mod 524288): B = 27593019154 (mod 77309411328), clock 33, endpoint 138276839 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨27593019154, 77309411328⟩, 33, [], 33⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27593019154 77309411328 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 187149 (mod 524288): B = 27596263186 (mod 77309411328), clock 33, endpoint 15365900 + 43046721 z. -/
def route530 : Chain :=
  ⟨⟨27596263186, 77309411328⟩, 33, [], 33⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27596263186 77309411328 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 187330 (mod 524288): B = 27622952722 (mod 77309411328), clock 33, endpoint 46142282 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨27622952722, 77309411328⟩, 33, [], 33⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27622952722 77309411328 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 188131 (mod 524288): B = 27741064978 (mod 77309411328), clock 33, endpoint 417056222 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨27741064978, 77309411328⟩, 33, [], 33⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27741064978 77309411328 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 188555 (mod 524288): B = 27803586322 (mod 77309411328), clock 33, endpoint 11285896313 + 31381059609 z. -/
def route533 : Chain :=
  ⟨⟨27803586322, 77309411328⟩, 33, [], 33⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27803586322 77309411328 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 188773 (mod 524288): B = 27835731730 (mod 77309411328), clock 33, endpoint 139493144 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨27835731730, 77309411328⟩, 33, [], 33⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27835731730 77309411328 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 188957 (mod 524288): B = 27862863634 (mod 77309411328), clock 33, endpoint 15514346 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨27862863634, 77309411328⟩, 33, [], 33⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27862863634 77309411328 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 190181 (mod 524288): B = 28043349778 (mod 77309411328), clock 33, endpoint 140533580 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨28043349778, 77309411328⟩, 33, [], 33⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28043349778 77309411328 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 190205 (mod 524288): B = 28046888722 (mod 77309411328), clock 33, endpoint 421653944 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨28046888722, 77309411328⟩, 33, [], 33⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28046888722 77309411328 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 190354 (mod 524288): B = 28068859666 (mod 77309411328), clock 33, endpoint 46887140 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨28068859666, 77309411328⟩, 33, [], 33⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28068859666 77309411328 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 190498 (mod 524288): B = 28090093330 (mod 77309411328), clock 33, endpoint 46922609 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨28090093330, 77309411328⟩, 33, [], 33⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28090093330 77309411328 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 191402 (mod 524288): B = 28223393554 (mod 77309411328), clock 33, endpoint 47145278 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨28223393554, 77309411328⟩, 33, [], 33⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28223393554 77309411328 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 191642 (mod 524288): B = 28258782994 (mod 77309411328), clock 33, endpoint 424839539 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨28258782994, 77309411328⟩, 33, [], 33⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28258782994 77309411328 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 191991 (mod 524288): B = 28310245138 (mod 77309411328), clock 33, endpoint 425613215 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨28310245138, 77309411328⟩, 33, [], 33⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28310245138 77309411328 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 192311 (mod 524288): B = 28357431058 (mod 77309411328), clock 33, endpoint 1278967808 + 3486784401 z. -/
def route543 : Chain :=
  ⟨⟨28357431058, 77309411328⟩, 33, [], 33⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28357431058 77309411328 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 193159 (mod 524288): B = 28482473746 (mod 77309411328), clock 33, endpoint 142734161 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨28482473746, 77309411328⟩, 33, [], 33⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28482473746 77309411328 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 193621 (mod 524288): B = 28550598418 (mod 77309411328), clock 33, endpoint 429226661 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨28550598418, 77309411328⟩, 33, [], 33⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28550598418 77309411328 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 194141 (mod 524288): B = 28627275538 (mod 77309411328), clock 33, endpoint 47819936 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨28627275538, 77309411328⟩, 33, [], 33⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28627275538 77309411328 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 194309 (mod 524288): B = 28652048146 (mod 77309411328), clock 33, endpoint 1292255534 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨28652048146, 77309411328⟩, 33, [], 33⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28652048146 77309411328 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 194634 (mod 524288): B = 28699971346 (mod 77309411328), clock 33, endpoint 1294416956 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨28699971346, 77309411328⟩, 33, [], 33⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28699971346 77309411328 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 195043 (mod 524288): B = 28760280850 (mod 77309411328), clock 33, endpoint 144126335 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨28760280850, 77309411328⟩, 33, [], 33⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28760280850 77309411328 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 195166 (mod 524288): B = 28778417938 (mod 77309411328), clock 33, endpoint 144217226 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨28778417938, 77309411328⟩, 33, [], 33⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28778417938 77309411328 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 195303 (mod 524288): B = 28798619410 (mod 77309411328), clock 33, endpoint 48106154 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨28798619410, 77309411328⟩, 33, [], 33⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28798619410 77309411328 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 195994 (mod 524288): B = 28900511506 (mod 77309411328), clock 33, endpoint 144829073 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨28900511506, 77309411328⟩, 33, [], 33⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28900511506 77309411328 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 196061 (mod 524288): B = 28910391058 (mod 77309411328), clock 33, endpoint 144878582 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨28910391058, 77309411328⟩, 33, [], 33⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28910391058 77309411328 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 196634 (mod 524288): B = 28994883346 (mod 77309411328), clock 33, endpoint 435905993 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨28994883346, 77309411328⟩, 33, [], 33⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28994883346 77309411328 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 197319 (mod 524288): B = 29095890706 (mod 77309411328), clock 33, endpoint 437424527 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨29095890706, 77309411328⟩, 33, [], 33⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29095890706 77309411328 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 197579 (mod 524288): B = 29134229266 (mod 77309411328), clock 33, endpoint 438000905 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨29134229266, 77309411328⟩, 33, [], 33⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29134229266 77309411328 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 197693 (mod 524288): B = 29151039250 (mod 77309411328), clock 33, endpoint 438253625 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨29151039250, 77309411328⟩, 33, [], 33⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29151039250 77309411328 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 197973 (mod 524288): B = 29192326930 (mod 77309411328), clock 33, endpoint 146291447 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨29192326930, 77309411328⟩, 33, [], 33⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29192326930 77309411328 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 198021 (mod 524288): B = 29199404818 (mod 77309411328), clock 33, endpoint 146326916 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨29199404818, 77309411328⟩, 33, [], 33⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29199404818 77309411328 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 198106 (mod 524288): B = 29211938578 (mod 77309411328), clock 33, endpoint 146389727 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨29211938578, 77309411328⟩, 33, [], 33⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29211938578 77309411328 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 198597 (mod 524288): B = 29284339474 (mod 77309411328), clock 33, endpoint 440257646 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨29284339474, 77309411328⟩, 33, [], 33⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29284339474 77309411328 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 198613 (mod 524288): B = 29286698770 (mod 77309411328), clock 33, endpoint 440293115 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨29286698770, 77309411328⟩, 33, [], 33⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29286698770 77309411328 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 199082 (mod 524288): B = 29355855634 (mod 77309411328), clock 33, endpoint 441332813 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨29355855634, 77309411328⟩, 33, [], 33⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29355855634 77309411328 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 199515 (mod 524288): B = 29419704082 (mod 77309411328), clock 33, endpoint 3980634320 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨29419704082, 77309411328⟩, 33, [], 33⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29419704082 77309411328 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 200989 (mod 524288): B = 29637054226 (mod 77309411328), clock 33, endpoint 148520108 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨29637054226, 77309411328⟩, 33, [], 33⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29637054226 77309411328 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 201018 (mod 524288): B = 29641330450 (mod 77309411328), clock 33, endpoint 148541537 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨29641330450, 77309411328⟩, 33, [], 33⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29641330450 77309411328 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 201061 (mod 524288): B = 29647671058 (mod 77309411328), clock 33, endpoint 445719935 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨29647671058, 77309411328⟩, 33, [], 33⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29647671058 77309411328 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 201074 (mod 524288): B = 29649587986 (mod 77309411328), clock 33, endpoint 445748753 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨29649587986, 77309411328⟩, 33, [], 33⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29649587986 77309411328 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 201274 (mod 524288): B = 29679079186 (mod 77309411328), clock 33, endpoint 4015729082 + 10460353203 z. -/
def route569 : Chain :=
  ⟨⟨29679079186, 77309411328⟩, 33, [], 33⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29679079186 77309411328 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 201783 (mod 524288): B = 29754134290 (mod 77309411328), clock 33, endpoint 1341961472 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨29754134290, 77309411328⟩, 33, [], 33⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29754134290 77309411328 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 202330 (mod 524288): B = 29834792722 (mod 77309411328), clock 33, endpoint 149511035 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨29834792722, 77309411328⟩, 33, [], 33⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29834792722 77309411328 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 202334 (mod 524288): B = 29835382546 (mod 77309411328), clock 33, endpoint 49837997 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨29835382546, 77309411328⟩, 33, [], 33⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29835382546 77309411328 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 202493 (mod 524288): B = 29858828050 (mod 77309411328), clock 33, endpoint 1346683340 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨29858828050, 77309411328⟩, 33, [], 33⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29858828050 77309411328 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 202590 (mod 524288): B = 29873131282 (mod 77309411328), clock 33, endpoint 16633685 + 43046721 z. -/
def route574 : Chain :=
  ⟨⟨29873131282, 77309411328⟩, 33, [], 33⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29873131282 77309411328 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 202631 (mod 524288): B = 29879176978 (mod 77309411328), clock 33, endpoint 449200370 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨29879176978, 77309411328⟩, 33, [], 33⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29879176978 77309411328 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 203589 (mod 524288): B = 30020439826 (mod 77309411328), clock 33, endpoint 451324100 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨30020439826, 77309411328⟩, 33, [], 33⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30020439826 77309411328 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 203781 (mod 524288): B = 30048751378 (mod 77309411328), clock 33, endpoint 1355249198 + 3486784401 z. -/
def route577 : Chain :=
  ⟨⟨30048751378, 77309411328⟩, 33, [], 33⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30048751378 77309411328 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 204427 (mod 524288): B = 30144007954 (mod 77309411328), clock 33, endpoint 1359545429 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨30144007954, 77309411328⟩, 33, [], 33⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30144007954 77309411328 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 204590 (mod 524288): B = 30168043282 (mod 77309411328), clock 33, endpoint 453543158 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨30168043282, 77309411328⟩, 33, [], 33⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30168043282 77309411328 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 205255 (mod 524288): B = 30266101522 (mod 77309411328), clock 33, endpoint 50557484 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨30266101522, 77309411328⟩, 33, [], 33⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30266101522 77309411328 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 205338 (mod 524288): B = 30278340370 (mod 77309411328), clock 33, endpoint 1365604049 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨30278340370, 77309411328⟩, 33, [], 33⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30278340370 77309411328 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 206851 (mod 524288): B = 30501441298 (mod 77309411328), clock 33, endpoint 1375666274 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨30501441298, 77309411328⟩, 33, [], 33⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30501441298 77309411328 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 207069 (mod 524288): B = 30533586706 (mod 77309411328), clock 33, endpoint 153012899 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨30533586706, 77309411328⟩, 33, [], 33⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30533586706 77309411328 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 207317 (mod 524288): B = 30570155794 (mod 77309411328), clock 33, endpoint 1378765415 + 3486784401 z. -/
def route584 : Chain :=
  ⟨⟨30570155794, 77309411328⟩, 33, [], 33⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30570155794 77309411328 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 207534 (mod 524288): B = 30602153746 (mod 77309411328), clock 33, endpoint 153356510 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨30602153746, 77309411328⟩, 33, [], 33⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30602153746 77309411328 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 207547 (mod 524288): B = 30604070674 (mod 77309411328), clock 33, endpoint 460098344 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨30604070674, 77309411328⟩, 33, [], 33⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30604070674 77309411328 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 207623 (mod 524288): B = 30615277330 (mod 77309411328), clock 33, endpoint 460266824 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨30615277330, 77309411328⟩, 33, [], 33⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30615277330 77309411328 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 208518 (mod 524288): B = 30747250450 (mod 77309411328), clock 33, endpoint 51361211 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨30747250450, 77309411328⟩, 33, [], 33⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30747250450 77309411328 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 208549 (mod 524288): B = 30751821586 (mod 77309411328), clock 33, endpoint 462319616 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨30751821586, 77309411328⟩, 33, [], 33⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30751821586 77309411328 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 208645 (mod 524288): B = 30765977362 (mod 77309411328), clock 33, endpoint 1387597295 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨30765977362, 77309411328⟩, 33, [], 33⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30765977362 77309411328 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 210250 (mod 524288): B = 31002644242 (mod 77309411328), clock 33, endpoint 51787829 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨31002644242, 77309411328⟩, 33, [], 33⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31002644242 77309411328 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 210563 (mod 524288): B = 31048797970 (mod 77309411328), clock 33, endpoint 466784327 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨31048797970, 77309411328⟩, 33, [], 33⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31048797970 77309411328 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 210758 (mod 524288): B = 31077551890 (mod 77309411328), clock 33, endpoint 17304320 + 43046721 z. -/
def route593 : Chain :=
  ⟨⟨31077551890, 77309411328⟩, 33, [], 33⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31077551890 77309411328 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 210915 (mod 524288): B = 31100702482 (mod 77309411328), clock 33, endpoint 467564654 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨31100702482, 77309411328⟩, 33, [], 33⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31100702482 77309411328 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 211390 (mod 524288): B = 31170744082 (mod 77309411328), clock 33, endpoint 52068629 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨31170744082, 77309411328⟩, 33, [], 33⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31170744082 77309411328 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 211858 (mod 524288): B = 31239753490 (mod 77309411328), clock 33, endpoint 17394635 + 43046721 z. -/
def route596 : Chain :=
  ⟨⟨31239753490, 77309411328⟩, 33, [], 33⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31239753490 77309411328 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 211895 (mod 524288): B = 31245209362 (mod 77309411328), clock 33, endpoint 469737155 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨31245209362, 77309411328⟩, 33, [], 33⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31245209362 77309411328 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 212007 (mod 524288): B = 31261724434 (mod 77309411328), clock 33, endpoint 156661814 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨31261724434, 77309411328⟩, 33, [], 33⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31261724434 77309411328 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 212210 (mod 524288): B = 31291658002 (mod 77309411328), clock 33, endpoint 52270607 + 129140163 z. -/
def route599 : Chain :=
  ⟨⟨31291658002, 77309411328⟩, 33, [], 33⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31291658002 77309411328 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 212221 (mod 524288): B = 31293280018 (mod 77309411328), clock 33, endpoint 470459846 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨31293280018, 77309411328⟩, 33, [], 33⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31293280018 77309411328 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 212293 (mod 524288): B = 31303896850 (mod 77309411328), clock 33, endpoint 1411858370 + 3486784401 z. -/
def route601 : Chain :=
  ⟨⟨31303896850, 77309411328⟩, 33, [], 33⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31303896850 77309411328 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 212901 (mod 524288): B = 31393550098 (mod 77309411328), clock 33, endpoint 157322432 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨31393550098, 77309411328⟩, 33, [], 33⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31393550098 77309411328 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 213178 (mod 524288): B = 31434395410 (mod 77309411328), clock 33, endpoint 12759696659 + 31381059609 z. -/
def route603 : Chain :=
  ⟨⟨31434395410, 77309411328⟩, 33, [], 33⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31434395410 77309411328 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 213198 (mod 524288): B = 31437344530 (mod 77309411328), clock 33, endpoint 52513967 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨31437344530, 77309411328⟩, 33, [], 33⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31437344530 77309411328 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 213342 (mod 524288): B = 31458578194 (mod 77309411328), clock 33, endpoint 52549436 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨31458578194, 77309411328⟩, 33, [], 33⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31458578194 77309411328 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 213882 (mod 524288): B = 31538204434 (mod 77309411328), clock 33, endpoint 1422426035 + 3486784401 z. -/
def route606 : Chain :=
  ⟨⟨31538204434, 77309411328⟩, 33, [], 33⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31538204434 77309411328 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 213938 (mod 524288): B = 31546461970 (mod 77309411328), clock 33, endpoint 158088719 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨31546461970, 77309411328⟩, 33, [], 33⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31546461970 77309411328 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 214010 (mod 524288): B = 31557078802 (mod 77309411328), clock 33, endpoint 474425768 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨31557078802, 77309411328⟩, 33, [], 33⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31557078802 77309411328 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 214766 (mod 524288): B = 31668555538 (mod 77309411328), clock 33, endpoint 1428305096 + 3486784401 z. -/
def route609 : Chain :=
  ⟨⟨31668555538, 77309411328⟩, 33, [], 33⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31668555538 77309411328 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 215013 (mod 524288): B = 31704977170 (mod 77309411328), clock 33, endpoint 158883086 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨31704977170, 77309411328⟩, 33, [], 33⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31704977170 77309411328 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 215523 (mod 524288): B = 31780179730 (mod 77309411328), clock 33, endpoint 477779843 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨31780179730, 77309411328⟩, 33, [], 33⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31780179730 77309411328 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 215898 (mod 524288): B = 31835475730 (mod 77309411328), clock 33, endpoint 159537053 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨31835475730, 77309411328⟩, 33, [], 33⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31835475730 77309411328 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 215902 (mod 524288): B = 31836065554 (mod 77309411328), clock 33, endpoint 478620029 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨31836065554, 77309411328⟩, 33, [], 33⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31836065554 77309411328 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 216890 (mod 524288): B = 31981752082 (mod 77309411328), clock 33, endpoint 480810260 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨31981752082, 77309411328⟩, 33, [], 33⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31981752082 77309411328 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 217925 (mod 524288): B = 32134369042 (mod 77309411328), clock 33, endpoint 161034896 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨32134369042, 77309411328⟩, 33, [], 33⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32134369042 77309411328 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 218381 (mod 524288): B = 32201608978 (mod 77309411328), clock 33, endpoint 17930207 + 43046721 z. -/
def route616 : Chain :=
  ⟨⟨32201608978, 77309411328⟩, 33, [], 33⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32201608978 77309411328 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 218501 (mod 524288): B = 32219303698 (mod 77309411328), clock 33, endpoint 484381586 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨32219303698, 77309411328⟩, 33, [], 33⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32219303698 77309411328 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 218629 (mod 524288): B = 32238178066 (mod 77309411328), clock 33, endpoint 161555114 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨32238178066, 77309411328⟩, 33, [], 33⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32238178066 77309411328 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 219390 (mod 524288): B = 32350392082 (mod 77309411328), clock 33, endpoint 162117452 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨32350392082, 77309411328⟩, 33, [], 33⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32350392082 77309411328 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 221251 (mod 524288): B = 32624807698 (mod 77309411328), clock 33, endpoint 4414301003 + 10460353203 z. -/
def route620 : Chain :=
  ⟨⟨32624807698, 77309411328⟩, 33, [], 33⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32624807698 77309411328 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 221258 (mod 524288): B = 32625839890 (mod 77309411328), clock 33, endpoint 54499268 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨32625839890, 77309411328⟩, 33, [], 33⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32625839890 77309411328 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 221495 (mod 524288): B = 32660786962 (mod 77309411328), clock 33, endpoint 491018798 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨32660786962, 77309411328⟩, 33, [], 33⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32660786962 77309411328 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 221498 (mod 524288): B = 32661229330 (mod 77309411328), clock 33, endpoint 491025449 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨32661229330, 77309411328⟩, 33, [], 33⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32661229330 77309411328 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 221626 (mod 524288): B = 32680103698 (mod 77309411328), clock 33, endpoint 163769735 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨32680103698, 77309411328⟩, 33, [], 33⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32680103698 77309411328 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 222333 (mod 524288): B = 32784355090 (mod 77309411328), clock 33, endpoint 54764057 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨32784355090, 77309411328⟩, 33, [], 33⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32784355090 77309411328 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 223363 (mod 524288): B = 32936234770 (mod 77309411328), clock 33, endpoint 495159851 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨32936234770, 77309411328⟩, 33, [], 33⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32936234770 77309411328 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 223493 (mod 524288): B = 32955404050 (mod 77309411328), clock 33, endpoint 495448040 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨32955404050, 77309411328⟩, 33, [], 33⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32955404050 77309411328 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 225330 (mod 524288): B = 33226280722 (mod 77309411328), clock 33, endpoint 55502264 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨33226280722, 77309411328⟩, 33, [], 33⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33226280722 77309411328 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 226298 (mod 524288): B = 33369018130 (mod 77309411328), clock 33, endpoint 1504998812 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨33369018130, 77309411328⟩, 33, [], 33⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33369018130 77309411328 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 226338 (mod 524288): B = 33374916370 (mod 77309411328), clock 33, endpoint 18583517 + 43046721 z. -/
def route630 : Chain :=
  ⟨⟨33374916370, 77309411328⟩, 33, [], 33⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33374916370 77309411328 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 226842 (mod 524288): B = 33449234194 (mod 77309411328), clock 33, endpoint 502872230 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨33449234194, 77309411328⟩, 33, [], 33⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33449234194 77309411328 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 226887 (mod 524288): B = 33455869714 (mod 77309411328), clock 33, endpoint 167657330 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨33455869714, 77309411328⟩, 33, [], 33⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33455869714 77309411328 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 227165 (mod 524288): B = 33496862482 (mod 77309411328), clock 33, endpoint 55954253 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨33496862482, 77309411328⟩, 33, [], 33⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33496862482 77309411328 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 227222 (mod 524288): B = 33505267474 (mod 77309411328), clock 33, endpoint 55968293 + 129140163 z. -/
def route634 : Chain :=
  ⟨⟨33505267474, 77309411328⟩, 33, [], 33⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33505267474 77309411328 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 227271 (mod 524288): B = 33512492818 (mod 77309411328), clock 33, endpoint 55980362 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨33512492818, 77309411328⟩, 33, [], 33⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33512492818 77309411328 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 227306 (mod 524288): B = 33517653778 (mod 77309411328), clock 33, endpoint 167966948 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨33517653778, 77309411328⟩, 33, [], 33⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33517653778 77309411328 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 227309 (mod 524288): B = 33518096146 (mod 77309411328), clock 33, endpoint 55989722 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨33518096146, 77309411328⟩, 33, [], 33⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33518096146 77309411328 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 227459 (mod 524288): B = 33540214546 (mod 77309411328), clock 33, endpoint 1512720056 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨33540214546, 77309411328⟩, 33, [], 33⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33540214546 77309411328 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 227483 (mod 524288): B = 33543753490 (mod 77309411328), clock 33, endpoint 3308667831182 + 7625597484987 z. -/
def route639 : Chain :=
  ⟨⟨33543753490, 77309411328⟩, 33, [], 33⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33543753490 77309411328 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 228453 (mod 524288): B = 33686785810 (mod 77309411328), clock 33, endpoint 506443556 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨33686785810, 77309411328⟩, 33, [], 33⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33686785810 77309411328 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 228821 (mod 524288): B = 33741049618 (mod 77309411328), clock 33, endpoint 507259352 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨33741049618, 77309411328⟩, 33, [], 33⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33741049618 77309411328 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 228914 (mod 524288): B = 33754763026 (mod 77309411328), clock 33, endpoint 169155173 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨33754763026, 77309411328⟩, 33, [], 33⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33754763026 77309411328 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 228938 (mod 524288): B = 33758301970 (mod 77309411328), clock 33, endpoint 507518723 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨33758301970, 77309411328⟩, 33, [], 33⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33758301970 77309411328 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 229490 (mod 524288): B = 33839697682 (mod 77309411328), clock 33, endpoint 508742417 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨33839697682, 77309411328⟩, 33, [], 33⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33839697682 77309411328 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 229691 (mod 524288): B = 33869336338 (mod 77309411328), clock 33, endpoint 4582692002 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨33869336338, 77309411328⟩, 33, [], 33⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33869336338 77309411328 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 229955 (mod 524288): B = 33908264722 (mod 77309411328), clock 33, endpoint 1529319737 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨33908264722, 77309411328⟩, 33, [], 33⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33908264722 77309411328 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 230085 (mod 524288): B = 33927434002 (mod 77309411328), clock 33, endpoint 13771658738 + 31381059609 z. -/
def route647 : Chain :=
  ⟨⟨33927434002, 77309411328⟩, 33, [], 33⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33927434002 77309411328 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 230795 (mod 524288): B = 34032127762 (mod 77309411328), clock 33, endpoint 4604718503 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨34032127762, 77309411328⟩, 33, [], 33⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34032127762 77309411328 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 230826 (mod 524288): B = 34036698898 (mod 77309411328), clock 33, endpoint 170568038 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨34036698898, 77309411328⟩, 33, [], 33⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34036698898 77309411328 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 232190 (mod 524288): B = 34237828882 (mod 77309411328), clock 33, endpoint 57191987 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨34237828882, 77309411328⟩, 33, [], 33⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34237828882 77309411328 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 232219 (mod 524288): B = 34242105106 (mod 77309411328), clock 33, endpoint 4633129496 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨34242105106, 77309411328⟩, 33, [], 33⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34242105106 77309411328 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 232342 (mod 524288): B = 34260242194 (mod 77309411328), clock 33, endpoint 57229427 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨34260242194, 77309411328⟩, 33, [], 33⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34260242194 77309411328 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 232894 (mod 524288): B = 34341637906 (mod 77309411328), clock 33, endpoint 19121798 + 43046721 z. -/
def route653 : Chain :=
  ⟨⟨34341637906, 77309411328⟩, 33, [], 33⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34341637906 77309411328 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 232967 (mod 524288): B = 34352402194 (mod 77309411328), clock 33, endpoint 172150121 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨34352402194, 77309411328⟩, 33, [], 33⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34352402194 77309411328 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 234093 (mod 524288): B = 34518437650 (mod 77309411328), clock 33, endpoint 57660725 + 129140163 z. -/
def route655 : Chain :=
  ⟨⟨34518437650, 77309411328⟩, 33, [], 33⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34518437650 77309411328 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 234566 (mod 524288): B = 34588184338 (mod 77309411328), clock 33, endpoint 6419693 + 14348907 z. -/
def route656 : Chain :=
  ⟨⟨34588184338, 77309411328⟩, 33, [], 33⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34588184338 77309411328 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 234587 (mod 524288): B = 34591280914 (mod 77309411328), clock 33, endpoint 4680374744 + 10460353203 z. -/
def route657 : Chain :=
  ⟨⟨34591280914, 77309411328⟩, 33, [], 33⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34591280914 77309411328 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 234851 (mod 524288): B = 34630209298 (mod 77309411328), clock 33, endpoint 173542295 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨34630209298, 77309411328⟩, 33, [], 33⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34630209298 77309411328 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 235194 (mod 524288): B = 34680786706 (mod 77309411328), clock 33, endpoint 1564161779 + 3486784401 z. -/
def route659 : Chain :=
  ⟨⟨34680786706, 77309411328⟩, 33, [], 33⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34680786706 77309411328 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 236090 (mod 524288): B = 34812907282 (mod 77309411328), clock 33, endpoint 523373546 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨34812907282, 77309411328⟩, 33, [], 33⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34812907282 77309411328 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 236518 (mod 524288): B = 34876018450 (mod 77309411328), clock 33, endpoint 19419347 + 43046721 z. -/
def route661 : Chain :=
  ⟨⟨34876018450, 77309411328⟩, 33, [], 33⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34876018450 77309411328 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 236850 (mod 524288): B = 34924973842 (mod 77309411328), clock 33, endpoint 525058343 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨34924973842, 77309411328⟩, 33, [], 33⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34924973842 77309411328 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 236925 (mod 524288): B = 34936033042 (mod 77309411328), clock 33, endpoint 175074869 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨34936033042, 77309411328⟩, 33, [], 33⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34936033042 77309411328 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 237090 (mod 524288): B = 34960363282 (mod 77309411328), clock 33, endpoint 58398932 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨34960363282, 77309411328⟩, 33, [], 33⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34960363282 77309411328 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 237150 (mod 524288): B = 34969210642 (mod 77309411328), clock 33, endpoint 175241132 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨34969210642, 77309411328⟩, 33, [], 33⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34969210642 77309411328 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 237411 (mod 524288): B = 35007696658 (mod 77309411328), clock 33, endpoint 1578905966 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨35007696658, 77309411328⟩, 33, [], 33⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35007696658 77309411328 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 237914 (mod 524288): B = 35081867026 (mod 77309411328), clock 33, endpoint 175805687 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨35081867026, 77309411328⟩, 33, [], 33⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35081867026 77309411328 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 237962 (mod 524288): B = 35088944914 (mod 77309411328), clock 33, endpoint 175841156 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨35088944914, 77309411328⟩, 33, [], 33⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35088944914 77309411328 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 237963 (mod 524288): B = 35089092370 (mod 77309411328), clock 33, endpoint 14243193434 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨35089092370, 77309411328⟩, 33, [], 33⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35089092370 77309411328 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 238139 (mod 524288): B = 35115044626 (mod 77309411328), clock 33, endpoint 4751242616 + 10460353203 z. -/
def route670 : Chain :=
  ⟨⟨35115044626, 77309411328⟩, 33, [], 33⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35115044626 77309411328 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 238405 (mod 524288): B = 35154267922 (mod 77309411328), clock 33, endpoint 528505526 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨35154267922, 77309411328⟩, 33, [], 33⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35154267922 77309411328 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 238866 (mod 524288): B = 35222245138 (mod 77309411328), clock 33, endpoint 176509163 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨35222245138, 77309411328⟩, 33, [], 33⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35222245138 77309411328 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 239922 (mod 524288): B = 35377958674 (mod 77309411328), clock 33, endpoint 177289490 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨35377958674, 77309411328⟩, 33, [], 33⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35377958674 77309411328 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 240106 (mod 524288): B = 35405090578 (mod 77309411328), clock 33, endpoint 59141819 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨35405090578, 77309411328⟩, 33, [], 33⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35405090578 77309411328 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 241155 (mod 524288): B = 35559771922 (mod 77309411328), clock 33, endpoint 4811416463 + 10460353203 z. -/
def route675 : Chain :=
  ⟨⟨35559771922, 77309411328⟩, 33, [], 33⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35559771922 77309411328 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 241162 (mod 524288): B = 35560804114 (mod 77309411328), clock 33, endpoint 59401928 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨35560804114, 77309411328⟩, 33, [], 33⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35560804114 77309411328 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 241853 (mod 524288): B = 35662696210 (mod 77309411328), clock 33, endpoint 178716395 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨35662696210, 77309411328⟩, 33, [], 33⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35662696210 77309411328 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 241863 (mod 524288): B = 35664170770 (mod 77309411328), clock 33, endpoint 178723784 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨35664170770, 77309411328⟩, 33, [], 33⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35664170770 77309411328 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 242066 (mod 524288): B = 35694104338 (mod 77309411328), clock 33, endpoint 59624597 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨35694104338, 77309411328⟩, 33, [], 33⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35694104338 77309411328 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 242379 (mod 524288): B = 35740258066 (mod 77309411328), clock 33, endpoint 537315239 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨35740258066, 77309411328⟩, 33, [], 33⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35740258066 77309411328 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 242890 (mod 524288): B = 35815608082 (mod 77309411328), clock 33, endpoint 179482682 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨35815608082, 77309411328⟩, 33, [], 33⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35815608082 77309411328 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 243198 (mod 524288): B = 35861024530 (mod 77309411328), clock 33, endpoint 59903426 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨35861024530, 77309411328⟩, 33, [], 33⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35861024530 77309411328 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 243467 (mod 524288): B = 35900690194 (mod 77309411328), clock 33, endpoint 4857544424 + 10460353203 z. -/
def route683 : Chain :=
  ⟨⟨35900690194, 77309411328⟩, 33, [], 33⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35900690194 77309411328 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 243738 (mod 524288): B = 35940650770 (mod 77309411328), clock 33, endpoint 1620983765 + 3486784401 z. -/
def route684 : Chain :=
  ⟨⟨35940650770, 77309411328⟩, 33, [], 33⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35940650770 77309411328 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 243866 (mod 524288): B = 35959525138 (mod 77309411328), clock 33, endpoint 540611678 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨35959525138, 77309411328⟩, 33, [], 33⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35959525138 77309411328 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 244082 (mod 524288): B = 35991375634 (mod 77309411328), clock 33, endpoint 541090514 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨35991375634, 77309411328⟩, 33, [], 33⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35991375634 77309411328 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 245082 (mod 524288): B = 36138831634 (mod 77309411328), clock 33, endpoint 60367484 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨36138831634, 77309411328⟩, 33, [], 33⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36138831634 77309411328 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 245431 (mod 524288): B = 36190293778 (mod 77309411328), clock 33, endpoint 181360343 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨36190293778, 77309411328⟩, 33, [], 33⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36190293778 77309411328 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 245717 (mod 524288): B = 36232466194 (mod 77309411328), clock 33, endpoint 1634145131 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨36232466194, 77309411328⟩, 33, [], 33⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36232466194 77309411328 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 245845 (mod 524288): B = 36251340562 (mod 77309411328), clock 33, endpoint 544998800 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨36251340562, 77309411328⟩, 33, [], 33⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36251340562 77309411328 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 246366 (mod 524288): B = 36328165138 (mod 77309411328), clock 33, endpoint 60683753 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨36328165138, 77309411328⟩, 33, [], 33⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36328165138 77309411328 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 246918 (mod 524288): B = 36409560850 (mod 77309411328), clock 33, endpoint 20273240 + 43046721 z. -/
def route692 : Chain :=
  ⟨⟨36409560850, 77309411328⟩, 33, [], 33⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36409560850 77309411328 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 247114 (mod 524288): B = 36438462226 (mod 77309411328), clock 33, endpoint 182603990 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨36438462226, 77309411328⟩, 33, [], 33⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36438462226 77309411328 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 247363 (mod 524288): B = 36475178770 (mod 77309411328), clock 33, endpoint 1645091876 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨36475178770, 77309411328⟩, 33, [], 33⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36475178770 77309411328 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 248178 (mod 524288): B = 36595355410 (mod 77309411328), clock 33, endpoint 1650512045 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨36595355410, 77309411328⟩, 33, [], 33⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36595355410 77309411328 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 248411 (mod 524288): B = 36629712658 (mod 77309411328), clock 33, endpoint 4956184838 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨36629712658, 77309411328⟩, 33, [], 33⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36629712658 77309411328 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 249306 (mod 524288): B = 36761685778 (mod 77309411328), clock 33, endpoint 61407920 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨36761685778, 77309411328⟩, 33, [], 33⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36761685778 77309411328 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 249859 (mod 524288): B = 36843228946 (mod 77309411328), clock 33, endpoint 1661691557 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨36843228946, 77309411328⟩, 33, [], 33⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36843228946 77309411328 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 250286 (mod 524288): B = 36906192658 (mod 77309411328), clock 33, endpoint 61649309 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨36906192658, 77309411328⟩, 33, [], 33⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36906192658 77309411328 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 250298 (mod 524288): B = 36907962130 (mod 77309411328), clock 33, endpoint 554870378 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨36907962130, 77309411328⟩, 33, [], 33⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36907962130 77309411328 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 250635 (mod 524288): B = 36957654802 (mod 77309411328), clock 33, endpoint 1666852355 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨36957654802, 77309411328⟩, 33, [], 33⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36957654802 77309411328 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 250821 (mod 524288): B = 36985081618 (mod 77309411328), clock 33, endpoint 556029785 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨36985081618, 77309411328⟩, 33, [], 33⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36985081618 77309411328 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 251206 (mod 524288): B = 37041852178 (mod 77309411328), clock 33, endpoint 61875920 + 129140163 z. -/
def route703 : Chain :=
  ⟨⟨37041852178, 77309411328⟩, 33, [], 33⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37041852178 77309411328 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 251459 (mod 524288): B = 37079158546 (mod 77309411328), clock 33, endpoint 5016997136 + 10460353203 z. -/
def route704 : Chain :=
  ⟨⟨37079158546, 77309411328⟩, 33, [], 33⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37079158546 77309411328 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 252045 (mod 524288): B = 37165567762 (mod 77309411328), clock 33, endpoint 62082578 + 129140163 z. -/
def route705 : Chain :=
  ⟨⟨37165567762, 77309411328⟩, 33, [], 33⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37165567762 77309411328 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 252101 (mod 524288): B = 37173825298 (mod 77309411328), clock 33, endpoint 1676602010 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨37173825298, 77309411328⟩, 33, [], 33⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37173825298 77309411328 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 252189 (mod 524288): B = 37186801426 (mod 77309411328), clock 33, endpoint 62118047 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨37186801426, 77309411328⟩, 33, [], 33⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37186801426 77309411328 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 252477 (mod 524288): B = 37229268754 (mod 77309411328), clock 33, endpoint 45335770247 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨37229268754, 77309411328⟩, 33, [], 33⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37229268754 77309411328 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 252842 (mod 524288): B = 37283090194 (mod 77309411328), clock 33, endpoint 186836672 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨37283090194, 77309411328⟩, 33, [], 33⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37283090194 77309411328 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 252871 (mod 524288): B = 37287366418 (mod 77309411328), clock 33, endpoint 186858101 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨37287366418, 77309411328⟩, 33, [], 33⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37287366418 77309411328 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 252890 (mod 524288): B = 37290168082 (mod 77309411328), clock 33, endpoint 186872141 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨37290168082, 77309411328⟩, 33, [], 33⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37290168082 77309411328 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 252909 (mod 524288): B = 37292969746 (mod 77309411328), clock 33, endpoint 186886181 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨37292969746, 77309411328⟩, 33, [], 33⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37292969746 77309411328 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 252997 (mod 524288): B = 37305945874 (mod 77309411328), clock 33, endpoint 560853623 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨37305945874, 77309411328⟩, 33, [], 33⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37305945874 77309411328 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 253189 (mod 524288): B = 37334257426 (mod 77309411328), clock 33, endpoint 1683837767 + 3486784401 z. -/
def route714 : Chain :=
  ⟨⟨37334257426, 77309411328⟩, 33, [], 33⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37334257426 77309411328 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 254723 (mod 524288): B = 37560454930 (mod 77309411328), clock 33, endpoint 1694039654 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨37560454930, 77309411328⟩, 33, [], 33⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37560454930 77309411328 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 255026 (mod 524288): B = 37605134098 (mod 77309411328), clock 33, endpoint 565351589 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨37605134098, 77309411328⟩, 33, [], 33⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37605134098 77309411328 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 255331 (mod 524288): B = 37650108178 (mod 77309411328), clock 33, endpoint 566027723 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨37650108178, 77309411328⟩, 33, [], 33⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37650108178 77309411328 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 255706 (mod 524288): B = 37705404178 (mod 77309411328), clock 33, endpoint 188953013 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨37705404178, 77309411328⟩, 33, [], 33⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37705404178 77309411328 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 256055 (mod 524288): B = 37756866322 (mod 77309411328), clock 33, endpoint 1702898138 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨37756866322, 77309411328⟩, 33, [], 33⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37756866322 77309411328 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 256154 (mod 524288): B = 37771464466 (mod 77309411328), clock 33, endpoint 1703556542 + 3486784401 z. -/
def route720 : Chain :=
  ⟨⟨37771464466, 77309411328⟩, 33, [], 33⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37771464466 77309411328 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 256259 (mod 524288): B = 37786947346 (mod 77309411328), clock 33, endpoint 1704254843 + 3486784401 z. -/
def route721 : Chain :=
  ⟨⟨37786947346, 77309411328⟩, 33, [], 33⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37786947346 77309411328 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 256629 (mod 524288): B = 37841506066 (mod 77309411328), clock 33, endpoint 189635060 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨37841506066, 77309411328⟩, 33, [], 33⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37841506066 77309411328 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 256743 (mod 524288): B = 37858316050 (mod 77309411328), clock 33, endpoint 189719300 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨37858316050, 77309411328⟩, 33, [], 33⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37858316050 77309411328 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 257005 (mod 524288): B = 37896949522 (mod 77309411328), clock 33, endpoint 569738711 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨37896949522, 77309411328⟩, 33, [], 33⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37896949522 77309411328 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 257165 (mod 524288): B = 37920542482 (mod 77309411328), clock 33, endpoint 63343712 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨37920542482, 77309411328⟩, 33, [], 33⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37920542482 77309411328 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 257253 (mod 524288): B = 37933518610 (mod 77309411328), clock 33, endpoint 570288485 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨37933518610, 77309411328⟩, 33, [], 33⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37933518610 77309411328 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 257533 (mod 524288): B = 37974806290 (mod 77309411328), clock 33, endpoint 190303067 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨37974806290, 77309411328⟩, 33, [], 33⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37974806290 77309411328 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 257591 (mod 524288): B = 37983358738 (mod 77309411328), clock 33, endpoint 1713113327 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨37983358738, 77309411328⟩, 33, [], 33⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37983358738 77309411328 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 257605 (mod 524288): B = 37985423122 (mod 77309411328), clock 33, endpoint 571068812 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨37985423122, 77309411328⟩, 33, [], 33⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37985423122 77309411328 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 257982 (mod 524288): B = 38041014034 (mod 77309411328), clock 33, endpoint 63544952 + 129140163 z. -/
def route730 : Chain :=
  ⟨⟨38041014034, 77309411328⟩, 33, [], 33⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38041014034 77309411328 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 258133 (mod 524288): B = 38063279890 (mod 77309411328), clock 33, endpoint 1716717908 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨38063279890, 77309411328⟩, 33, [], 33⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38063279890 77309411328 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 258198 (mod 524288): B = 38072864530 (mod 77309411328), clock 33, endpoint 190794467 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨38072864530, 77309411328⟩, 33, [], 33⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38072864530 77309411328 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 258875 (mod 524288): B = 38172692242 (mod 77309411328), clock 33, endpoint 5164957757 + 10460353203 z. -/
def route733 : Chain :=
  ⟨⟨38172692242, 77309411328⟩, 33, [], 33⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38172692242 77309411328 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 259941 (mod 524288): B = 38329880338 (mod 77309411328), clock 33, endpoint 15558678308 + 31381059609 z. -/
def route734 : Chain :=
  ⟨⟨38329880338, 77309411328⟩, 33, [], 33⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38329880338 77309411328 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 260010 (mod 524288): B = 38340054802 (mod 77309411328), clock 33, endpoint 64044479 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨38340054802, 77309411328⟩, 33, [], 33⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38340054802 77309411328 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 260323 (mod 524288): B = 38386208530 (mod 77309411328), clock 33, endpoint 577094177 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨38386208530, 77309411328⟩, 33, [], 33⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38386208530 77309411328 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 260378 (mod 524288): B = 38394318610 (mod 77309411328), clock 33, endpoint 192405368 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨38394318610, 77309411328⟩, 33, [], 33⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38394318610 77309411328 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 260682 (mod 524288): B = 38439145234 (mod 77309411328), clock 33, endpoint 192630008 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨38439145234, 77309411328⟩, 33, [], 33⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38439145234 77309411328 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 260701 (mod 524288): B = 38441946898 (mod 77309411328), clock 33, endpoint 192644048 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨38441946898, 77309411328⟩, 33, [], 33⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38441946898 77309411328 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 260773 (mod 524288): B = 38452563730 (mod 77309411328), clock 33, endpoint 578091755 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨38452563730, 77309411328⟩, 33, [], 33⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38452563730 77309411328 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 261143 (mod 524288): B = 38507122450 (mod 77309411328), clock 33, endpoint 1736735951 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨38507122450, 77309411328⟩, 33, [], 33⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38507122450 77309411328 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 261767 (mod 524288): B = 38599134994 (mod 77309411328), clock 33, endpoint 193431764 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨38599134994, 77309411328⟩, 33, [], 33⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38599134994 77309411328 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 262357 (mod 524288): B = 38686134034 (mod 77309411328), clock 33, endpoint 193867742 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨38686134034, 77309411328⟩, 33, [], 33⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38686134034 77309411328 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 263109 (mod 524288): B = 38797020946 (mod 77309411328), clock 33, endpoint 1749810863 + 3486784401 z. -/
def route744 : Chain :=
  ⟨⟨38797020946, 77309411328⟩, 33, [], 33⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38797020946 77309411328 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 263174 (mod 524288): B = 38806605586 (mod 77309411328), clock 33, endpoint 194471462 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨38806605586, 77309411328⟩, 33, [], 33⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38806605586 77309411328 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 263447 (mod 524288): B = 38846861074 (mod 77309411328), clock 33, endpoint 5256176204 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨38846861074, 77309411328⟩, 33, [], 33⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38846861074 77309411328 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 263774 (mod 524288): B = 38895079186 (mod 77309411328), clock 33, endpoint 194914829 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨38895079186, 77309411328⟩, 33, [], 33⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38895079186 77309411328 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 264174 (mod 524288): B = 38954061586 (mod 77309411328), clock 33, endpoint 195210407 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨38954061586, 77309411328⟩, 33, [], 33⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38954061586 77309411328 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 264234 (mod 524288): B = 38962908946 (mod 77309411328), clock 33, endpoint 65084915 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨38962908946, 77309411328⟩, 33, [], 33⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38962908946 77309411328 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 264326 (mod 524288): B = 38976474898 (mod 77309411328), clock 33, endpoint 65107577 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨38976474898, 77309411328⟩, 33, [], 33⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38976474898 77309411328 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 264973 (mod 524288): B = 39071878930 (mod 77309411328), clock 33, endpoint 21755648 + 43046721 z. -/
def route751 : Chain :=
  ⟨⟨39071878930, 77309411328⟩, 33, [], 33⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39071878930 77309411328 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 265138 (mod 524288): B = 39096209170 (mod 77309411328), clock 33, endpoint 65307584 + 129140163 z. -/
def route752 : Chain :=
  ⟨⟨39096209170, 77309411328⟩, 33, [], 33⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39096209170 77309411328 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 265274 (mod 524288): B = 39116263186 (mod 77309411328), clock 33, endpoint 1764209222 + 3486784401 z. -/
def route753 : Chain :=
  ⟨⟨39116263186, 77309411328⟩, 33, [], 33⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39116263186 77309411328 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 265335 (mod 524288): B = 39125258002 (mod 77309411328), clock 33, endpoint 196068323 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨39125258002, 77309411328⟩, 33, [], 33⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39125258002 77309411328 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 266315 (mod 524288): B = 39269764882 (mod 77309411328), clock 33, endpoint 196792490 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨39269764882, 77309411328⟩, 33, [], 33⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39269764882 77309411328 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 266695 (mod 524288): B = 39325798162 (mod 77309411328), clock 33, endpoint 197073290 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨39325798162, 77309411328⟩, 33, [], 33⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39325798162 77309411328 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 269054 (mod 524288): B = 39673646866 (mod 77309411328), clock 33, endpoint 198816464 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨39673646866, 77309411328⟩, 33, [], 33⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39673646866 77309411328 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 270330 (mod 524288): B = 39861800722 (mod 77309411328), clock 33, endpoint 199759358 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨39861800722, 77309411328⟩, 33, [], 33⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39861800722 77309411328 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 270866 (mod 524288): B = 39940837138 (mod 77309411328), clock 33, endpoint 66718478 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨39940837138, 77309411328⟩, 33, [], 33⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39940837138 77309411328 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 271922 (mod 524288): B = 40096550674 (mod 77309411328), clock 33, endpoint 66978587 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨40096550674, 77309411328⟩, 33, [], 33⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40096550674 77309411328 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 272006 (mod 524288): B = 40108936978 (mod 77309411328), clock 33, endpoint 66999278 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨40108936978, 77309411328⟩, 33, [], 33⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40108936978 77309411328 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 272093 (mod 524288): B = 40121765650 (mod 77309411328), clock 33, endpoint 67020707 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨40121765650, 77309411328⟩, 33, [], 33⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40121765650 77309411328 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 272666 (mod 524288): B = 40206257938 (mod 77309411328), clock 33, endpoint 604456607 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨40206257938, 77309411328⟩, 33, [], 33⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40206257938 77309411328 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 272682 (mod 524288): B = 40208617234 (mod 77309411328), clock 33, endpoint 67165787 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨40208617234, 77309411328⟩, 33, [], 33⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40208617234 77309411328 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 272771 (mod 524288): B = 40221740818 (mod 77309411328), clock 33, endpoint 604689374 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨40221740818, 77309411328⟩, 33, [], 33⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40221740818 77309411328 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 273061 (mod 524288): B = 40264503058 (mod 77309411328), clock 33, endpoint 1815996773 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨40264503058, 77309411328⟩, 33, [], 33⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40264503058 77309411328 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 273101 (mod 524288): B = 40270401298 (mod 77309411328), clock 33, endpoint 22422998 + 43046721 z. -/
def route767 : Chain :=
  ⟨⟨40270401298, 77309411328⟩, 33, [], 33⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40270401298 77309411328 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 273399 (mod 524288): B = 40314343186 (mod 77309411328), clock 33, endpoint 5454733934 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨40314343186, 77309411328⟩, 33, [], 33⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40314343186 77309411328 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 273650 (mod 524288): B = 40351354642 (mod 77309411328), clock 33, endpoint 202212659 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨40351354642, 77309411328⟩, 33, [], 33⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40351354642 77309411328 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 273863 (mod 524288): B = 40382762770 (mod 77309411328), clock 33, endpoint 67456685 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨40382762770, 77309411328⟩, 33, [], 33⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40382762770 77309411328 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 273901 (mod 524288): B = 40388366098 (mod 77309411328), clock 33, endpoint 67466045 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨40388366098, 77309411328⟩, 33, [], 33⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40388366098 77309411328 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 274030 (mod 524288): B = 40407387922 (mod 77309411328), clock 33, endpoint 202493459 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨40407387922, 77309411328⟩, 33, [], 33⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40407387922 77309411328 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 274034 (mod 524288): B = 40407977746 (mod 77309411328), clock 33, endpoint 67498805 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨40407977746, 77309411328⟩, 33, [], 33⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40407977746 77309411328 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 274645 (mod 524288): B = 40498073362 (mod 77309411328), clock 33, endpoint 608843729 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨40498073362, 77309411328⟩, 33, [], 33⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40498073362 77309411328 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 274830 (mod 524288): B = 40525352722 (mod 77309411328), clock 33, endpoint 203084615 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨40525352722, 77309411328⟩, 33, [], 33⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40525352722 77309411328 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 275083 (mod 524288): B = 40562659090 (mod 77309411328), clock 33, endpoint 609814703 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨40562659090, 77309411328⟩, 33, [], 33⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40562659090 77309411328 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 275270 (mod 524288): B = 40590233362 (mod 77309411328), clock 33, endpoint 7533695 + 14348907 z. -/
def route777 : Chain :=
  ⟨⟨40590233362, 77309411328⟩, 33, [], 33⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40590233362 77309411328 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 275677 (mod 524288): B = 40650247954 (mod 77309411328), clock 33, endpoint 203710502 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨40650247954, 77309411328⟩, 33, [], 33⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40650247954 77309411328 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 275898 (mod 524288): B = 40682835730 (mod 77309411328), clock 33, endpoint 611621426 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨40682835730, 77309411328⟩, 33, [], 33⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40682835730 77309411328 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 276222 (mod 524288): B = 40730611474 (mod 77309411328), clock 33, endpoint 68037743 + 129140163 z. -/
def route780 : Chain :=
  ⟨⟨40730611474, 77309411328⟩, 33, [], 33⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40730611474 77309411328 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 276867 (mod 524288): B = 40825720594 (mod 77309411328), clock 33, endpoint 1841308625 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨40825720594, 77309411328⟩, 33, [], 33⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40825720594 77309411328 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 276970 (mod 524288): B = 40840908562 (mod 77309411328), clock 33, endpoint 204665960 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨40840908562, 77309411328⟩, 33, [], 33⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40840908562 77309411328 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 276974 (mod 524288): B = 40841498386 (mod 77309411328), clock 33, endpoint 68222972 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨40841498386, 77309411328⟩, 33, [], 33⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40841498386 77309411328 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 277770 (mod 524288): B = 40958873362 (mod 77309411328), clock 33, endpoint 205257116 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨40958873362, 77309411328⟩, 33, [], 33⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40958873362 77309411328 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 278030 (mod 524288): B = 40997211922 (mod 77309411328), clock 33, endpoint 68483081 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨40997211922, 77309411328⟩, 33, [], 33⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40997211922 77309411328 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 278698 (mod 524288): B = 41095712530 (mod 77309411328), clock 33, endpoint 617828573 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨41095712530, 77309411328⟩, 33, [], 33⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41095712530 77309411328 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 279450 (mod 524288): B = 41206599442 (mod 77309411328), clock 33, endpoint 5575460708 + 10460353203 z. -/
def route787 : Chain :=
  ⟨⟨41206599442, 77309411328⟩, 33, [], 33⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41206599442 77309411328 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 279758 (mod 524288): B = 41252015890 (mod 77309411328), clock 33, endpoint 206726141 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨41252015890, 77309411328⟩, 33, [], 33⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41252015890 77309411328 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 280263 (mod 524288): B = 41326481170 (mod 77309411328), clock 33, endpoint 207099308 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨41326481170, 77309411328⟩, 33, [], 33⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41326481170 77309411328 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 280506 (mod 524288): B = 41362312978 (mod 77309411328), clock 33, endpoint 621836615 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨41362312978, 77309411328⟩, 33, [], 33⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41362312978 77309411328 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 280615 (mod 524288): B = 41378385682 (mod 77309411328), clock 33, endpoint 207359417 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨41378385682, 77309411328⟩, 33, [], 33⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41378385682 77309411328 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 280677 (mod 524288): B = 41387527954 (mod 77309411328), clock 33, endpoint 622215695 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨41387527954, 77309411328⟩, 33, [], 33⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41387527954 77309411328 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 280970 (mod 524288): B = 41430732562 (mod 77309411328), clock 33, endpoint 69207248 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨41430732562, 77309411328⟩, 33, [], 33⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41430732562 77309411328 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 281429 (mod 524288): B = 41498414866 (mod 77309411328), clock 33, endpoint 5614944806 + 10460353203 z. -/
def route794 : Chain :=
  ⟨⟨41498414866, 77309411328⟩, 33, [], 33⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41498414866 77309411328 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 281946 (mod 524288): B = 41574649618 (mod 77309411328), clock 33, endpoint 208342955 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨41574649618, 77309411328⟩, 33, [], 33⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41574649618 77309411328 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 281957 (mod 524288): B = 41576271634 (mod 77309411328), clock 33, endpoint 1875159740 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨41576271634, 77309411328⟩, 33, [], 33⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41576271634 77309411328 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 282502 (mod 524288): B = 41656635154 (mod 77309411328), clock 33, endpoint 7731623 + 14348907 z. -/
def route797 : Chain :=
  ⟨⟨41656635154, 77309411328⟩, 33, [], 33⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41656635154 77309411328 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 282618 (mod 524288): B = 41673740050 (mod 77309411328), clock 33, endpoint 626518577 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨41673740050, 77309411328⟩, 33, [], 33⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41673740050 77309411328 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 282698 (mod 524288): B = 41685536530 (mod 77309411328), clock 33, endpoint 208898642 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨41685536530, 77309411328⟩, 33, [], 33⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41685536530 77309411328 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 283613 (mod 524288): B = 41820458770 (mod 77309411328), clock 33, endpoint 628724330 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨41820458770, 77309411328⟩, 33, [], 33⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41820458770 77309411328 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 284138 (mod 524288): B = 41897873170 (mod 77309411328), clock 33, endpoint 69987575 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨41897873170, 77309411328⟩, 33, [], 33⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41897873170 77309411328 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 284202 (mod 524288): B = 41907310354 (mod 77309411328), clock 33, endpoint 1890090146 + 3486784401 z. -/
def route802 : Chain :=
  ⟨⟨41907310354, 77309411328⟩, 33, [], 33⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41907310354 77309411328 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 284571 (mod 524288): B = 41961721618 (mod 77309411328), clock 33, endpoint 17032897613 + 31381059609 z. -/
def route803 : Chain :=
  ⟨⟨41961721618, 77309411328⟩, 33, [], 33⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41961721618 77309411328 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 285126 (mod 524288): B = 42043559698 (mod 77309411328), clock 33, endpoint 70230935 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨42043559698, 77309411328⟩, 33, [], 33⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42043559698 77309411328 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 285463 (mod 524288): B = 42093252370 (mod 77309411328), clock 33, endpoint 632825480 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨42093252370, 77309411328⟩, 33, [], 33⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42093252370 77309411328 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 286685 (mod 524288): B = 42273443602 (mod 77309411328), clock 33, endpoint 211844819 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨42273443602, 77309411328⟩, 33, [], 33⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42273443602 77309411328 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 287150 (mod 524288): B = 42342010642 (mod 77309411328), clock 33, endpoint 212188430 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨42342010642, 77309411328⟩, 33, [], 33⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42342010642 77309411328 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 287982 (mod 524288): B = 42464694034 (mod 77309411328), clock 33, endpoint 70934411 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨42464694034, 77309411328⟩, 33, [], 33⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42464694034 77309411328 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 288626 (mod 524288): B = 42559655698 (mod 77309411328), clock 33, endpoint 213279113 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨42559655698, 77309411328⟩, 33, [], 33⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42559655698 77309411328 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 289866 (mod 524288): B = 42742501138 (mod 77309411328), clock 33, endpoint 71398469 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨42742501138, 77309411328⟩, 33, [], 33⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42742501138 77309411328 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 290550 (mod 524288): B = 42843361042 (mod 77309411328), clock 33, endpoint 71566949 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨42843361042, 77309411328⟩, 33, [], 33⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42843361042 77309411328 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 290557 (mod 524288): B = 42844393234 (mod 77309411328), clock 33, endpoint 214706018 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨42844393234, 77309411328⟩, 33, [], 33⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42844393234 77309411328 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 290686 (mod 524288): B = 42863415058 (mod 77309411328), clock 33, endpoint 644404025 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨42863415058, 77309411328⟩, 33, [], 33⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42863415058 77309411328 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 290986 (mod 524288): B = 42907651858 (mod 77309411328), clock 33, endpoint 1935207227 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨42907651858, 77309411328⟩, 33, [], 33⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42907651858 77309411328 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 291006 (mod 524288): B = 42910600978 (mod 77309411328), clock 33, endpoint 71679269 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨42910600978, 77309411328⟩, 33, [], 33⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42910600978 77309411328 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 291678 (mod 524288): B = 43009691410 (mod 77309411328), clock 33, endpoint 215534378 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨43009691410, 77309411328⟩, 33, [], 33⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43009691410 77309411328 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 291895 (mod 524288): B = 43041689362 (mod 77309411328), clock 33, endpoint 5823757622 + 10460353203 z. -/
def route817 : Chain :=
  ⟨⟨43041689362, 77309411328⟩, 33, [], 33⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43041689362 77309411328 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 292158 (mod 524288): B = 43080470290 (mod 77309411328), clock 33, endpoint 23987675 + 43046721 z. -/
def route818 : Chain :=
  ⟨⟨43080470290, 77309411328⟩, 33, [], 33⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43080470290 77309411328 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 292965 (mod 524288): B = 43199467282 (mod 77309411328), clock 33, endpoint 1948368593 + 3486784401 z. -/
def route819 : Chain :=
  ⟨⟨43199467282, 77309411328⟩, 33, [], 33⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43199467282 77309411328 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 293062 (mod 524288): B = 43213770514 (mod 77309411328), clock 33, endpoint 24061898 + 43046721 z. -/
def route820 : Chain :=
  ⟨⟨43213770514, 77309411328⟩, 33, [], 33⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43213770514 77309411328 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 293486 (mod 524288): B = 43276291858 (mod 77309411328), clock 33, endpoint 216870392 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨43276291858, 77309411328⟩, 33, [], 33⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43276291858 77309411328 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 293510 (mod 524288): B = 43279830802 (mod 77309411328), clock 33, endpoint 24098681 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨43279830802, 77309411328⟩, 33, [], 33⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43279830802 77309411328 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 293893 (mod 524288): B = 43336306450 (mod 77309411328), clock 33, endpoint 5863620800 + 10460353203 z. -/
def route823 : Chain :=
  ⟨⟨43336306450, 77309411328⟩, 33, [], 33⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43336306450 77309411328 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 294090 (mod 524288): B = 43365355282 (mod 77309411328), clock 33, endpoint 72438905 + 129140163 z. -/
def route824 : Chain :=
  ⟨⟨43365355282, 77309411328⟩, 33, [], 33⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43365355282 77309411328 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 295191 (mod 524288): B = 43527704338 (mod 77309411328), clock 33, endpoint 218130293 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨43527704338, 77309411328⟩, 33, [], 33⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43527704338 77309411328 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 295415 (mod 524288): B = 43560734482 (mod 77309411328), clock 33, endpoint 654887450 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨43560734482, 77309411328⟩, 33, [], 33⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43560734482 77309411328 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 295774 (mod 524288): B = 43613671186 (mod 77309411328), clock 33, endpoint 24284567 + 43046721 z. -/
def route827 : Chain :=
  ⟨⟨43613671186, 77309411328⟩, 33, [], 33⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43613671186 77309411328 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 295802 (mod 524288): B = 43617799954 (mod 77309411328), clock 33, endpoint 655745366 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨43617799954, 77309411328⟩, 33, [], 33⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43617799954 77309411328 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 296357 (mod 524288): B = 43699638034 (mod 77309411328), clock 33, endpoint 5912781401 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨43699638034, 77309411328⟩, 33, [], 33⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43699638034 77309411328 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 296395 (mod 524288): B = 43705241362 (mod 77309411328), clock 33, endpoint 657059951 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨43705241362, 77309411328⟩, 33, [], 33⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43705241362 77309411328 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 296509 (mod 524288): B = 43722051346 (mod 77309411328), clock 33, endpoint 657312671 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨43722051346, 77309411328⟩, 33, [], 33⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43722051346 77309411328 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 296826 (mod 524288): B = 43768794898 (mod 77309411328), clock 33, endpoint 1974046223 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨43768794898, 77309411328⟩, 33, [], 33⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43768794898 77309411328 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 296874 (mod 524288): B = 43775872786 (mod 77309411328), clock 33, endpoint 219373940 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨43775872786, 77309411328⟩, 33, [], 33⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43775872786 77309411328 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 296973 (mod 524288): B = 43790470930 (mod 77309411328), clock 33, endpoint 73149032 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨43790470930, 77309411328⟩, 33, [], 33⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43790470930 77309411328 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 297147 (mod 524288): B = 43816128274 (mod 77309411328), clock 33, endpoint 53356887992 + 94143178827 z. -/
def route835 : Chain :=
  ⟨⟨43816128274, 77309411328⟩, 33, [], 33⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43816128274 77309411328 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 297563 (mod 524288): B = 43877469970 (mod 77309411328), clock 33, endpoint 17810528852 + 31381059609 z. -/
def route836 : Chain :=
  ⟨⟨43877469970, 77309411328⟩, 33, [], 33⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43877469970 77309411328 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 297582 (mod 524288): B = 43880271634 (mod 77309411328), clock 33, endpoint 24433013 + 43046721 z. -/
def route837 : Chain :=
  ⟨⟨43880271634, 77309411328⟩, 33, [], 33⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43880271634 77309411328 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 297674 (mod 524288): B = 43893837586 (mod 77309411328), clock 33, endpoint 219965096 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨43893837586, 77309411328⟩, 33, [], 33⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43893837586 77309411328 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 297675 (mod 524288): B = 43893985042 (mod 77309411328), clock 33, endpoint 17817232574 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨43893985042, 77309411328⟩, 33, [], 33⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43893985042 77309411328 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 297731 (mod 524288): B = 43902242578 (mod 77309411328), clock 33, endpoint 1980064937 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨43902242578, 77309411328⟩, 33, [], 33⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43902242578 77309411328 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 297827 (mod 524288): B = 43916398354 (mod 77309411328), clock 33, endpoint 1980703388 + 3486784401 z. -/
def route841 : Chain :=
  ⟨⟨43916398354, 77309411328⟩, 33, [], 33⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43916398354 77309411328 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 298054 (mod 524288): B = 43949870866 (mod 77309411328), clock 33, endpoint 24471767 + 43046721 z. -/
def route842 : Chain :=
  ⟨⟨43949870866, 77309411328⟩, 33, [], 33⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43949870866 77309411328 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 298098 (mod 524288): B = 43956358930 (mod 77309411328), clock 33, endpoint 660835226 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨43956358930, 77309411328⟩, 33, [], 33⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43956358930 77309411328 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 299063 (mod 524288): B = 44098653970 (mod 77309411328), clock 33, endpoint 1988923421 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨44098653970, 77309411328⟩, 33, [], 33⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44098653970 77309411328 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 299634 (mod 524288): B = 44182851346 (mod 77309411328), clock 33, endpoint 221413430 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨44182851346, 77309411328⟩, 33, [], 33⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44182851346 77309411328 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 299818 (mod 524288): B = 44209983250 (mod 77309411328), clock 33, endpoint 73849799 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨44209983250, 77309411328⟩, 33, [], 33⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44209983250 77309411328 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 300101 (mod 524288): B = 44251713298 (mod 77309411328), clock 33, endpoint 1995826655 + 3486784401 z. -/
def route847 : Chain :=
  ⟨⟨44251713298, 77309411328⟩, 33, [], 33⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44251713298 77309411328 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 300186 (mod 524288): B = 44264247058 (mod 77309411328), clock 33, endpoint 221821328 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨44264247058, 77309411328⟩, 33, [], 33⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44264247058 77309411328 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 300490 (mod 524288): B = 44309073682 (mod 77309411328), clock 33, endpoint 222045968 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨44309073682, 77309411328⟩, 33, [], 33⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44309073682 77309411328 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 300766 (mod 524288): B = 44349771538 (mod 77309411328), clock 33, endpoint 24694436 + 43046721 z. -/
def route850 : Chain :=
  ⟨⟨44349771538, 77309411328⟩, 33, [], 33⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44349771538 77309411328 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 301102 (mod 524288): B = 44399316754 (mod 77309411328), clock 33, endpoint 74166068 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨44399316754, 77309411328⟩, 33, [], 33⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44399316754 77309411328 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 301242 (mod 524288): B = 44419960594 (mod 77309411328), clock 33, endpoint 222601655 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨44419960594, 77309411328⟩, 33, [], 33⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44419960594 77309411328 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 301565 (mod 524288): B = 44467588882 (mod 77309411328), clock 33, endpoint 222840335 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨44467588882, 77309411328⟩, 33, [], 33⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44467588882 77309411328 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 301789 (mod 524288): B = 44500619026 (mod 77309411328), clock 33, endpoint 669017576 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨44500619026, 77309411328⟩, 33, [], 33⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44500619026 77309411328 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 301949 (mod 524288): B = 44524211986 (mod 77309411328), clock 33, endpoint 74374697 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨44524211986, 77309411328⟩, 33, [], 33⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44524211986 77309411328 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 302078 (mod 524288): B = 44543233810 (mod 77309411328), clock 33, endpoint 223219415 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨44543233810, 77309411328⟩, 33, [], 33⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44543233810 77309411328 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 302165 (mod 524288): B = 44556062482 (mod 77309411328), clock 33, endpoint 223283702 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨44556062482, 77309411328⟩, 33, [], 33⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44556062482 77309411328 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 302475 (mod 524288): B = 44601773842 (mod 77309411328), clock 33, endpoint 6034844918 + 10460353203 z. -/
def route858 : Chain :=
  ⟨⟨44601773842, 77309411328⟩, 33, [], 33⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44601773842 77309411328 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 302602 (mod 524288): B = 44620500754 (mod 77309411328), clock 33, endpoint 223606622 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨44620500754, 77309411328⟩, 33, [], 33⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44620500754 77309411328 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 302910 (mod 524288): B = 44665917202 (mod 77309411328), clock 33, endpoint 74611406 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨44665917202, 77309411328⟩, 33, [], 33⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44665917202 77309411328 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 303506 (mod 524288): B = 44753800978 (mod 77309411328), clock 33, endpoint 224274629 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨44753800978, 77309411328⟩, 33, [], 33⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44753800978 77309411328 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 304197 (mod 524288): B = 44855693074 (mod 77309411328), clock 33, endpoint 6069201473 + 10460353203 z. -/
def route862 : Chain :=
  ⟨⟨44855693074, 77309411328⟩, 33, [], 33⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44855693074 77309411328 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 304695 (mod 524288): B = 44929126162 (mod 77309411328), clock 33, endpoint 6079137338 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨44929126162, 77309411328⟩, 33, [], 33⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44929126162 77309411328 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 305143 (mod 524288): B = 44995186450 (mod 77309411328), clock 33, endpoint 225484283 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨44995186450, 77309411328⟩, 33, [], 33⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44995186450 77309411328 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 305470 (mod 524288): B = 45043404562 (mod 77309411328), clock 33, endpoint 677177759 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨45043404562, 77309411328⟩, 33, [], 33⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45043404562 77309411328 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 305533 (mod 524288): B = 45052694290 (mod 77309411328), clock 33, endpoint 225772472 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨45052694290, 77309411328⟩, 33, [], 33⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45052694290 77309411328 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 305797 (mod 524288): B = 45091622674 (mod 77309411328), clock 33, endpoint 2033707979 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨45091622674, 77309411328⟩, 33, [], 33⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45091622674 77309411328 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 306551 (mod 524288): B = 45202804498 (mod 77309411328), clock 33, endpoint 226524719 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨45202804498, 77309411328⟩, 33, [], 33⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45202804498 77309411328 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 306606 (mod 524288): B = 45210914578 (mod 77309411328), clock 33, endpoint 226565363 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨45210914578, 77309411328⟩, 33, [], 33⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45210914578 77309411328 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 306630 (mod 524288): B = 45214453522 (mod 77309411328), clock 33, endpoint 25175900 + 43046721 z. -/
def route870 : Chain :=
  ⟨⟨45214453522, 77309411328⟩, 33, [], 33⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45214453522 77309411328 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 307141 (mod 524288): B = 45289803538 (mod 77309411328), clock 33, endpoint 226960697 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨45289803538, 77309411328⟩, 33, [], 33⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45289803538 77309411328 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 307479 (mod 524288): B = 45339643666 (mod 77309411328), clock 33, endpoint 681631382 + 1162261467 z. -/
def route872 : Chain :=
  ⟨⟨45339643666, 77309411328⟩, 33, [], 33⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45339643666 77309411328 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 308197 (mod 524288): B = 45445517074 (mod 77309411328), clock 33, endpoint 227741024 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨45445517074, 77309411328⟩, 33, [], 33⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45445517074 77309411328 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 308402 (mod 524288): B = 45475745554 (mod 77309411328), clock 33, endpoint 6153097709 + 10460353203 z. -/
def route874 : Chain :=
  ⟨⟨45475745554, 77309411328⟩, 33, [], 33⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45475745554 77309411328 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 308606 (mod 524288): B = 45505826578 (mod 77309411328), clock 33, endpoint 228043253 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨45505826578, 77309411328⟩, 33, [], 33⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45505826578 77309411328 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 308794 (mod 524288): B = 45533548306 (mod 77309411328), clock 33, endpoint 2053639568 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨45533548306, 77309411328⟩, 33, [], 33⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45533548306 77309411328 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 309379 (mod 524288): B = 45619810066 (mod 77309411328), clock 33, endpoint 685843373 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨45619810066, 77309411328⟩, 33, [], 33⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45619810066 77309411328 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 309550 (mod 524288): B = 45645025042 (mod 77309411328), clock 33, endpoint 76246940 + 129140163 z. -/
def route878 : Chain :=
  ⟨⟨45645025042, 77309411328⟩, 33, [], 33⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45645025042 77309411328 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 309574 (mod 524288): B = 45648563986 (mod 77309411328), clock 33, endpoint 76252853 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨45648563986, 77309411328⟩, 33, [], 33⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45648563986 77309411328 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 310347 (mod 524288): B = 45762547474 (mod 77309411328), clock 33, endpoint 229329758 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨45762547474, 77309411328⟩, 33, [], 33⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45762547474 77309411328 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 310702 (mod 524288): B = 45814894354 (mod 77309411328), clock 33, endpoint 25510232 + 43046721 z. -/
def route881 : Chain :=
  ⟨⟨45814894354, 77309411328⟩, 33, [], 33⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45814894354 77309411328 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 310826 (mod 524288): B = 45833178898 (mod 77309411328), clock 33, endpoint 76561238 + 129140163 z. -/
def route882 : Chain :=
  ⟨⟨45833178898, 77309411328⟩, 33, [], 33⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45833178898 77309411328 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 311422 (mod 524288): B = 45921062674 (mod 77309411328), clock 33, endpoint 230124125 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨45921062674, 77309411328⟩, 33, [], 33⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45921062674 77309411328 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 311678 (mod 524288): B = 45958811410 (mod 77309411328), clock 33, endpoint 690939884 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨45958811410, 77309411328⟩, 33, [], 33⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45958811410 77309411328 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 311730 (mod 524288): B = 45966479122 (mod 77309411328), clock 33, endpoint 76783907 + 129140163 z. -/
def route885 : Chain :=
  ⟨⟨45966479122, 77309411328⟩, 33, [], 33⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45966479122 77309411328 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 311901 (mod 524288): B = 45991694098 (mod 77309411328), clock 33, endpoint 76826027 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨45991694098, 77309411328⟩, 33, [], 33⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45991694098 77309411328 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 312474 (mod 524288): B = 46076186386 (mod 77309411328), clock 33, endpoint 692704487 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨46076186386, 77309411328⟩, 33, [], 33⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46076186386 77309411328 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 313838 (mod 524288): B = 46277316370 (mod 77309411328), clock 33, endpoint 231909419 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨46277316370, 77309411328⟩, 33, [], 33⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46277316370 77309411328 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 314362 (mod 524288): B = 46354583314 (mod 77309411328), clock 33, endpoint 232296626 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨46354583314, 77309411328⟩, 33, [], 33⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46354583314 77309411328 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 314453 (mod 524288): B = 46368001810 (mod 77309411328), clock 33, endpoint 697091609 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨46368001810, 77309411328⟩, 33, [], 33⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46368001810 77309411328 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 314467 (mod 524288): B = 46370066194 (mod 77309411328), clock 33, endpoint 232374215 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨46370066194, 77309411328⟩, 33, [], 33⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46370066194 77309411328 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 314638 (mod 524288): B = 46395281170 (mod 77309411328), clock 33, endpoint 232500575 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨46395281170, 77309411328⟩, 33, [], 33⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46395281170 77309411328 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 315069 (mod 524288): B = 46458834706 (mod 77309411328), clock 33, endpoint 77606354 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨46458834706, 77309411328⟩, 33, [], 33⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46458834706 77309411328 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 316599 (mod 524288): B = 46684442386 (mod 77309411328), clock 33, endpoint 18949921427 + 31381059609 z. -/
def route894 : Chain :=
  ⟨⟨46684442386, 77309411328⟩, 33, [], 33⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46684442386 77309411328 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 316699 (mod 524288): B = 46699187986 (mod 77309411328), clock 33, endpoint 56867720645 + 94143178827 z. -/
def route895 : Chain :=
  ⟨⟨46699187986, 77309411328⟩, 33, [], 33⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46699187986 77309411328 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 317093 (mod 524288): B = 46757285650 (mod 77309411328), clock 33, endpoint 234314687 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨46757285650, 77309411328⟩, 33, [], 33⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46757285650 77309411328 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 317431 (mod 524288): B = 46807125778 (mod 77309411328), clock 33, endpoint 703693352 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨46807125778, 77309411328⟩, 33, [], 33⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46807125778 77309411328 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 317838 (mod 524288): B = 46867140370 (mod 77309411328), clock 33, endpoint 78288401 + 129140163 z. -/
def route898 : Chain :=
  ⟨⟨46867140370, 77309411328⟩, 33, [], 33⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46867140370 77309411328 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 318149 (mod 524288): B = 46912999186 (mod 77309411328), clock 33, endpoint 235095014 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨46912999186, 77309411328⟩, 33, [], 33⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46912999186 77309411328 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 318525 (mod 524288): B = 46968442642 (mod 77309411328), clock 33, endpoint 706118573 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨46968442642, 77309411328⟩, 33, [], 33⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46968442642 77309411328 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 318598 (mod 524288): B = 46979206930 (mod 77309411328), clock 33, endpoint 78475601 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨46979206930, 77309411328⟩, 33, [], 33⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46979206930 77309411328 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 318685 (mod 524288): B = 46992035602 (mod 77309411328), clock 33, endpoint 78497030 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨46992035602, 77309411328⟩, 33, [], 33⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46992035602 77309411328 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 318814 (mod 524288): B = 47011057426 (mod 77309411328), clock 33, endpoint 235586414 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨47011057426, 77309411328⟩, 33, [], 33⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47011057426 77309411328 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 318979 (mod 524288): B = 47035387666 (mod 77309411328), clock 33, endpoint 707125016 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨47035387666, 77309411328⟩, 33, [], 33⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47035387666 77309411328 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 319067 (mod 524288): B = 47048363794 (mod 77309411328), clock 33, endpoint 6365880875 + 10460353203 z. -/
def route905 : Chain :=
  ⟨⟨47048363794, 77309411328⟩, 33, [], 33⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47048363794 77309411328 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 319331 (mod 524288): B = 47087292178 (mod 77309411328), clock 33, endpoint 707905343 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨47087292178, 77309411328⟩, 33, [], 33⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47087292178 77309411328 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 319429 (mod 524288): B = 47101742866 (mod 77309411328), clock 33, endpoint 708122594 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨47101742866, 77309411328⟩, 33, [], 33⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47101742866 77309411328 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 320005 (mod 524288): B = 47186677522 (mod 77309411328), clock 33, endpoint 2128198475 + 3486784401 z. -/
def route908 : Chain :=
  ⟨⟨47186677522, 77309411328⟩, 33, [], 33⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47186677522 77309411328 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 320485 (mod 524288): B = 47257456402 (mod 77309411328), clock 33, endpoint 710463575 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨47257456402, 77309411328⟩, 33, [], 33⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47257456402 77309411328 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 321006 (mod 524288): B = 47334280978 (mod 77309411328), clock 33, endpoint 79068728 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨47334280978, 77309411328⟩, 33, [], 33⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47334280978 77309411328 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 321070 (mod 524288): B = 47343718162 (mod 77309411328), clock 33, endpoint 2135281277 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨47343718162, 77309411328⟩, 33, [], 33⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47343718162 77309411328 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 321291 (mod 524288): B = 47376305938 (mod 77309411328), clock 33, endpoint 712250345 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨47376305938, 77309411328⟩, 33, [], 33⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47376305938 77309411328 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 321483 (mod 524288): B = 47404617490 (mod 77309411328), clock 33, endpoint 2138027933 + 3486784401 z. -/
def route913 : Chain :=
  ⟨⟨47404617490, 77309411328⟩, 33, [], 33⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47404617490 77309411328 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 321851 (mod 524288): B = 47458881298 (mod 77309411328), clock 33, endpoint 19264277891 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨47458881298, 77309411328⟩, 33, [], 33⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47458881298 77309411328 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 321862 (mod 524288): B = 47460503314 (mod 77309411328), clock 33, endpoint 8808842 + 14348907 z. -/
def route915 : Chain :=
  ⟨⟨47460503314, 77309411328⟩, 33, [], 33⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47460503314 77309411328 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 322597 (mod 524288): B = 47568883474 (mod 77309411328), clock 33, endpoint 715145537 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨47568883474, 77309411328⟩, 33, [], 33⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47568883474 77309411328 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 323002 (mod 524288): B = 47628603154 (mod 77309411328), clock 33, endpoint 2148130064 + 3486784401 z. -/
def route917 : Chain :=
  ⟨⟨47628603154, 77309411328⟩, 33, [], 33⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47628603154 77309411328 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 323482 (mod 524288): B = 47699382034 (mod 77309411328), clock 33, endpoint 717107438 + 1162261467 z. -/
def route918 : Chain :=
  ⟨⟨47699382034, 77309411328⟩, 33, [], 33⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47699382034 77309411328 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 323511 (mod 524288): B = 47703658258 (mod 77309411328), clock 33, endpoint 717171725 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨47703658258, 77309411328⟩, 33, [], 33⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47703658258 77309411328 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 323698 (mod 524288): B = 47731232530 (mod 77309411328), clock 33, endpoint 717586274 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨47731232530, 77309411328⟩, 33, [], 33⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47731232530 77309411328 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 324101 (mod 524288): B = 47790657298 (mod 77309411328), clock 33, endpoint 6466316933 + 10460353203 z. -/
def route921 : Chain :=
  ⟨⟨47790657298, 77309411328⟩, 33, [], 33⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47790657298 77309411328 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 325461 (mod 524288): B = 47991197458 (mod 77309411328), clock 33, endpoint 721494560 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨47991197458, 77309411328⟩, 33, [], 33⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47991197458 77309411328 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 325658 (mod 524288): B = 48020246290 (mod 77309411328), clock 33, endpoint 721931276 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨48020246290, 77309411328⟩, 33, [], 33⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48020246290 77309411328 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 325701 (mod 524288): B = 48026586898 (mod 77309411328), clock 33, endpoint 2166079799 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨48026586898, 77309411328⟩, 33, [], 33⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48026586898 77309411328 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 326682 (mod 524288): B = 48171241234 (mod 77309411328), clock 33, endpoint 2172603953 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨48171241234, 77309411328⟩, 33, [], 33⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48171241234 77309411328 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 326730 (mod 524288): B = 48178319122 (mod 77309411328), clock 33, endpoint 241435910 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨48178319122, 77309411328⟩, 33, [], 33⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48178319122 77309411328 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 327098 (mod 524288): B = 48232582930 (mod 77309411328), clock 33, endpoint 6526111700 + 10460353203 z. -/
def route927 : Chain :=
  ⟨⟨48232582930, 77309411328⟩, 33, [], 33⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48232582930 77309411328 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 327607 (mod 524288): B = 48307638034 (mod 77309411328), clock 33, endpoint 2178755678 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨48307638034, 77309411328⟩, 33, [], 33⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48307638034 77309411328 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 327637 (mod 524288): B = 48312061714 (mod 77309411328), clock 33, endpoint 726318398 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨48312061714, 77309411328⟩, 33, [], 33⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48312061714 77309411328 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 328661 (mod 524288): B = 48463056658 (mod 77309411328), clock 33, endpoint 2185765319 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨48463056658, 77309411328⟩, 33, [], 33⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48463056658 77309411328 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 329246 (mod 524288): B = 48549318418 (mod 77309411328), clock 33, endpoint 27032789 + 43046721 z. -/
def route931 : Chain :=
  ⟨⟨48549318418, 77309411328⟩, 33, [], 33⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48549318418 77309411328 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 329283 (mod 524288): B = 48554774290 (mod 77309411328), clock 33, endpoint 729967313 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨48554774290, 77309411328⟩, 33, [], 33⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48554774290 77309411328 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 329381 (mod 524288): B = 48569224978 (mod 77309411328), clock 33, endpoint 730184564 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨48569224978, 77309411328⟩, 33, [], 33⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48569224978 77309411328 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 330727 (mod 524288): B = 48767700754 (mod 77309411328), clock 33, endpoint 244389476 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨48767700754, 77309411328⟩, 33, [], 33⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48767700754 77309411328 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 330958 (mod 524288): B = 48801763090 (mod 77309411328), clock 33, endpoint 81520058 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨48801763090, 77309411328⟩, 33, [], 33⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48801763090 77309411328 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 331645 (mod 524288): B = 48903065362 (mod 77309411328), clock 33, endpoint 735203486 + 1162261467 z. -/
def route936 : Chain :=
  ⟨⟨48903065362, 77309411328⟩, 33, [], 33⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48903065362 77309411328 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 331718 (mod 524288): B = 48913829650 (mod 77309411328), clock 33, endpoint 81707258 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨48913829650, 77309411328⟩, 33, [], 33⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48913829650 77309411328 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 331979 (mod 524288): B = 48952315666 (mod 77309411328), clock 33, endpoint 59611456487 + 94143178827 z. -/
def route938 : Chain :=
  ⟨⟨48952315666, 77309411328⟩, 33, [], 33⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48952315666 77309411328 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 332343 (mod 524288): B = 49005989650 (mod 77309411328), clock 33, endpoint 6630757526 + 10460353203 z. -/
def route939 : Chain :=
  ⟨⟨49005989650, 77309411328⟩, 33, [], 33⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49005989650 77309411328 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 332359 (mod 524288): B = 49008348946 (mod 77309411328), clock 33, endpoint 736786307 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨49008348946, 77309411328⟩, 33, [], 33⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49008348946 77309411328 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 332538 (mod 524288): B = 49034743570 (mod 77309411328), clock 33, endpoint 81909236 + 129140163 z. -/
def route941 : Chain :=
  ⟨⟨49034743570, 77309411328⟩, 33, [], 33⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49034743570 77309411328 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 332842 (mod 524288): B = 49079570194 (mod 77309411328), clock 33, endpoint 81984116 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨49079570194, 77309411328⟩, 33, [], 33⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49079570194 77309411328 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 333362 (mod 524288): B = 49156247314 (mod 77309411328), clock 33, endpoint 246336599 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨49156247314, 77309411328⟩, 33, [], 33⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49156247314 77309411328 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 334295 (mod 524288): B = 49293823762 (mod 77309411328), clock 33, endpoint 247026035 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨49293823762, 77309411328⟩, 33, [], 33⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49293823762 77309411328 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 334371 (mod 524288): B = 49305030418 (mod 77309411328), clock 33, endpoint 247082195 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨49305030418, 77309411328⟩, 33, [], 33⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49305030418 77309411328 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 334517 (mod 524288): B = 49326558994 (mod 77309411328), clock 33, endpoint 82396694 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨49326558994, 77309411328⟩, 33, [], 33⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49326558994 77309411328 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 335018 (mod 524288): B = 49400434450 (mod 77309411328), clock 33, endpoint 247560293 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨49400434450, 77309411328⟩, 33, [], 33⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49400434450 77309411328 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 335341 (mod 524288): B = 49448062738 (mod 77309411328), clock 33, endpoint 247798973 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨49448062738, 77309411328⟩, 33, [], 33⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49448062738 77309411328 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 335707 (mod 524288): B = 49502031634 (mod 77309411328), clock 33, endpoint 2232624836 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨49502031634, 77309411328⟩, 33, [], 33⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49502031634 77309411328 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 335770 (mod 524288): B = 49511321362 (mod 77309411328), clock 33, endpoint 2233043822 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨49511321362, 77309411328⟩, 33, [], 33⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49511321362 77309411328 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 336503 (mod 524288): B = 49619406610 (mod 77309411328), clock 33, endpoint 20141267807 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨49619406610, 77309411328⟩, 33, [], 33⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49619406610 77309411328 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 336682 (mod 524288): B = 49645801234 (mod 77309411328), clock 33, endpoint 248789900 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨49645801234, 77309411328⟩, 33, [], 33⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49645801234 77309411328 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 336686 (mod 524288): B = 49646391058 (mod 77309411328), clock 33, endpoint 82930952 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨49646391058, 77309411328⟩, 33, [], 33⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49646391058 77309411328 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 336997 (mod 524288): B = 49692249874 (mod 77309411328), clock 33, endpoint 249022667 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨49692249874, 77309411328⟩, 33, [], 33⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49692249874 77309411328 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 337749 (mod 524288): B = 49803136786 (mod 77309411328), clock 33, endpoint 2246205188 + 3486784401 z. -/
def route955 : Chain :=
  ⟨⟨49803136786, 77309411328⟩, 33, [], 33⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49803136786 77309411328 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 338270 (mod 524288): B = 49879961362 (mod 77309411328), clock 33, endpoint 249963347 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨49879961362, 77309411328⟩, 33, [], 33⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49879961362 77309411328 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 338615 (mod 524288): B = 49930833682 (mod 77309411328), clock 33, endpoint 2251964531 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨49930833682, 77309411328⟩, 33, [], 33⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49930833682 77309411328 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 338891 (mod 524288): B = 49971531538 (mod 77309411328), clock 33, endpoint 2253800072 + 3486784401 z. -/
def route958 : Chain :=
  ⟨⟨49971531538, 77309411328⟩, 33, [], 33⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49971531538 77309411328 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 338942 (mod 524288): B = 49979051794 (mod 77309411328), clock 33, endpoint 751379753 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨49979051794, 77309411328⟩, 33, [], 33⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49979051794 77309411328 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 339075 (mod 524288): B = 49998663442 (mod 77309411328), clock 33, endpoint 2255023766 + 3486784401 z. -/
def route960 : Chain :=
  ⟨⟨49998663442, 77309411328⟩, 33, [], 33⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49998663442 77309411328 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 339162 (mod 524288): B = 50011492114 (mod 77309411328), clock 33, endpoint 6766807088 + 10460353203 z. -/
def route961 : Chain :=
  ⟨⟨50011492114, 77309411328⟩, 33, [], 33⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50011492114 77309411328 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 339470 (mod 524288): B = 50056908562 (mod 77309411328), clock 33, endpoint 250850081 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨50056908562, 77309411328⟩, 33, [], 33⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50056908562 77309411328 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 339850 (mod 524288): B = 50112941842 (mod 77309411328), clock 33, endpoint 251130881 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨50112941842, 77309411328⟩, 33, [], 33⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50112941842 77309411328 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 339971 (mod 524288): B = 50130784018 (mod 77309411328), clock 33, endpoint 6782947877 + 10460353203 z. -/
def route964 : Chain :=
  ⟨⟨50130784018, 77309411328⟩, 33, [], 33⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50130784018 77309411328 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 340389 (mod 524288): B = 50192420626 (mod 77309411328), clock 33, endpoint 754587515 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨50192420626, 77309411328⟩, 33, [], 33⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50192420626 77309411328 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 341383 (mod 524288): B = 50338991890 (mod 77309411328), clock 33, endpoint 252263684 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨50338991890, 77309411328⟩, 33, [], 33⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50338991890 77309411328 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 342366 (mod 524288): B = 50483941138 (mod 77309411328), clock 33, endpoint 28110008 + 43046721 z. -/
def route967 : Chain :=
  ⟨⟨50483941138, 77309411328⟩, 33, [], 33⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50483941138 77309411328 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 342410 (mod 524288): B = 50490429202 (mod 77309411328), clock 33, endpoint 253022582 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨50490429202, 77309411328⟩, 33, [], 33⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50490429202 77309411328 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 342987 (mod 524288): B = 50575511314 (mod 77309411328), clock 33, endpoint 6843121724 + 10460353203 z. -/
def route969 : Chain :=
  ⟨⟨50575511314, 77309411328⟩, 33, [], 33⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50575511314 77309411328 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 343301 (mod 524288): B = 50621812498 (mod 77309411328), clock 33, endpoint 6849386507 + 10460353203 z. -/
def route970 : Chain :=
  ⟨⟨50621812498, 77309411328⟩, 33, [], 33⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50621812498 77309411328 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 343527 (mod 524288): B = 50655137554 (mod 77309411328), clock 33, endpoint 84615995 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨50655137554, 77309411328⟩, 33, [], 33⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50655137554 77309411328 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 343850 (mod 524288): B = 50702765842 (mod 77309411328), clock 33, endpoint 84695555 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨50702765842, 77309411328⟩, 33, [], 33⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50702765842 77309411328 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 344199 (mod 524288): B = 50754227986 (mod 77309411328), clock 33, endpoint 254344556 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨50754227986, 77309411328⟩, 33, [], 33⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50754227986 77309411328 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 344218 (mod 524288): B = 50757029650 (mod 77309411328), clock 33, endpoint 254358596 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨50757029650, 77309411328⟩, 33, [], 33⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50757029650 77309411328 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 344469 (mod 524288): B = 50794041106 (mod 77309411328), clock 33, endpoint 84848024 + 129140163 z. -/
def route975 : Chain :=
  ⟨⟨50794041106, 77309411328⟩, 33, [], 33⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50794041106 77309411328 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 344583 (mod 524288): B = 50810851090 (mod 77309411328), clock 33, endpoint 84876104 + 129140163 z. -/
def route976 : Chain :=
  ⟨⟨50810851090, 77309411328⟩, 33, [], 33⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50810851090 77309411328 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 344754 (mod 524288): B = 50836066066 (mod 77309411328), clock 33, endpoint 84918224 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨50836066066, 77309411328⟩, 33, [], 33⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50836066066 77309411328 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 344823 (mod 524288): B = 50846240530 (mod 77309411328), clock 33, endpoint 764416973 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨50846240530, 77309411328⟩, 33, [], 33⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50846240530 77309411328 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 344842 (mod 524288): B = 50849042194 (mod 77309411328), clock 33, endpoint 764459093 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨50849042194, 77309411328⟩, 33, [], 33⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50849042194 77309411328 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 345274 (mod 524288): B = 50912743186 (mod 77309411328), clock 33, endpoint 255138923 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨50912743186, 77309411328⟩, 33, [], 33⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50912743186 77309411328 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 345341 (mod 524288): B = 50922622738 (mod 77309411328), clock 33, endpoint 255188432 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨50922622738, 77309411328⟩, 33, [], 33⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50922622738 77309411328 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 345498 (mod 524288): B = 50945773330 (mod 77309411328), clock 33, endpoint 765913340 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨50945773330, 77309411328⟩, 33, [], 33⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50945773330 77309411328 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 346011 (mod 524288): B = 51021418258 (mod 77309411328), clock 33, endpoint 20710365536 + 31381059609 z. -/
def route983 : Chain :=
  ⟨⟨51021418258, 77309411328⟩, 33, [], 33⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51021418258 77309411328 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 346197 (mod 524288): B = 51048845074 (mod 77309411328), clock 33, endpoint 255820970 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨51048845074, 77309411328⟩, 33, [], 33⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51048845074 77309411328 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 346381 (mod 524288): B = 51075976978 (mod 77309411328), clock 33, endpoint 28439660 + 43046721 z. -/
def route985 : Chain :=
  ⟨⟨51075976978, 77309411328⟩, 33, [], 33⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51075976978 77309411328 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 346862 (mod 524288): B = 51146903314 (mod 77309411328), clock 33, endpoint 256312370 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨51146903314, 77309411328⟩, 33, [], 33⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51146903314 77309411328 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 347139 (mod 524288): B = 51187748626 (mod 77309411328), clock 33, endpoint 2308653506 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨51187748626, 77309411328⟩, 33, [], 33⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51187748626 77309411328 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 347477 (mod 524288): B = 51237588754 (mod 77309411328), clock 33, endpoint 770300462 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨51237588754, 77309411328⟩, 33, [], 33⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51237588754 77309411328 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 347694 (mod 524288): B = 51269586706 (mod 77309411328), clock 33, endpoint 85642391 + 129140163 z. -/
def route989 : Chain :=
  ⟨⟨51269586706, 77309411328⟩, 33, [], 33⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51269586706 77309411328 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 347787 (mod 524288): B = 51283300114 (mod 77309411328), clock 33, endpoint 2312963039 + 3486784401 z. -/
def route990 : Chain :=
  ⟨⟨51283300114, 77309411328⟩, 33, [], 33⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51283300114 77309411328 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 347877 (mod 524288): B = 51296571154 (mod 77309411328), clock 33, endpoint 771187196 + 1162261467 z. -/
def route991 : Chain :=
  ⟨⟨51296571154, 77309411328⟩, 33, [], 33⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51296571154 77309411328 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 348005 (mod 524288): B = 51315445522 (mod 77309411328), clock 33, endpoint 257156984 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨51315445522, 77309411328⟩, 33, [], 33⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51315445522 77309411328 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 348039 (mod 524288): B = 51320459026 (mod 77309411328), clock 33, endpoint 6943916909 + 10460353203 z. -/
def route993 : Chain :=
  ⟨⟨51320459026, 77309411328⟩, 33, [], 33⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51320459026 77309411328 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 348414 (mod 524288): B = 51375755026 (mod 77309411328), clock 33, endpoint 257459213 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨51375755026, 77309411328⟩, 33, [], 33⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51375755026 77309411328 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 348541 (mod 524288): B = 51394481938 (mod 77309411328), clock 33, endpoint 85851020 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨51394481938, 77309411328⟩, 33, [], 33⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51394481938 77309411328 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 349118 (mod 524288): B = 51479564050 (mod 77309411328), clock 33, endpoint 2321814881 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨51479564050, 77309411328⟩, 33, [], 33⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51479564050 77309411328 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 349158 (mod 524288): B = 51485462290 (mod 77309411328), clock 33, endpoint 28667666 + 43046721 z. -/
def route997 : Chain :=
  ⟨⟨51485462290, 77309411328⟩, 33, [], 33⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51485462290 77309411328 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 349285 (mod 524288): B = 51504189202 (mod 77309411328), clock 33, endpoint 774308504 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨51504189202, 77309411328⟩, 33, [], 33⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51504189202 77309411328 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 349578 (mod 524288): B = 51547393810 (mod 77309411328), clock 33, endpoint 86106449 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨51547393810, 77309411328⟩, 33, [], 33⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51547393810 77309411328 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 350534 (mod 524288): B = 51688361746 (mod 77309411328), clock 33, endpoint 28780643 + 43046721 z. -/
def route1000 : Chain :=
  ⟨⟨51688361746, 77309411328⟩, 33, [], 33⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51688361746 77309411328 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 351173 (mod 524288): B = 51782586130 (mod 77309411328), clock 33, endpoint 259497965 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨51782586130, 77309411328⟩, 33, [], 33⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51782586130 77309411328 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 351549 (mod 524288): B = 51838029586 (mod 77309411328), clock 33, endpoint 779327426 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨51838029586, 77309411328⟩, 33, [], 33⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51838029586 77309411328 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 351813 (mod 524288): B = 51876957970 (mod 77309411328), clock 33, endpoint 779912669 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨51876957970, 77309411328⟩, 33, [], 33⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51876957970 77309411328 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 352318 (mod 524288): B = 51951423250 (mod 77309411328), clock 33, endpoint 28927118 + 43046721 z. -/
def route1004 : Chain :=
  ⟨⟨51951423250, 77309411328⟩, 33, [], 33⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51951423250 77309411328 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 352510 (mod 524288): B = 51979734802 (mod 77309411328), clock 33, endpoint 781457807 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨51979734802, 77309411328⟩, 33, [], 33⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51979734802 77309411328 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 352677 (mod 524288): B = 52004359954 (mod 77309411328), clock 33, endpoint 2345484053 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨52004359954, 77309411328⟩, 33, [], 33⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52004359954 77309411328 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 353883 (mod 524288): B = 52182191890 (mod 77309411328), clock 33, endpoint 21181541114 + 31381059609 z. -/
def route1007 : Chain :=
  ⟨⟨52182191890, 77309411328⟩, 33, [], 33⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52182191890 77309411328 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 354535 (mod 524288): B = 52278333202 (mod 77309411328), clock 33, endpoint 87327434 + 129140163 z. -/
def route1008 : Chain :=
  ⟨⟨52278333202, 77309411328⟩, 33, [], 33⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52278333202 77309411328 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 355165 (mod 524288): B = 52371230482 (mod 77309411328), clock 33, endpoint 7086091592 + 10460353203 z. -/
def route1009 : Chain :=
  ⟨⟨52371230482, 77309411328⟩, 33, [], 33⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52371230482 77309411328 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 355498 (mod 524288): B = 52420333330 (mod 77309411328), clock 33, endpoint 788081717 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨52420333330, 77309411328⟩, 33, [], 33⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52420333330 77309411328 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 356199 (mod 524288): B = 52523699986 (mod 77309411328), clock 33, endpoint 87737303 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨52523699986, 77309411328⟩, 33, [], 33⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52523699986 77309411328 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 356330 (mod 524288): B = 52543016722 (mod 77309411328), clock 33, endpoint 263308709 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨52543016722, 77309411328⟩, 33, [], 33⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52543016722 77309411328 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 357510 (mod 524288): B = 52717014802 (mod 77309411328), clock 33, endpoint 88060223 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨52717014802, 77309411328⟩, 33, [], 33⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52717014802 77309411328 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 357661 (mod 524288): B = 52739280658 (mod 77309411328), clock 33, endpoint 264292247 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨52739280658, 77309411328⟩, 33, [], 33⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52739280658 77309411328 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 358493 (mod 524288): B = 52861964050 (mod 77309411328), clock 33, endpoint 88302350 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨52861964050, 77309411328⟩, 33, [], 33⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52861964050 77309411328 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 358519 (mod 524288): B = 52865797906 (mod 77309411328), clock 33, endpoint 2384336351 + 3486784401 z. -/
def route1016 : Chain :=
  ⟨⟨52865797906, 77309411328⟩, 33, [], 33⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52865797906 77309411328 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 358550 (mod 524288): B = 52870369042 (mod 77309411328), clock 33, endpoint 88316390 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨52870369042, 77309411328⟩, 33, [], 33⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52870369042 77309411328 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 358787 (mod 524288): B = 52905316114 (mod 77309411328), clock 33, endpoint 795372896 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨52905316114, 77309411328⟩, 33, [], 33⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52905316114 77309411328 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 358862 (mod 524288): B = 52916375314 (mod 77309411328), clock 33, endpoint 88393241 + 129140163 z. -/
def route1019 : Chain :=
  ⟨⟨52916375314, 77309411328⟩, 33, [], 33⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52916375314 77309411328 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 360221 (mod 524288): B = 53116768018 (mod 77309411328), clock 33, endpoint 266183948 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨53116768018, 77309411328⟩, 33, [], 33⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53116768018 77309411328 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 360426 (mod 524288): B = 53146996498 (mod 77309411328), clock 33, endpoint 799006295 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨53146996498, 77309411328⟩, 33, [], 33⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53146996498 77309411328 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 361093 (mod 524288): B = 53245349650 (mod 77309411328), clock 33, endpoint 2401454771 + 3486784401 z. -/
def route1022 : Chain :=
  ⟨⟨53245349650, 77309411328⟩, 33, [], 33⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53245349650 77309411328 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 361125 (mod 524288): B = 53250068242 (mod 77309411328), clock 33, endpoint 266851955 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨53250068242, 77309411328⟩, 33, [], 33⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53250068242 77309411328 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 361563 (mod 524288): B = 53314653970 (mod 77309411328), clock 33, endpoint 7213741535 + 10460353203 z. -/
def route1024 : Chain :=
  ⟨⟨53314653970, 77309411328⟩, 33, [], 33⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53314653970 77309411328 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 361659 (mod 524288): B = 53328809746 (mod 77309411328), clock 33, endpoint 21646970651 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨53328809746, 77309411328⟩, 33, [], 33⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53328809746 77309411328 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 362181 (mod 524288): B = 53405781778 (mod 77309411328), clock 33, endpoint 267632282 + 387420489 z. -/
def route1026 : Chain :=
  ⟨⟨53405781778, 77309411328⟩, 33, [], 33⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53405781778 77309411328 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 362395 (mod 524288): B = 53437337362 (mod 77309411328), clock 33, endpoint 65073070946 + 94143178827 z. -/
def route1027 : Chain :=
  ⟨⟨53437337362, 77309411328⟩, 33, [], 33⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53437337362 77309411328 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 362405 (mod 524288): B = 53438811922 (mod 77309411328), clock 33, endpoint 803393417 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨53438811922, 77309411328⟩, 33, [], 33⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53438811922 77309411328 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 362458 (mod 524288): B = 53446627090 (mod 77309411328), clock 33, endpoint 21694794509 + 31381059609 z. -/
def route1029 : Chain :=
  ⟨⟨53446627090, 77309411328⟩, 33, [], 33⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53446627090 77309411328 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 362622 (mod 524288): B = 53470809874 (mod 77309411328), clock 33, endpoint 89319386 + 129140163 z. -/
def route1030 : Chain :=
  ⟨⟨53470809874, 77309411328⟩, 33, [], 33⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53470809874 77309411328 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 363526 (mod 524288): B = 53604110098 (mod 77309411328), clock 33, endpoint 89542055 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨53604110098, 77309411328⟩, 33, [], 33⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53604110098 77309411328 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 363789 (mod 524288): B = 53642891026 (mod 77309411328), clock 33, endpoint 89606837 + 129140163 z. -/
def route1032 : Chain :=
  ⟨⟨53642891026, 77309411328⟩, 33, [], 33⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53642891026 77309411328 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 364090 (mod 524288): B = 53687275282 (mod 77309411328), clock 33, endpoint 2421386360 + 3486784401 z. -/
def route1033 : Chain :=
  ⟨⟨53687275282, 77309411328⟩, 33, [], 33⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53687275282 77309411328 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 364103 (mod 524288): B = 53689192210 (mod 77309411328), clock 33, endpoint 269052536 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨53689192210, 77309411328⟩, 33, [], 33⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53689192210 77309411328 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 364122 (mod 524288): B = 53691993874 (mod 77309411328), clock 33, endpoint 269066576 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨53691993874, 77309411328⟩, 33, [], 33⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53691993874 77309411328 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 364286 (mod 524288): B = 53716176658 (mod 77309411328), clock 33, endpoint 89729255 + 129140163 z. -/
def route1036 : Chain :=
  ⟨⟨53716176658, 77309411328⟩, 33, [], 33⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53716176658 77309411328 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 364379 (mod 524288): B = 53729890066 (mod 77309411328), clock 33, endpoint 2423308358 + 3486784401 z. -/
def route1037 : Chain :=
  ⟨⟨53729890066, 77309411328⟩, 33, [], 33⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53729890066 77309411328 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 364727 (mod 524288): B = 53781204754 (mod 77309411328), clock 33, endpoint 808540913 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨53781204754, 77309411328⟩, 33, [], 33⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53781204754 77309411328 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 365402 (mod 524288): B = 53880737554 (mod 77309411328), clock 33, endpoint 810037280 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨53880737554, 77309411328⟩, 33, [], 33⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53880737554 77309411328 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 365410 (mod 524288): B = 53881917202 (mod 77309411328), clock 33, endpoint 90006113 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨53881917202, 77309411328⟩, 33, [], 33⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53881917202 77309411328 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 365894 (mod 524288): B = 53953285906 (mod 77309411328), clock 33, endpoint 30041777 + 43046721 z. -/
def route1041 : Chain :=
  ⟨⟨53953285906, 77309411328⟩, 33, [], 33⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53953285906 77309411328 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 366998 (mod 524288): B = 54116077330 (mod 77309411328), clock 33, endpoint 90397262 + 129140163 z. -/
def route1042 : Chain :=
  ⟨⟨54116077330, 77309411328⟩, 33, [], 33⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54116077330 77309411328 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 367259 (mod 524288): B = 54154563346 (mod 77309411328), clock 33, endpoint 21982156526 + 31381059609 z. -/
def route1043 : Chain :=
  ⟨⟨54154563346, 77309411328⟩, 33, [], 33⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54154563346 77309411328 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 367389 (mod 524288): B = 54173732626 (mod 77309411328), clock 33, endpoint 90493571 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨54173732626, 77309411328⟩, 33, [], 33⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54173732626 77309411328 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 367613 (mod 524288): B = 54206762770 (mod 77309411328), clock 33, endpoint 271646237 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨54206762770, 77309411328⟩, 33, [], 33⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54206762770 77309411328 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 368126 (mod 524288): B = 54282407698 (mod 77309411328), clock 33, endpoint 272025317 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨54282407698, 77309411328⟩, 33, [], 33⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54282407698 77309411328 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 369262 (mod 524288): B = 54449917714 (mod 77309411328), clock 33, endpoint 90954920 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨54449917714, 77309411328⟩, 33, [], 33⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54449917714 77309411328 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 369326 (mod 524288): B = 54459354898 (mod 77309411328), clock 33, endpoint 272912051 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨54459354898, 77309411328⟩, 33, [], 33⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54459354898 77309411328 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 369710 (mod 524288): B = 54515978002 (mod 77309411328), clock 33, endpoint 91065269 + 129140163 z. -/
def route1049 : Chain :=
  ⟨⟨54515978002, 77309411328⟩, 33, [], 33⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54515978002 77309411328 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 369719 (mod 524288): B = 54517305106 (mod 77309411328), clock 33, endpoint 819607367 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨54517305106, 77309411328⟩, 33, [], 33⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54517305106 77309411328 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 370107 (mod 524288): B = 54574518034 (mod 77309411328), clock 33, endpoint 273489167 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨54574518034, 77309411328⟩, 33, [], 33⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54574518034 77309411328 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 370610 (mod 524288): B = 54648688402 (mod 77309411328), clock 33, endpoint 273860858 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨54648688402, 77309411328⟩, 33, [], 33⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54648688402 77309411328 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 372202 (mod 524288): B = 54883438354 (mod 77309411328), clock 33, endpoint 91679087 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨54883438354, 77309411328⟩, 33, [], 33⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54883438354 77309411328 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 372222 (mod 524288): B = 54886387474 (mod 77309411328), clock 33, endpoint 30561338 + 43046721 z. -/
def route1054 : Chain :=
  ⟨⟨54886387474, 77309411328⟩, 33, [], 33⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54886387474 77309411328 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 372266 (mod 524288): B = 54892875538 (mod 77309411328), clock 33, endpoint 275084552 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨54892875538, 77309411328⟩, 33, [], 33⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54892875538 77309411328 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 372619 (mod 524288): B = 54944927506 (mod 77309411328), clock 33, endpoint 7434325766 + 10460353203 z. -/
def route1056 : Chain :=
  ⟨⟨54944927506, 77309411328⟩, 33, [], 33⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54944927506 77309411328 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 373447 (mod 524288): B = 55067021074 (mod 77309411328), clock 33, endpoint 2483615216 + 3486784401 z. -/
def route1057 : Chain :=
  ⟨⟨55067021074, 77309411328⟩, 33, [], 33⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55067021074 77309411328 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 373507 (mod 524288): B = 55075868434 (mod 77309411328), clock 33, endpoint 7452042734 + 10460353203 z. -/
def route1058 : Chain :=
  ⟨⟨55075868434, 77309411328⟩, 33, [], 33⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55075868434 77309411328 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 373550 (mod 524288): B = 55082209042 (mod 77309411328), clock 33, endpoint 276033359 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨55082209042, 77309411328⟩, 33, [], 33⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55082209042 77309411328 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 373623 (mod 524288): B = 55092973330 (mod 77309411328), clock 33, endpoint 828261902 + 1162261467 z. -/
def route1060 : Chain :=
  ⟨⟨55092973330, 77309411328⟩, 33, [], 33⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55092973330 77309411328 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 374275 (mod 524288): B = 55189114642 (mod 77309411328), clock 33, endpoint 22402096553 + 31381059609 z. -/
def route1061 : Chain :=
  ⟨⟨55189114642, 77309411328⟩, 33, [], 33⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55189114642 77309411328 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 374450 (mod 524288): B = 55214919442 (mod 77309411328), clock 33, endpoint 830095229 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨55214919442, 77309411328⟩, 33, [], 33⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55214919442 77309411328 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 374714 (mod 524288): B = 55253847826 (mod 77309411328), clock 33, endpoint 830680472 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨55253847826, 77309411328⟩, 33, [], 33⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55253847826 77309411328 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 374918 (mod 524288): B = 55283928850 (mod 77309411328), clock 33, endpoint 277044239 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨55283928850, 77309411328⟩, 33, [], 33⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55283928850 77309411328 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 376011 (mod 524288): B = 55445098258 (mod 77309411328), clock 33, endpoint 833555711 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨55445098258, 77309411328⟩, 33, [], 33⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55445098258 77309411328 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 376714 (mod 524288): B = 55548759826 (mod 77309411328), clock 33, endpoint 835114151 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨55548759826, 77309411328⟩, 33, [], 33⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55548759826 77309411328 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 376718 (mod 524288): B = 55549349650 (mod 77309411328), clock 33, endpoint 278374340 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨55549349650, 77309411328⟩, 33, [], 33⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55549349650 77309411328 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 377138 (mod 524288): B = 55611281170 (mod 77309411328), clock 33, endpoint 278684696 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨55611281170, 77309411328⟩, 33, [], 33⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55611281170 77309411328 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 377157 (mod 524288): B = 55614082834 (mod 77309411328), clock 33, endpoint 278698736 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨55614082834, 77309411328⟩, 33, [], 33⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55614082834 77309411328 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 377490 (mod 524288): B = 55663185682 (mod 77309411328), clock 33, endpoint 278944805 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨55663185682, 77309411328⟩, 33, [], 33⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55663185682 77309411328 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 377493 (mod 524288): B = 55663628050 (mod 77309411328), clock 33, endpoint 92982341 + 129140163 z. -/
def route1071 : Chain :=
  ⟨⟨55663628050, 77309411328⟩, 33, [], 33⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55663628050 77309411328 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 377531 (mod 524288): B = 55669231378 (mod 77309411328), clock 33, endpoint 2510775911 + 3486784401 z. -/
def route1072 : Chain :=
  ⟨⟨55669231378, 77309411328⟩, 33, [], 33⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55669231378 77309411328 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 377550 (mod 524288): B = 55672033042 (mod 77309411328), clock 33, endpoint 92996381 + 129140163 z. -/
def route1073 : Chain :=
  ⟨⟨55672033042, 77309411328⟩, 33, [], 33⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55672033042 77309411328 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 377714 (mod 524288): B = 55696215826 (mod 77309411328), clock 33, endpoint 837330986 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨55696215826, 77309411328⟩, 33, [], 33⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55696215826 77309411328 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 378310 (mod 524288): B = 55784099602 (mod 77309411328), clock 33, endpoint 93183581 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨55784099602, 77309411328⟩, 33, [], 33⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55784099602 77309411328 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 378426 (mod 524288): B = 55801204498 (mod 77309411328), clock 33, endpoint 2516728121 + 3486784401 z. -/
def route1076 : Chain :=
  ⟨⟨55801204498, 77309411328⟩, 33, [], 33⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55801204498 77309411328 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 379014 (mod 524288): B = 55887908626 (mod 77309411328), clock 33, endpoint 31118996 + 43046721 z. -/
def route1077 : Chain :=
  ⟨⟨55887908626, 77309411328⟩, 33, [], 33⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55887908626 77309411328 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 379122 (mod 524288): B = 55903833874 (mod 77309411328), clock 33, endpoint 840452294 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨55903833874, 77309411328⟩, 33, [], 33⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55903833874 77309411328 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 379278 (mod 524288): B = 55926837010 (mod 77309411328), clock 33, endpoint 280266041 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨55926837010, 77309411328⟩, 33, [], 33⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55926837010 77309411328 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 379434 (mod 524288): B = 55949840146 (mod 77309411328), clock 33, endpoint 93460439 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨55949840146, 77309411328⟩, 33, [], 33⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55949840146 77309411328 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 379671 (mod 524288): B = 55984787218 (mod 77309411328), clock 33, endpoint 841669337 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨55984787218, 77309411328⟩, 33, [], 33⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55984787218 77309411328 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 379783 (mod 524288): B = 56001302290 (mod 77309411328), clock 33, endpoint 280639208 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨56001302290, 77309411328⟩, 33, [], 33⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56001302290 77309411328 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 380125 (mod 524288): B = 56051732242 (mod 77309411328), clock 33, endpoint 280891928 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨56051732242, 77309411328⟩, 33, [], 33⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56051732242 77309411328 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 380330 (mod 524288): B = 56081960722 (mod 77309411328), clock 33, endpoint 843130235 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨56081960722, 77309411328⟩, 33, [], 33⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56081960722 77309411328 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 380343 (mod 524288): B = 56083877650 (mod 77309411328), clock 33, endpoint 2529477155 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨56083877650, 77309411328⟩, 33, [], 33⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56083877650 77309411328 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 380366 (mod 524288): B = 56087269138 (mod 77309411328), clock 33, endpoint 31230002 + 43046721 z. -/
def route1086 : Chain :=
  ⟨⟨56087269138, 77309411328⟩, 33, [], 33⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56087269138 77309411328 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 380391 (mod 524288): B = 56090955538 (mod 77309411328), clock 33, endpoint 281088488 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨56090955538, 77309411328⟩, 33, [], 33⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56090955538 77309411328 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 380718 (mod 524288): B = 56139173650 (mod 77309411328), clock 33, endpoint 93776708 + 129140163 z. -/
def route1088 : Chain :=
  ⟨⟨56139173650, 77309411328⟩, 33, [], 33⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56139173650 77309411328 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 380997 (mod 524288): B = 56180313874 (mod 77309411328), clock 33, endpoint 2533826591 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨56180313874, 77309411328⟩, 33, [], 33⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56180313874 77309411328 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 381029 (mod 524288): B = 56185032466 (mod 77309411328), clock 33, endpoint 281559935 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨56185032466, 77309411328⟩, 33, [], 33⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56185032466 77309411328 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 381077 (mod 524288): B = 56192110354 (mod 77309411328), clock 33, endpoint 281595404 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨56192110354, 77309411328⟩, 33, [], 33⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56192110354 77309411328 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 381191 (mod 524288): B = 56208920338 (mod 77309411328), clock 33, endpoint 281679644 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨56208920338, 77309411328⟩, 33, [], 33⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56208920338 77309411328 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 381246 (mod 524288): B = 56217030418 (mod 77309411328), clock 33, endpoint 281720288 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨56217030418, 77309411328⟩, 33, [], 33⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56217030418 77309411328 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 381710 (mod 524288): B = 56285450002 (mod 77309411328), clock 33, endpoint 846189470 + 1162261467 z. -/
def route1094 : Chain :=
  ⟨⟨56285450002, 77309411328⟩, 33, [], 33⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56285450002 77309411328 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 382021 (mod 524288): B = 56331308818 (mod 77309411328), clock 33, endpoint 846878906 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨56331308818, 77309411328⟩, 33, [], 33⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56331308818 77309411328 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 383194 (mod 524288): B = 56504274706 (mod 77309411328), clock 33, endpoint 849479258 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨56504274706, 77309411328⟩, 33, [], 33⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56504274706 77309411328 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 383643 (mod 524288): B = 56570482450 (mod 77309411328), clock 33, endpoint 68888443916 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨56570482450, 77309411328⟩, 33, [], 33⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56570482450 77309411328 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 383726 (mod 524288): B = 56582721298 (mod 77309411328), clock 33, endpoint 850658618 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨56582721298, 77309411328⟩, 33, [], 33⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56582721298 77309411328 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 383946 (mod 524288): B = 56615161618 (mod 77309411328), clock 33, endpoint 7660316873 + 10460353203 z. -/
def route1099 : Chain :=
  ⟨⟨56615161618, 77309411328⟩, 33, [], 33⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56615161618 77309411328 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 384370 (mod 524288): B = 56677682962 (mod 77309411328), clock 33, endpoint 852086258 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨56677682962, 77309411328⟩, 33, [], 33⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56677682962 77309411328 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 384631 (mod 524288): B = 56716168978 (mod 77309411328), clock 33, endpoint 852664853 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨56716168978, 77309411328⟩, 33, [], 33⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56716168978 77309411328 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 384773 (mod 524288): B = 56737107730 (mod 77309411328), clock 33, endpoint 7676816789 + 10460353203 z. -/
def route1102 : Chain :=
  ⟨⟨56737107730, 77309411328⟩, 33, [], 33⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56737107730 77309411328 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 385342 (mod 524288): B = 56821010194 (mod 77309411328), clock 33, endpoint 31638557 + 43046721 z. -/
def route1103 : Chain :=
  ⟨⟨56821010194, 77309411328⟩, 33, [], 33⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56821010194 77309411328 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 386022 (mod 524288): B = 56921280274 (mod 77309411328), clock 33, endpoint 95083166 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨56921280274, 77309411328⟩, 33, [], 33⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56921280274 77309411328 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 386446 (mod 524288): B = 56983801618 (mod 77309411328), clock 33, endpoint 95187602 + 129140163 z. -/
def route1105 : Chain :=
  ⟨⟨56983801618, 77309411328⟩, 33, [], 33⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56983801618 77309411328 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 387109 (mod 524288): B = 57081564946 (mod 77309411328), clock 33, endpoint 286052726 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨57081564946, 77309411328⟩, 33, [], 33⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57081564946 77309411328 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 388034 (mod 524288): B = 57217961746 (mod 77309411328), clock 33, endpoint 95578751 + 129140163 z. -/
def route1107 : Chain :=
  ⟨⟨57217961746, 77309411328⟩, 33, [], 33⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57217961746 77309411328 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 388349 (mod 524288): B = 57264410386 (mod 77309411328), clock 33, endpoint 95656340 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨57264410386, 77309411328⟩, 33, [], 33⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57264410386 77309411328 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 388375 (mod 524288): B = 57268244242 (mod 77309411328), clock 33, endpoint 2582894081 + 3486784401 z. -/
def route1109 : Chain :=
  ⟨⟨57268244242, 77309411328⟩, 33, [], 33⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57268244242 77309411328 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 389050 (mod 524288): B = 57367777042 (mod 77309411328), clock 33, endpoint 287487020 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨57367777042, 77309411328⟩, 33, [], 33⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57367777042 77309411328 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 389259 (mod 524288): B = 57398595346 (mod 77309411328), clock 33, endpoint 2588773133 + 3486784401 z. -/
def route1111 : Chain :=
  ⟨⟨57398595346, 77309411328⟩, 33, [], 33⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57398595346 77309411328 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 389623 (mod 524288): B = 57452269330 (mod 77309411328), clock 33, endpoint 863731307 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨57452269330, 77309411328⟩, 33, [], 33⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57452269330 77309411328 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 389626 (mod 524288): B = 57452711698 (mod 77309411328), clock 33, endpoint 863737958 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨57452711698, 77309411328⟩, 33, [], 33⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57452711698 77309411328 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 390290 (mod 524288): B = 57550622482 (mod 77309411328), clock 33, endpoint 96134438 + 129140163 z. -/
def route1114 : Chain :=
  ⟨⟨57550622482, 77309411328⟩, 33, [], 33⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57550622482 77309411328 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 390603 (mod 524288): B = 57596776210 (mod 77309411328), clock 33, endpoint 865903808 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨57596776210, 77309411328⟩, 33, [], 33⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57596776210 77309411328 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 390717 (mod 524288): B = 57613586194 (mod 77309411328), clock 33, endpoint 866156528 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨57613586194, 77309411328⟩, 33, [], 33⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57613586194 77309411328 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 390795 (mod 524288): B = 57625087762 (mod 77309411328), clock 33, endpoint 2598988322 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨57625087762, 77309411328⟩, 33, [], 33⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57625087762 77309411328 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 390962 (mod 524288): B = 57649712914 (mod 77309411328), clock 33, endpoint 288899885 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨57649712914, 77309411328⟩, 33, [], 33⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57649712914 77309411328 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 391038 (mod 524288): B = 57660919570 (mod 77309411328), clock 33, endpoint 288956045 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨57660919570, 77309411328⟩, 33, [], 33⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57660919570 77309411328 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 391357 (mod 524288): B = 57707958034 (mod 77309411328), clock 33, endpoint 867575306 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨57707958034, 77309411328⟩, 33, [], 33⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57707958034 77309411328 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 391517 (mod 524288): B = 57731550994 (mod 77309411328), clock 33, endpoint 96436667 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨57731550994, 77309411328⟩, 33, [], 33⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57731550994 77309411328 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 392037 (mod 524288): B = 57808228114 (mod 77309411328), clock 33, endpoint 289694252 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨57808228114, 77309411328⟩, 33, [], 33⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57808228114 77309411328 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 392071 (mod 524288): B = 57813241618 (mod 77309411328), clock 33, endpoint 869158127 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨57813241618, 77309411328⟩, 33, [], 33⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57813241618 77309411328 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 392675 (mod 524288): B = 57902305042 (mod 77309411328), clock 33, endpoint 290165699 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨57902305042, 77309411328⟩, 33, [], 33⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57902305042 77309411328 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 393198 (mod 524288): B = 57979424530 (mod 77309411328), clock 33, endpoint 290552168 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨57979424530, 77309411328⟩, 33, [], 33⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57979424530 77309411328 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 394007 (mod 524288): B = 58098716434 (mod 77309411328), clock 33, endpoint 291149975 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨58098716434, 77309411328⟩, 33, [], 33⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58098716434 77309411328 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 394525 (mod 524288): B = 58175098642 (mod 77309411328), clock 33, endpoint 874598249 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨58175098642, 77309411328⟩, 33, [], 33⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58175098642 77309411328 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 394679 (mod 524288): B = 58197806866 (mod 77309411328), clock 33, endpoint 2624818916 + 3486784401 z. -/
def route1128 : Chain :=
  ⟨⟨58197806866, 77309411328⟩, 33, [], 33⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58197806866 77309411328 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 395067 (mod 524288): B = 58255019794 (mod 77309411328), clock 33, endpoint 2627399315 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨58255019794, 77309411328⟩, 33, [], 33⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58255019794 77309411328 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 395482 (mod 524288): B = 58316214034 (mod 77309411328), clock 33, endpoint 2630159282 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨58316214034, 77309411328⟩, 33, [], 33⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58316214034 77309411328 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 395786 (mod 524288): B = 58361040658 (mod 77309411328), clock 33, endpoint 292464560 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨58361040658, 77309411328⟩, 33, [], 33⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58361040658 77309411328 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 397294 (mod 524288): B = 58583404306 (mod 77309411328), clock 33, endpoint 880736672 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨58583404306, 77309411328⟩, 33, [], 33⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58583404306 77309411328 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 397618 (mod 524288): B = 58631180050 (mod 77309411328), clock 33, endpoint 881454926 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨58631180050, 77309411328⟩, 33, [], 33⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58631180050 77309411328 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 398091 (mod 524288): B = 58700926738 (mod 77309411328), clock 33, endpoint 7942531403 + 10460353203 z. -/
def route1134 : Chain :=
  ⟨⟨58700926738, 77309411328⟩, 33, [], 33⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58700926738 77309411328 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 398327 (mod 524288): B = 58735726354 (mod 77309411328), clock 33, endpoint 2649079991 + 3486784401 z. -/
def route1135 : Chain :=
  ⟨⟨58735726354, 77309411328⟩, 33, [], 33⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58735726354 77309411328 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 399131 (mod 524288): B = 58854280978 (mod 77309411328), clock 33, endpoint 23889843011 + 31381059609 z. -/
def route1136 : Chain :=
  ⟨⟨58854280978, 77309411328⟩, 33, [], 33⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58854280978 77309411328 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 399415 (mod 524288): B = 58896158482 (mod 77309411328), clock 33, endpoint 2656315748 + 3486784401 z. -/
def route1137 : Chain :=
  ⟨⟨58896158482, 77309411328⟩, 33, [], 33⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58896158482 77309411328 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 399559 (mod 524288): B = 58917392146 (mod 77309411328), clock 33, endpoint 885757808 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨58917392146, 77309411328⟩, 33, [], 33⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58917392146 77309411328 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 400058 (mod 524288): B = 58990972690 (mod 77309411328), clock 33, endpoint 295621337 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨58990972690, 77309411328⟩, 33, [], 33⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58990972690 77309411328 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 400739 (mod 524288): B = 59091390226 (mod 77309411328), clock 33, endpoint 7995363086 + 10460353203 z. -/
def route1140 : Chain :=
  ⟨⟨59091390226, 77309411328⟩, 33, [], 33⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59091390226 77309411328 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 401298 (mod 524288): B = 59173818130 (mod 77309411328), clock 33, endpoint 98845877 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨59173818130, 77309411328⟩, 33, [], 33⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59173818130 77309411328 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 401413 (mod 524288): B = 59190775570 (mod 77309411328), clock 33, endpoint 2669603474 + 3486784401 z. -/
def route1142 : Chain :=
  ⟨⟨59190775570, 77309411328⟩, 33, [], 33⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59190775570 77309411328 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 401925 (mod 524288): B = 59266273042 (mod 77309411328), clock 33, endpoint 891002846 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨59266273042, 77309411328⟩, 33, [], 33⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59266273042 77309411328 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 402274 (mod 524288): B = 59317735186 (mod 77309411328), clock 33, endpoint 297258842 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨59317735186, 77309411328⟩, 33, [], 33⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59317735186 77309411328 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 402445 (mod 524288): B = 59342950162 (mod 77309411328), clock 33, endpoint 297385202 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨59342950162, 77309411328⟩, 33, [], 33⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59342950162 77309411328 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 402661 (mod 524288): B = 59374800658 (mod 77309411328), clock 33, endpoint 72303389498 + 94143178827 z. -/
def route1146 : Chain :=
  ⟨⟨59374800658, 77309411328⟩, 33, [], 33⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59374800658 77309411328 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 402962 (mod 524288): B = 59419184914 (mod 77309411328), clock 33, endpoint 99255746 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨59419184914, 77309411328⟩, 33, [], 33⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59419184914 77309411328 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 403133 (mod 524288): B = 59444399890 (mod 77309411328), clock 33, endpoint 99297866 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨59444399890, 77309411328⟩, 33, [], 33⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59444399890 77309411328 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 403607 (mod 524288): B = 59514294034 (mod 77309411328), clock 33, endpoint 298243856 + 387420489 z. -/
def route1149 : Chain :=
  ⟨⟨59514294034, 77309411328⟩, 33, [], 33⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59514294034 77309411328 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 403911 (mod 524288): B = 59559120658 (mod 77309411328), clock 33, endpoint 298468496 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨59559120658, 77309411328⟩, 33, [], 33⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59559120658 77309411328 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 403959 (mod 524288): B = 59566198546 (mod 77309411328), clock 33, endpoint 298503965 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨59566198546, 77309411328⟩, 33, [], 33⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59566198546 77309411328 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 404315 (mod 524288): B = 59618692882 (mod 77309411328), clock 33, endpoint 24200129369 + 31381059609 z. -/
def route1152 : Chain :=
  ⟨⟨59618692882, 77309411328⟩, 33, [], 33⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59618692882 77309411328 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 404530 (mod 524288): B = 59650395922 (mod 77309411328), clock 33, endpoint 2690333129 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨59650395922, 77309411328⟩, 33, [], 33⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59650395922 77309411328 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 404663 (mod 524288): B = 59670007570 (mod 77309411328), clock 33, endpoint 299024183 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨59670007570, 77309411328⟩, 33, [], 33⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59670007570 77309411328 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 404922 (mod 524288): B = 59708198674 (mod 77309411328), clock 33, endpoint 897646709 + 1162261467 z. -/
def route1155 : Chain :=
  ⟨⟨59708198674, 77309411328⟩, 33, [], 33⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59708198674 77309411328 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 405210 (mod 524288): B = 59750666002 (mod 77309411328), clock 33, endpoint 898285160 + 1162261467 z. -/
def route1156 : Chain :=
  ⟨⟨59750666002, 77309411328⟩, 33, [], 33⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59750666002 77309411328 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 405957 (mod 524288): B = 59860815634 (mod 77309411328), clock 33, endpoint 299980379 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨59860815634, 77309411328⟩, 33, [], 33⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59860815634 77309411328 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 406023 (mod 524288): B = 59870547730 (mod 77309411328), clock 33, endpoint 300029150 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨59870547730, 77309411328⟩, 33, [], 33⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59870547730 77309411328 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 406642 (mod 524288): B = 59961822994 (mod 77309411328), clock 33, endpoint 300486557 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨59961822994, 77309411328⟩, 33, [], 33⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59961822994 77309411328 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 407242 (mod 524288): B = 60050296594 (mod 77309411328), clock 33, endpoint 24375323864 + 31381059609 z. -/
def route1160 : Chain :=
  ⟨⟨60050296594, 77309411328⟩, 33, [], 33⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60050296594 77309411328 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 407474 (mod 524288): B = 60084506386 (mod 77309411328), clock 33, endpoint 903304082 + 1162261467 z. -/
def route1161 : Chain :=
  ⟨⟨60084506386, 77309411328⟩, 33, [], 33⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60084506386 77309411328 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 408074 (mod 524288): B = 60172979986 (mod 77309411328), clock 33, endpoint 904634183 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨60172979986, 77309411328⟩, 33, [], 33⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60172979986 77309411328 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 408382 (mod 524288): B = 60218396434 (mod 77309411328), clock 33, endpoint 301772324 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨60218396434, 77309411328⟩, 33, [], 33⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60218396434 77309411328 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 408906 (mod 524288): B = 60295663378 (mod 77309411328), clock 33, endpoint 302159531 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨60295663378, 77309411328⟩, 33, [], 33⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60295663378 77309411328 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 409070 (mod 524288): B = 60319846162 (mod 77309411328), clock 33, endpoint 100760240 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨60319846162, 77309411328⟩, 33, [], 33⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60319846162 77309411328 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 409134 (mod 524288): B = 60329283346 (mod 77309411328), clock 33, endpoint 302328011 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨60329283346, 77309411328⟩, 33, [], 33⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60329283346 77309411328 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 409527 (mod 524288): B = 60387233554 (mod 77309411328), clock 33, endpoint 907855247 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨60387233554, 77309411328⟩, 33, [], 33⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60387233554 77309411328 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 409530 (mod 524288): B = 60387675922 (mod 77309411328), clock 33, endpoint 907861898 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨60387675922, 77309411328⟩, 33, [], 33⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60387675922 77309411328 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 409981 (mod 524288): B = 60454178578 (mod 77309411328), clock 33, endpoint 302953898 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨60454178578, 77309411328⟩, 33, [], 33⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60454178578 77309411328 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 410186 (mod 524288): B = 60484407058 (mod 77309411328), clock 33, endpoint 909316145 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨60484407058, 77309411328⟩, 33, [], 33⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60484407058 77309411328 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 410365 (mod 524288): B = 60510801682 (mod 77309411328), clock 33, endpoint 101079218 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨60510801682, 77309411328⟩, 33, [], 33⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60510801682 77309411328 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 410866 (mod 524288): B = 60584677138 (mod 77309411328), clock 33, endpoint 303607865 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨60584677138, 77309411328⟩, 33, [], 33⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60584677138 77309411328 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 411469 (mod 524288): B = 60673593106 (mod 77309411328), clock 33, endpoint 101351150 + 129140163 z. -/
def route1173 : Chain :=
  ⟨⟨60673593106, 77309411328⟩, 33, [], 33⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60673593106 77309411328 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 412910 (mod 524288): B = 60886077202 (mod 77309411328), clock 33, endpoint 305118272 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨60886077202, 77309411328⟩, 33, [], 33⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60886077202 77309411328 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 413582 (mod 524288): B = 60985167634 (mod 77309411328), clock 33, endpoint 916844528 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨60985167634, 77309411328⟩, 33, [], 33⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60985167634 77309411328 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 414046 (mod 524288): B = 61053587218 (mod 77309411328), clock 33, endpoint 101985905 + 129140163 z. -/
def route1176 : Chain :=
  ⟨⟨61053587218, 77309411328⟩, 33, [], 33⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61053587218 77309411328 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 414114 (mod 524288): B = 61063614226 (mod 77309411328), clock 33, endpoint 102002654 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨61063614226, 77309411328⟩, 33, [], 33⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61063614226 77309411328 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 414487 (mod 524288): B = 61118615314 (mod 77309411328), clock 33, endpoint 918850763 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨61118615314, 77309411328⟩, 33, [], 33⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61118615314 77309411328 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 414790 (mod 524288): B = 61163294482 (mod 77309411328), clock 33, endpoint 34056389 + 43046721 z. -/
def route1179 : Chain :=
  ⟨⟨61163294482, 77309411328⟩, 33, [], 33⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61163294482 77309411328 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 415322 (mod 524288): B = 61241741074 (mod 77309411328), clock 33, endpoint 102300203 + 129140163 z. -/
def route1180 : Chain :=
  ⟨⟨61241741074, 77309411328⟩, 33, [], 33⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61241741074 77309411328 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 416061 (mod 524288): B = 61350711058 (mod 77309411328), clock 33, endpoint 307446689 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨61350711058, 77309411328⟩, 33, [], 33⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61350711058 77309411328 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 416298 (mod 524288): B = 61385658130 (mod 77309411328), clock 33, endpoint 307621820 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨61385658130, 77309411328⟩, 33, [], 33⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61385658130 77309411328 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 416302 (mod 524288): B = 61386247954 (mod 77309411328), clock 33, endpoint 102541592 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨61386247954, 77309411328⟩, 33, [], 33⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61386247954 77309411328 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 416803 (mod 524288): B = 61460123410 (mod 77309411328), clock 33, endpoint 307994987 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨61460123410, 77309411328⟩, 33, [], 33⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61460123410 77309411328 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 416965 (mod 524288): B = 61484011282 (mod 77309411328), clock 33, endpoint 308114696 + 387420489 z. -/
def route1185 : Chain :=
  ⟨⟨61484011282, 77309411328⟩, 33, [], 33⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61484011282 77309411328 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 417006 (mod 524288): B = 61490056978 (mod 77309411328), clock 33, endpoint 34238333 + 43046721 z. -/
def route1186 : Chain :=
  ⟨⟨61490056978, 77309411328⟩, 33, [], 33⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61490056978 77309411328 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 417051 (mod 524288): B = 61496692498 (mod 77309411328), clock 33, endpoint 8320812608 + 10460353203 z. -/
def route1187 : Chain :=
  ⟨⟨61496692498, 77309411328⟩, 33, [], 33⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61496692498 77309411328 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 417222 (mod 524288): B = 61521907474 (mod 77309411328), clock 33, endpoint 102768203 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨61521907474, 77309411328⟩, 33, [], 33⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61521907474 77309411328 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 417373 (mod 524288): B = 61544173330 (mod 77309411328), clock 33, endpoint 308416187 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨61544173330, 77309411328⟩, 33, [], 33⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61544173330 77309411328 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 417795 (mod 524288): B = 61606399762 (mod 77309411328), clock 33, endpoint 926184062 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨61606399762, 77309411328⟩, 33, [], 33⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61606399762 77309411328 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 418061 (mod 524288): B = 61645623058 (mod 77309411328), clock 33, endpoint 102974861 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨61645623058, 77309411328⟩, 33, [], 33⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61645623058 77309411328 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 418930 (mod 524288): B = 61773762322 (mod 77309411328), clock 33, endpoint 928700174 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨61773762322, 77309411328⟩, 33, [], 33⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61773762322 77309411328 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 419006 (mod 524288): B = 61784968978 (mod 77309411328), clock 33, endpoint 8359817888 + 10460353203 z. -/
def route1193 : Chain :=
  ⟨⟨61784968978, 77309411328⟩, 33, [], 33⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61784968978 77309411328 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 419463 (mod 524288): B = 61852356370 (mod 77309411328), clock 33, endpoint 929881748 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨61852356370, 77309411328⟩, 33, [], 33⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61852356370 77309411328 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 419482 (mod 524288): B = 61855158034 (mod 77309411328), clock 33, endpoint 929923868 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨61855158034, 77309411328⟩, 33, [], 33⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61855158034 77309411328 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 420526 (mod 524288): B = 62009102098 (mod 77309411328), clock 33, endpoint 103582028 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨62009102098, 77309411328⟩, 33, [], 33⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62009102098 77309411328 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 420811 (mod 524288): B = 62051127058 (mod 77309411328), clock 33, endpoint 932870045 + 1162261467 z. -/
def route1197 : Chain :=
  ⟨⟨62051127058, 77309411328⟩, 33, [], 33⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62051127058 77309411328 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 421213 (mod 524288): B = 62110404370 (mod 77309411328), clock 33, endpoint 933761216 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨62110404370, 77309411328⟩, 33, [], 33⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62110404370 77309411328 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 421461 (mod 524288): B = 62146973458 (mod 77309411328), clock 33, endpoint 934310990 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨62146973458, 77309411328⟩, 33, [], 33⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62146973458 77309411328 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 421927 (mod 524288): B = 62215687954 (mod 77309411328), clock 33, endpoint 935344037 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨62215687954, 77309411328⟩, 33, [], 33⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62215687954 77309411328 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 422327 (mod 524288): B = 62274670354 (mod 77309411328), clock 33, endpoint 936230771 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨62274670354, 77309411328⟩, 33, [], 33⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62274670354 77309411328 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 422334 (mod 524288): B = 62275702546 (mod 77309411328), clock 33, endpoint 104027366 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨62275702546, 77309411328⟩, 33, [], 33⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62275702546 77309411328 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 422755 (mod 524288): B = 62337781522 (mod 77309411328), clock 33, endpoint 937179578 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨62337781522, 77309411328⟩, 33, [], 33⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62337781522 77309411328 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 423739 (mod 524288): B = 62482878226 (mod 77309411328), clock 33, endpoint 2818082837 + 3486784401 z. -/
def route1204 : Chain :=
  ⟨⟨62482878226, 77309411328⟩, 33, [], 33⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62482878226 77309411328 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 423834 (mod 524288): B = 62496886546 (mod 77309411328), clock 33, endpoint 313190516 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨62496886546, 77309411328⟩, 33, [], 33⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62496886546 77309411328 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 423901 (mod 524288): B = 62506766098 (mod 77309411328), clock 33, endpoint 313240025 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨62506766098, 77309411328⟩, 33, [], 33⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62506766098 77309411328 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 423998 (mod 524288): B = 62521069330 (mod 77309411328), clock 33, endpoint 104437235 + 129140163 z. -/
def route1207 : Chain :=
  ⟨⟨62521069330, 77309411328⟩, 33, [], 33⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62521069330 77309411328 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 424110 (mod 524288): B = 62537584402 (mod 77309411328), clock 33, endpoint 313394465 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨62537584402, 77309411328⟩, 33, [], 33⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62537584402 77309411328 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 424439 (mod 524288): B = 62586097426 (mod 77309411328), clock 33, endpoint 940912733 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨62586097426, 77309411328⟩, 33, [], 33⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62586097426 77309411328 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 424567 (mod 524288): B = 62604971794 (mod 77309411328), clock 33, endpoint 313732163 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨62604971794, 77309411328⟩, 33, [], 33⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62604971794 77309411328 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 425015 (mod 524288): B = 62671032082 (mod 77309411328), clock 33, endpoint 25439120030 + 31381059609 z. -/
def route1211 : Chain :=
  ⟨⟨62671032082, 77309411328⟩, 33, [], 33⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62671032082 77309411328 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 425813 (mod 524288): B = 62788701970 (mod 77309411328), clock 33, endpoint 314652890 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨62788701970, 77309411328⟩, 33, [], 33⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62788701970 77309411328 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 426730 (mod 524288): B = 62923919122 (mod 77309411328), clock 33, endpoint 35036723 + 43046721 z. -/
def route1213 : Chain :=
  ⟨⟨62923919122, 77309411328⟩, 33, [], 33⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62923919122 77309411328 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 426822 (mod 524288): B = 62937485074 (mod 77309411328), clock 33, endpoint 11681426 + 14348907 z. -/
def route1214 : Chain :=
  ⟨⟨62937485074, 77309411328⟩, 33, [], 33⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62937485074 77309411328 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 426982 (mod 524288): B = 62961078034 (mod 77309411328), clock 33, endpoint 35057414 + 43046721 z. -/
def route1215 : Chain :=
  ⟨⟨62961078034, 77309411328⟩, 33, [], 33⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62961078034 77309411328 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 427154 (mod 524288): B = 62986440466 (mod 77309411328), clock 33, endpoint 315643817 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨62986440466, 77309411328⟩, 33, [], 33⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62986440466 77309411328 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 427838 (mod 524288): B = 63087300370 (mod 77309411328), clock 33, endpoint 316149257 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨63087300370, 77309411328⟩, 33, [], 33⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63087300370 77309411328 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 427862 (mod 524288): B = 63090839314 (mod 77309411328), clock 33, endpoint 35129666 + 43046721 z. -/
def route1218 : Chain :=
  ⟨⟨63090839314, 77309411328⟩, 33, [], 33⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63090839314 77309411328 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 427978 (mod 524288): B = 63107944210 (mod 77309411328), clock 33, endpoint 948758123 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨63107944210, 77309411328⟩, 33, [], 33⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63107944210 77309411328 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 428421 (mod 524288): B = 63173267218 (mod 77309411328), clock 33, endpoint 2849220542 + 3486784401 z. -/
def route1220 : Chain :=
  ⟨⟨63173267218, 77309411328⟩, 33, [], 33⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63173267218 77309411328 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 428766 (mod 524288): B = 63224139538 (mod 77309411328), clock 33, endpoint 35203889 + 43046721 z. -/
def route1221 : Chain :=
  ⟨⟨63224139538, 77309411328⟩, 33, [], 33⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63224139538 77309411328 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 429079 (mod 524288): B = 63270293266 (mod 77309411328), clock 33, endpoint 951198860 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨63270293266, 77309411328⟩, 33, [], 33⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63270293266 77309411328 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 429187 (mod 524288): B = 63286218514 (mod 77309411328), clock 33, endpoint 8562944504 + 10460353203 z. -/
def route1223 : Chain :=
  ⟨⟨63286218514, 77309411328⟩, 33, [], 33⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63286218514 77309411328 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 429851 (mod 524288): B = 63384129298 (mod 77309411328), clock 33, endpoint 77185730918 + 94143178827 z. -/
def route1224 : Chain :=
  ⟨⟨63384129298, 77309411328⟩, 33, [], 33⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63384129298 77309411328 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 429914 (mod 524288): B = 63393419026 (mod 77309411328), clock 33, endpoint 317683307 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨63393419026, 77309411328⟩, 33, [], 33⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63393419026 77309411328 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 430411 (mod 524288): B = 63466704658 (mod 77309411328), clock 33, endpoint 954151688 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨63466704658, 77309411328⟩, 33, [], 33⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63466704658 77309411328 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 430846 (mod 524288): B = 63530848018 (mod 77309411328), clock 33, endpoint 318372005 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨63530848018, 77309411328⟩, 33, [], 33⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63530848018 77309411328 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 430874 (mod 524288): B = 63534976786 (mod 77309411328), clock 33, endpoint 955178084 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨63534976786, 77309411328⟩, 33, [], 33⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63534976786 77309411328 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 431154 (mod 524288): B = 63576264466 (mod 77309411328), clock 33, endpoint 106199867 + 129140163 z. -/
def route1229 : Chain :=
  ⟨⟨63576264466, 77309411328⟩, 33, [], 33⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63576264466 77309411328 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 431418 (mod 524288): B = 63615192850 (mod 77309411328), clock 33, endpoint 2869152131 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨63615192850, 77309411328⟩, 33, [], 33⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63615192850 77309411328 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 431914 (mod 524288): B = 63688331026 (mod 77309411328), clock 33, endpoint 106387067 + 129140163 z. -/
def route1231 : Chain :=
  ⟨⟨63688331026, 77309411328⟩, 33, [], 33⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63688331026 77309411328 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 431934 (mod 524288): B = 63691280146 (mod 77309411328), clock 33, endpoint 35463998 + 43046721 z. -/
def route1232 : Chain :=
  ⟨⟨63691280146, 77309411328⟩, 33, [], 33⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63691280146 77309411328 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 432483 (mod 524288): B = 63772233490 (mod 77309411328), clock 33, endpoint 319581659 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨63772233490, 77309411328⟩, 33, [], 33⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63772233490 77309411328 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 432654 (mod 524288): B = 63797448466 (mod 77309411328), clock 33, endpoint 319708019 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨63797448466, 77309411328⟩, 33, [], 33⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63797448466 77309411328 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 432853 (mod 524288): B = 63826792210 (mod 77309411328), clock 33, endpoint 959565206 + 1162261467 z. -/
def route1235 : Chain :=
  ⟨⟨63826792210, 77309411328⟩, 33, [], 33⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63826792210 77309411328 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 433687 (mod 524288): B = 63949770514 (mod 77309411328), clock 33, endpoint 961414049 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨63949770514, 77309411328⟩, 33, [], 33⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63949770514 77309411328 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 433834 (mod 524288): B = 63971446546 (mod 77309411328), clock 33, endpoint 320579975 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨63971446546, 77309411328⟩, 33, [], 33⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63971446546 77309411328 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 433891 (mod 524288): B = 63979851538 (mod 77309411328), clock 33, endpoint 320622095 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨63979851538, 77309411328⟩, 33, [], 33⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63979851538 77309411328 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 434797 (mod 524288): B = 64113446674 (mod 77309411328), clock 33, endpoint 107097194 + 129140163 z. -/
def route1239 : Chain :=
  ⟨⟨64113446674, 77309411328⟩, 33, [], 33⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64113446674 77309411328 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 435466 (mod 524288): B = 64212094738 (mod 77309411328), clock 33, endpoint 965357804 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨64212094738, 77309411328⟩, 33, [], 33⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64212094738 77309411328 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 435813 (mod 524288): B = 64263261970 (mod 77309411328), clock 33, endpoint 322042349 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨64263261970, 77309411328⟩, 33, [], 33⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64263261970 77309411328 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 435965 (mod 524288): B = 64285675282 (mod 77309411328), clock 33, endpoint 322154669 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨64285675282, 77309411328⟩, 33, [], 33⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64285675282 77309411328 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 436389 (mod 524288): B = 64348196626 (mod 77309411328), clock 33, endpoint 967403945 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨64348196626, 77309411328⟩, 33, [], 33⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64348196626 77309411328 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 436430 (mod 524288): B = 64354242322 (mod 77309411328), clock 33, endpoint 322498280 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨64354242322, 77309411328⟩, 33, [], 33⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64354242322 77309411328 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 437725 (mod 524288): B = 64545197842 (mod 77309411328), clock 33, endpoint 323455214 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨64545197842, 77309411328⟩, 33, [], 33⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64545197842 77309411328 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 437794 (mod 524288): B = 64555372306 (mod 77309411328), clock 33, endpoint 107835401 + 129140163 z. -/
def route1246 : Chain :=
  ⟨⟨64555372306, 77309411328⟩, 33, [], 33⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64555372306 77309411328 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 438166 (mod 524288): B = 64610225938 (mod 77309411328), clock 33, endpoint 107927030 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨64610225938, 77309411328⟩, 33, [], 33⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64610225938 77309411328 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 438270 (mod 524288): B = 64625561362 (mod 77309411328), clock 33, endpoint 35984216 + 43046721 z. -/
def route1248 : Chain :=
  ⟨⟨64625561362, 77309411328⟩, 33, [], 33⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64625561362 77309411328 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 438667 (mod 524288): B = 64684101394 (mod 77309411328), clock 33, endpoint 2917361702 + 3486784401 z. -/
def route1249 : Chain :=
  ⟨⟨64684101394, 77309411328⟩, 33, [], 33⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64684101394 77309411328 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 438762 (mod 524288): B = 64698109714 (mod 77309411328), clock 33, endpoint 324221501 + 387420489 z. -/
def route1250 : Chain :=
  ⟨⟨64698109714, 77309411328⟩, 33, [], 33⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64698109714 77309411328 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 438810 (mod 524288): B = 64705187602 (mod 77309411328), clock 33, endpoint 324256970 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨64705187602, 77309411328⟩, 33, [], 33⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64705187602 77309411328 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 438834 (mod 524288): B = 64708726546 (mod 77309411328), clock 33, endpoint 972824114 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨64708726546, 77309411328⟩, 33, [], 33⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64708726546 77309411328 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 440085 (mod 524288): B = 64893194002 (mod 77309411328), clock 33, endpoint 325199126 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨64893194002, 77309411328⟩, 33, [], 33⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64893194002 77309411328 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 440266 (mod 524288): B = 64919883538 (mod 77309411328), clock 33, endpoint 2927995877 + 3486784401 z. -/
def route1254 : Chain :=
  ⟨⟨64919883538, 77309411328⟩, 33, [], 33⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64919883538 77309411328 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 440741 (mod 524288): B = 64989925138 (mod 77309411328), clock 33, endpoint 325683875 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨64989925138, 77309411328⟩, 33, [], 33⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64989925138 77309411328 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 440789 (mod 524288): B = 64997003026 (mod 77309411328), clock 33, endpoint 325719344 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨64997003026, 77309411328⟩, 33, [], 33⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64997003026 77309411328 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 440826 (mod 524288): B = 65002458898 (mod 77309411328), clock 33, endpoint 977240054 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨65002458898, 77309411328⟩, 33, [], 33⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65002458898 77309411328 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 440899 (mod 524288): B = 65013223186 (mod 77309411328), clock 33, endpoint 977401883 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨65013223186, 77309411328⟩, 33, [], 33⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65013223186 77309411328 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 443902 (mod 524288): B = 65456033554 (mod 77309411328), clock 33, endpoint 109339895 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨65456033554, 77309411328⟩, 33, [], 33⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65456033554 77309411328 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 444218 (mod 524288): B = 65502629650 (mod 77309411328), clock 33, endpoint 2954278703 + 3486784401 z. -/
def route1260 : Chain :=
  ⟨⟨65502629650, 77309411328⟩, 33, [], 33⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65502629650 77309411328 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 444381 (mod 524288): B = 65526664978 (mod 77309411328), clock 33, endpoint 985120913 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨65526664978, 77309411328⟩, 33, [], 33⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65526664978 77309411328 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 444771 (mod 524288): B = 65584172818 (mod 77309411328), clock 33, endpoint 985985480 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨65584172818, 77309411328⟩, 33, [], 33⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65584172818 77309411328 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 444842 (mod 524288): B = 65594642194 (mod 77309411328), clock 33, endpoint 328714292 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨65594642194, 77309411328⟩, 33, [], 33⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65594642194 77309411328 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 444942 (mod 524288): B = 65609387794 (mod 77309411328), clock 33, endpoint 986364560 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨65609387794, 77309411328⟩, 33, [], 33⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65609387794 77309411328 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 444995 (mod 524288): B = 65617202962 (mod 77309411328), clock 33, endpoint 2959446152 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨65617202962, 77309411328⟩, 33, [], 33⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65617202962 77309411328 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 445187 (mod 524288): B = 65645514514 (mod 77309411328), clock 33, endpoint 8882169149 + 10460353203 z. -/
def route1266 : Chain :=
  ⟨⟨65645514514, 77309411328⟩, 33, [], 33⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65645514514 77309411328 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 445765 (mod 524288): B = 65730744082 (mod 77309411328), clock 33, endpoint 329396339 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨65730744082, 77309411328⟩, 33, [], 33⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65730744082 77309411328 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 445822 (mod 524288): B = 65739149074 (mod 77309411328), clock 33, endpoint 329438459 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨65739149074, 77309411328⟩, 33, [], 33⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65739149074 77309411328 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 445987 (mod 524288): B = 65763479314 (mod 77309411328), clock 33, endpoint 109853462 + 129140163 z. -/
def route1269 : Chain :=
  ⟨⟨65763479314, 77309411328⟩, 33, [], 33⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65763479314 77309411328 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 446322 (mod 524288): B = 65812877074 (mod 77309411328), clock 33, endpoint 989423795 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨65812877074, 77309411328⟩, 33, [], 33⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65812877074 77309411328 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 446519 (mod 524288): B = 65841925906 (mod 77309411328), clock 33, endpoint 8908744601 + 10460353203 z. -/
def route1271 : Chain :=
  ⟨⟨65841925906, 77309411328⟩, 33, [], 33⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65841925906 77309411328 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 446693 (mod 524288): B = 65867583250 (mod 77309411328), clock 33, endpoint 990246242 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨65867583250, 77309411328⟩, 33, [], 33⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65867583250 77309411328 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 446821 (mod 524288): B = 65886457618 (mod 77309411328), clock 33, endpoint 330176666 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨65886457618, 77309411328⟩, 33, [], 33⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65886457618 77309411328 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 447639 (mod 524288): B = 66007076626 (mod 77309411328), clock 33, endpoint 330781124 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨66007076626, 77309411328⟩, 33, [], 33⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66007076626 77309411328 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 447766 (mod 524288): B = 66025803538 (mod 77309411328), clock 33, endpoint 36763886 + 43046721 z. -/
def route1275 : Chain :=
  ⟨⟨66025803538, 77309411328⟩, 33, [], 33⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66025803538 77309411328 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 448187 (mod 524288): B = 66087882514 (mod 77309411328), clock 33, endpoint 993558197 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨66087882514, 77309411328⟩, 33, [], 33⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66087882514 77309411328 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 448263 (mod 524288): B = 66099089170 (mod 77309411328), clock 33, endpoint 993726677 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨66099089170, 77309411328⟩, 33, [], 33⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66099089170 77309411328 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 448325 (mod 524288): B = 66108231442 (mod 77309411328), clock 33, endpoint 2981592362 + 3486784401 z. -/
def route1278 : Chain :=
  ⟨⟨66108231442, 77309411328⟩, 33, [], 33⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66108231442 77309411328 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 448823 (mod 524288): B = 66181664530 (mod 77309411328), clock 33, endpoint 2984904317 + 3486784401 z. -/
def route1279 : Chain :=
  ⟨⟨66181664530, 77309411328⟩, 33, [], 33⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66181664530 77309411328 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 449789 (mod 524288): B = 66324107026 (mod 77309411328), clock 33, endpoint 332369858 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨66324107026, 77309411328⟩, 33, [], 33⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66324107026 77309411328 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 449994 (mod 524288): B = 66354335506 (mod 77309411328), clock 33, endpoint 997564025 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨66354335506, 77309411328⟩, 33, [], 33⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66354335506 77309411328 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 450238 (mod 524288): B = 66390314770 (mod 77309411328), clock 33, endpoint 110900549 + 129140163 z. -/
def route1282 : Chain :=
  ⟨⟨66390314770, 77309411328⟩, 33, [], 33⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66390314770 77309411328 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 450522 (mod 524288): B = 66432192274 (mod 77309411328), clock 33, endpoint 332911505 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨66432192274, 77309411328⟩, 33, [], 33⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66432192274 77309411328 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 450821 (mod 524288): B = 66476281618 (mod 77309411328), clock 33, endpoint 2998192043 + 3486784401 z. -/
def route1284 : Chain :=
  ⟨⟨66476281618, 77309411328⟩, 33, [], 33⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66476281618 77309411328 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 450951 (mod 524288): B = 66495450898 (mod 77309411328), clock 33, endpoint 26991509492 + 31381059609 z. -/
def route1285 : Chain :=
  ⟨⟨66495450898, 77309411328⟩, 33, [], 33⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66495450898 77309411328 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 451203 (mod 524288): B = 66532609810 (mod 77309411328), clock 33, endpoint 1000244180 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨66532609810, 77309411328⟩, 33, [], 33⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66532609810 77309411328 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 451293 (mod 524288): B = 66545880850 (mod 77309411328), clock 33, endpoint 3001331090 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨66545880850, 77309411328⟩, 33, [], 33⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66545880850 77309411328 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 451783 (mod 524288): B = 66618134290 (mod 77309411328), clock 33, endpoint 1001529947 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨66618134290, 77309411328⟩, 33, [], 33⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66618134290 77309411328 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 451981 (mod 524288): B = 66647330578 (mod 77309411328), clock 33, endpoint 111329876 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨66647330578, 77309411328⟩, 33, [], 33⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66647330578 77309411328 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 453166 (mod 524288): B = 66822065938 (mod 77309411328), clock 33, endpoint 334865279 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨66822065938, 77309411328⟩, 33, [], 33⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66822065938 77309411328 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 453367 (mod 524288): B = 66851704594 (mod 77309411328), clock 33, endpoint 335013806 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨66851704594, 77309411328⟩, 33, [], 33⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66851704594 77309411328 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 454237 (mod 524288): B = 66979991314 (mod 77309411328), clock 33, endpoint 1006970069 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨66979991314, 77309411328⟩, 33, [], 33⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66979991314 77309411328 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 455717 (mod 524288): B = 67198226194 (mod 77309411328), clock 33, endpoint 336750329 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨67198226194, 77309411328⟩, 33, [], 33⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67198226194 77309411328 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 456957 (mod 524288): B = 67381071634 (mod 77309411328), clock 33, endpoint 112555541 + 129140163 z. -/
def route1294 : Chain :=
  ⟨⟨67381071634, 77309411328⟩, 33, [], 33⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67381071634 77309411328 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 456973 (mod 524288): B = 67383430930 (mod 77309411328), clock 33, endpoint 112559483 + 129140163 z. -/
def route1295 : Chain :=
  ⟨⟨67383430930, 77309411328⟩, 33, [], 33⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67383430930 77309411328 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 459078 (mod 524288): B = 67693825810 (mod 77309411328), clock 33, endpoint 37692659 + 43046721 z. -/
def route1296 : Chain :=
  ⟨⟨67693825810, 77309411328⟩, 33, [], 33⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67693825810 77309411328 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 459290 (mod 524288): B = 67725086482 (mod 77309411328), clock 33, endpoint 1018171748 + 1162261467 z. -/
def route1297 : Chain :=
  ⟨⟨67725086482, 77309411328⟩, 33, [], 33⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67725086482 77309411328 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 459770 (mod 524288): B = 67795865362 (mod 77309411328), clock 33, endpoint 339745277 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨67795865362, 77309411328⟩, 33, [], 33⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67795865362 77309411328 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 460106 (mod 524288): B = 67845410578 (mod 77309411328), clock 33, endpoint 113331188 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨67845410578, 77309411328⟩, 33, [], 33⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67845410578 77309411328 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 461269 (mod 524288): B = 68016901906 (mod 77309411328), clock 33, endpoint 1022558870 + 1162261467 z. -/
def route1300 : Chain :=
  ⟨⟨68016901906, 77309411328⟩, 33, [], 33⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68016901906 77309411328 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 461635 (mod 524288): B = 68070870802 (mod 77309411328), clock 33, endpoint 341123411 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨68070870802, 77309411328⟩, 33, [], 33⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68070870802 77309411328 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 461723 (mod 524288): B = 68083846930 (mod 77309411328), clock 33, endpoint 82908790373 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨68083846930, 77309411328⟩, 33, [], 33⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68083846930 77309411328 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 462211 (mod 524288): B = 68155805458 (mod 77309411328), clock 33, endpoint 1024647131 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨68155805458, 77309411328⟩, 33, [], 33⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68155805458 77309411328 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 462910 (mod 524288): B = 68258877202 (mod 77309411328), clock 33, endpoint 114021857 + 129140163 z. -/
def route1304 : Chain :=
  ⟨⟨68258877202, 77309411328⟩, 33, [], 33⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68258877202 77309411328 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 462989 (mod 524288): B = 68270526226 (mod 77309411328), clock 33, endpoint 114041315 + 129140163 z. -/
def route1305 : Chain :=
  ⟨⟨68270526226, 77309411328⟩, 33, [], 33⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68270526226 77309411328 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 463543 (mod 524288): B = 68352216850 (mod 77309411328), clock 33, endpoint 1027599959 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨68352216850, 77309411328⟩, 33, [], 33⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68352216850 77309411328 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 463675 (mod 524288): B = 68371681042 (mod 77309411328), clock 33, endpoint 27753099680 + 31381059609 z. -/
def route1307 : Chain :=
  ⟨⟨68371681042, 77309411328⟩, 33, [], 33⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68371681042 77309411328 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 463843 (mod 524288): B = 68396453650 (mod 77309411328), clock 33, endpoint 27763155263 + 31381059609 z. -/
def route1308 : Chain :=
  ⟨⟨68396453650, 77309411328⟩, 33, [], 33⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68396453650 77309411328 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 464071 (mod 524288): B = 68430073618 (mod 77309411328), clock 33, endpoint 3086311349 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨68430073618, 77309411328⟩, 33, [], 33⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68430073618 77309411328 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 464247 (mod 524288): B = 68456025874 (mod 77309411328), clock 33, endpoint 1029160613 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨68456025874, 77309411328⟩, 33, [], 33⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68456025874 77309411328 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 464938 (mod 524288): B = 68557917970 (mod 77309411328), clock 33, endpoint 114521384 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨68557917970, 77309411328⟩, 33, [], 33⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68557917970 77309411328 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 465655 (mod 524288): B = 68663643922 (mod 77309411328), clock 33, endpoint 1032281921 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨68663643922, 77309411328⟩, 33, [], 33⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68663643922 77309411328 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 466245 (mod 524288): B = 68750642962 (mod 77309411328), clock 33, endpoint 1033589855 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨68750642962, 77309411328⟩, 33, [], 33⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68750642962 77309411328 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 466758 (mod 524288): B = 68826287890 (mod 77309411328), clock 33, endpoint 344909036 + 387420489 z. -/
def route1314 : Chain :=
  ⟨⟨68826287890, 77309411328⟩, 33, [], 33⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68826287890 77309411328 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 468666 (mod 524288): B = 69107633938 (mod 77309411328), clock 33, endpoint 346318940 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨69107633938, 77309411328⟩, 33, [], 33⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69107633938 77309411328 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 468709 (mod 524288): B = 69113974546 (mod 77309411328), clock 33, endpoint 1039052144 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨69113974546, 77309411328⟩, 33, [], 33⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69113974546 77309411328 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 468782 (mod 524288): B = 69124738834 (mod 77309411328), clock 33, endpoint 115468220 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨69124738834, 77309411328⟩, 33, [], 33⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69124738834 77309411328 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 470219 (mod 524288): B = 69336633106 (mod 77309411328), clock 33, endpoint 1042399568 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨69336633106, 77309411328⟩, 33, [], 33⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69336633106 77309411328 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 470578 (mod 524288): B = 69389569810 (mod 77309411328), clock 33, endpoint 347731805 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨69389569810, 77309411328⟩, 33, [], 33⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69389569810 77309411328 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 470682 (mod 524288): B = 69404905234 (mod 77309411328), clock 33, endpoint 1043425964 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨69404905234, 77309411328⟩, 33, [], 33⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69404905234 77309411328 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 471190 (mod 524288): B = 69479812882 (mod 77309411328), clock 33, endpoint 116061347 + 129140163 z. -/
def route1321 : Chain :=
  ⟨⟨69479812882, 77309411328⟩, 33, [], 33⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69479812882 77309411328 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 471687 (mod 524288): B = 69553098514 (mod 77309411328), clock 33, endpoint 1045653887 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨69553098514, 77309411328⟩, 33, [], 33⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69553098514 77309411328 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 471922 (mod 524288): B = 69587750674 (mod 77309411328), clock 33, endpoint 1046174843 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨69587750674, 77309411328⟩, 33, [], 33⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69587750674 77309411328 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 471934 (mod 524288): B = 69589520146 (mod 77309411328), clock 33, endpoint 1046201447 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨69589520146, 77309411328⟩, 33, [], 33⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69589520146 77309411328 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 472163 (mod 524288): B = 69623287570 (mod 77309411328), clock 33, endpoint 1046709101 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨69623287570, 77309411328⟩, 33, [], 33⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69623287570 77309411328 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 472198 (mod 524288): B = 69628448530 (mod 77309411328), clock 33, endpoint 38769878 + 43046721 z. -/
def route1326 : Chain :=
  ⟨⟨69628448530, 77309411328⟩, 33, [], 33⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69628448530 77309411328 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 472334 (mod 524288): B = 69648502546 (mod 77309411328), clock 33, endpoint 1047088181 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨69648502546, 77309411328⟩, 33, [], 33⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69648502546 77309411328 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 472661 (mod 524288): B = 69696720658 (mod 77309411328), clock 33, endpoint 1047813086 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨69696720658, 77309411328⟩, 33, [], 33⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69696720658 77309411328 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 472967 (mod 524288): B = 69741842194 (mod 77309411328), clock 33, endpoint 3145474316 + 3486784401 z. -/
def route1329 : Chain :=
  ⟨⟨69741842194, 77309411328⟩, 33, [], 33⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69741842194 77309411328 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 473294 (mod 524288): B = 69790060306 (mod 77309411328), clock 33, endpoint 1049216348 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨69790060306, 77309411328⟩, 33, [], 33⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69790060306 77309411328 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 473733 (mod 524288): B = 69854793490 (mod 77309411328), clock 33, endpoint 1050189536 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨69854793490, 77309411328⟩, 33, [], 33⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69854793490 77309411328 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 474381 (mod 524288): B = 69950344978 (mod 77309411328), clock 33, endpoint 350542019 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨69950344978, 77309411328⟩, 33, [], 33⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69950344978 77309411328 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 474698 (mod 524288): B = 69997088530 (mod 77309411328), clock 33, endpoint 350776262 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨69997088530, 77309411328⟩, 33, [], 33⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69997088530 77309411328 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 474806 (mod 524288): B = 70013013778 (mod 77309411328), clock 33, endpoint 116952023 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨70013013778, 77309411328⟩, 33, [], 33⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70013013778 77309411328 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 475630 (mod 524288): B = 70134517522 (mod 77309411328), clock 33, endpoint 351464960 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨70134517522, 77309411328⟩, 33, [], 33⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70134517522 77309411328 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 476166 (mod 524288): B = 70213553938 (mod 77309411328), clock 33, endpoint 117287012 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨70213553938, 77309411328⟩, 33, [], 33⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70213553938 77309411328 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 476183 (mod 524288): B = 70216060690 (mod 77309411328), clock 33, endpoint 3166862366 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨70216060690, 77309411328⟩, 33, [], 33⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70216060690 77309411328 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 477470 (mod 524288): B = 70405836562 (mod 77309411328), clock 33, endpoint 13067579 + 14348907 z. -/
def route1338 : Chain :=
  ⟨⟨70405836562, 77309411328⟩, 33, [], 33⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70405836562 77309411328 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 477917 (mod 524288): B = 70471749394 (mod 77309411328), clock 33, endpoint 117718310 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨70471749394, 77309411328⟩, 33, [], 33⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70471749394 77309411328 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 478477 (mod 524288): B = 70554324754 (mod 77309411328), clock 33, endpoint 39285416 + 43046721 z. -/
def route1340 : Chain :=
  ⟨⟨70554324754, 77309411328⟩, 33, [], 33⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70554324754 77309411328 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 478618 (mod 524288): B = 70575116050 (mod 77309411328), clock 33, endpoint 353672930 + 387420489 z. -/
def route1341 : Chain :=
  ⟨⟨70575116050, 77309411328⟩, 33, [], 33⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70575116050 77309411328 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 479463 (mod 524288): B = 70699716370 (mod 77309411328), clock 33, endpoint 354297341 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨70699716370, 77309411328⟩, 33, [], 33⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70699716370 77309411328 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 479626 (mod 524288): B = 70723751698 (mod 77309411328), clock 33, endpoint 354417788 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨70723751698, 77309411328⟩, 33, [], 33⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70723751698 77309411328 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 480094 (mod 524288): B = 70792761106 (mod 77309411328), clock 33, endpoint 118254539 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨70792761106, 77309411328⟩, 33, [], 33⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70792761106 77309411328 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 480279 (mod 524288): B = 70820040466 (mod 77309411328), clock 33, endpoint 9582308606 + 10460353203 z. -/
def route1345 : Chain :=
  ⟨⟨70820040466, 77309411328⟩, 33, [], 33⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70820040466 77309411328 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 480597 (mod 524288): B = 70866931474 (mod 77309411328), clock 33, endpoint 355135304 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨70866931474, 77309411328⟩, 33, [], 33⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70866931474 77309411328 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 480907 (mod 524288): B = 70912642834 (mod 77309411328), clock 33, endpoint 9594838172 + 10460353203 z. -/
def route1347 : Chain :=
  ⟨⟨70912642834, 77309411328⟩, 33, [], 33⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70912642834 77309411328 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 481149 (mod 524288): B = 70948327186 (mod 77309411328), clock 33, endpoint 3199888820 + 3486784401 z. -/
def route1348 : Chain :=
  ⟨⟨70948327186, 77309411328⟩, 33, [], 33⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70948327186 77309411328 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 481214 (mod 524288): B = 70957911826 (mod 77309411328), clock 33, endpoint 355591235 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨70957911826, 77309411328⟩, 33, [], 33⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70957911826 77309411328 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 481902 (mod 524288): B = 71059361554 (mod 77309411328), clock 33, endpoint 118699877 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨71059361554, 77309411328⟩, 33, [], 33⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71059361554 77309411328 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 482046 (mod 524288): B = 71080595218 (mod 77309411328), clock 33, endpoint 118735346 + 129140163 z. -/
def route1351 : Chain :=
  ⟨⟨71080595218, 77309411328⟩, 33, [], 33⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71080595218 77309411328 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 482851 (mod 524288): B = 71199297298 (mod 77309411328), clock 33, endpoint 356800889 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨71199297298, 77309411328⟩, 33, [], 33⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71199297298 77309411328 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 483019 (mod 524288): B = 71224069906 (mod 77309411328), clock 33, endpoint 1070775092 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨71224069906, 77309411328⟩, 33, [], 33⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71224069906 77309411328 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 483054 (mod 524288): B = 71229230866 (mod 77309411328), clock 33, endpoint 39661211 + 43046721 z. -/
def route1354 : Chain :=
  ⟨⟨71229230866, 77309411328⟩, 33, [], 33⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71229230866 77309411328 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 483447 (mod 524288): B = 71287181074 (mod 77309411328), clock 33, endpoint 1071723899 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨71287181074, 77309411328⟩, 33, [], 33⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71287181074 77309411328 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 483546 (mod 524288): B = 71301779218 (mod 77309411328), clock 33, endpoint 357314456 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨71301779218, 77309411328⟩, 33, [], 33⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71301779218 77309411328 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 483559 (mod 524288): B = 71303696146 (mod 77309411328), clock 33, endpoint 39702674 + 43046721 z. -/
def route1357 : Chain :=
  ⟨⟨71303696146, 77309411328⟩, 33, [], 33⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71303696146 77309411328 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 483834 (mod 524288): B = 71344246546 (mod 77309411328), clock 33, endpoint 1072581815 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨71344246546, 77309411328⟩, 33, [], 33⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71344246546 77309411328 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 483975 (mod 524288): B = 71365037842 (mod 77309411328), clock 33, endpoint 3218683169 + 3486784401 z. -/
def route1359 : Chain :=
  ⟨⟨71365037842, 77309411328⟩, 33, [], 33⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71365037842 77309411328 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 485382 (mod 524288): B = 71572508434 (mod 77309411328), clock 33, endpoint 358671161 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨71572508434, 77309411328⟩, 33, [], 33⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71572508434 77309411328 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 485573 (mod 524288): B = 71600672530 (mod 77309411328), clock 33, endpoint 358812299 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨71600672530, 77309411328⟩, 33, [], 33⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71600672530 77309411328 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 485597 (mod 524288): B = 71604211474 (mod 77309411328), clock 33, endpoint 1076490101 + 1162261467 z. -/
def route1362 : Chain :=
  ⟨⟨71604211474, 77309411328⟩, 33, [], 33⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71604211474 77309411328 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 485859 (mod 524288): B = 71642844946 (mod 77309411328), clock 33, endpoint 3231212735 + 3486784401 z. -/
def route1363 : Chain :=
  ⟨⟨71642844946, 77309411328⟩, 33, [], 33⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71642844946 77309411328 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 486626 (mod 524288): B = 71755943698 (mod 77309411328), clock 33, endpoint 359590409 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨71755943698, 77309411328⟩, 33, [], 33⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71755943698 77309411328 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 486797 (mod 524288): B = 71781158674 (mod 77309411328), clock 33, endpoint 359716769 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨71781158674, 77309411328⟩, 33, [], 33⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71781158674 77309411328 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 487022 (mod 524288): B = 71814336274 (mod 77309411328), clock 33, endpoint 119961011 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨71814336274, 77309411328⟩, 33, [], 33⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71814336274 77309411328 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 487115 (mod 524288): B = 71828049682 (mod 77309411328), clock 33, endpoint 3239565779 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨71828049682, 77309411328⟩, 33, [], 33⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71828049682 77309411328 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 487367 (mod 524288): B = 71865208594 (mod 77309411328), clock 33, endpoint 9723725129 + 10460353203 z. -/
def route1368 : Chain :=
  ⟨⟨71865208594, 77309411328⟩, 33, [], 33⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71865208594 77309411328 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 487589 (mod 524288): B = 71897943826 (mod 77309411328), clock 33, endpoint 1080906041 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨71897943826, 77309411328⟩, 33, [], 33⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71897943826 77309411328 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 488686 (mod 524288): B = 72059703058 (mod 77309411328), clock 33, endpoint 120370880 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨72059703058, 77309411328⟩, 33, [], 33⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72059703058 77309411328 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 488837 (mod 524288): B = 72081968914 (mod 77309411328), clock 33, endpoint 3251017964 + 3486784401 z. -/
def route1371 : Chain :=
  ⟨⟨72081968914, 77309411328⟩, 33, [], 33⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72081968914 77309411328 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 489146 (mod 524288): B = 72127532818 (mod 77309411328), clock 33, endpoint 1084357658 + 1162261467 z. -/
def route1372 : Chain :=
  ⟨⟨72127532818, 77309411328⟩, 33, [], 33⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72127532818 77309411328 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 489150 (mod 524288): B = 72128122642 (mod 77309411328), clock 33, endpoint 120485171 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨72128122642, 77309411328⟩, 33, [], 33⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72128122642 77309411328 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 489611 (mod 524288): B = 72196099858 (mod 77309411328), clock 33, endpoint 3256165460 + 3486784401 z. -/
def route1374 : Chain :=
  ⟨⟨72196099858, 77309411328⟩, 33, [], 33⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72196099858 77309411328 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 489626 (mod 524288): B = 72198311698 (mod 77309411328), clock 33, endpoint 361807247 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨72198311698, 77309411328⟩, 33, [], 33⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72198311698 77309411328 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 489962 (mod 524288): B = 72247856914 (mod 77309411328), clock 33, endpoint 120685178 + 129140163 z. -/
def route1376 : Chain :=
  ⟨⟨72247856914, 77309411328⟩, 33, [], 33⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72247856914 77309411328 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 490250 (mod 524288): B = 72290324242 (mod 77309411328), clock 33, endpoint 88031208746 + 94143178827 z. -/
def route1377 : Chain :=
  ⟨⟨72290324242, 77309411328⟩, 33, [], 33⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72290324242 77309411328 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 490958 (mod 524288): B = 72394723090 (mod 77309411328), clock 33, endpoint 120930509 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨72394723090, 77309411328⟩, 33, [], 33⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72394723090 77309411328 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 491275 (mod 524288): B = 72441466642 (mod 77309411328), clock 33, endpoint 3267231914 + 3486784401 z. -/
def route1379 : Chain :=
  ⟨⟨72441466642, 77309411328⟩, 33, [], 33⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72441466642 77309411328 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 491494 (mod 524288): B = 72473759506 (mod 77309411328), clock 33, endpoint 13451393 + 14348907 z. -/
def route1380 : Chain :=
  ⟨⟨72473759506, 77309411328⟩, 33, [], 33⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72473759506 77309411328 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 491605 (mod 524288): B = 72490127122 (mod 77309411328), clock 33, endpoint 363269621 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨72490127122, 77309411328⟩, 33, [], 33⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72490127122 77309411328 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 491834 (mod 524288): B = 72523894546 (mod 77309411328), clock 33, endpoint 3270949553 + 3486784401 z. -/
def route1382 : Chain :=
  ⟨⟨72523894546, 77309411328⟩, 33, [], 33⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72523894546 77309411328 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 492187 (mod 524288): B = 72575946514 (mod 77309411328), clock 33, endpoint 88379023907 + 94143178827 z. -/
def route1383 : Chain :=
  ⟨⟨72575946514, 77309411328⟩, 33, [], 33⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72575946514 77309411328 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 492594 (mod 524288): B = 72635961106 (mod 77309411328), clock 33, endpoint 364000439 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨72635961106, 77309411328⟩, 33, [], 33⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72635961106 77309411328 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 493637 (mod 524288): B = 72789757714 (mod 77309411328), clock 33, endpoint 1094313476 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨72789757714, 77309411328⟩, 33, [], 33⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72789757714 77309411328 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 494554 (mod 524288): B = 72924974866 (mod 77309411328), clock 33, endpoint 365448773 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨72924974866, 77309411328⟩, 33, [], 33⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72924974866 77309411328 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 494573 (mod 524288): B = 72927776530 (mod 77309411328), clock 33, endpoint 365462813 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨72927776530, 77309411328⟩, 33, [], 33⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72927776530 77309411328 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 494595 (mod 524288): B = 72931020562 (mod 77309411328), clock 33, endpoint 9867934856 + 10460353203 z. -/
def route1388 : Chain :=
  ⟨⟨72931020562, 77309411328⟩, 33, [], 33⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72931020562 77309411328 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 494938 (mod 524288): B = 72981597970 (mod 77309411328), clock 33, endpoint 121910843 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨72981597970, 77309411328⟩, 33, [], 33⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72981597970 77309411328 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 495022 (mod 524288): B = 72993984274 (mod 77309411328), clock 33, endpoint 121931534 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨72993984274, 77309411328⟩, 33, [], 33⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72993984274 77309411328 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 495306 (mod 524288): B = 73035861778 (mod 77309411328), clock 33, endpoint 366004460 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨73035861778, 77309411328⟩, 33, [], 33⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73035861778 77309411328 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 495525 (mod 524288): B = 73068154642 (mod 77309411328), clock 33, endpoint 366166289 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨73068154642, 77309411328⟩, 33, [], 33⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73068154642 77309411328 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 495734 (mod 524288): B = 73098972946 (mod 77309411328), clock 33, endpoint 40702304 + 43046721 z. -/
def route1393 : Chain :=
  ⟨⟨73098972946, 77309411328⟩, 33, [], 33⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73098972946 77309411328 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 496581 (mod 524288): B = 73223868178 (mod 77309411328), clock 33, endpoint 366946616 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨73223868178, 77309411328⟩, 33, [], 33⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73223868178 77309411328 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 496765 (mod 524288): B = 73251000082 (mod 77309411328), clock 33, endpoint 122360861 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨73251000082, 77309411328⟩, 33, [], 33⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73251000082 77309411328 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 497046 (mod 524288): B = 73292435218 (mod 77309411328), clock 33, endpoint 367290227 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨73292435218, 77309411328⟩, 33, [], 33⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73292435218 77309411328 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 497731 (mod 524288): B = 73393442578 (mod 77309411328), clock 33, endpoint 3310167629 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨73393442578, 77309411328⟩, 33, [], 33⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73393442578 77309411328 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 498474 (mod 524288): B = 73503002386 (mod 77309411328), clock 33, endpoint 368345441 + 387420489 z. -/
def route1398 : Chain :=
  ⟨⟨73503002386, 77309411328⟩, 33, [], 33⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73503002386 77309411328 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 498522 (mod 524288): B = 73510080274 (mod 77309411328), clock 33, endpoint 368380910 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨73510080274, 77309411328⟩, 33, [], 33⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73510080274 77309411328 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 498725 (mod 524288): B = 73540013842 (mod 77309411328), clock 33, endpoint 122843639 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨73540013842, 77309411328⟩, 33, [], 33⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73540013842 77309411328 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 498782 (mod 524288): B = 73548418834 (mod 77309411328), clock 33, endpoint 122857679 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨73548418834, 77309411328⟩, 33, [], 33⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73548418834 77309411328 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 499003 (mod 524288): B = 73581006610 (mod 77309411328), clock 33, endpoint 9955881245 + 10460353203 z. -/
def route1402 : Chain :=
  ⟨⟨73581006610, 77309411328⟩, 33, [], 33⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73581006610 77309411328 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 499207 (mod 524288): B = 73611087634 (mod 77309411328), clock 33, endpoint 368887088 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨73611087634, 77309411328⟩, 33, [], 33⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73611087634 77309411328 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 499542 (mod 524288): B = 73660485394 (mod 77309411328), clock 33, endpoint 123044879 + 129140163 z. -/
def route1404 : Chain :=
  ⟨⟨73660485394, 77309411328⟩, 33, [], 33⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73660485394 77309411328 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 499595 (mod 524288): B = 73668300562 (mod 77309411328), clock 33, endpoint 9967692557 + 10460353203 z. -/
def route1405 : Chain :=
  ⟨⟨73668300562, 77309411328⟩, 33, [], 33⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73668300562 77309411328 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 499762 (mod 524288): B = 73692925714 (mod 77309411328), clock 33, endpoint 123099068 + 129140163 z. -/
def route1406 : Chain :=
  ⟨⟨73692925714, 77309411328⟩, 33, [], 33⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73692925714 77309411328 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 499826 (mod 524288): B = 73702362898 (mod 77309411328), clock 33, endpoint 3324100457 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨73702362898, 77309411328⟩, 33, [], 33⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73702362898 77309411328 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 500142 (mod 524288): B = 73748958994 (mod 77309411328), clock 33, endpoint 123192668 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨73748958994, 77309411328⟩, 33, [], 33⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73748958994 77309411328 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 500963 (mod 524288): B = 73870020370 (mod 77309411328), clock 33, endpoint 1110554030 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨73870020370, 77309411328⟩, 33, [], 33⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73870020370 77309411328 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 501598 (mod 524288): B = 73963654930 (mod 77309411328), clock 33, endpoint 41183768 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨73963654930, 77309411328⟩, 33, [], 33⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73963654930 77309411328 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 501733 (mod 524288): B = 73983561490 (mod 77309411328), clock 33, endpoint 1112260997 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨73983561490, 77309411328⟩, 33, [], 33⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73983561490 77309411328 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 501741 (mod 524288): B = 73984741138 (mod 77309411328), clock 33, endpoint 123586526 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨73984741138, 77309411328⟩, 33, [], 33⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73984741138 77309411328 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 501783 (mod 524288): B = 73990934290 (mod 77309411328), clock 33, endpoint 3337115510 + 3486784401 z. -/
def route1413 : Chain :=
  ⟨⟨73990934290, 77309411328⟩, 33, [], 33⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73990934290 77309411328 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 501806 (mod 524288): B = 73994325778 (mod 77309411328), clock 33, endpoint 123602537 + 129140163 z. -/
def route1414 : Chain :=
  ⟨⟨73994325778, 77309411328⟩, 33, [], 33⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73994325778 77309411328 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 502797 (mod 524288): B = 74140454674 (mod 77309411328), clock 33, endpoint 123846635 + 129140163 z. -/
def route1415 : Chain :=
  ⟨⟨74140454674, 77309411328⟩, 33, [], 33⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74140454674 77309411328 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 502923 (mod 524288): B = 74159034130 (mod 77309411328), clock 33, endpoint 1114899032 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨74159034130, 77309411328⟩, 33, [], 33⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74159034130 77309411328 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 503387 (mod 524288): B = 74227453714 (mod 77309411328), clock 33, endpoint 10043348798 + 10460353203 z. -/
def route1417 : Chain :=
  ⟨⟨74227453714, 77309411328⟩, 33, [], 33⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74227453714 77309411328 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 503462 (mod 524288): B = 74238512914 (mod 77309411328), clock 33, endpoint 124010435 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨74238512914, 77309411328⟩, 33, [], 33⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74238512914 77309411328 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 503614 (mod 524288): B = 74260926226 (mod 77309411328), clock 33, endpoint 124047875 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨74260926226, 77309411328⟩, 33, [], 33⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74260926226 77309411328 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 503986 (mod 524288): B = 74315779858 (mod 77309411328), clock 33, endpoint 124139504 + 129140163 z. -/
def route1420 : Chain :=
  ⟨⟨74315779858, 77309411328⟩, 33, [], 33⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74315779858 77309411328 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 506039 (mod 524288): B = 74618507026 (mod 77309411328), clock 33, endpoint 3365420096 + 3486784401 z. -/
def route1421 : Chain :=
  ⟨⟨74618507026, 77309411328⟩, 33, [], 33⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74618507026 77309411328 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 506053 (mod 524288): B = 74620571410 (mod 77309411328), clock 33, endpoint 1121837735 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨74620571410, 77309411328⟩, 33, [], 33⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74620571410 77309411328 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 506533 (mod 524288): B = 74691350290 (mod 77309411328), clock 33, endpoint 374300606 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨74691350290, 77309411328⟩, 33, [], 33⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74691350290 77309411328 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 507011 (mod 524288): B = 74761834258 (mod 77309411328), clock 33, endpoint 1123961465 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨74761834258, 77309411328⟩, 33, [], 33⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74761834258 77309411328 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 507773 (mod 524288): B = 74874195730 (mod 77309411328), clock 33, endpoint 125072300 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨74874195730, 77309411328⟩, 33, [], 33⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74874195730 77309411328 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 508103 (mod 524288): B = 74922856210 (mod 77309411328), clock 33, endpoint 375460751 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨74922856210, 77309411328⟩, 33, [], 33⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74922856210 77309411328 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 508741 (mod 524288): B = 75016933138 (mod 77309411328), clock 33, endpoint 3383389784 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨75016933138, 77309411328⟩, 33, [], 33⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75016933138 77309411328 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 508811 (mod 524288): B = 75027255058 (mod 77309411328), clock 33, endpoint 3383855318 + 3486784401 z. -/
def route1428 : Chain :=
  ⟨⟨75027255058, 77309411328⟩, 33, [], 33⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75027255058 77309411328 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 509699 (mod 524288): B = 75158195986 (mod 77309411328), clock 33, endpoint 3389760974 + 3486784401 z. -/
def route1429 : Chain :=
  ⟨⟨75158195986, 77309411328⟩, 33, [], 33⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75158195986 77309411328 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 509866 (mod 524288): B = 75182821138 (mod 77309411328), clock 33, endpoint 125587838 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨75182821138, 77309411328⟩, 33, [], 33⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75182821138 77309411328 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 510135 (mod 524288): B = 75222486802 (mod 77309411328), clock 33, endpoint 10177981796 + 10460353203 z. -/
def route1431 : Chain :=
  ⟨⟨75222486802, 77309411328⟩, 33, [], 33⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75222486802 77309411328 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 510341 (mod 524288): B = 75252862738 (mod 77309411328), clock 33, endpoint 1131343535 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨75252862738, 77309411328⟩, 33, [], 33⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75252862738 77309411328 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 511395 (mod 524288): B = 75408281362 (mod 77309411328), clock 33, endpoint 377893361 + 387420489 z. -/
def route1433 : Chain :=
  ⟨⟨75408281362, 77309411328⟩, 33, [], 33⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75408281362 77309411328 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 511495 (mod 524288): B = 75423026962 (mod 77309411328), clock 33, endpoint 1133901767 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨75423026962, 77309411328⟩, 33, [], 33⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75423026962 77309411328 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 511835 (mod 524288): B = 75473162002 (mod 77309411328), clock 33, endpoint 10211899412 + 10460353203 z. -/
def route1435 : Chain :=
  ⟨⟨75473162002, 77309411328⟩, 33, [], 33⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75473162002 77309411328 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 511971 (mod 524288): B = 75493216018 (mod 77309411328), clock 33, endpoint 1134956981 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨75493216018, 77309411328⟩, 33, [], 33⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75493216018 77309411328 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 512067 (mod 524288): B = 75507371794 (mod 77309411328), clock 33, endpoint 3405509390 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨75507371794, 77309411328⟩, 33, [], 33⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75507371794 77309411328 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 512434 (mod 524288): B = 75561488146 (mod 77309411328), clock 33, endpoint 126220376 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨75561488146, 77309411328⟩, 33, [], 33⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75561488146 77309411328 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 512951 (mod 524288): B = 75637722898 (mod 77309411328), clock 33, endpoint 1137129482 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨75637722898, 77309411328⟩, 33, [], 33⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75637722898 77309411328 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 513338 (mod 524288): B = 75694788370 (mod 77309411328), clock 33, endpoint 1137987398 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨75694788370, 77309411328⟩, 33, [], 33⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75694788370 77309411328 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 513421 (mod 524288): B = 75707027218 (mod 77309411328), clock 33, endpoint 379390466 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨75707027218, 77309411328⟩, 33, [], 33⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75707027218 77309411328 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 513450 (mod 524288): B = 75711303442 (mod 77309411328), clock 33, endpoint 379411895 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨75711303442, 77309411328⟩, 33, [], 33⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75711303442 77309411328 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 513607 (mod 524288): B = 75734454034 (mod 77309411328), clock 33, endpoint 1138583729 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨75734454034, 77309411328⟩, 33, [], 33⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75734454034 77309411328 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 513690 (mod 524288): B = 75746692882 (mod 77309411328), clock 33, endpoint 1138767725 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨75746692882, 77309411328⟩, 33, [], 33⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75746692882 77309411328 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 513821 (mod 524288): B = 75766009618 (mod 77309411328), clock 33, endpoint 379686044 + 387420489 z. -/
def route1445 : Chain :=
  ⟨⟨75766009618, 77309411328⟩, 33, [], 33⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766009618 77309411328 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 515058 (mod 524288): B = 75948412690 (mod 77309411328), clock 33, endpoint 380600120 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨75948412690, 77309411328⟩, 33, [], 33⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75948412690 77309411328 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 515070 (mod 524288): B = 75950182162 (mod 77309411328), clock 33, endpoint 126869663 + 129140163 z. -/
def route1447 : Chain :=
  ⟨⟨75950182162, 77309411328⟩, 33, [], 33⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75950182162 77309411328 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 515429 (mod 524288): B = 76003118866 (mod 77309411328), clock 33, endpoint 380874269 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨76003118866, 77309411328⟩, 33, [], 33⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76003118866 77309411328 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 515453 (mod 524288): B = 76006657810 (mod 77309411328), clock 33, endpoint 1142676011 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨76006657810, 77309411328⟩, 33, [], 33⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76006657810 77309411328 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 515669 (mod 524288): B = 76038508306 (mod 77309411328), clock 33, endpoint 1143154847 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨76038508306, 77309411328⟩, 33, [], 33⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76038508306 77309411328 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 516494 (mod 524288): B = 76160159506 (mod 77309411328), clock 33, endpoint 381661247 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨76160159506, 77309411328⟩, 33, [], 33⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76160159506 77309411328 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 516963 (mod 524288): B = 76229316370 (mod 77309411328), clock 33, endpoint 1146023435 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨76229316370, 77309411328⟩, 33, [], 33⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76229316370 77309411328 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 517341 (mod 524288): B = 76285054738 (mod 77309411328), clock 33, endpoint 382287134 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨76285054738, 77309411328⟩, 33, [], 33⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76285054738 77309411328 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 518078 (mod 524288): B = 76393729810 (mod 77309411328), clock 33, endpoint 1148495213 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨76393729810, 77309411328⟩, 33, [], 33⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76393729810 77309411328 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 518426 (mod 524288): B = 76445044498 (mod 77309411328), clock 33, endpoint 383088890 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨76445044498, 77309411328⟩, 33, [], 33⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76445044498 77309411328 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 518450 (mod 524288): B = 76448583442 (mod 77309411328), clock 33, endpoint 1149319874 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨76448583442, 77309411328⟩, 33, [], 33⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76448583442 77309411328 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 519031 (mod 524288): B = 76534255378 (mod 77309411328), clock 33, endpoint 93199236275 + 94143178827 z. -/
def route1457 : Chain :=
  ⟨⟨76534255378, 77309411328⟩, 33, [], 33⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76534255378 77309411328 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 520391 (mod 524288): B = 76734795538 (mod 77309411328), clock 33, endpoint 1153622756 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨76734795538, 77309411328⟩, 33, [], 33⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76734795538 77309411328 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 520405 (mod 524288): B = 76736859922 (mod 77309411328), clock 33, endpoint 384551264 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨76736859922, 77309411328⟩, 33, [], 33⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76736859922 77309411328 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 520762 (mod 524288): B = 76789501714 (mod 77309411328), clock 33, endpoint 3463335605 + 3486784401 z. -/
def route1460 : Chain :=
  ⟨⟨76789501714, 77309411328⟩, 33, [], 33⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76789501714 77309411328 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 520891 (mod 524288): B = 76808523538 (mod 77309411328), clock 33, endpoint 3464193521 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨76808523538, 77309411328⟩, 33, [], 33⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76808523538 77309411328 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 521386 (mod 524288): B = 76881514258 (mod 77309411328), clock 33, endpoint 1155828509 + 1162261467 z. -/
def route1462 : Chain :=
  ⟨⟨76881514258, 77309411328⟩, 33, [], 33⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76881514258 77309411328 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 521626 (mod 524288): B = 76916903698 (mod 77309411328), clock 33, endpoint 128484506 + 129140163 z. -/
def route1463 : Chain :=
  ⟨⟨76916903698, 77309411328⟩, 33, [], 33⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76916903698 77309411328 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 522279 (mod 524288): B = 77013192466 (mod 77309411328), clock 33, endpoint 385936049 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨77013192466, 77309411328⟩, 33, [], 33⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77013192466 77309411328 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 522555 (mod 524288): B = 77053890322 (mod 77309411328), clock 33, endpoint 3475259975 + 3486784401 z. -/
def route1465 : Chain :=
  ⟨⟨77053890322, 77309411328⟩, 33, [], 33⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77053890322 77309411328 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 523605 (mod 524288): B = 77208719122 (mod 77309411328), clock 33, endpoint 128971964 + 129140163 z. -/
def route1466 : Chain :=
  ⟨⟨77208719122, 77309411328⟩, 33, [], 33⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77208719122 77309411328 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 523954 (mod 524288): B = 77260181266 (mod 77309411328), clock 33, endpoint 3484564049 + 3486784401 z. -/
def route1467 : Chain :=
  ⟨⟨77260181266, 77309411328⟩, 33, [], 33⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77260181266 77309411328 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 524214 (mod 524288): B = 77298519826 (mod 77309411328), clock 33, endpoint 43040657 + 43046721 z. -/
def route1468 : Chain :=
  ⟨⟨77298519826, 77309411328⟩, 33, [], 33⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77298519826 77309411328 :=
  path (face J) hinv route1468 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth19
