import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 20 part A: 1573 of 4717 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 19 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14, UnifiedMergedRow5Depth15,
UnifiedMergedRow5Depth16, UnifiedMergedRow5Depth17,
UnifiedMergedRow5Depth18, UnifiedMergedRow5Depth19); these are the
minimal equal-clock merged classes at depth 20, excluding largest
subclasses:
n = 277, 620, 912, 920, 943, 944, 1097, 1246, 1324, 1444, 1672, 2256, 2609, 2739, 3138, 3160, 3196, 3368, 3817, 3950, 4372, 4387, 4616, 4900, 5125, 5692, 6563, 6637, 6746, 6764, 6849, 6982, 7052, 7076, 7566, 8054, 8086, 8584, 8638, 8743, 8836, 8884, 8904, 9112, 9276, 9673, 9764, 9841, 10424, 10745, 10807, 10978, 11108, 11496, 11601, 11852, 12246, 12360, 12398, 12688, 12976, 13090, 13128, 13147, 13161, 13198, 13375, 13432, 13583, 13694, 14096, 14304, 14728, 14972, 15009, 15180, 15294, 15620, 15672, 15962, 16246, 16405, 16928, 16988, 16996, 17028, 17078, 17199, 17249, 17460, 17465, 17484, 18393, 18454, 18511, 18545, 18707, 18723, 18799, 18873, 18926, 19236, 19793, 20048, 20600, 21330, 21449, 21609, 21856, 22275, 22456, 22465, 22583, 22925, 23038, 23049, 23560, 24177, 24716, 24929, 25073, 25188, 25420, 26199, 26289, 26309, 26575, 26612, 26715, 26924, 27000, 27569, 27708, 27892, 28326, 28332, 28345, 28724, 28748, 28837, 28917, 29457, 30305, 30328, 30785, 30953, 31305, 31322, 31400, 31457, 32227, 32284, 32778, 33022, 33260, 33464, 33833, 34273, 34300, 34326, 34767, 34958, 35068, 35600, 35760, 35777, 36105, 36322, 36590, 36741, 37337, 37489, 37916, 37942, 38147, 38221, 38278, 38446, 38703, 38790, 38798, 38928, 38961, 39477, 39934, 39994, 40069, 40158, 40206, 40237, 40325, 40352, 40736, 40790, 40948, 40986, 41024, 41232, 41257, 41353, 41384, 41420, 41460, 42181, 42312, 42697, 42775, 42953, 43150, 43450, 43700, 43853, 43921, 43952, 44083, 44168, 44195, 44309, 44482, 44769, 44977, 45375, 45377, 45589, 46185, 46213, 46915, 46974, 47032, 47289, 47321, 47431, 47486, 47508, 47925, 47951, 48191, 48211, 48350, 48692, 48769, 48940, 49034, 49168, 49296, 49923, 50300, 50417, 50932, 51660, 51812, 51913, 52097, 52207, 52264, 52496, 52744, 53240, 53316, 53577, 53816, 54679, 54928, 54988, 55184, 55841, 55990, 56112, 56145, 56213, 56241, 56482, 56632, 56739, 57334, 57715, 57939, 57953, 58017, 58192, 58645, 58718, 58789, 58808, 59006, 59060, 59191, 59381, 59532, 59753, 59996, 60256, 60408, 60592, 60814, 61022, 61161, 61256, 61300, 62006, 62063, 62083, 62216, 62317, 62321, 62406, 62964, 63108, 63235, 63529, 63742, 64117, 64126, 64129, 64182, 64328, 64655, 64691, 64696, 64753, 64823, 64943, 65079, 65157, 65250, 65337, 65649, 65831, 65926, 65933, 66040, 66097, 66131, 66420, 66959, 66979, 66984, 67093, 67601, 67715, 67973, 68084, 69208, 69286, 69352, 69940, 70264, 70593, 70893, 71208, 71265, 71406, 71863, 71969, 72212, 72286, 72661, 72825, 72995, 73073, 73244, 73508, 73726, 74261, 74436, 74632, 74932, 75096, 75973, 76399, 76790, 76961, 76988, 78153, 78172, 78223, 78508, 78572, 78625, 78940, 79105, 79181, 79200, 79665, 80236, 80437, 80528, 80756, 81022, 81790, 81864, 81967, 82010, 82081, 82157, 82168, 82505, 82572, 83196, 83433, 83744, 83976, 84060, 84109, 84194, 84204, 84356, 84706, 84727, 84728, 84877, 84958, 85001, 85018, 85089, 85502, 85748, 86021, 86097, 86268, 86424, 86593, 86712, 86897, 86952, 87890, 87904, 87976, 87991, 88391, 88428, 88520, 89313, 89348, 89560, 89750, 89982, 89997, 90423, 90513, 90764, 90977, 91012, 91017, 91156, 91721, 92177, 92592, 92729, 93841, 93940, 94012, 94032, 94340, 94446, 94780, 95193, 95288, 96021, 96401, 96417, 96487, 96790, 97097, 97133, 97201, 97525, 97761, 98396, 98700, 99189, 100341, 100361, 100652, 101225, 101390, 102020, 102068, 102125, 102129, 102544, 102614, 102638, 102766, 103910, 104172, 104333, 104846, 105145, 105570, 106100, 106296, 106438, 106744, 106760, 107049, 107904, 107956, 108009, 108022, 108035, 108193, 108770, 108780, 109594, 109730, 109881, 109904, 109920, 109958, 110129, 110172, 110212, 110574, 110580, 110688, 111156, 111652, 111980, 112014, 112020, 112108, 112222, 112361, 112439, 112449, 112456, 112493, 112526, 112686, 112704, 113082, 113824, 113840, 113889, 114030, 114640, 114646, 114733, 114917, 114988, 115025, 115624, 115697, 115702, 115807, 116109, 116357, 116648, 116751, 117004, 117252, 117856, 117987, 118159, 118732, 119008, 119204, 119853, 119864, 120265, 120597, 121577, 121680, 121852, 122413, 122478, 122585, 123004, 123112, 123719, 123765, 123831, 123894, 124465, 124993, 125588, 125715, 125719, 125801, 126065, 126401, 126444, 126705, 126729, 126862, 126953, 127057, 127617, 127736, 128236, 128260, 128366, 129012, 129033, 129064, 129144, 129634, 129863, 130057, 130068, 130116, 130305, 130473, 130744, 130920, 131784, 131985, 132373, 132451, 132532, 132937, 133193, 133485, 133651, 133728, 134094, 134189, 134208, 134396, 134550, 134992, 135028, 135096, 135610, 136228, 136316, 136452, 136905, 137396, 137627, 137690, 137760, 137808, 138260, 138337, 138424, 138481, 138692, 138733, 138817, 138997, 139422, 139769, 139872, 140240, 141177, 141679, 141832, 141880, 142889, 142908, 143016, 143145, 143204, 143449, 143644, 143697, 143905, 143916, 144160, 144232, 144437, 144556, 144670, 144673, 144730, 144760, 144773, 144849, 144915, 145097, 145980, 146137, 146569, 146633, 146780, 146820, 146860, 146910, 146961, 147065, 147388, 147731, 147817, 148118, 148232, 148574, 148937, 148953, 148968, 149068, 149500, 149581, 149595, 149880, 149956, 150005, 150133, 150134, 150607, 150689, 151636, 151688, 151718, 151745, 152030, 152169, 152244, 152329, 152412, 152668, 152717, 152760, 152869, 152968, 153553, 153652, 153697, 153744, 153966, 153972, 154217, 154248, 154256, 154484, 154511, 154568, 154744, 155057, 155217, 155459, 155501, 155505, 155676, 155790, 156384, 156561, 156585, 157734, 157822, 158051, 158325, 158349, 158605, 158905, 159076, 159508, 159861, 159935, 160542, 160600, 160776, 161390, 161534, 161613, 161806, 162203, 162782, 162793, 162812, 163049, 163162, 163516, 163573, 163639, 163759, 163820, 163828, 164007, 164118, 164151, 164216, 164406, 164589, 164601, 164791, 164801, 164932, 165457, 165489, 165504, 165628, 165655, 165713, 165846, 165873, 166366, 166456, 166650, 166700, 167417, 167470, 167633, 167721, 168076, 168364, 168673, 169582, 169670, 169924, 170080, 170172, 171084, 171382, 171649, 171688, 171904, 172164, 172197, 172233, 172393, 172793, 172816, 173484, 173544, 173648, 173867, 174038, 174358, 175441, 175607, 175950, 175993, 176017, 176056, 176067, 176109, 176608, 176636, 176713, 176766, 177016, 177568, 177625, 177800, 178012, 178197, 178548, 178625, 178686, 179547, 179633, 179756, 179950, 179991, 180067, 180292, 180860, 181392, 181564, 181644, 181741, 182718, 182824, 183395, 183505, 183694, 183949, 184006, 184310, 184657, 184761, 184905, 185000, 185209, 185388, 185475, 185589, 185598, 185900, 185985, 186188, 186212, 186676, 186873, 187234, 187577, 187678, 187983, 188376, 188396, 188461, 188496, 188529, 189289, 189423, 189486, 189876, 189943, 189974, 190585, 190740, 190937, 191012, 191287, 191459, 191516, 191630, 191710, 191849, 192100, 192264, 192454, 192932, 193201, 193518, 193615, 194108, 194808, 194832, 194960, 195304, 195804, 196013, 196241, 196385, 196788, 197413, 197453, 197774, 198049, 198193, 198575, 198676, 199203, 199747, 199912, 200028, 200172, 200689, 200889, 201284, 201296, 201741, 201760, 201817, 202094, 202614, 202629, 203335, 203430, 203535, 203656, 203872, 204065, 204340, 204409, 204855, 205436, 205677, 205965, 206230, 206280, 206532, 206569, 207085, 207294, 207354, 207388, 207481, 207542, 207830, 207852, 208088, 208661, 208772, 208881, 209212, 209217, 209299, 209337, 209477, 209489, 209592, 209660, 209688, 209843, 209936, 210165, 210170, 211252, 211496, 211655, 211727, 213325, 213960, 213968, 213976, 213999, 214057, 214608, 214622, 214643, 214761, 214769, 215445, 215572, 215606, 215633, 215678, 215932, 216088, 216185, 216676, 216824, 217108, 217185, 217317, 217319, 218078, 218481, 218488, 218632, 219164, 219315, 219336, 219384, 219544, 219636, 219816, 219873, 220488, 220559, 220596, 220638, 221036, 221203, 221257, 221315, 221580, 222505, 222524, 222860, 223300, 223304, 223361, 223383, 223400, 223605, 223798, 223870, 223920, 223928, 224091, 224346, 224465, 224644, 224808, 225101, 225340, 225424, 225425, 225698, 225720, 225753, 226097, 226362, 226387, 227139, 227734, 227747, 227808, 227828, 228260, 228304, 228328, 228432, 228873, 229211, 229884, 230068, 230320, 230393, 230580, 230696, 231216, 231779, 231917, 232034, 232262, 232388, 232390, 232476, 232584, 232910, 232952, 233113, 233191, 233454, 233557, 233791, 233800, 234328, 234734, 235281, 235319, 235320, 235452, 235705, 235779, 235916, 235992, 236000, 236220, 236348, 236388, 236428, 236982, 237246, 237854, 238022, 238351, 238413, 238432, 239345, 239699, 240021, 240094, 240329, 240345, 240428, 241238, 242016, 242157, 243009, 243164, 243265, 243464, 243547, 243791, 243908, 244532, 245100, 245118, 245244, 245825, 245900, 246628, 246805, 246836, 246984, 247000, 247065, 247223, 247249, 247617, 247753, 247790, 247937, 248302, 248777, 248894, 248963, 249058, 249101, 249540, 249621, 249623, 249839, 250110, 251094, 251113, 251209, 251228, 251437, 251705, 251740, 253572, 253686, 253700, 253974, 254028, 254031, 254145, 254275, 254321, 255192, 255534, 255609, 255720, 255809, 255990, 255993, 256224, 256389, 256529, 256632, 256917, 257165, 257260, 257677, 257734, 257773, 257774, 257932, 258419, 258751, 259011, 259372, 259477, 259624, 259713, 260296, 260367, 260448, 260780, 261217, 261256, 261313, 261390, 261602, 262232, 262275, 262832, 263025, 263052, 263121, 263330, 263622, 263671, 263906, 264197, 264436, 264638, 264884, 264908, 264967, 265430, 265470, 265518, 266281, 266641, 266945, 267040, 267155, 267174, 267180, 267254, 267564, 267668, 267841, 268055, 268136, 268142, 268596, 269001, 269372, 269806, 270113, 270201, 270998, 271024, 271112, 271246, 271358, 271609, 271842, 272392, 273076, 273148, 273240, 273262, 273318, 273460, 273476, 273858, 273908, 274020, 274120, 274168, 274473, 274884, 274926, 275052, 275537, 275545, 275553, 275681, 275887, 276001, 276350, 276878, 277031, 277126, 277509, 277776, 277779, 278344, 278821, 278876, 279029, 279128, 279332, 279433, 279438, 279544, 280008, 280137, 280268, 280308, 280716, 281050, 281065, 281208, 281265, 281432, 281561, 281656, 281680, 282245, 282500, 282872, 283017, 283073, 283234, 283270, 283501, 283582, 284001, 284025, 284286, 284813, 284943, 284947, 285137, 285448, 285557, 285611, 285633, 285638, 286792, 286887, 286917, 286970, 287145, 287598, 287704, 287788, 287906, 287932, 288040, 288649, 288833, 288890, 288908, 289304, 289596, 290465, 291112, 291116, 291426, 291513, 291860, 292169, 292400, 292444, 292590, 292622, 293072, 293396, 293625, 293776, 293869, 293939, 294120, 294860, 295469, 295612, 295648, 295704, 296193, 297036, 297452, 297566, 297656, 297819, 297897, 298381, 298796, 298876, 298935, 299216, 299285, 299316, 299716, 299971, 300152, 300269, 300284, 300580, 300745, 300779, 300782, 300819, 300897, 301064, 301182, 301223, 301480, 301804, 302040, 302168, 302216, 302718, 302833, 302871, 302891, 302920, 302929, 302990, 303333, 303503, 303671, 303929, 304113, 304497, 304888, 304899, 304956, 305314, 305331, 305548, 305743, 305782, 305841, 306145, 306812, 306821, 306963, 306988, 307119, 307190, 307417, 307424, 307444, 307649, 307806, 308659, 308732, 308809, 309029, 309300, 309956, 309961, 309993, 311420, 311587, 311721, 312614, 312820, 312929, 312942, 313061, 313177, 313523, 313743, 314024, 314376, 314784, 314851, 314936, 315432, 316763, 317422, 317872, 318317, 318836, 318974, 319089, 319336, 319376, 319737, 319961, 320250, 320329, 320478, 320742, 320769, 320784, 320858, 320902, 321012, 321016, 321351, 321944, 322025, 322516, 322908, 323276, 323806, 323937, 323980, 324661, 324860, 325036, 325297, 325365, 325572, 325712, 326509, 326713, 326752, 326893, 327368, 327419, 327520, 327646, 327848, 328415, 328581, 328641, 328845, 328888, 328901, 329271, 329475, 329518, 329670, 329913, 330281, 330569, 330597, 330710, 330825, 331038, 331380, 332073, 332373, 332633, 332689, 332728, 332846, 332860, 333189, 333228, 333265, 333400, 333684, 333785, 334869, 335336, 335854, 335925, 335992, 336001, 336633, 336838, 336876, 336996, 337171, 337187, 337350, 337505, 337800, 338515, 338665, 338968, 339237, 339240, 339413, 339638, 339817, 339836, 340521, 340553, 340868, 341339, 341392, 341620, 341870, 342584, 342610 (mod 1048576).
Arms `B` and `9B-1` meet at equal clock 31, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 4717 classes together are
4717/1048576 of row parameter, pairwise disjoint, disjoint from
depth <= 19 classes and from mali's largest paid row-5 class
`n = 29 (mod 32)` (excluded largest subclasses: 4413, 4797, 8445, 28349, 39037, 42141, 62269, 69981, 70461, 81245, 84733, 103965, 116541, 137405, 140957, 144445, 147773, 155453, 157533, 160157, 161469, 163645, 175485, 181917, 191421, 201277, 209917, 217245, 223389, 225597, 233341, 233725, 235741, 241181, 247581, 263197, 263869, 276733, 296861, 303677, 306813, 307005, 319837, 327197, 330749, 337149, 354877, 358493, 363069, 370461, 370557, 371037, 371229, 379229, 394749, 396861, 400413, 422429, 439101, 450077, 454973, 460029, 474045, 474813, 479933, 482109, 494269, 497821, 507773, 513693, 519741, 522461, 525469, 532285, 537629, 538781, 542525, 543261, 548541, 583581, 593533, 607997, 631005, 633597, 651613, 655613, 658941, 661021, 667005, 674749, 675293, 696861, 702685, 703293, 707325, 711325, 724509, 729821, 734557, 737821, 775517, 780445, 787133, 790397, 805021, 812733, 820253, 833373, 838205, 841821, 852541, 874333, 886461, 893085, 900797, 905469, 913661, 926269, 932669, 934045, 938333, 952541, 954173, 959293, 965565, 971709, 979485, 991101, 1004061, 1020957, 1023517, 1030909, 1045181).
Split into parts ['A', 'B', 'C'] only for the 1MB upload limit.
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth20A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 277 (mod 1048576): B = 5116690 (mod 19327352832), clock 31, endpoint 102566 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨5116690, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116690 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 620 (mod 1048576): B = 11438866 (mod 19327352832), clock 31, endpoint 229295 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨11438866, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11438866 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 912 (mod 1048576): B = 16821010 (mod 19327352832), clock 31, endpoint 112394 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨16821010, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16821010 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 920 (mod 1048576): B = 16968466 (mod 19327352832), clock 31, endpoint 340139 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨16968466, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16968466 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 943 (mod 1048576): B = 17392402 (mod 19327352832), clock 31, endpoint 38738 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨17392402, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17392402 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 944 (mod 1048576): B = 17410834 (mod 19327352832), clock 31, endpoint 116336 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨17410834, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17410834 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1097 (mod 1048576): B = 20230930 (mod 19327352832), clock 31, endpoint 3649799 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨20230930, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20230930 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1246 (mod 1048576): B = 22977298 (mod 19327352832), clock 31, endpoint 460586 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨22977298, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22977298 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1324 (mod 1048576): B = 24414994 (mod 19327352832), clock 31, endpoint 489404 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨24414994, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24414994 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1444 (mod 1048576): B = 26626834 (mod 19327352832), clock 31, endpoint 177914 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨26626834, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26626834 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1672 (mod 1048576): B = 30829330 (mod 19327352832), clock 31, endpoint 205994 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨30829330, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30829330 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2256 (mod 1048576): B = 41593618 (mod 19327352832), clock 31, endpoint 833753 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨41593618, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41593618 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2609 (mod 1048576): B = 48100114 (mod 19327352832), clock 31, endpoint 2892530 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨48100114, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48100114 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2739 (mod 1048576): B = 50496274 (mod 19327352832), clock 31, endpoint 337403 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨50496274, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50496274 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3138 (mod 1048576): B = 57850642 (mod 19327352832), clock 31, endpoint 386543 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨57850642, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57850642 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3160 (mod 1048576): B = 58256146 (mod 19327352832), clock 31, endpoint 3503270 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨58256146, 19327352832⟩, 31, [], 31⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58256146 19327352832 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3196 (mod 1048576): B = 58919698 (mod 19327352832), clock 31, endpoint 10629512 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨58919698, 19327352832⟩, 31, [], 31⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58919698 19327352832 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3368 (mod 1048576): B = 62090002 (mod 19327352832), clock 31, endpoint 11201456 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨62090002, 19327352832⟩, 31, [], 31⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62090002 19327352832 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3817 (mod 1048576): B = 70365970 (mod 19327352832), clock 31, endpoint 1410500 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨70365970, 19327352832⟩, 31, [], 31⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70365970 19327352832 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3950 (mod 1048576): B = 72817426 (mod 19327352832), clock 31, endpoint 13136762 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨72817426, 19327352832⟩, 31, [], 31⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72817426 19327352832 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4372 (mod 1048576): B = 80595730 (mod 19327352832), clock 31, endpoint 179507 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨80595730, 19327352832⟩, 31, [], 31⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80595730 19327352832 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4387 (mod 1048576): B = 80872210 (mod 19327352832), clock 31, endpoint 1621100 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨80872210, 19327352832⟩, 31, [], 31⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80872210 19327352832 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4616 (mod 1048576): B = 85093138 (mod 19327352832), clock 31, endpoint 1705709 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨85093138, 19327352832⟩, 31, [], 31⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85093138 19327352832 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4900 (mod 1048576): B = 90327826 (mod 19327352832), clock 31, endpoint 1810640 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨90327826, 19327352832⟩, 31, [], 31⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90327826 19327352832 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5125 (mod 1048576): B = 94475026 (mod 19327352832), clock 31, endpoint 17043932 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨94475026, 19327352832⟩, 31, [], 31⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94475026 19327352832 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5692 (mod 1048576): B = 104925970 (mod 19327352832), clock 31, endpoint 6309785 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨104925970, 19327352832⟩, 31, [], 31⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104925970 19327352832 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6563 (mod 1048576): B = 120980242 (mod 19327352832), clock 31, endpoint 269453 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨120980242, 19327352832⟩, 31, [], 31⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120980242 19327352832 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6637 (mod 1048576): B = 122344210 (mod 19327352832), clock 31, endpoint 817472 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨122344210, 19327352832⟩, 31, [], 31⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122344210 19327352832 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6746 (mod 1048576): B = 124353298 (mod 19327352832), clock 31, endpoint 2492687 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨124353298, 19327352832⟩, 31, [], 31⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124353298 19327352832 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6764 (mod 1048576): B = 124685074 (mod 19327352832), clock 31, endpoint 7498010 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨124685074, 19327352832⟩, 31, [], 31⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124685074 19327352832 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6849 (mod 1048576): B = 126251794 (mod 19327352832), clock 31, endpoint 843581 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨126251794, 19327352832⟩, 31, [], 31⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126251794 19327352832 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6982 (mod 1048576): B = 128703250 (mod 19327352832), clock 31, endpoint 859961 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨128703250, 19327352832⟩, 31, [], 31⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128703250 19327352832 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7052 (mod 1048576): B = 129993490 (mod 19327352832), clock 31, endpoint 868583 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨129993490, 19327352832⟩, 31, [], 31⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129993490 19327352832 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7076 (mod 1048576): B = 130435858 (mod 19327352832), clock 31, endpoint 290513 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨130435858, 19327352832⟩, 31, [], 31⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130435858 19327352832 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7566 (mod 1048576): B = 139467538 (mod 19327352832), clock 31, endpoint 25160888 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨139467538, 19327352832⟩, 31, [], 31⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139467538 19327352832 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8054 (mod 1048576): B = 148462354 (mod 19327352832), clock 31, endpoint 2975960 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨148462354, 19327352832⟩, 31, [], 31⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148462354 19327352832 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8086 (mod 1048576): B = 149052178 (mod 19327352832), clock 31, endpoint 331976 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨149052178, 19327352832⟩, 31, [], 31⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149052178 19327352832 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8584 (mod 1048576): B = 158231314 (mod 19327352832), clock 31, endpoint 9515333 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨158231314, 19327352832⟩, 31, [], 31⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158231314 19327352832 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8638 (mod 1048576): B = 159226642 (mod 19327352832), clock 31, endpoint 354638 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨159226642, 19327352832⟩, 31, [], 31⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159226642 19327352832 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8743 (mod 1048576): B = 161162002 (mod 19327352832), clock 31, endpoint 9691571 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨161162002, 19327352832⟩, 31, [], 31⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161162002 19327352832 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8836 (mod 1048576): B = 162876178 (mod 19327352832), clock 31, endpoint 3264887 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨162876178, 19327352832⟩, 31, [], 31⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162876178 19327352832 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8884 (mod 1048576): B = 163760914 (mod 19327352832), clock 31, endpoint 364736 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨163760914, 19327352832⟩, 31, [], 31⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163760914 19327352832 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8904 (mod 1048576): B = 164129554 (mod 19327352832), clock 31, endpoint 1096670 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨164129554, 19327352832⟩, 31, [], 31⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164129554 19327352832 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9112 (mod 1048576): B = 167963410 (mod 19327352832), clock 31, endpoint 374096 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨167963410, 19327352832⟩, 31, [], 31⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167963410 19327352832 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9276 (mod 1048576): B = 170986258 (mod 19327352832), clock 31, endpoint 3427454 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨170986258, 19327352832⟩, 31, [], 31⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170986258 19327352832 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9673 (mod 1048576): B = 178303762 (mod 19327352832), clock 31, endpoint 32167199 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨178303762, 19327352832⟩, 31, [], 31⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178303762 19327352832 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9764 (mod 1048576): B = 179981074 (mod 19327352832), clock 31, endpoint 10823267 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨179981074, 19327352832⟩, 31, [], 31⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179981074 19327352832 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9841 (mod 1048576): B = 181400338 (mod 19327352832), clock 31, endpoint 98177528 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨181400338, 19327352832⟩, 31, [], 31⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181400338 19327352832 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10424 (mod 1048576): B = 192146194 (mod 19327352832), clock 31, endpoint 1283870 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨192146194, 19327352832⟩, 31, [], 31⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192146194 19327352832 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10745 (mod 1048576): B = 198062866 (mod 19327352832), clock 31, endpoint 321586868 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨198062866, 19327352832⟩, 31, [], 31⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198062866 19327352832 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10807 (mod 1048576): B = 199205650 (mod 19327352832), clock 31, endpoint 1331039 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨199205650, 19327352832⟩, 31, [], 31⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199205650 19327352832 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10978 (mod 1048576): B = 202357522 (mod 19327352832), clock 31, endpoint 1352099 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨202357522, 19327352832⟩, 31, [], 31⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202357522 19327352832 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11108 (mod 1048576): B = 204753682 (mod 19327352832), clock 31, endpoint 1368110 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨204753682, 19327352832⟩, 31, [], 31⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204753682 19327352832 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11496 (mod 1048576): B = 211905298 (mod 19327352832), clock 31, endpoint 12743048 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨211905298, 19327352832⟩, 31, [], 31⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211905298 19327352832 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11601 (mod 1048576): B = 213840658 (mod 19327352832), clock 31, endpoint 38578295 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨213840658, 19327352832⟩, 31, [], 31⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213840658 19327352832 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11852 (mod 1048576): B = 218467090 (mod 19327352832), clock 31, endpoint 1459739 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨218467090, 19327352832⟩, 31, [], 31⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218467090 19327352832 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12246 (mod 1048576): B = 225729298 (mod 19327352832), clock 31, endpoint 4524788 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨225729298, 19327352832⟩, 31, [], 31⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225729298 19327352832 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12360 (mod 1048576): B = 227830546 (mod 19327352832), clock 31, endpoint 4566908 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨227830546, 19327352832⟩, 31, [], 31⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227830546 19327352832 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12398 (mod 1048576): B = 228530962 (mod 19327352832), clock 31, endpoint 4580948 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨228530962, 19327352832⟩, 31, [], 31⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228530962 19327352832 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12688 (mod 1048576): B = 233876242 (mod 19327352832), clock 31, endpoint 1562699 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨233876242, 19327352832⟩, 31, [], 31⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233876242 19327352832 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12976 (mod 1048576): B = 239184658 (mod 19327352832), clock 31, endpoint 1598168 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨239184658, 19327352832⟩, 31, [], 31⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239184658 19327352832 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13090 (mod 1048576): B = 241285906 (mod 19327352832), clock 31, endpoint 1612208 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨241285906, 19327352832⟩, 31, [], 31⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241285906 19327352832 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 13128 (mod 1048576): B = 241986322 (mod 19327352832), clock 31, endpoint 1616888 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨241986322, 19327352832⟩, 31, [], 31⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241986322 19327352832 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 13147 (mod 1048576): B = 242336530 (mod 19327352832), clock 31, endpoint 1619228 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨242336530, 19327352832⟩, 31, [], 31⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242336530 19327352832 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13161 (mod 1048576): B = 242594578 (mod 19327352832), clock 31, endpoint 43765697 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨242594578, 19327352832⟩, 31, [], 31⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242594578 19327352832 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13198 (mod 1048576): B = 243276562 (mod 19327352832), clock 31, endpoint 4876526 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨243276562, 19327352832⟩, 31, [], 31⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243276562 19327352832 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13375 (mod 1048576): B = 246539026 (mod 19327352832), clock 31, endpoint 1647308 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨246539026, 19327352832⟩, 31, [], 31⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246539026 19327352832 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13432 (mod 1048576): B = 247589650 (mod 19327352832), clock 31, endpoint 44666840 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨247589650, 19327352832⟩, 31, [], 31⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247589650 19327352832 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13583 (mod 1048576): B = 250372882 (mod 19327352832), clock 31, endpoint 557642 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨250372882, 19327352832⟩, 31, [], 31⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250372882 19327352832 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13694 (mod 1048576): B = 252418834 (mod 19327352832), clock 31, endpoint 187400 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨252418834, 19327352832⟩, 31, [], 31⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252418834 19327352832 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14096 (mod 1048576): B = 259828498 (mod 19327352832), clock 31, endpoint 578702 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨259828498, 19327352832⟩, 31, [], 31⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259828498 19327352832 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 14304 (mod 1048576): B = 263662354 (mod 19327352832), clock 31, endpoint 15855488 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨263662354, 19327352832⟩, 31, [], 31⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263662354 19327352832 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 14728 (mod 1048576): B = 271477522 (mod 19327352832), clock 31, endpoint 48976373 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨271477522, 19327352832⟩, 31, [], 31⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271477522 19327352832 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 14972 (mod 1048576): B = 275974930 (mod 19327352832), clock 31, endpoint 16595912 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨275974930, 19327352832⟩, 31, [], 31⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275974930 19327352832 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 15009 (mod 1048576): B = 276656914 (mod 19327352832), clock 31, endpoint 1848548 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨276656914, 19327352832⟩, 31, [], 31⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276656914 19327352832 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 15180 (mod 1048576): B = 279808786 (mod 19327352832), clock 31, endpoint 1869608 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨279808786, 19327352832⟩, 31, [], 31⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279808786 19327352832 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 15294 (mod 1048576): B = 281910034 (mod 19327352832), clock 31, endpoint 1883648 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨281910034, 19327352832⟩, 31, [], 31⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281910034 19327352832 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15620 (mod 1048576): B = 287918866 (mod 19327352832), clock 31, endpoint 1923797 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨287918866, 19327352832⟩, 31, [], 31⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287918866 19327352832 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 15672 (mod 1048576): B = 288877330 (mod 19327352832), clock 31, endpoint 5790602 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨288877330, 19327352832⟩, 31, [], 31⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288877330 19327352832 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 15962 (mod 1048576): B = 294222610 (mod 19327352832), clock 31, endpoint 1965917 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨294222610, 19327352832⟩, 31, [], 31⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294222610 19327352832 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16246 (mod 1048576): B = 299457298 (mod 19327352832), clock 31, endpoint 666965 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨299457298, 19327352832⟩, 31, [], 31⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299457298 19327352832 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 16405 (mod 1048576): B = 302387986 (mod 19327352832), clock 31, endpoint 18184277 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨302387986, 19327352832⟩, 31, [], 31⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302387986 19327352832 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 16928 (mod 1048576): B = 312027922 (mod 19327352832), clock 31, endpoint 6254660 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨312027922, 19327352832⟩, 31, [], 31⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312027922 19327352832 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 16988 (mod 1048576): B = 313133842 (mod 19327352832), clock 31, endpoint 2092277 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨313133842, 19327352832⟩, 31, [], 31⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313133842 19327352832 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 16996 (mod 1048576): B = 313281298 (mod 19327352832), clock 31, endpoint 6279788 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨313281298, 19327352832⟩, 31, [], 31⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313281298 19327352832 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 17028 (mod 1048576): B = 313871122 (mod 19327352832), clock 31, endpoint 699068 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨313871122, 19327352832⟩, 31, [], 31⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313871122 19327352832 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 17078 (mod 1048576): B = 314792722 (mod 19327352832), clock 31, endpoint 6310082 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨314792722, 19327352832⟩, 31, [], 31⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314792722 19327352832 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 17199 (mod 1048576): B = 317022994 (mod 19327352832), clock 31, endpoint 706088 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨317022994, 19327352832⟩, 31, [], 31⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317022994 19327352832 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 17249 (mod 1048576): B = 317944594 (mod 19327352832), clock 31, endpoint 6373262 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨317944594, 19327352832⟩, 31, [], 31⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317944594 19327352832 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 17460 (mod 1048576): B = 321833746 (mod 19327352832), clock 31, endpoint 2150408 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨321833746, 19327352832⟩, 31, [], 31⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321833746 19327352832 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 17465 (mod 1048576): B = 321925906 (mod 19327352832), clock 31, endpoint 19359200 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨321925906, 19327352832⟩, 31, [], 31⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321925906 19327352832 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 17484 (mod 1048576): B = 322276114 (mod 19327352832), clock 31, endpoint 717788 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨322276114, 19327352832⟩, 31, [], 31⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322276114 19327352832 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 18393 (mod 1048576): B = 339030802 (mod 19327352832), clock 31, endpoint 6795938 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨339030802, 19327352832⟩, 31, [], 31⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339030802 19327352832 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 18454 (mod 1048576): B = 340155154 (mod 19327352832), clock 31, endpoint 2272826 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨340155154, 19327352832⟩, 31, [], 31⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340155154 19327352832 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 18511 (mod 1048576): B = 341205778 (mod 19327352832), clock 31, endpoint 2279846 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨341205778, 19327352832⟩, 31, [], 31⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341205778 19327352832 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 18545 (mod 1048576): B = 341832466 (mod 19327352832), clock 31, endpoint 185006630 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨341832466, 19327352832⟩, 31, [], 31⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341832466 19327352832 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 18707 (mod 1048576): B = 344818450 (mod 19327352832), clock 31, endpoint 20735858 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨344818450, 19327352832⟩, 31, [], 31⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344818450 19327352832 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 18723 (mod 1048576): B = 345113362 (mod 19327352832), clock 31, endpoint 2305955 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨345113362, 19327352832⟩, 31, [], 31⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345113362 19327352832 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 18799 (mod 1048576): B = 346514194 (mod 19327352832), clock 31, endpoint 2315315 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨346514194, 19327352832⟩, 31, [], 31⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346514194 19327352832 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 18873 (mod 1048576): B = 347878162 (mod 19327352832), clock 31, endpoint 20919854 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨347878162, 19327352832⟩, 31, [], 31⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347878162 19327352832 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 18926 (mod 1048576): B = 348855058 (mod 19327352832), clock 31, endpoint 2330957 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨348855058, 19327352832⟩, 31, [], 31⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348855058 19327352832 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 19236 (mod 1048576): B = 354568978 (mod 19327352832), clock 31, endpoint 2369135 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨354568978, 19327352832⟩, 31, [], 31⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354568978 19327352832 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 19793 (mod 1048576): B = 364835602 (mod 19327352832), clock 31, endpoint 197456393 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨364835602, 19327352832⟩, 31, [], 31⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364835602 19327352832 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 20048 (mod 1048576): B = 369535762 (mod 19327352832), clock 31, endpoint 7407416 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨369535762, 19327352832⟩, 31, [], 31⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369535762 19327352832 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 20600 (mod 1048576): B = 379710226 (mod 19327352832), clock 31, endpoint 7611365 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨379710226, 19327352832⟩, 31, [], 31⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379710226 19327352832 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 21330 (mod 1048576): B = 393165586 (mod 19327352832), clock 31, endpoint 2627027 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨393165586, 19327352832⟩, 31, [], 31⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393165586 19327352832 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 21449 (mod 1048576): B = 395358994 (mod 19327352832), clock 31, endpoint 71325422 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨395358994, 19327352832⟩, 31, [], 31⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395358994 19327352832 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 21609 (mod 1048576): B = 398308114 (mod 19327352832), clock 31, endpoint 7984163 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨398308114, 19327352832⟩, 31, [], 31⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398308114 19327352832 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 21856 (mod 1048576): B = 402860818 (mod 19327352832), clock 31, endpoint 8075423 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨402860818, 19327352832⟩, 31, [], 31⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402860818 19327352832 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 22275 (mod 1048576): B = 410583826 (mod 19327352832), clock 31, endpoint 8230232 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨410583826, 19327352832⟩, 31, [], 31⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410583826 19327352832 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 22456 (mod 1048576): B = 413920018 (mod 19327352832), clock 31, endpoint 24891320 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨413920018, 19327352832⟩, 31, [], 31⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413920018 19327352832 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 22465 (mod 1048576): B = 414085906 (mod 19327352832), clock 31, endpoint 8300432 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨414085906, 19327352832⟩, 31, [], 31⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414085906 19327352832 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 22583 (mod 1048576): B = 416260882 (mod 19327352832), clock 31, endpoint 2781344 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨416260882, 19327352832⟩, 31, [], 31⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416260882 19327352832 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 22925 (mod 1048576): B = 422564626 (mod 19327352832), clock 31, endpoint 2823464 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨422564626, 19327352832⟩, 31, [], 31⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422564626 19327352832 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 23038 (mod 1048576): B = 424647442 (mod 19327352832), clock 31, endpoint 945794 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨424647442, 19327352832⟩, 31, [], 31⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424647442 19327352832 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 23049 (mod 1048576): B = 424850194 (mod 19327352832), clock 31, endpoint 229937498 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨424850194, 19327352832⟩, 31, [], 31⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424850194 19327352832 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 23560 (mod 1048576): B = 434268946 (mod 19327352832), clock 31, endpoint 26115014 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨434268946, 19327352832⟩, 31, [], 31⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434268946 19327352832 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 24177 (mod 1048576): B = 445641490 (mod 19327352832), clock 31, endpoint 80396723 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨445641490, 19327352832⟩, 31, [], 31⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445641490 19327352832 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 24716 (mod 1048576): B = 455576338 (mod 19327352832), clock 31, endpoint 1014680 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨455576338, 19327352832⟩, 31, [], 31⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455576338 19327352832 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 24929 (mod 1048576): B = 459502354 (mod 19327352832), clock 31, endpoint 27632441 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨459502354, 19327352832⟩, 31, [], 31⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459502354 19327352832 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 25073 (mod 1048576): B = 462156562 (mod 19327352832), clock 31, endpoint 83376155 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨462156562, 19327352832⟩, 31, [], 31⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462156562 19327352832 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 25188 (mod 1048576): B = 464276242 (mod 19327352832), clock 31, endpoint 1034057 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨464276242, 19327352832⟩, 31, [], 31⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464276242 19327352832 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 25420 (mod 1048576): B = 468552466 (mod 19327352832), clock 31, endpoint 3130742 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨468552466, 19327352832⟩, 31, [], 31⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468552466 19327352832 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 26199 (mod 1048576): B = 482910994 (mod 19327352832), clock 31, endpoint 3226682 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨482910994, 19327352832⟩, 31, [], 31⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482910994 19327352832 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 26289 (mod 1048576): B = 484569874 (mod 19327352832), clock 31, endpoint 9713297 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨484569874, 19327352832⟩, 31, [], 31⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484569874 19327352832 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 26309 (mod 1048576): B = 484938514 (mod 19327352832), clock 31, endpoint 9720686 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨484938514, 19327352832⟩, 31, [], 31⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484938514 19327352832 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 26575 (mod 1048576): B = 489841426 (mod 19327352832), clock 31, endpoint 9818966 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨489841426, 19327352832⟩, 31, [], 31⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489841426 19327352832 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 26612 (mod 1048576): B = 490523410 (mod 19327352832), clock 31, endpoint 9832637 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨490523410, 19327352832⟩, 31, [], 31⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490523410 19327352832 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 26715 (mod 1048576): B = 492421906 (mod 19327352832), clock 31, endpoint 3290231 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨492421906, 19327352832⟩, 31, [], 31⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492421906 19327352832 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 26924 (mod 1048576): B = 496274194 (mod 19327352832), clock 31, endpoint 3315971 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨496274194, 19327352832⟩, 31, [], 31⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496274194 19327352832 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 27000 (mod 1048576): B = 497675026 (mod 19327352832), clock 31, endpoint 3325331 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨497675026, 19327352832⟩, 31, [], 31⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497675026 19327352832 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 27569 (mod 1048576): B = 508162834 (mod 19327352832), clock 31, endpoint 30558665 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨508162834, 19327352832⟩, 31, [], 31⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508162834 19327352832 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 27708 (mod 1048576): B = 510724882 (mod 19327352832), clock 31, endpoint 30712736 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨510724882, 19327352832⟩, 31, [], 31⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510724882 19327352832 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 27892 (mod 1048576): B = 514116370 (mod 19327352832), clock 31, endpoint 1145063 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨514116370, 19327352832⟩, 31, [], 31⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514116370 19327352832 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 28326 (mod 1048576): B = 522115858 (mod 19327352832), clock 31, endpoint 10465913 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨522115858, 19327352832⟩, 31, [], 31⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522115858 19327352832 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 28332 (mod 1048576): B = 522226450 (mod 19327352832), clock 31, endpoint 1163126 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨522226450, 19327352832⟩, 31, [], 31⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522226450 19327352832 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 28345 (mod 1048576): B = 522466066 (mod 19327352832), clock 31, endpoint 10472933 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨522466066, 19327352832⟩, 31, [], 31⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522466066 19327352832 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 28724 (mod 1048576): B = 529451794 (mod 19327352832), clock 31, endpoint 95516678 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨529451794, 19327352832⟩, 31, [], 31⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529451794 19327352832 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 28748 (mod 1048576): B = 529894162 (mod 19327352832), clock 31, endpoint 3540611 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨529894162, 19327352832⟩, 31, [], 31⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529894162 19327352832 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 28837 (mod 1048576): B = 531534610 (mod 19327352832), clock 31, endpoint 95892419 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨531534610, 19327352832⟩, 31, [], 31⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531534610 19327352832 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 28917 (mod 1048576): B = 533009170 (mod 19327352832), clock 31, endpoint 96158441 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨533009170, 19327352832⟩, 31, [], 31⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533009170 19327352832 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 29457 (mod 1048576): B = 542962450 (mod 19327352832), clock 31, endpoint 32651363 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨542962450, 19327352832⟩, 31, [], 31⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542962450 19327352832 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 30305 (mod 1048576): B = 558592786 (mod 19327352832), clock 31, endpoint 11197100 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨558592786, 19327352832⟩, 31, [], 31⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558592786 19327352832 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 30328 (mod 1048576): B = 559016722 (mod 19327352832), clock 31, endpoint 33616793 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨559016722, 19327352832⟩, 31, [], 31⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559016722 19327352832 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 30785 (mod 1048576): B = 567440146 (mod 19327352832), clock 31, endpoint 34123340 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨567440146, 19327352832⟩, 31, [], 31⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567440146 19327352832 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 30953 (mod 1048576): B = 570536722 (mod 19327352832), clock 31, endpoint 102928664 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨570536722, 19327352832⟩, 31, [], 31⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570536722 19327352832 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 31305 (mod 1048576): B = 577024786 (mod 19327352832), clock 31, endpoint 34699718 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨577024786, 19327352832⟩, 31, [], 31⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577024786 19327352832 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 31322 (mod 1048576): B = 577338130 (mod 19327352832), clock 31, endpoint 34718564 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨577338130, 19327352832⟩, 31, [], 31⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577338130 19327352832 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 31400 (mod 1048576): B = 578775826 (mod 19327352832), clock 31, endpoint 34805018 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨578775826, 19327352832⟩, 31, [], 31⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578775826 19327352832 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 31457 (mod 1048576): B = 579826450 (mod 19327352832), clock 31, endpoint 34868198 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨579826450, 19327352832⟩, 31, [], 31⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579826450 19327352832 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 32227 (mod 1048576): B = 594019090 (mod 19327352832), clock 31, endpoint 11907227 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨594019090, 19327352832⟩, 31, [], 31⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594019090 19327352832 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 32284 (mod 1048576): B = 595069714 (mod 19327352832), clock 31, endpoint 11928287 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨595069714, 19327352832⟩, 31, [], 31⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595069714 19327352832 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 32778 (mod 1048576): B = 604175122 (mod 19327352832), clock 31, endpoint 1345646 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨604175122, 19327352832⟩, 31, [], 31⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604175122 19327352832 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 33022 (mod 1048576): B = 608672530 (mod 19327352832), clock 31, endpoint 1355663 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨608672530, 19327352832⟩, 31, [], 31⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608672530 19327352832 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 33260 (mod 1048576): B = 613059346 (mod 19327352832), clock 31, endpoint 4096298 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨613059346, 19327352832⟩, 31, [], 31⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613059346 19327352832 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 33464 (mod 1048576): B = 616819474 (mod 19327352832), clock 31, endpoint 111278387 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨616819474, 19327352832⟩, 31, [], 31⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616819474 19327352832 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 33833 (mod 1048576): B = 623620882 (mod 19327352832), clock 31, endpoint 112505402 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨623620882, 19327352832⟩, 31, [], 31⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623620882 19327352832 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 34273 (mod 1048576): B = 631730962 (mod 19327352832), clock 31, endpoint 37989506 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨631730962, 19327352832⟩, 31, [], 31⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631730962 19327352832 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 34300 (mod 1048576): B = 632228626 (mod 19327352832), clock 31, endpoint 12673145 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨632228626, 19327352832⟩, 31, [], 31⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632228626 19327352832 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 34326 (mod 1048576): B = 632707858 (mod 19327352832), clock 31, endpoint 1409195 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨632707858, 19327352832⟩, 31, [], 31⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632707858 19327352832 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 34767 (mod 1048576): B = 640836370 (mod 19327352832), clock 31, endpoint 38537066 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨640836370, 19327352832⟩, 31, [], 31⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640836370 19327352832 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 34958 (mod 1048576): B = 644356882 (mod 19327352832), clock 31, endpoint 38748773 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨644356882, 19327352832⟩, 31, [], 31⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644356882 19327352832 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 35068 (mod 1048576): B = 646384402 (mod 19327352832), clock 31, endpoint 4318967 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨646384402, 19327352832⟩, 31, [], 31⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646384402 19327352832 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 35600 (mod 1048576): B = 656190226 (mod 19327352832), clock 31, endpoint 4384487 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨656190226, 19327352832⟩, 31, [], 31⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656190226 19327352832 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 35760 (mod 1048576): B = 659139346 (mod 19327352832), clock 31, endpoint 13212578 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨659139346, 19327352832⟩, 31, [], 31⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659139346 19327352832 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 35777 (mod 1048576): B = 659452690 (mod 19327352832), clock 31, endpoint 356909105 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨659452690, 19327352832⟩, 31, [], 31⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659452690 19327352832 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 36105 (mod 1048576): B = 665498386 (mod 19327352832), clock 31, endpoint 360181154 + 10460353203 z. -/
def route166 : Chain :=
  ⟨⟨665498386, 19327352832⟩, 31, [], 31⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665498386 19327352832 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 36322 (mod 1048576): B = 669498130 (mod 19327352832), clock 31, endpoint 4473407 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨669498130, 19327352832⟩, 31, [], 31⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669498130 19327352832 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 36590 (mod 1048576): B = 674437906 (mod 19327352832), clock 31, endpoint 1502138 + 43046721 z. -/
def route168 : Chain :=
  ⟨⟨674437906, 19327352832⟩, 31, [], 31⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674437906 19327352832 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 36741 (mod 1048576): B = 677221138 (mod 19327352832), clock 31, endpoint 40725083 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨677221138, 19327352832⟩, 31, [], 31⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677221138 19327352832 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 37337 (mod 1048576): B = 688206610 (mod 19327352832), clock 31, endpoint 41385701 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨688206610, 19327352832⟩, 31, [], 31⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688206610 19327352832 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 37489 (mod 1048576): B = 691008274 (mod 19327352832), clock 31, endpoint 41554181 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨691008274, 19327352832⟩, 31, [], 31⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691008274 19327352832 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 37916 (mod 1048576): B = 698878738 (mod 19327352832), clock 31, endpoint 14009159 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨698878738, 19327352832⟩, 31, [], 31⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698878738 19327352832 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 37942 (mod 1048576): B = 699357970 (mod 19327352832), clock 31, endpoint 1557641 + 43046721 z. -/
def route173 : Chain :=
  ⟨⟨699357970, 19327352832⟩, 31, [], 31⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699357970 19327352832 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 38147 (mod 1048576): B = 703136530 (mod 19327352832), clock 31, endpoint 42283520 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨703136530, 19327352832⟩, 31, [], 31⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703136530 19327352832 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 38221 (mod 1048576): B = 704500498 (mod 19327352832), clock 31, endpoint 14121848 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨704500498, 19327352832⟩, 31, [], 31⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704500498 19327352832 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 38278 (mod 1048576): B = 705551122 (mod 19327352832), clock 31, endpoint 14142908 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨705551122, 19327352832⟩, 31, [], 31⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705551122 19327352832 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 38446 (mod 1048576): B = 708647698 (mod 19327352832), clock 31, endpoint 1578332 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨708647698, 19327352832⟩, 31, [], 31⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708647698 19327352832 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 38703 (mod 1048576): B = 713384722 (mod 19327352832), clock 31, endpoint 4766645 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨713384722, 19327352832⟩, 31, [], 31⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713384722 19327352832 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 38790 (mod 1048576): B = 714988306 (mod 19327352832), clock 31, endpoint 14332079 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨714988306, 19327352832⟩, 31, [], 31⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714988306 19327352832 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 38798 (mod 1048576): B = 715135762 (mod 19327352832), clock 31, endpoint 4778345 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨715135762, 19327352832⟩, 31, [], 31⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715135762 19327352832 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 38928 (mod 1048576): B = 717531922 (mod 19327352832), clock 31, endpoint 4794356 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨717531922, 19327352832⟩, 31, [], 31⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717531922 19327352832 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 38961 (mod 1048576): B = 718140178 (mod 19327352832), clock 31, endpoint 14395259 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨718140178, 19327352832⟩, 31, [], 31⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718140178 19327352832 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 39477 (mod 1048576): B = 727651090 (mod 19327352832), clock 31, endpoint 14585906 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨727651090, 19327352832⟩, 31, [], 31⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727651090 19327352832 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 39934 (mod 1048576): B = 736074514 (mod 19327352832), clock 31, endpoint 546473 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨736074514, 19327352832⟩, 31, [], 31⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736074514 19327352832 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 39994 (mod 1048576): B = 737180434 (mod 19327352832), clock 31, endpoint 1641881 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨737180434, 19327352832⟩, 31, [], 31⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737180434 19327352832 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 40069 (mod 1048576): B = 738562834 (mod 19327352832), clock 31, endpoint 44413901 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨738562834, 19327352832⟩, 31, [], 31⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738562834 19327352832 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 40158 (mod 1048576): B = 740203282 (mod 19327352832), clock 31, endpoint 14837519 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨740203282, 19327352832⟩, 31, [], 31⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740203282 19327352832 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 40206 (mod 1048576): B = 741088018 (mod 19327352832), clock 31, endpoint 1650584 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨741088018, 19327352832⟩, 31, [], 31⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741088018 19327352832 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 40237 (mod 1048576): B = 741659410 (mod 19327352832), clock 31, endpoint 14866706 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨741659410, 19327352832⟩, 31, [], 31⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741659410 19327352832 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 40325 (mod 1048576): B = 743281426 (mod 19327352832), clock 31, endpoint 402278906 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨743281426, 19327352832⟩, 31, [], 31⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743281426 19327352832 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 40352 (mod 1048576): B = 743779090 (mod 19327352832), clock 31, endpoint 14909195 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨743779090, 19327352832⟩, 31, [], 31⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743779090 19327352832 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 40736 (mod 1048576): B = 750856978 (mod 19327352832), clock 31, endpoint 5017025 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨750856978, 19327352832⟩, 31, [], 31⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750856978 19327352832 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 40790 (mod 1048576): B = 751852306 (mod 19327352832), clock 31, endpoint 15071024 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨751852306, 19327352832⟩, 31, [], 31⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751852306 19327352832 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 40948 (mod 1048576): B = 754764562 (mod 19327352832), clock 31, endpoint 5043134 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨754764562, 19327352832⟩, 31, [], 31⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754764562 19327352832 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 40986 (mod 1048576): B = 755464978 (mod 19327352832), clock 31, endpoint 5047814 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨755464978, 19327352832⟩, 31, [], 31⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755464978 19327352832 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 41024 (mod 1048576): B = 756165394 (mod 19327352832), clock 31, endpoint 5052494 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨756165394, 19327352832⟩, 31, [], 31⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756165394 19327352832 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 41232 (mod 1048576): B = 759999250 (mod 19327352832), clock 31, endpoint 1692704 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨759999250, 19327352832⟩, 31, [], 31⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759999250 19327352832 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 41257 (mod 1048576): B = 760460050 (mod 19327352832), clock 31, endpoint 45730703 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨760460050, 19327352832⟩, 31, [], 31⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760460050 19327352832 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 41353 (mod 1048576): B = 762229522 (mod 19327352832), clock 31, endpoint 137511332 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨762229522, 19327352832⟩, 31, [], 31⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762229522 19327352832 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 41384 (mod 1048576): B = 762800914 (mod 19327352832), clock 31, endpoint 45871472 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨762800914, 19327352832⟩, 31, [], 31⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762800914 19327352832 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 41420 (mod 1048576): B = 763464466 (mod 19327352832), clock 31, endpoint 5101265 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨763464466, 19327352832⟩, 31, [], 31⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763464466 19327352832 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 41460 (mod 1048576): B = 764201746 (mod 19327352832), clock 31, endpoint 1702064 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨764201746, 19327352832⟩, 31, [], 31⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764201746 19327352832 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 42181 (mod 1048576): B = 777491218 (mod 19327352832), clock 31, endpoint 46754882 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨777491218, 19327352832⟩, 31, [], 31⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777491218 19327352832 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 42312 (mod 1048576): B = 779905810 (mod 19327352832), clock 31, endpoint 15633362 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨779905810, 19327352832⟩, 31, [], 31⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779905810 19327352832 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 42697 (mod 1048576): B = 787002130 (mod 19327352832), clock 31, endpoint 47326826 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨787002130, 19327352832⟩, 31, [], 31⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787002130 19327352832 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 42775 (mod 1048576): B = 788439826 (mod 19327352832), clock 31, endpoint 5268143 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨788439826, 19327352832⟩, 31, [], 31⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788439826 19327352832 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 42953 (mod 1048576): B = 791720722 (mod 19327352832), clock 31, endpoint 428495228 + 10460353203 z. -/
def route207 : Chain :=
  ⟨⟨791720722, 19327352832⟩, 31, [], 31⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791720722 19327352832 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 43150 (mod 1048576): B = 795351826 (mod 19327352832), clock 31, endpoint 143486822 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨795351826, 19327352832⟩, 31, [], 31⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795351826 19327352832 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 43450 (mod 1048576): B = 800881426 (mod 19327352832), clock 31, endpoint 594587 + 14348907 z. -/
def route209 : Chain :=
  ⟨⟨800881426, 19327352832⟩, 31, [], 31⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800881426 19327352832 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 43700 (mod 1048576): B = 805489426 (mod 19327352832), clock 31, endpoint 5382065 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨805489426, 19327352832⟩, 31, [], 31⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805489426 19327352832 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 43853 (mod 1048576): B = 808309522 (mod 19327352832), clock 31, endpoint 16202720 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨808309522, 19327352832⟩, 31, [], 31⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808309522 19327352832 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 43921 (mod 1048576): B = 809562898 (mod 19327352832), clock 31, endpoint 438151781 + 10460353203 z. -/
def route212 : Chain :=
  ⟨⟨809562898, 19327352832⟩, 31, [], 31⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809562898 19327352832 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 43952 (mod 1048576): B = 810134290 (mod 19327352832), clock 31, endpoint 1804367 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨810134290, 19327352832⟩, 31, [], 31⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810134290 19327352832 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 44083 (mod 1048576): B = 812548882 (mod 19327352832), clock 31, endpoint 146589284 + 3486784401 z. -/
def route214 : Chain :=
  ⟨⟨812548882, 19327352832⟩, 31, [], 31⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812548882 19327352832 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 44168 (mod 1048576): B = 814115602 (mod 19327352832), clock 31, endpoint 48957311 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨814115602, 19327352832⟩, 31, [], 31⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814115602 19327352832 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 44195 (mod 1048576): B = 814613266 (mod 19327352832), clock 31, endpoint 16329080 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨814613266, 19327352832⟩, 31, [], 31⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814613266 19327352832 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 44309 (mod 1048576): B = 816714514 (mod 19327352832), clock 31, endpoint 16371200 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨816714514, 19327352832⟩, 31, [], 31⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816714514 19327352832 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 44482 (mod 1048576): B = 819903250 (mod 19327352832), clock 31, endpoint 5478374 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨819903250, 19327352832⟩, 31, [], 31⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819903250 19327352832 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 44769 (mod 1048576): B = 825193234 (mod 19327352832), clock 31, endpoint 49623470 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨825193234, 19327352832⟩, 31, [], 31⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825193234 19327352832 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 44977 (mod 1048576): B = 829027090 (mod 19327352832), clock 31, endpoint 149562065 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨829027090, 19327352832⟩, 31, [], 31⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829027090 19327352832 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 45375 (mod 1048576): B = 836363026 (mod 19327352832), clock 31, endpoint 16765058 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨836363026, 19327352832⟩, 31, [], 31⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836363026 19327352832 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 45377 (mod 1048576): B = 836399890 (mod 19327352832), clock 31, endpoint 150892166 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨836399890, 19327352832⟩, 31, [], 31⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836399890 19327352832 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 45589 (mod 1048576): B = 840307474 (mod 19327352832), clock 31, endpoint 50532374 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨840307474, 19327352832⟩, 31, [], 31⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840307474 19327352832 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 46185 (mod 1048576): B = 851292946 (mod 19327352832), clock 31, endpoint 51192992 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨851292946, 19327352832⟩, 31, [], 31⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851292946 19327352832 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 46213 (mod 1048576): B = 851809042 (mod 19327352832), clock 31, endpoint 17074676 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨851809042, 19327352832⟩, 31, [], 31⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851809042 19327352832 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 46915 (mod 1048576): B = 864748306 (mod 19327352832), clock 31, endpoint 52002137 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨864748306, 19327352832⟩, 31, [], 31⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864748306 19327352832 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 46974 (mod 1048576): B = 865835794 (mod 19327352832), clock 31, endpoint 5785283 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨865835794, 19327352832⟩, 31, [], 31⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 865835794 19327352832 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 47032 (mod 1048576): B = 866904850 (mod 19327352832), clock 31, endpoint 156395468 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨866904850, 19327352832⟩, 31, [], 31⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866904850 19327352832 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 47289 (mod 1048576): B = 871641874 (mod 19327352832), clock 31, endpoint 52416686 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨871641874, 19327352832⟩, 31, [], 31⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871641874 19327352832 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 47321 (mod 1048576): B = 872231698 (mod 19327352832), clock 31, endpoint 52452155 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨872231698, 19327352832⟩, 31, [], 31⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872231698 19327352832 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 47431 (mod 1048576): B = 874259218 (mod 19327352832), clock 31, endpoint 17524694 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨874259218, 19327352832⟩, 31, [], 31⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874259218 19327352832 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 47486 (mod 1048576): B = 875272978 (mod 19327352832), clock 31, endpoint 1949447 + 43046721 z. -/
def route232 : Chain :=
  ⟨⟨875272978, 19327352832⟩, 31, [], 31⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875272978 19327352832 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 47508 (mod 1048576): B = 875678482 (mod 19327352832), clock 31, endpoint 650117 + 14348907 z. -/
def route233 : Chain :=
  ⟨⟨875678482, 19327352832⟩, 31, [], 31⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875678482 19327352832 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 47925 (mod 1048576): B = 883364626 (mod 19327352832), clock 31, endpoint 17707214 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨883364626, 19327352832⟩, 31, [], 31⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883364626 19327352832 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 47951 (mod 1048576): B = 883843858 (mod 19327352832), clock 31, endpoint 1968536 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨883843858, 19327352832⟩, 31, [], 31⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883843858 19327352832 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 48191 (mod 1048576): B = 888267538 (mod 19327352832), clock 31, endpoint 17805494 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨888267538, 19327352832⟩, 31, [], 31⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888267538 19327352832 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 48211 (mod 1048576): B = 888636178 (mod 19327352832), clock 31, endpoint 17812883 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨888636178, 19327352832⟩, 31, [], 31⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888636178 19327352832 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 48350 (mod 1048576): B = 891198226 (mod 19327352832), clock 31, endpoint 1984916 + 43046721 z. -/
def route238 : Chain :=
  ⟨⟨891198226, 19327352832⟩, 31, [], 31⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891198226 19327352832 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 48692 (mod 1048576): B = 897501970 (mod 19327352832), clock 31, endpoint 1998956 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨897501970, 19327352832⟩, 31, [], 31⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897501970 19327352832 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 48769 (mod 1048576): B = 898921234 (mod 19327352832), clock 31, endpoint 6006350 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨898921234, 19327352832⟩, 31, [], 31⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898921234 19327352832 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 48940 (mod 1048576): B = 902073106 (mod 19327352832), clock 31, endpoint 6027410 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨902073106, 19327352832⟩, 31, [], 31⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902073106 19327352832 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 49034 (mod 1048576): B = 903805714 (mod 19327352832), clock 31, endpoint 2012996 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨903805714, 19327352832⟩, 31, [], 31⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903805714 19327352832 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 49168 (mod 1048576): B = 906275602 (mod 19327352832), clock 31, endpoint 6055490 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨906275602, 19327352832⟩, 31, [], 31⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906275602 19327352832 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 49296 (mod 1048576): B = 908634898 (mod 19327352832), clock 31, endpoint 163923851 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨908634898, 19327352832⟩, 31, [], 31⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908634898 19327352832 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 49923 (mod 1048576): B = 920191762 (mod 19327352832), clock 31, endpoint 18445421 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨920191762, 19327352832⟩, 31, [], 31⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920191762 19327352832 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 50300 (mod 1048576): B = 927140626 (mod 19327352832), clock 31, endpoint 55754135 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨927140626, 19327352832⟩, 31, [], 31⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927140626 19327352832 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 50417 (mod 1048576): B = 929297170 (mod 19327352832), clock 31, endpoint 18627941 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨929297170, 19327352832⟩, 31, [], 31⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929297170 19327352832 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 50932 (mod 1048576): B = 938789650 (mod 19327352832), clock 31, endpoint 6272741 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨938789650, 19327352832⟩, 31, [], 31⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938789650 19327352832 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 51660 (mod 1048576): B = 952208146 (mod 19327352832), clock 31, endpoint 6362399 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨952208146, 19327352832⟩, 31, [], 31⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952208146 19327352832 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 51812 (mod 1048576): B = 955009810 (mod 19327352832), clock 31, endpoint 57430073 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨955009810, 19327352832⟩, 31, [], 31⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955009810 19327352832 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 51913 (mod 1048576): B = 956871442 (mod 19327352832), clock 31, endpoint 57542015 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨956871442, 19327352832⟩, 31, [], 31⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956871442 19327352832 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 52097 (mod 1048576): B = 960262930 (mod 19327352832), clock 31, endpoint 6416219 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨960262930, 19327352832⟩, 31, [], 31⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960262930 19327352832 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 52207 (mod 1048576): B = 962290450 (mod 19327352832), clock 31, endpoint 19289297 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨962290450, 19327352832⟩, 31, [], 31⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962290450 19327352832 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 52264 (mod 1048576): B = 963341074 (mod 19327352832), clock 31, endpoint 19310357 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨963341074, 19327352832⟩, 31, [], 31⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963341074 19327352832 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 52496 (mod 1048576): B = 967617298 (mod 19327352832), clock 31, endpoint 6465359 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨967617298, 19327352832⟩, 31, [], 31⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967617298 19327352832 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 52744 (mod 1048576): B = 972188434 (mod 19327352832), clock 31, endpoint 58463111 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨972188434, 19327352832⟩, 31, [], 31⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972188434 19327352832 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 53240 (mod 1048576): B = 981330706 (mod 19327352832), clock 31, endpoint 6556988 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨981330706, 19327352832⟩, 31, [], 31⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981330706 19327352832 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 53316 (mod 1048576): B = 982731538 (mod 19327352832), clock 31, endpoint 6566348 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨982731538, 19327352832⟩, 31, [], 31⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982731538 19327352832 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 53577 (mod 1048576): B = 987542290 (mod 19327352832), clock 31, endpoint 19795475 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨987542290, 19327352832⟩, 31, [], 31⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987542290 19327352832 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 53816 (mod 1048576): B = 991947538 (mod 19327352832), clock 31, endpoint 536862026 + 10460353203 z. -/
def route260 : Chain :=
  ⟨⟨991947538, 19327352832⟩, 31, [], 31⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991947538 19327352832 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 54679 (mod 1048576): B = 1007854354 (mod 19327352832), clock 31, endpoint 20202635 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨1007854354, 19327352832⟩, 31, [], 31⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007854354 19327352832 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 54928 (mod 1048576): B = 1012443922 (mod 19327352832), clock 31, endpoint 20294633 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨1012443922, 19327352832⟩, 31, [], 31⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012443922 19327352832 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 54988 (mod 1048576): B = 1013549842 (mod 19327352832), clock 31, endpoint 6772268 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨1013549842, 19327352832⟩, 31, [], 31⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013549842 19327352832 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 55184 (mod 1048576): B = 1017162514 (mod 19327352832), clock 31, endpoint 61167656 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨1017162514, 19327352832⟩, 31, [], 31⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017162514 19327352832 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 55841 (mod 1048576): B = 1029272338 (mod 19327352832), clock 31, endpoint 20631962 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨1029272338, 19327352832⟩, 31, [], 31⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029272338 19327352832 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 55990 (mod 1048576): B = 1032018706 (mod 19327352832), clock 31, endpoint 20687015 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨1032018706, 19327352832⟩, 31, [], 31⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032018706 19327352832 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 56112 (mod 1048576): B = 1034267410 (mod 19327352832), clock 31, endpoint 6910697 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1034267410, 19327352832⟩, 31, [], 31⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034267410 19327352832 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 56145 (mod 1048576): B = 1034875666 (mod 19327352832), clock 31, endpoint 20744282 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨1034875666, 19327352832⟩, 31, [], 31⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034875666 19327352832 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 56213 (mod 1048576): B = 1036129042 (mod 19327352832), clock 31, endpoint 62308217 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨1036129042, 19327352832⟩, 31, [], 31⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036129042 19327352832 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 56241 (mod 1048576): B = 1036645138 (mod 19327352832), clock 31, endpoint 20779751 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨1036645138, 19327352832⟩, 31, [], 31⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036645138 19327352832 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 56482 (mod 1048576): B = 1041087250 (mod 19327352832), clock 31, endpoint 20868794 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1041087250, 19327352832⟩, 31, [], 31⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041087250 19327352832 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 56632 (mod 1048576): B = 1043852050 (mod 19327352832), clock 31, endpoint 62772644 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨1043852050, 19327352832⟩, 31, [], 31⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043852050 19327352832 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 56739 (mod 1048576): B = 1045824274 (mod 19327352832), clock 31, endpoint 6987917 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨1045824274, 19327352832⟩, 31, [], 31⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045824274 19327352832 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 57334 (mod 1048576): B = 1056791314 (mod 19327352832), clock 31, endpoint 63550757 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨1056791314, 19327352832⟩, 31, [], 31⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056791314 19327352832 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 57715 (mod 1048576): B = 1063813906 (mod 19327352832), clock 31, endpoint 63973061 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨1063813906, 19327352832⟩, 31, [], 31⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063813906 19327352832 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 57939 (mod 1048576): B = 1067942674 (mod 19327352832), clock 31, endpoint 64221347 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨1067942674, 19327352832⟩, 31, [], 31⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067942674 19327352832 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 57953 (mod 1048576): B = 1068200722 (mod 19327352832), clock 31, endpoint 21412289 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨1068200722, 19327352832⟩, 31, [], 31⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068200722 19327352832 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 58017 (mod 1048576): B = 1069380370 (mod 19327352832), clock 31, endpoint 2381771 + 43046721 z. -/
def route278 : Chain :=
  ⟨⟨1069380370, 19327352832⟩, 31, [], 31⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069380370 19327352832 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 58192 (mod 1048576): B = 1072605970 (mod 19327352832), clock 31, endpoint 64501778 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨1072605970, 19327352832⟩, 31, [], 31⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072605970 19327352832 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 58645 (mod 1048576): B = 1080955666 (mod 19327352832), clock 31, endpoint 7222655 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨1080955666, 19327352832⟩, 31, [], 31⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080955666 19327352832 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 58718 (mod 1048576): B = 1082301202 (mod 19327352832), clock 31, endpoint 7231646 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨1082301202, 19327352832⟩, 31, [], 31⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082301202 19327352832 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 58789 (mod 1048576): B = 1083609874 (mod 19327352832), clock 31, endpoint 65163503 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨1083609874, 19327352832⟩, 31, [], 31⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083609874 19327352832 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 58808 (mod 1048576): B = 1083960082 (mod 19327352832), clock 31, endpoint 21728189 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨1083960082, 19327352832⟩, 31, [], 31⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083960082 19327352832 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 59006 (mod 1048576): B = 1087609618 (mod 19327352832), clock 31, endpoint 7267115 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨1087609618, 19327352832⟩, 31, [], 31⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087609618 19327352832 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 59060 (mod 1048576): B = 1088604946 (mod 19327352832), clock 31, endpoint 7273766 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨1088604946, 19327352832⟩, 31, [], 31⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088604946 19327352832 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 59191 (mod 1048576): B = 1091019538 (mod 19327352832), clock 31, endpoint 196827266 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨1091019538, 19327352832⟩, 31, [], 31⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091019538 19327352832 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 59381 (mod 1048576): B = 1094521618 (mod 19327352832), clock 31, endpoint 21939896 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨1094521618, 19327352832⟩, 31, [], 31⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094521618 19327352832 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 59532 (mod 1048576): B = 1097304850 (mod 19327352832), clock 31, endpoint 7331897 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨1097304850, 19327352832⟩, 31, [], 31⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097304850 19327352832 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 59753 (mod 1048576): B = 1101378322 (mod 19327352832), clock 31, endpoint 596088173 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨1101378322, 19327352832⟩, 31, [], 31⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101378322 19327352832 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 59996 (mod 1048576): B = 1105857298 (mod 19327352832), clock 31, endpoint 2463014 + 43046721 z. -/
def route290 : Chain :=
  ⟨⟨1105857298, 19327352832⟩, 31, [], 31⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105857298 19327352832 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 60256 (mod 1048576): B = 1110649618 (mod 19327352832), clock 31, endpoint 22263185 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨1110649618, 19327352832⟩, 31, [], 31⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110649618 19327352832 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 60408 (mod 1048576): B = 1113451282 (mod 19327352832), clock 31, endpoint 22319345 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨1113451282, 19327352832⟩, 31, [], 31⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113451282 19327352832 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 60592 (mod 1048576): B = 1116842770 (mod 19327352832), clock 31, endpoint 22387328 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨1116842770, 19327352832⟩, 31, [], 31⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116842770 19327352832 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 60814 (mod 1048576): B = 1120934674 (mod 19327352832), clock 31, endpoint 7489784 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨1120934674, 19327352832⟩, 31, [], 31⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120934674 19327352832 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 61022 (mod 1048576): B = 1124768530 (mod 19327352832), clock 31, endpoint 2505134 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨1124768530, 19327352832⟩, 31, [], 31⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124768530 19327352832 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 61161 (mod 1048576): B = 1127330578 (mod 19327352832), clock 31, endpoint 67792673 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨1127330578, 19327352832⟩, 31, [], 31⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127330578 19327352832 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 61256 (mod 1048576): B = 1129081618 (mod 19327352832), clock 31, endpoint 67897973 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨1129081618, 19327352832⟩, 31, [], 31⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129081618 19327352832 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 61300 (mod 1048576): B = 1129892626 (mod 19327352832), clock 31, endpoint 22648916 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨1129892626, 19327352832⟩, 31, [], 31⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129892626 19327352832 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 62006 (mod 1048576): B = 1142905618 (mod 19327352832), clock 31, endpoint 22909763 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨1142905618, 19327352832⟩, 31, [], 31⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142905618 19327352832 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 62063 (mod 1048576): B = 1143956242 (mod 19327352832), clock 31, endpoint 22930823 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨1143956242, 19327352832⟩, 31, [], 31⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143956242 19327352832 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 62083 (mod 1048576): B = 1144324882 (mod 19327352832), clock 31, endpoint 22938212 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨1144324882, 19327352832⟩, 31, [], 31⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144324882 19327352832 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 62216 (mod 1048576): B = 1146776338 (mod 19327352832), clock 31, endpoint 22987352 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨1146776338, 19327352832⟩, 31, [], 31⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146776338 19327352832 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 62317 (mod 1048576): B = 1148637970 (mod 19327352832), clock 31, endpoint 2558297 + 43046721 z. -/
def route303 : Chain :=
  ⟨⟨1148637970, 19327352832⟩, 31, [], 31⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148637970 19327352832 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 62321 (mod 1048576): B = 1148711698 (mod 19327352832), clock 31, endpoint 69078440 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨1148711698, 19327352832⟩, 31, [], 31⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148711698 19327352832 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 62406 (mod 1048576): B = 1150278418 (mod 19327352832), clock 31, endpoint 23057552 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨1150278418, 19327352832⟩, 31, [], 31⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150278418 19327352832 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 62964 (mod 1048576): B = 1160563474 (mod 19327352832), clock 31, endpoint 7754573 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨1160563474, 19327352832⟩, 31, [], 31⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160563474 19327352832 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 63108 (mod 1048576): B = 1163217682 (mod 19327352832), clock 31, endpoint 23316923 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨1163217682, 19327352832⟩, 31, [], 31⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163217682 19327352832 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 63235 (mod 1048576): B = 1165558546 (mod 19327352832), clock 31, endpoint 70091534 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨1165558546, 19327352832⟩, 31, [], 31⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165558546 19327352832 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 63529 (mod 1048576): B = 1170977554 (mod 19327352832), clock 31, endpoint 23472470 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨1170977554, 19327352832⟩, 31, [], 31⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170977554 19327352832 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 63742 (mod 1048576): B = 1174903570 (mod 19327352832), clock 31, endpoint 2616797 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨1174903570, 19327352832⟩, 31, [], 31⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174903570 19327352832 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 64117 (mod 1048576): B = 1181815570 (mod 19327352832), clock 31, endpoint 71069159 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨1181815570, 19327352832⟩, 31, [], 31⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181815570 19327352832 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 64126 (mod 1048576): B = 1181981458 (mod 19327352832), clock 31, endpoint 71079140 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨1181981458, 19327352832⟩, 31, [], 31⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181981458 19327352832 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 64129 (mod 1048576): B = 1182036754 (mod 19327352832), clock 31, endpoint 71082461 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨1182036754, 19327352832⟩, 31, [], 31⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182036754 19327352832 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 64182 (mod 1048576): B = 1183013650 (mod 19327352832), clock 31, endpoint 2634860 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨1183013650, 19327352832⟩, 31, [], 31⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183013650 19327352832 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 64328 (mod 1048576): B = 1185704722 (mod 19327352832), clock 31, endpoint 23767679 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨1185704722, 19327352832⟩, 31, [], 31⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185704722 19327352832 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 64655 (mod 1048576): B = 1191731986 (mod 19327352832), clock 31, endpoint 7962833 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨1191731986, 19327352832⟩, 31, [], 31⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191731986 19327352832 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 64691 (mod 1048576): B = 1192395538 (mod 19327352832), clock 31, endpoint 215116175 + 3486784401 z. -/
def route317 : Chain :=
  ⟨⟨1192395538, 19327352832⟩, 31, [], 31⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192395538 19327352832 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 64696 (mod 1048576): B = 1192487698 (mod 19327352832), clock 31, endpoint 7967882 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨1192487698, 19327352832⟩, 31, [], 31⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192487698 19327352832 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 64753 (mod 1048576): B = 1193538322 (mod 19327352832), clock 31, endpoint 7974902 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨1193538322, 19327352832⟩, 31, [], 31⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193538322 19327352832 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 64823 (mod 1048576): B = 1194828562 (mod 19327352832), clock 31, endpoint 23950568 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨1194828562, 19327352832⟩, 31, [], 31⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194828562 19327352832 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 64943 (mod 1048576): B = 1197040402 (mod 19327352832), clock 31, endpoint 7998302 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨1197040402, 19327352832⟩, 31, [], 31⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197040402 19327352832 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 65079 (mod 1048576): B = 1199547154 (mod 19327352832), clock 31, endpoint 72135461 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨1199547154, 19327352832⟩, 31, [], 31⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199547154 19327352832 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 65157 (mod 1048576): B = 1200984850 (mod 19327352832), clock 31, endpoint 72221915 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨1200984850, 19327352832⟩, 31, [], 31⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200984850 19327352832 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 65250 (mod 1048576): B = 1202699026 (mod 19327352832), clock 31, endpoint 72325001 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨1202699026, 19327352832⟩, 31, [], 31⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202699026 19327352832 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 65337 (mod 1048576): B = 1204302610 (mod 19327352832), clock 31, endpoint 24140477 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨1204302610, 19327352832⟩, 31, [], 31⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204302610 19327352832 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 65649 (mod 1048576): B = 1210053394 (mod 19327352832), clock 31, endpoint 218301770 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨1210053394, 19327352832⟩, 31, [], 31⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210053394 19327352832 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 65831 (mod 1048576): B = 1213408018 (mod 19327352832), clock 31, endpoint 24322997 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨1213408018, 19327352832⟩, 31, [], 31⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213408018 19327352832 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 65926 (mod 1048576): B = 1215159058 (mod 19327352832), clock 31, endpoint 24358097 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨1215159058, 19327352832⟩, 31, [], 31⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1215159058 19327352832 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 65933 (mod 1048576): B = 1215288082 (mod 19327352832), clock 31, endpoint 2706743 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨1215288082, 19327352832⟩, 31, [], 31⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1215288082 19327352832 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 66040 (mod 1048576): B = 1217260306 (mod 19327352832), clock 31, endpoint 24400217 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨1217260306, 19327352832⟩, 31, [], 31⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217260306 19327352832 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 66097 (mod 1048576): B = 1218310930 (mod 19327352832), clock 31, endpoint 24421277 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨1218310930, 19327352832⟩, 31, [], 31⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218310930 19327352832 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 66131 (mod 1048576): B = 1218937618 (mod 19327352832), clock 31, endpoint 219904544 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨1218937618, 19327352832⟩, 31, [], 31⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218937618 19327352832 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 66420 (mod 1048576): B = 1224264466 (mod 19327352832), clock 31, endpoint 24540617 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨1224264466, 19327352832⟩, 31, [], 31⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224264466 19327352832 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 66959 (mod 1048576): B = 1234199314 (mod 19327352832), clock 31, endpoint 2748863 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨1234199314, 19327352832⟩, 31, [], 31⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234199314 19327352832 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 66979 (mod 1048576): B = 1234567954 (mod 19327352832), clock 31, endpoint 8249051 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨1234567954, 19327352832⟩, 31, [], 31⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234567954 19327352832 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 66984 (mod 1048576): B = 1234660114 (mod 19327352832), clock 31, endpoint 74246996 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨1234660114, 19327352832⟩, 31, [], 31⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234660114 19327352832 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 67093 (mod 1048576): B = 1236669202 (mod 19327352832), clock 31, endpoint 8263091 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨1236669202, 19327352832⟩, 31, [], 31⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236669202 19327352832 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 67601 (mod 1048576): B = 1246032658 (mod 19327352832), clock 31, endpoint 24976964 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨1246032658, 19327352832⟩, 31, [], 31⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246032658 19327352832 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 67715 (mod 1048576): B = 1248133906 (mod 19327352832), clock 31, endpoint 25019084 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨1248133906, 19327352832⟩, 31, [], 31⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248133906 19327352832 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 67973 (mod 1048576): B = 1252889362 (mod 19327352832), clock 31, endpoint 75343223 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨1252889362, 19327352832⟩, 31, [], 31⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252889362 19327352832 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 68084 (mod 1048576): B = 1254935314 (mod 19327352832), clock 31, endpoint 75466262 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨1254935314, 19327352832⟩, 31, [], 31⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254935314 19327352832 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 69208 (mod 1048576): B = 1275652882 (mod 19327352832), clock 31, endpoint 76712123 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨1275652882, 19327352832⟩, 31, [], 31⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275652882 19327352832 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 69286 (mod 1048576): B = 1277090578 (mod 19327352832), clock 31, endpoint 76798577 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨1277090578, 19327352832⟩, 31, [], 31⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277090578 19327352832 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 69352 (mod 1048576): B = 1278307090 (mod 19327352832), clock 31, endpoint 25623911 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨1278307090, 19327352832⟩, 31, [], 31⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1278307090 19327352832 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 69940 (mod 1048576): B = 1289145106 (mod 19327352832), clock 31, endpoint 8613722 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨1289145106, 19327352832⟩, 31, [], 31⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289145106 19327352832 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 70264 (mod 1048576): B = 1295117074 (mod 19327352832), clock 31, endpoint 25960871 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨1295117074, 19327352832⟩, 31, [], 31⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295117074 19327352832 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 70593 (mod 1048576): B = 1301181202 (mod 19327352832), clock 31, endpoint 78247280 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨1301181202, 19327352832⟩, 31, [], 31⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301181202 19327352832 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 70893 (mod 1048576): B = 1306710802 (mod 19327352832), clock 31, endpoint 8731091 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨1306710802, 19327352832⟩, 31, [], 31⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306710802 19327352832 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 71208 (mod 1048576): B = 1312516882 (mod 19327352832), clock 31, endpoint 78928958 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨1312516882, 19327352832⟩, 31, [], 31⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312516882 19327352832 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 71265 (mod 1048576): B = 1313567506 (mod 19327352832), clock 31, endpoint 78992138 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨1313567506, 19327352832⟩, 31, [], 31⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313567506 19327352832 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 71406 (mod 1048576): B = 1316166418 (mod 19327352832), clock 31, endpoint 8794271 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨1316166418, 19327352832⟩, 31, [], 31⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1316166418 19327352832 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 71863 (mod 1048576): B = 1324589842 (mod 19327352832), clock 31, endpoint 26551658 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨1324589842, 19327352832⟩, 31, [], 31⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324589842 19327352832 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 71969 (mod 1048576): B = 1326543634 (mod 19327352832), clock 31, endpoint 717952187 + 10460353203 z. -/
def route353 : Chain :=
  ⟨⟨1326543634, 19327352832⟩, 31, [], 31⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326543634 19327352832 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 72212 (mod 1048576): B = 1331022610 (mod 19327352832), clock 31, endpoint 2964512 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨1331022610, 19327352832⟩, 31, [], 31⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331022610 19327352832 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 72286 (mod 1048576): B = 1332386578 (mod 19327352832), clock 31, endpoint 8902649 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨1332386578, 19327352832⟩, 31, [], 31⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332386578 19327352832 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 72661 (mod 1048576): B = 1339298578 (mod 19327352832), clock 31, endpoint 26846498 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨1339298578, 19327352832⟩, 31, [], 31⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339298578 19327352832 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 72825 (mod 1048576): B = 1342321426 (mod 19327352832), clock 31, endpoint 242163812 + 3486784401 z. -/
def route357 : Chain :=
  ⟨⟨1342321426, 19327352832⟩, 31, [], 31⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342321426 19327352832 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 72995 (mod 1048576): B = 1345454866 (mod 19327352832), clock 31, endpoint 80909705 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨1345454866, 19327352832⟩, 31, [], 31⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345454866 19327352832 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 73073 (mod 1048576): B = 1346892562 (mod 19327352832), clock 31, endpoint 80996159 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨1346892562, 19327352832⟩, 31, [], 31⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346892562 19327352832 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 73244 (mod 1048576): B = 1350044434 (mod 19327352832), clock 31, endpoint 81185699 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨1350044434, 19327352832⟩, 31, [], 31⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350044434 19327352832 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 73508 (mod 1048576): B = 1354910482 (mod 19327352832), clock 31, endpoint 81478325 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨1354910482, 19327352832⟩, 31, [], 31⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354910482 19327352832 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 73726 (mod 1048576): B = 1358928658 (mod 19327352832), clock 31, endpoint 3026666 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨1358928658, 19327352832⟩, 31, [], 31⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358928658 19327352832 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 74261 (mod 1048576): B = 1368789778 (mod 19327352832), clock 31, endpoint 27437654 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨1368789778, 19327352832⟩, 31, [], 31⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368789778 19327352832 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 74436 (mod 1048576): B = 1372015378 (mod 19327352832), clock 31, endpoint 9167438 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨1372015378, 19327352832⟩, 31, [], 31⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372015378 19327352832 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 74632 (mod 1048576): B = 1375628050 (mod 19327352832), clock 31, endpoint 82724186 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨1375628050, 19327352832⟩, 31, [], 31⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375628050 19327352832 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 74932 (mod 1048576): B = 1381157650 (mod 19327352832), clock 31, endpoint 3076175 + 43046721 z. -/
def route366 : Chain :=
  ⟨⟨1381157650, 19327352832⟩, 31, [], 31⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381157650 19327352832 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 75096 (mod 1048576): B = 1384180498 (mod 19327352832), clock 31, endpoint 27746165 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨1384180498, 19327352832⟩, 31, [], 31⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384180498 19327352832 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 75973 (mod 1048576): B = 1400345362 (mod 19327352832), clock 31, endpoint 28070192 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨1400345362, 19327352832⟩, 31, [], 31⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400345362 19327352832 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 76399 (mod 1048576): B = 1408197394 (mod 19327352832), clock 31, endpoint 9409196 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨1408197394, 19327352832⟩, 31, [], 31⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408197394 19327352832 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 76790 (mod 1048576): B = 1415404306 (mod 19327352832), clock 31, endpoint 28372052 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨1415404306, 19327352832⟩, 31, [], 31⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415404306 19327352832 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 76961 (mod 1048576): B = 1418556178 (mod 19327352832), clock 31, endpoint 28435232 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨1418556178, 19327352832⟩, 31, [], 31⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418556178 19327352832 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 76988 (mod 1048576): B = 1419053842 (mod 19327352832), clock 31, endpoint 9481736 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨1419053842, 19327352832⟩, 31, [], 31⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419053842 19327352832 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 78153 (mod 1048576): B = 1440527122 (mod 19327352832), clock 31, endpoint 86626928 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨1440527122, 19327352832⟩, 31, [], 31⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440527122 19327352832 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 78172 (mod 1048576): B = 1440877330 (mod 19327352832), clock 31, endpoint 86647988 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨1440877330, 19327352832⟩, 31, [], 31⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440877330 19327352832 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 78223 (mod 1048576): B = 1441817362 (mod 19327352832), clock 31, endpoint 9633836 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨1441817362, 19327352832⟩, 31, [], 31⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441817362 19327352832 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 78508 (mod 1048576): B = 1447070482 (mod 19327352832), clock 31, endpoint 9668936 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨1447070482, 19327352832⟩, 31, [], 31⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447070482 19327352832 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 78572 (mod 1048576): B = 1448250130 (mod 19327352832), clock 31, endpoint 87091355 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨1448250130, 19327352832⟩, 31, [], 31⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448250130 19327352832 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 78625 (mod 1048576): B = 1449227026 (mod 19327352832), clock 31, endpoint 9683345 + 129140163 z. -/
def route378 : Chain :=
  ⟨⟨1449227026, 19327352832⟩, 31, [], 31⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449227026 19327352832 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 78940 (mod 1048576): B = 1455033106 (mod 19327352832), clock 31, endpoint 29166419 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨1455033106, 19327352832⟩, 31, [], 31⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455033106 19327352832 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 79105 (mod 1048576): B = 1458074386 (mod 19327352832), clock 31, endpoint 87682142 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨1458074386, 19327352832⟩, 31, [], 31⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458074386 19327352832 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 79181 (mod 1048576): B = 1459475218 (mod 19327352832), clock 31, endpoint 87766382 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨1459475218, 19327352832⟩, 31, [], 31⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459475218 19327352832 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 79200 (mod 1048576): B = 1459825426 (mod 19327352832), clock 31, endpoint 87787442 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨1459825426, 19327352832⟩, 31, [], 31⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459825426 19327352832 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 79665 (mod 1048576): B = 1468396306 (mod 19327352832), clock 31, endpoint 264908576 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨1468396306, 19327352832⟩, 31, [], 31⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468396306 19327352832 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 80236 (mod 1048576): B = 1478920978 (mod 19327352832), clock 31, endpoint 29645255 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨1478920978, 19327352832⟩, 31, [], 31⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478920978 19327352832 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 80437 (mod 1048576): B = 1482625810 (mod 19327352832), clock 31, endpoint 89158556 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨1482625810, 19327352832⟩, 31, [], 31⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482625810 19327352832 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 80528 (mod 1048576): B = 1484303122 (mod 19327352832), clock 31, endpoint 9917714 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨1484303122, 19327352832⟩, 31, [], 31⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484303122 19327352832 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 80756 (mod 1048576): B = 1488505618 (mod 19327352832), clock 31, endpoint 9945794 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨1488505618, 19327352832⟩, 31, [], 31⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488505618 19327352832 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 81022 (mod 1048576): B = 1493408530 (mod 19327352832), clock 31, endpoint 9978554 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨1493408530, 19327352832⟩, 31, [], 31⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493408530 19327352832 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 81790 (mod 1048576): B = 1507564306 (mod 19327352832), clock 31, endpoint 30219419 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨1507564306, 19327352832⟩, 31, [], 31⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507564306 19327352832 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 81864 (mod 1048576): B = 1508928274 (mod 19327352832), clock 31, endpoint 816662432 + 10460353203 z. -/
def route390 : Chain :=
  ⟨⟨1508928274, 19327352832⟩, 31, [], 31⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508928274 19327352832 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 81967 (mod 1048576): B = 1510826770 (mod 19327352832), clock 31, endpoint 30284813 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨1510826770, 19327352832⟩, 31, [], 31⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510826770 19327352832 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 82010 (mod 1048576): B = 1511619346 (mod 19327352832), clock 31, endpoint 10100234 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨1511619346, 19327352832⟩, 31, [], 31⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511619346 19327352832 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 82081 (mod 1048576): B = 1512928018 (mod 19327352832), clock 31, endpoint 30326933 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨1512928018, 19327352832⟩, 31, [], 31⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512928018 19327352832 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 82157 (mod 1048576): B = 1514328850 (mod 19327352832), clock 31, endpoint 273195119 + 3486784401 z. -/
def route394 : Chain :=
  ⟨⟨1514328850, 19327352832⟩, 31, [], 31⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514328850 19327352832 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 82168 (mod 1048576): B = 1514531602 (mod 19327352832), clock 31, endpoint 91077230 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨1514531602, 19327352832⟩, 31, [], 31⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514531602 19327352832 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 82505 (mod 1048576): B = 1520743186 (mod 19327352832), clock 31, endpoint 91450766 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨1520743186, 19327352832⟩, 31, [], 31⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520743186 19327352832 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 82572 (mod 1048576): B = 1521978130 (mod 19327352832), clock 31, endpoint 30508346 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨1521978130, 19327352832⟩, 31, [], 31⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521978130 19327352832 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 83196 (mod 1048576): B = 1533479698 (mod 19327352832), clock 31, endpoint 92216684 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨1533479698, 19327352832⟩, 31, [], 31⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533479698 19327352832 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 83433 (mod 1048576): B = 1537848082 (mod 19327352832), clock 31, endpoint 30826460 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨1537848082, 19327352832⟩, 31, [], 31⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1537848082 19327352832 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 83744 (mod 1048576): B = 1543580434 (mod 19327352832), clock 31, endpoint 3437930 + 43046721 z. -/
def route400 : Chain :=
  ⟨⟨1543580434, 19327352832⟩, 31, [], 31⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543580434 19327352832 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 83976 (mod 1048576): B = 1547856658 (mod 19327352832), clock 31, endpoint 93081251 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨1547856658, 19327352832⟩, 31, [], 31⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547856658 19327352832 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 84060 (mod 1048576): B = 1549404946 (mod 19327352832), clock 31, endpoint 31058120 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨1549404946, 19327352832⟩, 31, [], 31⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549404946 19327352832 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 84109 (mod 1048576): B = 1550308114 (mod 19327352832), clock 31, endpoint 93228671 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨1550308114, 19327352832⟩, 31, [], 31⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550308114 19327352832 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 84194 (mod 1048576): B = 1551874834 (mod 19327352832), clock 31, endpoint 31107629 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨1551874834, 19327352832⟩, 31, [], 31⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551874834 19327352832 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 84204 (mod 1048576): B = 1552059154 (mod 19327352832), clock 31, endpoint 93333971 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨1552059154, 19327352832⟩, 31, [], 31⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552059154 19327352832 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 84356 (mod 1048576): B = 1554860818 (mod 19327352832), clock 31, endpoint 841522061 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨1554860818, 19327352832⟩, 31, [], 31⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554860818 19327352832 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 84706 (mod 1048576): B = 1561312018 (mod 19327352832), clock 31, endpoint 31296800 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1561312018, 19327352832⟩, 31, [], 31⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561312018 19327352832 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 84727 (mod 1048576): B = 1561699090 (mod 19327352832), clock 31, endpoint 31304558 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨1561699090, 19327352832⟩, 31, [], 31⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561699090 19327352832 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 84728 (mod 1048576): B = 1561717522 (mod 19327352832), clock 31, endpoint 281744345 + 3486784401 z. -/
def route409 : Chain :=
  ⟨⟨1561717522, 19327352832⟩, 31, [], 31⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561717522 19327352832 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 84877 (mod 1048576): B = 1564463890 (mod 19327352832), clock 31, endpoint 31359980 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨1564463890, 19327352832⟩, 31, [], 31⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564463890 19327352832 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 84958 (mod 1048576): B = 1565956882 (mod 19327352832), clock 31, endpoint 10463303 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨1565956882, 19327352832⟩, 31, [], 31⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565956882 19327352832 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 85001 (mod 1048576): B = 1566749458 (mod 19327352832), clock 31, endpoint 847956413 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨1566749458, 19327352832⟩, 31, [], 31⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566749458 19327352832 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 85018 (mod 1048576): B = 1567062802 (mod 19327352832), clock 31, endpoint 10470692 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨1567062802, 19327352832⟩, 31, [], 31⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567062802 19327352832 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 85089 (mod 1048576): B = 1568371474 (mod 19327352832), clock 31, endpoint 282944765 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨1568371474, 19327352832⟩, 31, [], 31⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568371474 19327352832 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 85502 (mod 1048576): B = 1575983890 (mod 19327352832), clock 31, endpoint 3510101 + 43046721 z. -/
def route415 : Chain :=
  ⟨⟨1575983890, 19327352832⟩, 31, [], 31⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575983890 19327352832 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 85748 (mod 1048576): B = 1580518162 (mod 19327352832), clock 31, endpoint 31681793 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨1580518162, 19327352832⟩, 31, [], 31⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580518162 19327352832 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 86021 (mod 1048576): B = 1585550098 (mod 19327352832), clock 31, endpoint 31782656 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨1585550098, 19327352832⟩, 31, [], 31⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585550098 19327352832 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 86097 (mod 1048576): B = 1586950930 (mod 19327352832), clock 31, endpoint 31810736 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨1586950930, 19327352832⟩, 31, [], 31⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586950930 19327352832 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 86268 (mod 1048576): B = 1590102802 (mod 19327352832), clock 31, endpoint 31873916 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨1590102802, 19327352832⟩, 31, [], 31⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590102802 19327352832 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 86424 (mod 1048576): B = 1592978194 (mod 19327352832), clock 31, endpoint 10643852 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨1592978194, 19327352832⟩, 31, [], 31⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592978194 19327352832 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 86593 (mod 1048576): B = 1596093202 (mod 19327352832), clock 31, endpoint 287945948 + 3486784401 z. -/
def route421 : Chain :=
  ⟨⟨1596093202, 19327352832⟩, 31, [], 31⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596093202 19327352832 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 86712 (mod 1048576): B = 1598286610 (mod 19327352832), clock 31, endpoint 10679321 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨1598286610, 19327352832⟩, 31, [], 31⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598286610 19327352832 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 86897 (mod 1048576): B = 1601696530 (mod 19327352832), clock 31, endpoint 288956828 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨1601696530, 19327352832⟩, 31, [], 31⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601696530 19327352832 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 86952 (mod 1048576): B = 1602710290 (mod 19327352832), clock 31, endpoint 289139714 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨1602710290, 19327352832⟩, 31, [], 31⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602710290 19327352832 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 87890 (mod 1048576): B = 1619999506 (mod 19327352832), clock 31, endpoint 10824401 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨1619999506, 19327352832⟩, 31, [], 31⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619999506 19327352832 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 87904 (mod 1048576): B = 1620257554 (mod 19327352832), clock 31, endpoint 32478374 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨1620257554, 19327352832⟩, 31, [], 31⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620257554 19327352832 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 87976 (mod 1048576): B = 1621584658 (mod 19327352832), clock 31, endpoint 292544777 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨1621584658, 19327352832⟩, 31, [], 31⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621584658 19327352832 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 87991 (mod 1048576): B = 1621861138 (mod 19327352832), clock 31, endpoint 97531553 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨1621861138, 19327352832⟩, 31, [], 31⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621861138 19327352832 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 88391 (mod 1048576): B = 1629233938 (mod 19327352832), clock 31, endpoint 97974920 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨1629233938, 19327352832⟩, 31, [], 31⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629233938 19327352832 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 88428 (mod 1048576): B = 1629915922 (mod 19327352832), clock 31, endpoint 98015933 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨1629915922, 19327352832⟩, 31, [], 31⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629915922 19327352832 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 88520 (mod 1048576): B = 1631611666 (mod 19327352832), clock 31, endpoint 10901990 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨1631611666, 19327352832⟩, 31, [], 31⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631611666 19327352832 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 89313 (mod 1048576): B = 1646228242 (mod 19327352832), clock 31, endpoint 32998961 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨1646228242, 19327352832⟩, 31, [], 31⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646228242 19327352832 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 89348 (mod 1048576): B = 1646873362 (mod 19327352832), clock 31, endpoint 33011894 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨1646873362, 19327352832⟩, 31, [], 31⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646873362 19327352832 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 89560 (mod 1048576): B = 1650780946 (mod 19327352832), clock 31, endpoint 297811991 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨1650780946, 19327352832⟩, 31, [], 31⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650780946 19327352832 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 89750 (mod 1048576): B = 1654283026 (mod 19327352832), clock 31, endpoint 33160421 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨1654283026, 19327352832⟩, 31, [], 31⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654283026 19327352832 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 89982 (mod 1048576): B = 1658559250 (mod 19327352832), clock 31, endpoint 3694016 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨1658559250, 19327352832⟩, 31, [], 31⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658559250 19327352832 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 89997 (mod 1048576): B = 1658835730 (mod 19327352832), clock 31, endpoint 33251681 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨1658835730, 19327352832⟩, 31, [], 31⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658835730 19327352832 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 90423 (mod 1048576): B = 1666687762 (mod 19327352832), clock 31, endpoint 11136359 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨1666687762, 19327352832⟩, 31, [], 31⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666687762 19327352832 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 90513 (mod 1048576): B = 1668346642 (mod 19327352832), clock 31, endpoint 2708828588 + 31381059609 z. -/
def route439 : Chain :=
  ⟨⟨1668346642, 19327352832⟩, 31, [], 31⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668346642 19327352832 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 90764 (mod 1048576): B = 1672973074 (mod 19327352832), clock 31, endpoint 3726119 + 43046721 z. -/
def route440 : Chain :=
  ⟨⟨1672973074, 19327352832⟩, 31, [], 31⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672973074 19327352832 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 90977 (mod 1048576): B = 1676899090 (mod 19327352832), clock 31, endpoint 100841294 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨1676899090, 19327352832⟩, 31, [], 31⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676899090 19327352832 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 91012 (mod 1048576): B = 1677544210 (mod 19327352832), clock 31, endpoint 11208899 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨1677544210, 19327352832⟩, 31, [], 31⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677544210 19327352832 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 91017 (mod 1048576): B = 1677636370 (mod 19327352832), clock 31, endpoint 100885628 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨1677636370, 19327352832⟩, 31, [], 31⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677636370 19327352832 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 91156 (mod 1048576): B = 1680198418 (mod 19327352832), clock 31, endpoint 33679901 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨1680198418, 19327352832⟩, 31, [], 31⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680198418 19327352832 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 91721 (mod 1048576): B = 1690612498 (mod 19327352832), clock 31, endpoint 101665955 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨1690612498, 19327352832⟩, 31, [], 31⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690612498 19327352832 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 92177 (mod 1048576): B = 1699017490 (mod 19327352832), clock 31, endpoint 102171395 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨1699017490, 19327352832⟩, 31, [], 31⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1699017490 19327352832 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 92592 (mod 1048576): B = 1706666770 (mod 19327352832), clock 31, endpoint 11403488 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨1706666770, 19327352832⟩, 31, [], 31⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706666770 19327352832 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 92729 (mod 1048576): B = 1709191954 (mod 19327352832), clock 31, endpoint 308349722 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨1709191954, 19327352832⟩, 31, [], 31⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709191954 19327352832 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 93841 (mod 1048576): B = 1729688338 (mod 19327352832), clock 31, endpoint 34671935 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨1729688338, 19327352832⟩, 31, [], 31⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729688338 19327352832 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 93940 (mod 1048576): B = 1731513106 (mod 19327352832), clock 31, endpoint 3856502 + 43046721 z. -/
def route450 : Chain :=
  ⟨⟨1731513106, 19327352832⟩, 31, [], 31⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731513106 19327352832 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 94012 (mod 1048576): B = 1732840210 (mod 19327352832), clock 31, endpoint 34735115 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨1732840210, 19327352832⟩, 31, [], 31⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732840210 19327352832 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 94032 (mod 1048576): B = 1733208850 (mod 19327352832), clock 31, endpoint 34742504 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨1733208850, 19327352832⟩, 31, [], 31⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733208850 19327352832 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 94340 (mod 1048576): B = 1738885906 (mod 19327352832), clock 31, endpoint 11618768 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨1738885906, 19327352832⟩, 31, [], 31⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738885906 19327352832 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 94446 (mod 1048576): B = 1740839698 (mod 19327352832), clock 31, endpoint 34895468 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨1740839698, 19327352832⟩, 31, [], 31⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740839698 19327352832 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 94780 (mod 1048576): B = 1746995986 (mod 19327352832), clock 31, endpoint 11672957 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨1746995986, 19327352832⟩, 31, [], 31⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746995986 19327352832 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 95193 (mod 1048576): B = 1754608402 (mod 19327352832), clock 31, endpoint 35171462 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨1754608402, 19327352832⟩, 31, [], 31⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754608402 19327352832 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 95288 (mod 1048576): B = 1756359442 (mod 19327352832), clock 31, endpoint 35206562 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨1756359442, 19327352832⟩, 31, [], 31⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1756359442 19327352832 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 96021 (mod 1048576): B = 1769870098 (mod 19327352832), clock 31, endpoint 106432157 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨1769870098, 19327352832⟩, 31, [], 31⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769870098 19327352832 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 96401 (mod 1048576): B = 1776874258 (mod 19327352832), clock 31, endpoint 106853357 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨1776874258, 19327352832⟩, 31, [], 31⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1776874258 19327352832 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 96417 (mod 1048576): B = 1777169170 (mod 19327352832), clock 31, endpoint 11874566 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨1777169170, 19327352832⟩, 31, [], 31⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777169170 19327352832 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 96487 (mod 1048576): B = 1778459410 (mod 19327352832), clock 31, endpoint 35649560 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨1778459410, 19327352832⟩, 31, [], 31⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778459410 19327352832 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 96790 (mod 1048576): B = 1784044306 (mod 19327352832), clock 31, endpoint 3973502 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨1784044306, 19327352832⟩, 31, [], 31⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784044306 19327352832 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 97097 (mod 1048576): B = 1789702930 (mod 19327352832), clock 31, endpoint 322874444 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨1789702930, 19327352832⟩, 31, [], 31⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789702930 19327352832 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 97133 (mod 1048576): B = 1790366482 (mod 19327352832), clock 31, endpoint 11962748 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨1790366482, 19327352832⟩, 31, [], 31⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790366482 19327352832 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 97201 (mod 1048576): B = 1791619858 (mod 19327352832), clock 31, endpoint 107740091 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨1791619858, 19327352832⟩, 31, [], 31⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791619858 19327352832 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 97525 (mod 1048576): B = 1797591826 (mod 19327352832), clock 31, endpoint 972892964 + 10460353203 z. -/
def route466 : Chain :=
  ⟨⟨1797591826, 19327352832⟩, 31, [], 31⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797591826 19327352832 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 97761 (mod 1048576): B = 1801941778 (mod 19327352832), clock 31, endpoint 36120269 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨1801941778, 19327352832⟩, 31, [], 31⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801941778 19327352832 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 98396 (mod 1048576): B = 1813646098 (mod 19327352832), clock 31, endpoint 12118295 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨1813646098, 19327352832⟩, 31, [], 31⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813646098 19327352832 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 98700 (mod 1048576): B = 1819249426 (mod 19327352832), clock 31, endpoint 12155735 + 129140163 z. -/
def route469 : Chain :=
  ⟨⟨1819249426, 19327352832⟩, 31, [], 31⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819249426 19327352832 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 99189 (mod 1048576): B = 1828262674 (mod 19327352832), clock 31, endpoint 36647876 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨1828262674, 19327352832⟩, 31, [], 31⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828262674 19327352832 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 100341 (mod 1048576): B = 1849496338 (mod 19327352832), clock 31, endpoint 111220526 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨1849496338, 19327352832⟩, 31, [], 31⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849496338 19327352832 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 100361 (mod 1048576): B = 1849864978 (mod 19327352832), clock 31, endpoint 333728081 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨1849864978, 19327352832⟩, 31, [], 31⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849864978 19327352832 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 100652 (mod 1048576): B = 1855228690 (mod 19327352832), clock 31, endpoint 37188416 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨1855228690, 19327352832⟩, 31, [], 31⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855228690 19327352832 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 101225 (mod 1048576): B = 1865790226 (mod 19327352832), clock 31, endpoint 37400123 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨1865790226, 19327352832⟩, 31, [], 31⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865790226 19327352832 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 101390 (mod 1048576): B = 1868831506 (mod 19327352832), clock 31, endpoint 37461086 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨1868831506, 19327352832⟩, 31, [], 31⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868831506 19327352832 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 102020 (mod 1048576): B = 1880443666 (mod 19327352832), clock 31, endpoint 37693856 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨1880443666, 19327352832⟩, 31, [], 31⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880443666 19327352832 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 102068 (mod 1048576): B = 1881328402 (mod 19327352832), clock 31, endpoint 4190177 + 43046721 z. -/
def route477 : Chain :=
  ⟨⟨1881328402, 19327352832⟩, 31, [], 31⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881328402 19327352832 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 102125 (mod 1048576): B = 1882379026 (mod 19327352832), clock 31, endpoint 4192517 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨1882379026, 19327352832⟩, 31, [], 31⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882379026 19327352832 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 102129 (mod 1048576): B = 1882452754 (mod 19327352832), clock 31, endpoint 113202380 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨1882452754, 19327352832⟩, 31, [], 31⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882452754 19327352832 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 102544 (mod 1048576): B = 1890102034 (mod 19327352832), clock 31, endpoint 12629153 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨1890102034, 19327352832⟩, 31, [], 31⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890102034 19327352832 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 102614 (mod 1048576): B = 1891392274 (mod 19327352832), clock 31, endpoint 37913321 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨1891392274, 19327352832⟩, 31, [], 31⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891392274 19327352832 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 102638 (mod 1048576): B = 1891834642 (mod 19327352832), clock 31, endpoint 4213577 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨1891834642, 19327352832⟩, 31, [], 31⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891834642 19327352832 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 102766 (mod 1048576): B = 1894193938 (mod 19327352832), clock 31, endpoint 37969481 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨1894193938, 19327352832⟩, 31, [], 31⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894193938 19327352832 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 103910 (mod 1048576): B = 1915280146 (mod 19327352832), clock 31, endpoint 115176473 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨1915280146, 19327352832⟩, 31, [], 31⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915280146 19327352832 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 104172 (mod 1048576): B = 1920109330 (mod 19327352832), clock 31, endpoint 115466879 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨1920109330, 19327352832⟩, 31, [], 31⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920109330 19327352832 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 104333 (mod 1048576): B = 1923076882 (mod 19327352832), clock 31, endpoint 12849482 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨1923076882, 19327352832⟩, 31, [], 31⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923076882 19327352832 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 104846 (mod 1048576): B = 1932532498 (mod 19327352832), clock 31, endpoint 12912662 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨1932532498, 19327352832⟩, 31, [], 31⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932532498 19327352832 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 105145 (mod 1048576): B = 1938043666 (mod 19327352832), clock 31, endpoint 38848457 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨1938043666, 19327352832⟩, 31, [], 31⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938043666 19327352832 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 105570 (mod 1048576): B = 1945877266 (mod 19327352832), clock 31, endpoint 4333943 + 43046721 z. -/
def route489 : Chain :=
  ⟨⟨1945877266, 19327352832⟩, 31, [], 31⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945877266 19327352832 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 106100 (mod 1048576): B = 1955646226 (mod 19327352832), clock 31, endpoint 13067102 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨1955646226, 19327352832⟩, 31, [], 31⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955646226 19327352832 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 106296 (mod 1048576): B = 1959258898 (mod 19327352832), clock 31, endpoint 117821162 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨1959258898, 19327352832⟩, 31, [], 31⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959258898 19327352832 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 106438 (mod 1048576): B = 1961876242 (mod 19327352832), clock 31, endpoint 39326186 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨1961876242, 19327352832⟩, 31, [], 31⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961876242 19327352832 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 106744 (mod 1048576): B = 1967516434 (mod 19327352832), clock 31, endpoint 354953198 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨1967516434, 19327352832⟩, 31, [], 31⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967516434 19327352832 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 106760 (mod 1048576): B = 1967811346 (mod 19327352832), clock 31, endpoint 39445157 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨1967811346, 19327352832⟩, 31, [], 31⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967811346 19327352832 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 107049 (mod 1048576): B = 1973138194 (mod 19327352832), clock 31, endpoint 355967399 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨1973138194, 19327352832⟩, 31, [], 31⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973138194 19327352832 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 107904 (mod 1048576): B = 1988897554 (mod 19327352832), clock 31, endpoint 39867833 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨1988897554, 19327352832⟩, 31, [], 31⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988897554 19327352832 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 107956 (mod 1048576): B = 1989856018 (mod 19327352832), clock 31, endpoint 13295684 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨1989856018, 19327352832⟩, 31, [], 31⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989856018 19327352832 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 108009 (mod 1048576): B = 1990832914 (mod 19327352832), clock 31, endpoint 119719883 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨1990832914, 19327352832⟩, 31, [], 31⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990832914 19327352832 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 108022 (mod 1048576): B = 1991072530 (mod 19327352832), clock 31, endpoint 13303811 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨1991072530, 19327352832⟩, 31, [], 31⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991072530 19327352832 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 108035 (mod 1048576): B = 1991312146 (mod 19327352832), clock 31, endpoint 119748701 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨1991312146, 19327352832⟩, 31, [], 31⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991312146 19327352832 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 108193 (mod 1048576): B = 1994224402 (mod 19327352832), clock 31, endpoint 13324871 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨1994224402, 19327352832⟩, 31, [], 31⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1994224402 19327352832 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 108770 (mod 1048576): B = 2004859666 (mod 19327352832), clock 31, endpoint 120563390 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨2004859666, 19327352832⟩, 31, [], 31⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004859666 19327352832 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 108780 (mod 1048576): B = 2005043986 (mod 19327352832), clock 31, endpoint 361723421 + 3486784401 z. -/
def route503 : Chain :=
  ⟨⟨2005043986, 19327352832⟩, 31, [], 31⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005043986 19327352832 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 109594 (mod 1048576): B = 2020047634 (mod 19327352832), clock 31, endpoint 40492244 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨2020047634, 19327352832⟩, 31, [], 31⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020047634 19327352832 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 109730 (mod 1048576): B = 2022554386 (mod 19327352832), clock 31, endpoint 40542491 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨2022554386, 19327352832⟩, 31, [], 31⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022554386 19327352832 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 109881 (mod 1048576): B = 2025337618 (mod 19327352832), clock 31, endpoint 121794842 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨2025337618, 19327352832⟩, 31, [], 31⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025337618 19327352832 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 109904 (mod 1048576): B = 2025761554 (mod 19327352832), clock 31, endpoint 121820336 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨2025761554, 19327352832⟩, 31, [], 31⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025761554 19327352832 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 109920 (mod 1048576): B = 2026056466 (mod 19327352832), clock 31, endpoint 40612691 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨2026056466, 19327352832⟩, 31, [], 31⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026056466 19327352832 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 109958 (mod 1048576): B = 2026756882 (mod 19327352832), clock 31, endpoint 40626731 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨2026756882, 19327352832⟩, 31, [], 31⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026756882 19327352832 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 110129 (mod 1048576): B = 2029908754 (mod 19327352832), clock 31, endpoint 40689911 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨2029908754, 19327352832⟩, 31, [], 31⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029908754 19327352832 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 110172 (mod 1048576): B = 2030701330 (mod 19327352832), clock 31, endpoint 13568600 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨2030701330, 19327352832⟩, 31, [], 31⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030701330 19327352832 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 110212 (mod 1048576): B = 2031438610 (mod 19327352832), clock 31, endpoint 4524509 + 43046721 z. -/
def route512 : Chain :=
  ⟨⟨2031438610, 19327352832⟩, 31, [], 31⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031438610 19327352832 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 110574 (mod 1048576): B = 2038110994 (mod 19327352832), clock 31, endpoint 13618109 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨2038110994, 19327352832⟩, 31, [], 31⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038110994 19327352832 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 110580 (mod 1048576): B = 2038221586 (mod 19327352832), clock 31, endpoint 40856543 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨2038221586, 19327352832⟩, 31, [], 31⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038221586 19327352832 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 110688 (mod 1048576): B = 2040212242 (mod 19327352832), clock 31, endpoint 13632149 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨2040212242, 19327352832⟩, 31, [], 31⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040212242 19327352832 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 111156 (mod 1048576): B = 2048838418 (mod 19327352832), clock 31, endpoint 4563263 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨2048838418, 19327352832⟩, 31, [], 31⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048838418 19327352832 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 111652 (mod 1048576): B = 2057980690 (mod 19327352832), clock 31, endpoint 41252618 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨2057980690, 19327352832⟩, 31, [], 31⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2057980690 19327352832 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 111980 (mod 1048576): B = 2064026386 (mod 19327352832), clock 31, endpoint 13791269 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨2064026386, 19327352832⟩, 31, [], 31⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064026386 19327352832 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 112014 (mod 1048576): B = 2064653074 (mod 19327352832), clock 31, endpoint 41386367 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨2064653074, 19327352832⟩, 31, [], 31⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064653074 19327352832 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 112020 (mod 1048576): B = 2064763666 (mod 19327352832), clock 31, endpoint 4598732 + 43046721 z. -/
def route520 : Chain :=
  ⟨⟨2064763666, 19327352832⟩, 31, [], 31⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064763666 19327352832 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 112108 (mod 1048576): B = 2066385682 (mod 19327352832), clock 31, endpoint 41421098 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨2066385682, 19327352832⟩, 31, [], 31⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066385682 19327352832 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 112222 (mod 1048576): B = 2068486930 (mod 19327352832), clock 31, endpoint 41463218 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨2068486930, 19327352832⟩, 31, [], 31⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068486930 19327352832 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 112361 (mod 1048576): B = 2071048978 (mod 19327352832), clock 31, endpoint 124543721 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨2071048978, 19327352832⟩, 31, [], 31⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071048978 19327352832 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 112439 (mod 1048576): B = 2072486674 (mod 19327352832), clock 31, endpoint 13847798 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨2072486674, 19327352832⟩, 31, [], 31⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072486674 19327352832 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 112449 (mod 1048576): B = 2072670994 (mod 19327352832), clock 31, endpoint 373923785 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨2072670994, 19327352832⟩, 31, [], 31⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072670994 19327352832 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 112456 (mod 1048576): B = 2072800018 (mod 19327352832), clock 31, endpoint 124649021 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨2072800018, 19327352832⟩, 31, [], 31⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072800018 19327352832 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 112493 (mod 1048576): B = 2073482002 (mod 19327352832), clock 31, endpoint 13854449 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨2073482002, 19327352832⟩, 31, [], 31⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073482002 19327352832 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 112526 (mod 1048576): B = 2074090258 (mod 19327352832), clock 31, endpoint 41575538 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨2074090258, 19327352832⟩, 31, [], 31⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074090258 19327352832 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 112686 (mod 1048576): B = 2077039378 (mod 19327352832), clock 31, endpoint 13878218 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨2077039378, 19327352832⟩, 31, [], 31⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077039378 19327352832 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 112704 (mod 1048576): B = 2077371154 (mod 19327352832), clock 31, endpoint 4626812 + 43046721 z. -/
def route530 : Chain :=
  ⟨⟨2077371154, 19327352832⟩, 31, [], 31⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077371154 19327352832 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 113082 (mod 1048576): B = 2084338450 (mod 19327352832), clock 31, endpoint 1547444 + 14348907 z. -/
def route531 : Chain :=
  ⟨⟨2084338450, 19327352832⟩, 31, [], 31⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084338450 19327352832 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 113824 (mod 1048576): B = 2098014994 (mod 19327352832), clock 31, endpoint 126165338 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨2098014994, 19327352832⟩, 31, [], 31⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098014994 19327352832 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 113840 (mod 1048576): B = 2098309906 (mod 19327352832), clock 31, endpoint 42061025 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨2098309906, 19327352832⟩, 31, [], 31⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098309906 19327352832 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 113889 (mod 1048576): B = 2099213074 (mod 19327352832), clock 31, endpoint 126237386 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨2099213074, 19327352832⟩, 31, [], 31⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099213074 19327352832 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 114030 (mod 1048576): B = 2101811986 (mod 19327352832), clock 31, endpoint 42131225 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨2101811986, 19327352832⟩, 31, [], 31⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101811986 19327352832 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 114640 (mod 1048576): B = 2113055506 (mod 19327352832), clock 31, endpoint 42356603 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨2113055506, 19327352832⟩, 31, [], 31⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113055506 19327352832 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 114646 (mod 1048576): B = 2113166098 (mod 19327352832), clock 31, endpoint 14119607 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨2113166098, 19327352832⟩, 31, [], 31⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113166098 19327352832 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 114733 (mod 1048576): B = 2114769682 (mod 19327352832), clock 31, endpoint 42390965 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨2114769682, 19327352832⟩, 31, [], 31⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2114769682 19327352832 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 114917 (mod 1048576): B = 2118161170 (mod 19327352832), clock 31, endpoint 127376840 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨2118161170, 19327352832⟩, 31, [], 31⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118161170 19327352832 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 114988 (mod 1048576): B = 2119469842 (mod 19327352832), clock 31, endpoint 14161727 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨2119469842, 19327352832⟩, 31, [], 31⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119469842 19327352832 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 115025 (mod 1048576): B = 2120151826 (mod 19327352832), clock 31, endpoint 127496549 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨2120151826, 19327352832⟩, 31, [], 31⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2120151826 19327352832 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 115624 (mod 1048576): B = 2131192594 (mod 19327352832), clock 31, endpoint 384481475 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨2131192594, 19327352832⟩, 31, [], 31⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131192594 19327352832 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 115697 (mod 1048576): B = 2132538130 (mod 19327352832), clock 31, endpoint 128241407 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨2132538130, 19327352832⟩, 31, [], 31⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132538130 19327352832 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 115702 (mod 1048576): B = 2132630290 (mod 19327352832), clock 31, endpoint 42748985 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨2132630290, 19327352832⟩, 31, [], 31⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132630290 19327352832 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 115807 (mod 1048576): B = 2134565650 (mod 19327352832), clock 31, endpoint 4754198 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨2134565650, 19327352832⟩, 31, [], 31⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134565650 19327352832 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 116109 (mod 1048576): B = 2140132114 (mod 19327352832), clock 31, endpoint 14299787 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨2140132114, 19327352832⟩, 31, [], 31⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140132114 19327352832 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 116357 (mod 1048576): B = 2144703250 (mod 19327352832), clock 31, endpoint 128972963 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨2144703250, 19327352832⟩, 31, [], 31⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144703250 19327352832 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 116648 (mod 1048576): B = 2150066962 (mod 19327352832), clock 31, endpoint 387886538 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨2150066962, 19327352832⟩, 31, [], 31⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2150066962 19327352832 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 116751 (mod 1048576): B = 2151965458 (mod 19327352832), clock 31, endpoint 4792952 + 43046721 z. -/
def route549 : Chain :=
  ⟨⟨2151965458, 19327352832⟩, 31, [], 31⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151965458 19327352832 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 117004 (mod 1048576): B = 2156628754 (mod 19327352832), clock 31, endpoint 4803338 + 43046721 z. -/
def route550 : Chain :=
  ⟨⟨2156628754, 19327352832⟩, 31, [], 31⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156628754 19327352832 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 117252 (mod 1048576): B = 2161199890 (mod 19327352832), clock 31, endpoint 14440556 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨2161199890, 19327352832⟩, 31, [], 31⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161199890 19327352832 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 117856 (mod 1048576): B = 2172332818 (mod 19327352832), clock 31, endpoint 43544828 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨2172332818, 19327352832⟩, 31, [], 31⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172332818 19327352832 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 117987 (mod 1048576): B = 2174747410 (mod 19327352832), clock 31, endpoint 130779686 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨2174747410, 19327352832⟩, 31, [], 31⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174747410 19327352832 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 118159 (mod 1048576): B = 2177917714 (mod 19327352832), clock 31, endpoint 43656779 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨2177917714, 19327352832⟩, 31, [], 31⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177917714 19327352832 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 118732 (mod 1048576): B = 2188479250 (mod 19327352832), clock 31, endpoint 3553347386 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨2188479250, 19327352832⟩, 31, [], 31⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188479250 19327352832 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 119008 (mod 1048576): B = 2193566482 (mod 19327352832), clock 31, endpoint 131911382 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨2193566482, 19327352832⟩, 31, [], 31⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193566482 19327352832 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 119204 (mod 1048576): B = 2197179154 (mod 19327352832), clock 31, endpoint 44042879 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨2197179154, 19327352832⟩, 31, [], 31⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197179154 19327352832 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 119853 (mod 1048576): B = 2209141522 (mod 19327352832), clock 31, endpoint 44282666 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨2209141522, 19327352832⟩, 31, [], 31⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209141522 19327352832 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 119864 (mod 1048576): B = 2209344274 (mod 19327352832), clock 31, endpoint 132860189 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨2209344274, 19327352832⟩, 31, [], 31⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209344274 19327352832 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 120265 (mod 1048576): B = 2216735506 (mod 19327352832), clock 31, endpoint 399913991 + 3486784401 z. -/
def route560 : Chain :=
  ⟨⟨2216735506, 19327352832⟩, 31, [], 31⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216735506 19327352832 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 120597 (mod 1048576): B = 2222854930 (mod 19327352832), clock 31, endpoint 401017979 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨2222854930, 19327352832⟩, 31, [], 31⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222854930 19327352832 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 121577 (mod 1048576): B = 2240918290 (mod 19327352832), clock 31, endpoint 134758910 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨2240918290, 19327352832⟩, 31, [], 31⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2240918290 19327352832 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 121680 (mod 1048576): B = 2242816786 (mod 19327352832), clock 31, endpoint 44957693 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨2242816786, 19327352832⟩, 31, [], 31⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242816786 19327352832 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 121852 (mod 1048576): B = 2245987090 (mod 19327352832), clock 31, endpoint 45021242 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨2245987090, 19327352832⟩, 31, [], 31⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245987090 19327352832 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 122413 (mod 1048576): B = 2256327442 (mod 19327352832), clock 31, endpoint 135685550 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨2256327442, 19327352832⟩, 31, [], 31⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256327442 19327352832 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 122478 (mod 1048576): B = 2257525522 (mod 19327352832), clock 31, endpoint 45252533 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨2257525522, 19327352832⟩, 31, [], 31⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257525522 19327352832 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 122585 (mod 1048576): B = 2259497746 (mod 19327352832), clock 31, endpoint 407628587 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨2259497746, 19327352832⟩, 31, [], 31⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259497746 19327352832 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 123004 (mod 1048576): B = 2267220754 (mod 19327352832), clock 31, endpoint 136340624 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨2267220754, 19327352832⟩, 31, [], 31⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267220754 19327352832 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 123112 (mod 1048576): B = 2269211410 (mod 19327352832), clock 31, endpoint 136460333 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨2269211410, 19327352832⟩, 31, [], 31⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269211410 19327352832 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 123719 (mod 1048576): B = 2280399634 (mod 19327352832), clock 31, endpoint 137133143 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨2280399634, 19327352832⟩, 31, [], 31⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280399634 19327352832 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 123765 (mod 1048576): B = 2281247506 (mod 19327352832), clock 31, endpoint 137184131 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨2281247506, 19327352832⟩, 31, [], 31⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281247506 19327352832 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 123831 (mod 1048576): B = 2282464018 (mod 19327352832), clock 31, endpoint 45752429 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨2282464018, 19327352832⟩, 31, [], 31⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282464018 19327352832 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 123894 (mod 1048576): B = 2283625234 (mod 19327352832), clock 31, endpoint 5086190 + 43046721 z. -/
def route573 : Chain :=
  ⟨⟨2283625234, 19327352832⟩, 31, [], 31⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283625234 19327352832 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 124465 (mod 1048576): B = 2294149906 (mod 19327352832), clock 31, endpoint 15328892 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨2294149906, 19327352832⟩, 31, [], 31⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294149906 19327352832 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 124993 (mod 1048576): B = 2303882002 (mod 19327352832), clock 31, endpoint 415635806 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨2303882002, 19327352832⟩, 31, [], 31⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303882002 19327352832 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 125588 (mod 1048576): B = 2314849042 (mod 19327352832), clock 31, endpoint 5155733 + 43046721 z. -/
def route576 : Chain :=
  ⟨⟨2314849042, 19327352832⟩, 31, [], 31⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314849042 19327352832 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 125715 (mod 1048576): B = 2317189906 (mod 19327352832), clock 31, endpoint 46448516 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨2317189906, 19327352832⟩, 31, [], 31⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317189906 19327352832 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 125719 (mod 1048576): B = 2317263634 (mod 19327352832), clock 31, endpoint 15483332 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨2317263634, 19327352832⟩, 31, [], 31⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317263634 19327352832 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 125801 (mod 1048576): B = 2318775058 (mod 19327352832), clock 31, endpoint 139440872 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨2318775058, 19327352832⟩, 31, [], 31⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318775058 19327352832 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 126065 (mod 1048576): B = 2323641106 (mod 19327352832), clock 31, endpoint 419200481 + 3486784401 z. -/
def route580 : Chain :=
  ⟨⟨2323641106, 19327352832⟩, 31, [], 31⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323641106 19327352832 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 126401 (mod 1048576): B = 2329834258 (mod 19327352832), clock 31, endpoint 420317768 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨2329834258, 19327352832⟩, 31, [], 31⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2329834258 19327352832 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 126444 (mod 1048576): B = 2330626834 (mod 19327352832), clock 31, endpoint 15572621 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨2330626834, 19327352832⟩, 31, [], 31⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330626834 19327352832 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 126705 (mod 1048576): B = 2335437586 (mod 19327352832), clock 31, endpoint 421328648 + 3486784401 z. -/
def route583 : Chain :=
  ⟨⟨2335437586, 19327352832⟩, 31, [], 31⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335437586 19327352832 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 126729 (mod 1048576): B = 2335879954 (mod 19327352832), clock 31, endpoint 421408451 + 3486784401 z. -/
def route584 : Chain :=
  ⟨⟨2335879954, 19327352832⟩, 31, [], 31⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335879954 19327352832 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 126862 (mod 1048576): B = 2338331410 (mod 19327352832), clock 31, endpoint 15624101 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨2338331410, 19327352832⟩, 31, [], 31⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338331410 19327352832 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 126953 (mod 1048576): B = 2340008722 (mod 19327352832), clock 31, endpoint 422153309 + 3486784401 z. -/
def route586 : Chain :=
  ⟨⟨2340008722, 19327352832⟩, 31, [], 31⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340008722 19327352832 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 127057 (mod 1048576): B = 2341925650 (mod 19327352832), clock 31, endpoint 140833046 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨2341925650, 19327352832⟩, 31, [], 31⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341925650 19327352832 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 127617 (mod 1048576): B = 2352247570 (mod 19327352832), clock 31, endpoint 47151254 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨2352247570, 19327352832⟩, 31, [], 31⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352247570 19327352832 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 127736 (mod 1048576): B = 2354440978 (mod 19327352832), clock 31, endpoint 141585662 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨2354440978, 19327352832⟩, 31, [], 31⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354440978 19327352832 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 128236 (mod 1048576): B = 2363656978 (mod 19327352832), clock 31, endpoint 142139873 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨2363656978, 19327352832⟩, 31, [], 31⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363656978 19327352832 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 128260 (mod 1048576): B = 2364099346 (mod 19327352832), clock 31, endpoint 47388827 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨2364099346, 19327352832⟩, 31, [], 31⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364099346 19327352832 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 128366 (mod 1048576): B = 2366053138 (mod 19327352832), clock 31, endpoint 15809330 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨2366053138, 19327352832⟩, 31, [], 31⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366053138 19327352832 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 129012 (mod 1048576): B = 2377960210 (mod 19327352832), clock 31, endpoint 15888890 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨2377960210, 19327352832⟩, 31, [], 31⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377960210 19327352832 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 129033 (mod 1048576): B = 2378347282 (mod 19327352832), clock 31, endpoint 429069842 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨2378347282, 19327352832⟩, 31, [], 31⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378347282 19327352832 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 129064 (mod 1048576): B = 2378918674 (mod 19327352832), clock 31, endpoint 47685881 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨2378918674, 19327352832⟩, 31, [], 31⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378918674 19327352832 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 129144 (mod 1048576): B = 2380393234 (mod 19327352832), clock 31, endpoint 143146316 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨2380393234, 19327352832⟩, 31, [], 31⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380393234 19327352832 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 129634 (mod 1048576): B = 2389424914 (mod 19327352832), clock 31, endpoint 47896481 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨2389424914, 19327352832⟩, 31, [], 31⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389424914 19327352832 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 129863 (mod 1048576): B = 2393645842 (mod 19327352832), clock 31, endpoint 47981090 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨2393645842, 19327352832⟩, 31, [], 31⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393645842 19327352832 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 130057 (mod 1048576): B = 2397221650 (mod 19327352832), clock 31, endpoint 432474905 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨2397221650, 19327352832⟩, 31, [], 31⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397221650 19327352832 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 130068 (mod 1048576): B = 2397424402 (mod 19327352832), clock 31, endpoint 48056834 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨2397424402, 19327352832⟩, 31, [], 31⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397424402 19327352832 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 130116 (mod 1048576): B = 2398309138 (mod 19327352832), clock 31, endpoint 5341619 + 43046721 z. -/
def route601 : Chain :=
  ⟨⟨2398309138, 19327352832⟩, 31, [], 31⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398309138 19327352832 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 130305 (mod 1048576): B = 2401792786 (mod 19327352832), clock 31, endpoint 144433190 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨2401792786, 19327352832⟩, 31, [], 31⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401792786 19327352832 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 130473 (mod 1048576): B = 2404889362 (mod 19327352832), clock 31, endpoint 433858214 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨2404889362, 19327352832⟩, 31, [], 31⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404889362 19327352832 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 130744 (mod 1048576): B = 2409884434 (mod 19327352832), clock 31, endpoint 16102199 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨2409884434, 19327352832⟩, 31, [], 31⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409884434 19327352832 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 130920 (mod 1048576): B = 2413128466 (mod 19327352832), clock 31, endpoint 145114868 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨2413128466, 19327352832⟩, 31, [], 31⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413128466 19327352832 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 131784 (mod 1048576): B = 2429053714 (mod 19327352832), clock 31, endpoint 48690848 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨2429053714, 19327352832⟩, 31, [], 31⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429053714 19327352832 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 131985 (mod 1048576): B = 2432758546 (mod 19327352832), clock 31, endpoint 146295335 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨2432758546, 19327352832⟩, 31, [], 31⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432758546 19327352832 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 132373 (mod 1048576): B = 2439910162 (mod 19327352832), clock 31, endpoint 48908468 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨2439910162, 19327352832⟩, 31, [], 31⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439910162 19327352832 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 132451 (mod 1048576): B = 2441347858 (mod 19327352832), clock 31, endpoint 48937286 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨2441347858, 19327352832⟩, 31, [], 31⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441347858 19327352832 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 132532 (mod 1048576): B = 2442840850 (mod 19327352832), clock 31, endpoint 1813601 + 14348907 z. -/
def route610 : Chain :=
  ⟨⟨2442840850, 19327352832⟩, 31, [], 31⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442840850 19327352832 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 132937 (mod 1048576): B = 2450305810 (mod 19327352832), clock 31, endpoint 147350549 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨2450305810, 19327352832⟩, 31, [], 31⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450305810 19327352832 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 133193 (mod 1048576): B = 2455024402 (mod 19327352832), clock 31, endpoint 49211435 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨2455024402, 19327352832⟩, 31, [], 31⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455024402 19327352832 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 133485 (mod 1048576): B = 2460406546 (mod 19327352832), clock 31, endpoint 1826642 + 14348907 z. -/
def route613 : Chain :=
  ⟨⟨2460406546, 19327352832⟩, 31, [], 31⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460406546 19327352832 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 133651 (mod 1048576): B = 2463466258 (mod 19327352832), clock 31, endpoint 444425879 + 3486784401 z. -/
def route614 : Chain :=
  ⟨⟨2463466258, 19327352832⟩, 31, [], 31⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2463466258 19327352832 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 133728 (mod 1048576): B = 2464885522 (mod 19327352832), clock 31, endpoint 148227308 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨2464885522, 19327352832⟩, 31, [], 31⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464885522 19327352832 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 134094 (mod 1048576): B = 2471631634 (mod 19327352832), clock 31, endpoint 16514777 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨2471631634, 19327352832⟩, 31, [], 31⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471631634 19327352832 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 134189 (mod 1048576): B = 2473382674 (mod 19327352832), clock 31, endpoint 16526477 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨2473382674, 19327352832⟩, 31, [], 31⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473382674 19327352832 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 134208 (mod 1048576): B = 2473732882 (mod 19327352832), clock 31, endpoint 16528817 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨2473732882, 19327352832⟩, 31, [], 31⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473732882 19327352832 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 134396 (mod 1048576): B = 2477198098 (mod 19327352832), clock 31, endpoint 148967732 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨2477198098, 19327352832⟩, 31, [], 31⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2477198098 19327352832 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 134550 (mod 1048576): B = 2480036626 (mod 19327352832), clock 31, endpoint 16570937 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨2480036626, 19327352832⟩, 31, [], 31⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480036626 19327352832 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 134992 (mod 1048576): B = 2488183570 (mod 19327352832), clock 31, endpoint 149628350 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨2488183570, 19327352832⟩, 31, [], 31⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488183570 19327352832 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 135028 (mod 1048576): B = 2488847122 (mod 19327352832), clock 31, endpoint 149668256 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨2488847122, 19327352832⟩, 31, [], 31⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488847122 19327352832 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 135096 (mod 1048576): B = 2490100498 (mod 19327352832), clock 31, endpoint 49914542 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨2490100498, 19327352832⟩, 31, [], 31⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2490100498 19327352832 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 135610 (mod 1048576): B = 2499574546 (mod 19327352832), clock 31, endpoint 1855721 + 14348907 z. -/
def route624 : Chain :=
  ⟨⟨2499574546, 19327352832⟩, 31, [], 31⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499574546 19327352832 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 136228 (mod 1048576): B = 2510965522 (mod 19327352832), clock 31, endpoint 150998357 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨2510965522, 19327352832⟩, 31, [], 31⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510965522 19327352832 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 136316 (mod 1048576): B = 2512587538 (mod 19327352832), clock 31, endpoint 151095896 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨2512587538, 19327352832⟩, 31, [], 31⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512587538 19327352832 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 136452 (mod 1048576): B = 2515094290 (mod 19327352832), clock 31, endpoint 5601728 + 43046721 z. -/
def route627 : Chain :=
  ⟨⟨2515094290, 19327352832⟩, 31, [], 31⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2515094290 19327352832 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 136905 (mod 1048576): B = 2523443986 (mod 19327352832), clock 31, endpoint 455246264 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨2523443986, 19327352832⟩, 31, [], 31⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2523443986 19327352832 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 137396 (mod 1048576): B = 2532494098 (mod 19327352832), clock 31, endpoint 5640482 + 43046721 z. -/
def route629 : Chain :=
  ⟨⟨2532494098, 19327352832⟩, 31, [], 31⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532494098 19327352832 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 137627 (mod 1048576): B = 2536751890 (mod 19327352832), clock 31, endpoint 50849678 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨2536751890, 19327352832⟩, 31, [], 31⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2536751890 19327352832 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 137690 (mod 1048576): B = 2537913106 (mod 19327352832), clock 31, endpoint 5652551 + 43046721 z. -/
def route631 : Chain :=
  ⟨⟨2537913106, 19327352832⟩, 31, [], 31⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537913106 19327352832 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 137760 (mod 1048576): B = 2539203346 (mod 19327352832), clock 31, endpoint 50898818 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨2539203346, 19327352832⟩, 31, [], 31⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539203346 19327352832 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 137808 (mod 1048576): B = 2540088082 (mod 19327352832), clock 31, endpoint 152749658 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨2540088082, 19327352832⟩, 31, [], 31⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540088082 19327352832 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 138260 (mod 1048576): B = 2548419346 (mod 19327352832), clock 31, endpoint 5675951 + 43046721 z. -/
def route634 : Chain :=
  ⟨⟨2548419346, 19327352832⟩, 31, [], 31⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548419346 19327352832 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 138337 (mod 1048576): B = 2549838610 (mod 19327352832), clock 31, endpoint 17037335 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨2549838610, 19327352832⟩, 31, [], 31⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549838610 19327352832 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 138424 (mod 1048576): B = 2551442194 (mod 19327352832), clock 31, endpoint 51144149 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨2551442194, 19327352832⟩, 31, [], 31⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551442194 19327352832 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 138481 (mod 1048576): B = 2552492818 (mod 19327352832), clock 31, endpoint 51165209 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨2552492818, 19327352832⟩, 31, [], 31⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552492818 19327352832 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 138692 (mod 1048576): B = 2556381970 (mod 19327352832), clock 31, endpoint 17081057 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨2556381970, 19327352832⟩, 31, [], 31⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2556381970 19327352832 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 138733 (mod 1048576): B = 2557137682 (mod 19327352832), clock 31, endpoint 17086106 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨2557137682, 19327352832⟩, 31, [], 31⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557137682 19327352832 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 138817 (mod 1048576): B = 2558685970 (mod 19327352832), clock 31, endpoint 153868052 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨2558685970, 19327352832⟩, 31, [], 31⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558685970 19327352832 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 138997 (mod 1048576): B = 2562003730 (mod 19327352832), clock 31, endpoint 51355856 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨2562003730, 19327352832⟩, 31, [], 31⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2562003730 19327352832 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 139422 (mod 1048576): B = 2569837330 (mod 19327352832), clock 31, endpoint 1907885 + 14348907 z. -/
def route642 : Chain :=
  ⟨⟨2569837330, 19327352832⟩, 31, [], 31⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2569837330 19327352832 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 139769 (mod 1048576): B = 2576233234 (mod 19327352832), clock 31, endpoint 1394309396 + 10460353203 z. -/
def route643 : Chain :=
  ⟨⟨2576233234, 19327352832⟩, 31, [], 31⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576233234 19327352832 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 139872 (mod 1048576): B = 2578131730 (mod 19327352832), clock 31, endpoint 51679145 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨2578131730, 19327352832⟩, 31, [], 31⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578131730 19327352832 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 140240 (mod 1048576): B = 2584914706 (mod 19327352832), clock 31, endpoint 17271704 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨2584914706, 19327352832⟩, 31, [], 31⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584914706 19327352832 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 141177 (mod 1048576): B = 2602185490 (mod 19327352832), clock 31, endpoint 1408355282 + 10460353203 z. -/
def route646 : Chain :=
  ⟨⟨2602185490, 19327352832⟩, 31, [], 31⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2602185490 19327352832 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 141679 (mod 1048576): B = 2611438354 (mod 19327352832), clock 31, endpoint 52346783 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨2611438354, 19327352832⟩, 31, [], 31⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611438354 19327352832 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 141832 (mod 1048576): B = 2614258450 (mod 19327352832), clock 31, endpoint 52403312 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨2614258450, 19327352832⟩, 31, [], 31⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614258450 19327352832 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 141880 (mod 1048576): B = 2615143186 (mod 19327352832), clock 31, endpoint 157263140 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨2615143186, 19327352832⟩, 31, [], 31⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615143186 19327352832 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 142889 (mod 1048576): B = 2633741074 (mod 19327352832), clock 31, endpoint 158381534 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨2633741074, 19327352832⟩, 31, [], 31⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633741074 19327352832 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 142908 (mod 1048576): B = 2634091282 (mod 19327352832), clock 31, endpoint 158402594 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨2634091282, 19327352832⟩, 31, [], 31⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634091282 19327352832 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 143016 (mod 1048576): B = 2636081938 (mod 19327352832), clock 31, endpoint 158522303 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨2636081938, 19327352832⟩, 31, [], 31⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636081938 19327352832 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 143145 (mod 1048576): B = 2638459666 (mod 19327352832), clock 31, endpoint 52888430 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨2638459666, 19327352832⟩, 31, [], 31⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638459666 19327352832 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 143204 (mod 1048576): B = 2639547154 (mod 19327352832), clock 31, endpoint 17636744 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨2639547154, 19327352832⟩, 31, [], 31⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639547154 19327352832 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 143449 (mod 1048576): B = 2644062994 (mod 19327352832), clock 31, endpoint 53000750 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨2644062994, 19327352832⟩, 31, [], 31⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644062994 19327352832 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 143644 (mod 1048576): B = 2647657234 (mod 19327352832), clock 31, endpoint 17690933 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨2647657234, 19327352832⟩, 31, [], 31⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2647657234 19327352832 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 143697 (mod 1048576): B = 2648634130 (mod 19327352832), clock 31, endpoint 53092379 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨2648634130, 19327352832⟩, 31, [], 31⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648634130 19327352832 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 143905 (mod 1048576): B = 2652467986 (mod 19327352832), clock 31, endpoint 53169230 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨2652467986, 19327352832⟩, 31, [], 31⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652467986 19327352832 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 143916 (mod 1048576): B = 2652670738 (mod 19327352832), clock 31, endpoint 159519881 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨2652670738, 19327352832⟩, 31, [], 31⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652670738 19327352832 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 144160 (mod 1048576): B = 2657168146 (mod 19327352832), clock 31, endpoint 17754482 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨2657168146, 19327352832⟩, 31, [], 31⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657168146 19327352832 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 144232 (mod 1048576): B = 2658495250 (mod 19327352832), clock 31, endpoint 159870140 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨2658495250, 19327352832⟩, 31, [], 31⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2658495250 19327352832 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 144437 (mod 1048576): B = 2662273810 (mod 19327352832), clock 31, endpoint 160097366 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨2662273810, 19327352832⟩, 31, [], 31⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2662273810 19327352832 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 144556 (mod 1048576): B = 2664467218 (mod 19327352832), clock 31, endpoint 17803253 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨2664467218, 19327352832⟩, 31, [], 31⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664467218 19327352832 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 144670 (mod 1048576): B = 2666568466 (mod 19327352832), clock 31, endpoint 17817293 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨2666568466, 19327352832⟩, 31, [], 31⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666568466 19327352832 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 144673 (mod 1048576): B = 2666623762 (mod 19327352832), clock 31, endpoint 17817662 + 129140163 z. -/
def route665 : Chain :=
  ⟨⟨2666623762, 19327352832⟩, 31, [], 31⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666623762 19327352832 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 144730 (mod 1048576): B = 2667674386 (mod 19327352832), clock 31, endpoint 17824682 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨2667674386, 19327352832⟩, 31, [], 31⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667674386 19327352832 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 144760 (mod 1048576): B = 2668227346 (mod 19327352832), clock 31, endpoint 53485130 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨2668227346, 19327352832⟩, 31, [], 31⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668227346 19327352832 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 144773 (mod 1048576): B = 2668466962 (mod 19327352832), clock 31, endpoint 160469795 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨2668466962, 19327352832⟩, 31, [], 31⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668466962 19327352832 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 144849 (mod 1048576): B = 2669867794 (mod 19327352832), clock 31, endpoint 160554035 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨2669867794, 19327352832⟩, 31, [], 31⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669867794 19327352832 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 144915 (mod 1048576): B = 2671084306 (mod 19327352832), clock 31, endpoint 53542397 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨2671084306, 19327352832⟩, 31, [], 31⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2671084306 19327352832 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 145097 (mod 1048576): B = 2674438930 (mod 19327352832), clock 31, endpoint 1447460300 + 10460353203 z. -/
def route671 : Chain :=
  ⟨⟨2674438930, 19327352832⟩, 31, [], 31⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674438930 19327352832 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 145980 (mod 1048576): B = 2690714386 (mod 19327352832), clock 31, endpoint 53935886 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨2690714386, 19327352832⟩, 31, [], 31⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690714386 19327352832 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 146137 (mod 1048576): B = 2693608210 (mod 19327352832), clock 31, endpoint 161981678 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨2693608210, 19327352832⟩, 31, [], 31⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693608210 19327352832 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 146569 (mod 1048576): B = 2701570834 (mod 19327352832), clock 31, endpoint 487381544 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨2701570834, 19327352832⟩, 31, [], 31⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2701570834 19327352832 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 146633 (mod 1048576): B = 2702750482 (mod 19327352832), clock 31, endpoint 487594361 + 3486784401 z. -/
def route675 : Chain :=
  ⟨⟨2702750482, 19327352832⟩, 31, [], 31⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2702750482 19327352832 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 146780 (mod 1048576): B = 2705459986 (mod 19327352832), clock 31, endpoint 488083178 + 3486784401 z. -/
def route676 : Chain :=
  ⟨⟨2705459986, 19327352832⟩, 31, [], 31⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705459986 19327352832 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 146820 (mod 1048576): B = 2706197266 (mod 19327352832), clock 31, endpoint 18082082 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨2706197266, 19327352832⟩, 31, [], 31⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706197266 19327352832 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 146860 (mod 1048576): B = 2706934546 (mod 19327352832), clock 31, endpoint 6029003 + 43046721 z. -/
def route678 : Chain :=
  ⟨⟨2706934546, 19327352832⟩, 31, [], 31⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706934546 19327352832 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 146910 (mod 1048576): B = 2707856146 (mod 19327352832), clock 31, endpoint 54279497 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨2707856146, 19327352832⟩, 31, [], 31⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707856146 19327352832 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 146961 (mod 1048576): B = 2708796178 (mod 19327352832), clock 31, endpoint 162895016 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨2708796178, 19327352832⟩, 31, [], 31⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708796178 19327352832 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 147065 (mod 1048576): B = 2710713106 (mod 19327352832), clock 31, endpoint 54336764 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨2710713106, 19327352832⟩, 31, [], 31⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2710713106 19327352832 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 147388 (mod 1048576): B = 2716666642 (mod 19327352832), clock 31, endpoint 54456104 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨2716666642, 19327352832⟩, 31, [], 31⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716666642 19327352832 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 147731 (mod 1048576): B = 2722988818 (mod 19327352832), clock 31, endpoint 54582833 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨2722988818, 19327352832⟩, 31, [], 31⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722988818 19327352832 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 147817 (mod 1048576): B = 2724573970 (mod 19327352832), clock 31, endpoint 163843823 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨2724573970, 19327352832⟩, 31, [], 31⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724573970 19327352832 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 148118 (mod 1048576): B = 2730122002 (mod 19327352832), clock 31, endpoint 18241940 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨2730122002, 19327352832⟩, 31, [], 31⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2730122002 19327352832 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 148232 (mod 1048576): B = 2732223250 (mod 19327352832), clock 31, endpoint 18255980 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨2732223250, 19327352832⟩, 31, [], 31⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732223250 19327352832 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 148574 (mod 1048576): B = 2738526994 (mod 19327352832), clock 31, endpoint 18298100 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨2738526994, 19327352832⟩, 31, [], 31⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738526994 19327352832 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 148937 (mod 1048576): B = 2745217810 (mod 19327352832), clock 31, endpoint 495255752 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨2745217810, 19327352832⟩, 31, [], 31⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745217810 19327352832 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 148953 (mod 1048576): B = 2745512722 (mod 19327352832), clock 31, endpoint 165102986 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨2745512722, 19327352832⟩, 31, [], 31⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745512722 19327352832 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 148968 (mod 1048576): B = 2745789202 (mod 19327352832), clock 31, endpoint 55039871 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨2745789202, 19327352832⟩, 31, [], 31⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745789202 19327352832 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 149068 (mod 1048576): B = 2747632402 (mod 19327352832), clock 31, endpoint 18358940 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨2747632402, 19327352832⟩, 31, [], 31⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2747632402 19327352832 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 149500 (mod 1048576): B = 2755595026 (mod 19327352832), clock 31, endpoint 55236431 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨2755595026, 19327352832⟩, 31, [], 31⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2755595026 19327352832 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 149581 (mod 1048576): B = 2757088018 (mod 19327352832), clock 31, endpoint 18422120 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨2757088018, 19327352832⟩, 31, [], 31⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757088018 19327352832 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 149595 (mod 1048576): B = 2757346066 (mod 19327352832), clock 31, endpoint 55271531 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨2757346066, 19327352832⟩, 31, [], 31⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757346066 19327352832 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 149880 (mod 1048576): B = 2762599186 (mod 19327352832), clock 31, endpoint 55376831 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨2762599186, 19327352832⟩, 31, [], 31⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762599186 19327352832 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 149956 (mod 1048576): B = 2764000018 (mod 19327352832), clock 31, endpoint 498644201 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨2764000018, 19327352832⟩, 31, [], 31⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764000018 19327352832 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 150005 (mod 1048576): B = 2764903186 (mod 19327352832), clock 31, endpoint 166269044 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨2764903186, 19327352832⟩, 31, [], 31⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764903186 19327352832 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 150133 (mod 1048576): B = 2767262482 (mod 19327352832), clock 31, endpoint 166410920 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨2767262482, 19327352832⟩, 31, [], 31⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767262482 19327352832 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 150134 (mod 1048576): B = 2767280914 (mod 19327352832), clock 31, endpoint 6163409 + 43046721 z. -/
def route699 : Chain :=
  ⟨⟨2767280914, 19327352832⟩, 31, [], 31⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767280914 19327352832 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 150607 (mod 1048576): B = 2775999250 (mod 19327352832), clock 31, endpoint 18548480 + 129140163 z. -/
def route700 : Chain :=
  ⟨⟨2775999250, 19327352832⟩, 31, [], 31⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775999250 19327352832 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 150689 (mod 1048576): B = 2777510674 (mod 19327352832), clock 31, endpoint 167027204 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨2777510674, 19327352832⟩, 31, [], 31⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777510674 19327352832 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 151636 (mod 1048576): B = 2794965778 (mod 19327352832), clock 31, endpoint 2075024 + 14348907 z. -/
def route702 : Chain :=
  ⟨⟨2794965778, 19327352832⟩, 31, [], 31⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2794965778 19327352832 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 151688 (mod 1048576): B = 2795924242 (mod 19327352832), clock 31, endpoint 56044838 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨2795924242, 19327352832⟩, 31, [], 31⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2795924242 19327352832 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 151718 (mod 1048576): B = 2796477202 (mod 19327352832), clock 31, endpoint 168167765 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨2796477202, 19327352832⟩, 31, [], 31⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796477202 19327352832 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 151745 (mod 1048576): B = 2796974866 (mod 19327352832), clock 31, endpoint 56065898 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨2796974866, 19327352832⟩, 31, [], 31⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796974866 19327352832 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 152030 (mod 1048576): B = 2802227986 (mod 19327352832), clock 31, endpoint 56171198 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨2802227986, 19327352832⟩, 31, [], 31⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2802227986 19327352832 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 152169 (mod 1048576): B = 2804790034 (mod 19327352832), clock 31, endpoint 168667661 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨2804790034, 19327352832⟩, 31, [], 31⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804790034 19327352832 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 152244 (mod 1048576): B = 2806172434 (mod 19327352832), clock 31, endpoint 18750089 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨2806172434, 19327352832⟩, 31, [], 31⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806172434 19327352832 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 152329 (mod 1048576): B = 2807739154 (mod 19327352832), clock 31, endpoint 506535023 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨2807739154, 19327352832⟩, 31, [], 31⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807739154 19327352832 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 152412 (mod 1048576): B = 2809269010 (mod 19327352832), clock 31, endpoint 56312336 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨2809269010, 19327352832⟩, 31, [], 31⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809269010 19327352832 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 152668 (mod 1048576): B = 2813987602 (mod 19327352832), clock 31, endpoint 169220765 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨2813987602, 19327352832⟩, 31, [], 31⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813987602 19327352832 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 152717 (mod 1048576): B = 2814890770 (mod 19327352832), clock 31, endpoint 507825227 + 3486784401 z. -/
def route712 : Chain :=
  ⟨⟨2814890770, 19327352832⟩, 31, [], 31⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814890770 19327352832 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 152760 (mod 1048576): B = 2815683346 (mod 19327352832), clock 31, endpoint 18813638 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨2815683346, 19327352832⟩, 31, [], 31⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815683346 19327352832 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 152869 (mod 1048576): B = 2817692434 (mod 19327352832), clock 31, endpoint 56481185 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨2817692434, 19327352832⟩, 31, [], 31⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817692434 19327352832 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 152968 (mod 1048576): B = 2819517202 (mod 19327352832), clock 31, endpoint 169553288 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨2819517202, 19327352832⟩, 31, [], 31⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819517202 19327352832 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 153553 (mod 1048576): B = 2830299922 (mod 19327352832), clock 31, endpoint 56733905 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨2830299922, 19327352832⟩, 31, [], 31⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2830299922 19327352832 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 153652 (mod 1048576): B = 2832124690 (mod 19327352832), clock 31, endpoint 6307832 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨2832124690, 19327352832⟩, 31, [], 31⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832124690 19327352832 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 153697 (mod 1048576): B = 2832954130 (mod 19327352832), clock 31, endpoint 170361326 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨2832954130, 19327352832⟩, 31, [], 31⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832954130 19327352832 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 153744 (mod 1048576): B = 2833820434 (mod 19327352832), clock 31, endpoint 56804474 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨2833820434, 19327352832⟩, 31, [], 31⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833820434 19327352832 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 153966 (mod 1048576): B = 2837912338 (mod 19327352832), clock 31, endpoint 56886497 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨2837912338, 19327352832⟩, 31, [], 31⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837912338 19327352832 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 153972 (mod 1048576): B = 2838022930 (mod 19327352832), clock 31, endpoint 56888714 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨2838022930, 19327352832⟩, 31, [], 31⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838022930 19327352832 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 154217 (mod 1048576): B = 2842538770 (mod 19327352832), clock 31, endpoint 512813108 + 3486784401 z. -/
def route722 : Chain :=
  ⟨⟨2842538770, 19327352832⟩, 31, [], 31⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842538770 19327352832 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 154248 (mod 1048576): B = 2843110162 (mod 19327352832), clock 31, endpoint 170972066 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨2843110162, 19327352832⟩, 31, [], 31⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843110162 19327352832 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 154256 (mod 1048576): B = 2843257618 (mod 19327352832), clock 31, endpoint 56993645 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨2843257618, 19327352832⟩, 31, [], 31⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843257618 19327352832 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 154484 (mod 1048576): B = 2847460114 (mod 19327352832), clock 31, endpoint 57077885 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨2847460114, 19327352832⟩, 31, [], 31⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847460114 19327352832 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 154511 (mod 1048576): B = 2847957778 (mod 19327352832), clock 31, endpoint 19029287 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨2847957778, 19327352832⟩, 31, [], 31⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847957778 19327352832 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 154568 (mod 1048576): B = 2849008402 (mod 19327352832), clock 31, endpoint 19036307 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨2849008402, 19327352832⟩, 31, [], 31⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849008402 19327352832 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 154744 (mod 1048576): B = 2852252434 (mod 19327352832), clock 31, endpoint 171521840 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨2852252434, 19327352832⟩, 31, [], 31⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852252434 19327352832 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 155057 (mod 1048576): B = 2858021650 (mod 19327352832), clock 31, endpoint 57289592 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨2858021650, 19327352832⟩, 31, [], 31⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858021650 19327352832 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 155217 (mod 1048576): B = 2860970770 (mod 19327352832), clock 31, endpoint 516138365 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨2860970770, 19327352832⟩, 31, [], 31⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860970770 19327352832 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 155459 (mod 1048576): B = 2865431314 (mod 19327352832), clock 31, endpoint 172314359 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨2865431314, 19327352832⟩, 31, [], 31⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865431314 19327352832 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 155501 (mod 1048576): B = 2866205458 (mod 19327352832), clock 31, endpoint 6383738 + 43046721 z. -/
def route732 : Chain :=
  ⟨⟨2866205458, 19327352832⟩, 31, [], 31⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866205458 19327352832 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 155505 (mod 1048576): B = 2866279186 (mod 19327352832), clock 31, endpoint 172365347 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨2866279186, 19327352832⟩, 31, [], 31⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866279186 19327352832 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 155676 (mod 1048576): B = 2869431058 (mod 19327352832), clock 31, endpoint 172554887 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨2869431058, 19327352832⟩, 31, [], 31⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869431058 19327352832 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 155790 (mod 1048576): B = 2871532306 (mod 19327352832), clock 31, endpoint 172681247 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨2871532306, 19327352832⟩, 31, [], 31⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871532306 19327352832 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 156384 (mod 1048576): B = 2882480914 (mod 19327352832), clock 31, endpoint 520018940 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨2882480914, 19327352832⟩, 31, [], 31⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882480914 19327352832 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 156561 (mod 1048576): B = 2885743378 (mod 19327352832), clock 31, endpoint 520607513 + 3486784401 z. -/
def route737 : Chain :=
  ⟨⟨2885743378, 19327352832⟩, 31, [], 31⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885743378 19327352832 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 156585 (mod 1048576): B = 2886185746 (mod 19327352832), clock 31, endpoint 520687316 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨2886185746, 19327352832⟩, 31, [], 31⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2886185746 19327352832 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 157734 (mod 1048576): B = 2907364114 (mod 19327352832), clock 31, endpoint 58278671 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨2907364114, 19327352832⟩, 31, [], 31⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907364114 19327352832 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 157822 (mod 1048576): B = 2908986130 (mod 19327352832), clock 31, endpoint 6479021 + 43046721 z. -/
def route740 : Chain :=
  ⟨⟨2908986130, 19327352832⟩, 31, [], 31⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908986130 19327352832 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 158051 (mod 1048576): B = 2913207058 (mod 19327352832), clock 31, endpoint 19465265 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨2913207058, 19327352832⟩, 31, [], 31⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913207058 19327352832 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 158325 (mod 1048576): B = 2918257426 (mod 19327352832), clock 31, endpoint 526473263 + 3486784401 z. -/
def route742 : Chain :=
  ⟨⟨2918257426, 19327352832⟩, 31, [], 31⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918257426 19327352832 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 158349 (mod 1048576): B = 2918699794 (mod 19327352832), clock 31, endpoint 58505897 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨2918699794, 19327352832⟩, 31, [], 31⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918699794 19327352832 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 158605 (mod 1048576): B = 2923418386 (mod 19327352832), clock 31, endpoint 175801448 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨2923418386, 19327352832⟩, 31, [], 31⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2923418386 19327352832 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 158905 (mod 1048576): B = 2928947986 (mod 19327352832), clock 31, endpoint 176133971 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨2928947986, 19327352832⟩, 31, [], 31⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928947986 19327352832 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 159076 (mod 1048576): B = 2932099858 (mod 19327352832), clock 31, endpoint 6530501 + 43046721 z. -/
def route746 : Chain :=
  ⟨⟨2932099858, 19327352832⟩, 31, [], 31⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932099858 19327352832 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 159508 (mod 1048576): B = 2940062482 (mod 19327352832), clock 31, endpoint 19644707 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨2940062482, 19327352832⟩, 31, [], 31⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940062482 19327352832 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 159861 (mod 1048576): B = 2946568978 (mod 19327352832), clock 31, endpoint 177193619 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨2946568978, 19327352832⟩, 31, [], 31⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2946568978 19327352832 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 159935 (mod 1048576): B = 2947932946 (mod 19327352832), clock 31, endpoint 19697294 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨2947932946, 19327352832⟩, 31, [], 31⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2947932946 19327352832 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 160542 (mod 1048576): B = 2959121170 (mod 19327352832), clock 31, endpoint 6590684 + 43046721 z. -/
def route750 : Chain :=
  ⟨⟨2959121170, 19327352832⟩, 31, [], 31⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2959121170 19327352832 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 160600 (mod 1048576): B = 2960190226 (mod 19327352832), clock 31, endpoint 19779194 + 129140163 z. -/
def route751 : Chain :=
  ⟨⟨2960190226, 19327352832⟩, 31, [], 31⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960190226 19327352832 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 160776 (mod 1048576): B = 2963434258 (mod 19327352832), clock 31, endpoint 178207823 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨2963434258, 19327352832⟩, 31, [], 31⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2963434258 19327352832 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 161390 (mod 1048576): B = 2974751506 (mod 19327352832), clock 31, endpoint 59629466 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨2974751506, 19327352832⟩, 31, [], 31⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2974751506 19327352832 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 161534 (mod 1048576): B = 2977405714 (mod 19327352832), clock 31, endpoint 6631409 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨2977405714, 19327352832⟩, 31, [], 31⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2977405714 19327352832 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 161613 (mod 1048576): B = 2978861842 (mod 19327352832), clock 31, endpoint 179135570 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨2978861842, 19327352832⟩, 31, [], 31⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978861842 19327352832 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 161806 (mod 1048576): B = 2982419218 (mod 19327352832), clock 31, endpoint 59783165 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨2982419218, 19327352832⟩, 31, [], 31⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982419218 19327352832 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 162203 (mod 1048576): B = 2989736722 (mod 19327352832), clock 31, endpoint 179789537 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨2989736722, 19327352832⟩, 31, [], 31⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989736722 19327352832 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 162782 (mod 1048576): B = 3000408850 (mod 19327352832), clock 31, endpoint 20047925 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨3000408850, 19327352832⟩, 31, [], 31⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000408850 19327352832 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 162793 (mod 1048576): B = 3000611602 (mod 19327352832), clock 31, endpoint 180443504 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨3000611602, 19327352832⟩, 31, [], 31⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000611602 19327352832 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 162812 (mod 1048576): B = 3000961810 (mod 19327352832), clock 31, endpoint 180464564 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨3000961810, 19327352832⟩, 31, [], 31⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000961810 19327352832 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 163049 (mod 1048576): B = 3005330194 (mod 19327352832), clock 31, endpoint 60242420 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨3005330194, 19327352832⟩, 31, [], 31⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005330194 19327352832 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 163162 (mod 1048576): B = 3007413010 (mod 19327352832), clock 31, endpoint 60284171 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨3007413010, 19327352832⟩, 31, [], 31⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3007413010 19327352832 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 163516 (mod 1048576): B = 3013937938 (mod 19327352832), clock 31, endpoint 1631204021 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨3013937938, 19327352832⟩, 31, [], 31⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013937938 19327352832 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 163573 (mod 1048576): B = 3014988562 (mod 19327352832), clock 31, endpoint 181308071 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨3014988562, 19327352832⟩, 31, [], 31⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3014988562 19327352832 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 163639 (mod 1048576): B = 3016205074 (mod 19327352832), clock 31, endpoint 60460409 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨3016205074, 19327352832⟩, 31, [], 31⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3016205074 19327352832 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 163759 (mod 1048576): B = 3018416914 (mod 19327352832), clock 31, endpoint 6722750 + 43046721 z. -/
def route766 : Chain :=
  ⟨⟨3018416914, 19327352832⟩, 31, [], 31⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018416914 19327352832 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 163820 (mod 1048576): B = 3019541266 (mod 19327352832), clock 31, endpoint 181581851 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨3019541266, 19327352832⟩, 31, [], 31⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019541266 19327352832 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 163828 (mod 1048576): B = 3019688722 (mod 19327352832), clock 31, endpoint 60530240 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨3019688722, 19327352832⟩, 31, [], 31⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019688722 19327352832 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 164007 (mod 1048576): B = 3022988050 (mod 19327352832), clock 31, endpoint 20198792 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨3022988050, 19327352832⟩, 31, [], 31⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3022988050 19327352832 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 164118 (mod 1048576): B = 3025034002 (mod 19327352832), clock 31, endpoint 20212463 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨3025034002, 19327352832⟩, 31, [], 31⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025034002 19327352832 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 164151 (mod 1048576): B = 3025642258 (mod 19327352832), clock 31, endpoint 60649580 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨3025642258, 19327352832⟩, 31, [], 31⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025642258 19327352832 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 164216 (mod 1048576): B = 3026840338 (mod 19327352832), clock 31, endpoint 20224532 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨3026840338, 19327352832⟩, 31, [], 31⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026840338 19327352832 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 164406 (mod 1048576): B = 3030342418 (mod 19327352832), clock 31, endpoint 20247932 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨3030342418, 19327352832⟩, 31, [], 31⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3030342418 19327352832 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 164589 (mod 1048576): B = 3033715474 (mod 19327352832), clock 31, endpoint 6756824 + 43046721 z. -/
def route774 : Chain :=
  ⟨⟨3033715474, 19327352832⟩, 31, [], 31⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3033715474 19327352832 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 164601 (mod 1048576): B = 3033936658 (mod 19327352832), clock 31, endpoint 182447525 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨3033936658, 19327352832⟩, 31, [], 31⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3033936658 19327352832 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 164791 (mod 1048576): B = 3037438738 (mod 19327352832), clock 31, endpoint 182658125 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨3037438738, 19327352832⟩, 31, [], 31⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037438738 19327352832 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 164801 (mod 1048576): B = 3037623058 (mod 19327352832), clock 31, endpoint 548007626 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨3037623058, 19327352832⟩, 31, [], 31⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037623058 19327352832 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 164932 (mod 1048576): B = 3040037650 (mod 19327352832), clock 31, endpoint 20312714 + 129140163 z. -/
def route778 : Chain :=
  ⟨⟨3040037650, 19327352832⟩, 31, [], 31⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040037650 19327352832 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 165457 (mod 1048576): B = 3049714450 (mod 19327352832), clock 31, endpoint 183396332 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨3049714450, 19327352832⟩, 31, [], 31⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049714450 19327352832 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 165489 (mod 1048576): B = 3050304274 (mod 19327352832), clock 31, endpoint 183431801 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨3050304274, 19327352832⟩, 31, [], 31⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050304274 19327352832 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 165504 (mod 1048576): B = 3050580754 (mod 19327352832), clock 31, endpoint 61149476 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨3050580754, 19327352832⟩, 31, [], 31⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050580754 19327352832 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 165628 (mod 1048576): B = 3052866322 (mod 19327352832), clock 31, endpoint 183585872 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨3052866322, 19327352832⟩, 31, [], 31⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3052866322 19327352832 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 165655 (mod 1048576): B = 3053363986 (mod 19327352832), clock 31, endpoint 61205267 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨3053363986, 19327352832⟩, 31, [], 31⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053363986 19327352832 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 165713 (mod 1048576): B = 3054433042 (mod 19327352832), clock 31, endpoint 61226696 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨3054433042, 19327352832⟩, 31, [], 31⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054433042 19327352832 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 165846 (mod 1048576): B = 3056884498 (mod 19327352832), clock 31, endpoint 61275836 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨3056884498, 19327352832⟩, 31, [], 31⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056884498 19327352832 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 165873 (mod 1048576): B = 3057382162 (mod 19327352832), clock 31, endpoint 551572301 + 3486784401 z. -/
def route786 : Chain :=
  ⟨⟨3057382162, 19327352832⟩, 31, [], 31⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057382162 19327352832 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 166366 (mod 1048576): B = 3066469138 (mod 19327352832), clock 31, endpoint 20489321 + 129140163 z. -/
def route787 : Chain :=
  ⟨⟨3066469138, 19327352832⟩, 31, [], 31⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066469138 19327352832 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 166456 (mod 1048576): B = 3068128018 (mod 19327352832), clock 31, endpoint 553510928 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨3068128018, 19327352832⟩, 31, [], 31⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3068128018 19327352832 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 166650 (mod 1048576): B = 3071703826 (mod 19327352832), clock 31, endpoint 6841433 + 43046721 z. -/
def route789 : Chain :=
  ⟨⟨3071703826, 19327352832⟩, 31, [], 31⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071703826 19327352832 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 166700 (mod 1048576): B = 3072625426 (mod 19327352832), clock 31, endpoint 61591367 + 387420489 z. -/
def route790 : Chain :=
  ⟨⟨3072625426, 19327352832⟩, 31, [], 31⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072625426 19327352832 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 167417 (mod 1048576): B = 3085841170 (mod 19327352832), clock 31, endpoint 185568833 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨3085841170, 19327352832⟩, 31, [], 31⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085841170 19327352832 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 167470 (mod 1048576): B = 3086818066 (mod 19327352832), clock 31, endpoint 2291699 + 14348907 z. -/
def route792 : Chain :=
  ⟨⟨3086818066, 19327352832⟩, 31, [], 31⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086818066 19327352832 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 167633 (mod 1048576): B = 3089822482 (mod 19327352832), clock 31, endpoint 185808251 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨3089822482, 19327352832⟩, 31, [], 31⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089822482 19327352832 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 167721 (mod 1048576): B = 3091444498 (mod 19327352832), clock 31, endpoint 185905793 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨3091444498, 19327352832⟩, 31, [], 31⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091444498 19327352832 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 168076 (mod 1048576): B = 3097987858 (mod 19327352832), clock 31, endpoint 20699921 + 129140163 z. -/
def route795 : Chain :=
  ⟨⟨3097987858, 19327352832⟩, 31, [], 31⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097987858 19327352832 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 168364 (mod 1048576): B = 3103296274 (mod 19327352832), clock 31, endpoint 20735390 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨3103296274, 19327352832⟩, 31, [], 31⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103296274 19327352832 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 168673 (mod 1048576): B = 3108991762 (mod 19327352832), clock 31, endpoint 186961007 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨3108991762, 19327352832⟩, 31, [], 31⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108991762 19327352832 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 169582 (mod 1048576): B = 3125746450 (mod 19327352832), clock 31, endpoint 6961799 + 43046721 z. -/
def route798 : Chain :=
  ⟨⟨3125746450, 19327352832⟩, 31, [], 31⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125746450 19327352832 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 169670 (mod 1048576): B = 3127368466 (mod 19327352832), clock 31, endpoint 62688701 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨3127368466, 19327352832⟩, 31, [], 31⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3127368466 19327352832 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 169924 (mod 1048576): B = 3132050194 (mod 19327352832), clock 31, endpoint 6975839 + 43046721 z. -/
def route800 : Chain :=
  ⟨⟨3132050194, 19327352832⟩, 31, [], 31⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132050194 19327352832 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 170080 (mod 1048576): B = 3134925586 (mod 19327352832), clock 31, endpoint 188520554 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨3134925586, 19327352832⟩, 31, [], 31⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134925586 19327352832 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 170172 (mod 1048576): B = 3136621330 (mod 19327352832), clock 31, endpoint 20958059 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨3136621330, 19327352832⟩, 31, [], 31⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136621330 19327352832 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 171084 (mod 1048576): B = 3153431314 (mod 19327352832), clock 31, endpoint 21070379 + 129140163 z. -/
def route803 : Chain :=
  ⟨⟨3153431314, 19327352832⟩, 31, [], 31⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153431314 19327352832 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 171382 (mod 1048576): B = 3158924050 (mod 19327352832), clock 31, endpoint 21107081 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨3158924050, 19327352832⟩, 31, [], 31⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158924050 19327352832 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 171649 (mod 1048576): B = 3163845394 (mod 19327352832), clock 31, endpoint 63419888 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3163845394, 19327352832⟩, 31, [], 31⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163845394 19327352832 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 171688 (mod 1048576): B = 3164564242 (mod 19327352832), clock 31, endpoint 63434297 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨3164564242, 19327352832⟩, 31, [], 31⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3164564242 19327352832 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 171904 (mod 1048576): B = 3168545554 (mod 19327352832), clock 31, endpoint 21171368 + 129140163 z. -/
def route807 : Chain :=
  ⟨⟨3168545554, 19327352832⟩, 31, [], 31⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3168545554 19327352832 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 172164 (mod 1048576): B = 3173337874 (mod 19327352832), clock 31, endpoint 21203390 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨3173337874, 19327352832⟩, 31, [], 31⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173337874 19327352832 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 172197 (mod 1048576): B = 3173946130 (mod 19327352832), clock 31, endpoint 572601224 + 3486784401 z. -/
def route809 : Chain :=
  ⟨⟨3173946130, 19327352832⟩, 31, [], 31⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173946130 19327352832 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 172233 (mod 1048576): B = 3174609682 (mod 19327352832), clock 31, endpoint 572720933 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨3174609682, 19327352832⟩, 31, [], 31⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174609682 19327352832 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 172393 (mod 1048576): B = 3177558802 (mod 19327352832), clock 31, endpoint 573252977 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨3177558802, 19327352832⟩, 31, [], 31⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177558802 19327352832 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 172793 (mod 1048576): B = 3184931602 (mod 19327352832), clock 31, endpoint 574583078 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨3184931602, 19327352832⟩, 31, [], 31⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184931602 19327352832 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 172816 (mod 1048576): B = 3185355538 (mod 19327352832), clock 31, endpoint 21283688 + 129140163 z. -/
def route813 : Chain :=
  ⟨⟨3185355538, 19327352832⟩, 31, [], 31⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185355538 19327352832 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 173484 (mod 1048576): B = 3197668114 (mod 19327352832), clock 31, endpoint 192293615 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨3197668114, 19327352832⟩, 31, [], 31⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197668114 19327352832 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 173544 (mod 1048576): B = 3198774034 (mod 19327352832), clock 31, endpoint 192360116 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨3198774034, 19327352832⟩, 31, [], 31⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198774034 19327352832 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 173648 (mod 1048576): B = 3200690962 (mod 19327352832), clock 31, endpoint 64158464 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨3200690962, 19327352832⟩, 31, [], 31⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200690962 19327352832 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 173867 (mod 1048576): B = 3204727570 (mod 19327352832), clock 31, endpoint 192718136 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨3204727570, 19327352832⟩, 31, [], 31⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204727570 19327352832 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 174038 (mod 1048576): B = 3207879442 (mod 19327352832), clock 31, endpoint 192907676 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨3207879442, 19327352832⟩, 31, [], 31⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207879442 19327352832 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 174358 (mod 1048576): B = 3213777682 (mod 19327352832), clock 31, endpoint 21473597 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨3213777682, 19327352832⟩, 31, [], 31⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213777682 19327352832 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 175441 (mod 1048576): B = 3233739538 (mod 19327352832), clock 31, endpoint 194462786 + 1162261467 z. -/
def route820 : Chain :=
  ⟨⟨3233739538, 19327352832⟩, 31, [], 31⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3233739538 19327352832 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 175607 (mod 1048576): B = 3236799250 (mod 19327352832), clock 31, endpoint 64882262 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨3236799250, 19327352832⟩, 31, [], 31⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236799250 19327352832 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 175950 (mod 1048576): B = 3243121426 (mod 19327352832), clock 31, endpoint 7223222 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨3243121426, 19327352832⟩, 31, [], 31⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243121426 19327352832 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 175993 (mod 1048576): B = 3243914002 (mod 19327352832), clock 31, endpoint 195074633 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨3243914002, 19327352832⟩, 31, [], 31⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243914002 19327352832 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 176017 (mod 1048576): B = 3244356370 (mod 19327352832), clock 31, endpoint 195101237 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨3244356370, 19327352832⟩, 31, [], 31⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244356370 19327352832 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 176056 (mod 1048576): B = 3245075218 (mod 19327352832), clock 31, endpoint 195144464 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨3245075218, 19327352832⟩, 31, [], 31⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245075218 19327352832 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 176067 (mod 1048576): B = 3245277970 (mod 19327352832), clock 31, endpoint 195156656 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨3245277970, 19327352832⟩, 31, [], 31⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245277970 19327352832 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 176109 (mod 1048576): B = 3246052114 (mod 19327352832), clock 31, endpoint 21689246 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨3246052114, 19327352832⟩, 31, [], 31⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246052114 19327352832 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 176608 (mod 1048576): B = 3255249682 (mod 19327352832), clock 31, endpoint 195756311 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨3255249682, 19327352832⟩, 31, [], 31⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255249682 19327352832 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 176636 (mod 1048576): B = 3255765778 (mod 19327352832), clock 31, endpoint 587362043 + 3486784401 z. -/
def route829 : Chain :=
  ⟨⟨3255765778, 19327352832⟩, 31, [], 31⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255765778 19327352832 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 176713 (mod 1048576): B = 3257185042 (mod 19327352832), clock 31, endpoint 587618084 + 3486784401 z. -/
def route830 : Chain :=
  ⟨⟨3257185042, 19327352832⟩, 31, [], 31⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257185042 19327352832 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 176766 (mod 1048576): B = 3258161938 (mod 19327352832), clock 31, endpoint 65310482 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨3258161938, 19327352832⟩, 31, [], 31⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3258161938 19327352832 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 177016 (mod 1048576): B = 3262769938 (mod 19327352832), clock 31, endpoint 65402849 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨3262769938, 19327352832⟩, 31, [], 31⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262769938 19327352832 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 177568 (mod 1048576): B = 3272944402 (mod 19327352832), clock 31, endpoint 65606798 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨3272944402, 19327352832⟩, 31, [], 31⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272944402 19327352832 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 177625 (mod 1048576): B = 3273995026 (mod 19327352832), clock 31, endpoint 65627858 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨3273995026, 19327352832⟩, 31, [], 31⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273995026 19327352832 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 177800 (mod 1048576): B = 3277220626 (mod 19327352832), clock 31, endpoint 21897506 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨3277220626, 19327352832⟩, 31, [], 31⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277220626 19327352832 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 178012 (mod 1048576): B = 3281128210 (mod 19327352832), clock 31, endpoint 21923615 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨3281128210, 19327352832⟩, 31, [], 31⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281128210 19327352832 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 178197 (mod 1048576): B = 3284538130 (mod 19327352832), clock 31, endpoint 592552766 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨3284538130, 19327352832⟩, 31, [], 31⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3284538130 19327352832 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 178548 (mod 1048576): B = 3291007762 (mod 19327352832), clock 31, endpoint 197906645 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨3291007762, 19327352832⟩, 31, [], 31⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291007762 19327352832 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 178625 (mod 1048576): B = 3292427026 (mod 19327352832), clock 31, endpoint 197991992 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨3292427026, 19327352832⟩, 31, [], 31⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292427026 19327352832 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 178686 (mod 1048576): B = 3293551378 (mod 19327352832), clock 31, endpoint 7335542 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨3293551378, 19327352832⟩, 31, [], 31⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293551378 19327352832 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 179547 (mod 1048576): B = 3309421330 (mod 19327352832), clock 31, endpoint 66337985 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨3309421330, 19327352832⟩, 31, [], 31⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309421330 19327352832 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 179633 (mod 1048576): B = 3311006482 (mod 19327352832), clock 31, endpoint 199109279 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨3311006482, 19327352832⟩, 31, [], 31⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311006482 19327352832 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 179756 (mod 1048576): B = 3313273618 (mod 19327352832), clock 31, endpoint 66415205 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨3313273618, 19327352832⟩, 31, [], 31⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3313273618 19327352832 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 179950 (mod 1048576): B = 3316849426 (mod 19327352832), clock 31, endpoint 22162295 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨3316849426, 19327352832⟩, 31, [], 31⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3316849426 19327352832 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 179991 (mod 1048576): B = 3317605138 (mod 19327352832), clock 31, endpoint 22167344 + 129140163 z. -/
def route845 : Chain :=
  ⟨⟨3317605138, 19327352832⟩, 31, [], 31⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3317605138 19327352832 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 180067 (mod 1048576): B = 3319005970 (mod 19327352832), clock 31, endpoint 22176704 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨3319005970, 19327352832⟩, 31, [], 31⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319005970 19327352832 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 180292 (mod 1048576): B = 3323153170 (mod 19327352832), clock 31, endpoint 22204415 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨3323153170, 19327352832⟩, 31, [], 31⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323153170 19327352832 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 180860 (mod 1048576): B = 3333622546 (mod 19327352832), clock 31, endpoint 66823103 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨3333622546, 19327352832⟩, 31, [], 31⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333622546 19327352832 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 181392 (mod 1048576): B = 3343428370 (mod 19327352832), clock 31, endpoint 67019663 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨3343428370, 19327352832⟩, 31, [], 31⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3343428370 19327352832 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 181564 (mod 1048576): B = 3346598674 (mod 19327352832), clock 31, endpoint 67083212 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨3346598674, 19327352832⟩, 31, [], 31⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346598674 19327352832 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 181644 (mod 1048576): B = 3348073234 (mod 19327352832), clock 31, endpoint 22370924 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨3348073234, 19327352832⟩, 31, [], 31⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348073234 19327352832 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 181741 (mod 1048576): B = 3349861138 (mod 19327352832), clock 31, endpoint 7460957 + 43046721 z. -/
def route852 : Chain :=
  ⟨⟨3349861138, 19327352832⟩, 31, [], 31⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3349861138 19327352832 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 182718 (mod 1048576): B = 3367869202 (mod 19327352832), clock 31, endpoint 22503197 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨3367869202, 19327352832⟩, 31, [], 31⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3367869202 19327352832 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 182824 (mod 1048576): B = 3369822994 (mod 19327352832), clock 31, endpoint 202646243 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨3369822994, 19327352832⟩, 31, [], 31⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369822994 19327352832 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 183395 (mod 1048576): B = 3380347666 (mod 19327352832), clock 31, endpoint 22586573 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨3380347666, 19327352832⟩, 31, [], 31⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3380347666 19327352832 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 183505 (mod 1048576): B = 3382375186 (mod 19327352832), clock 31, endpoint 67800359 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨3382375186, 19327352832⟩, 31, [], 31⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382375186 19327352832 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 183694 (mod 1048576): B = 3385858834 (mod 19327352832), clock 31, endpoint 67870190 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨3385858834, 19327352832⟩, 31, [], 31⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385858834 19327352832 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 183949 (mod 1048576): B = 3390558994 (mod 19327352832), clock 31, endpoint 22654802 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨3390558994, 19327352832⟩, 31, [], 31⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3390558994 19327352832 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 184006 (mod 1048576): B = 3391609618 (mod 19327352832), clock 31, endpoint 22661822 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨3391609618, 19327352832⟩, 31, [], 31⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391609618 19327352832 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 184310 (mod 1048576): B = 3397212946 (mod 19327352832), clock 31, endpoint 22699262 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨3397212946, 19327352832⟩, 31, [], 31⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397212946 19327352832 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 184657 (mod 1048576): B = 3403608850 (mod 19327352832), clock 31, endpoint 204677975 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨3403608850, 19327352832⟩, 31, [], 31⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403608850 19327352832 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 184761 (mod 1048576): B = 3405525778 (mod 19327352832), clock 31, endpoint 68264417 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨3405525778, 19327352832⟩, 31, [], 31⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3405525778 19327352832 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 184905 (mod 1048576): B = 3408179986 (mod 19327352832), clock 31, endpoint 1844575760 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨3408179986, 19327352832⟩, 31, [], 31⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3408179986 19327352832 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 185000 (mod 1048576): B = 3409931026 (mod 19327352832), clock 31, endpoint 1845523460 + 10460353203 z. -/
def route864 : Chain :=
  ⟨⟨3409931026, 19327352832⟩, 31, [], 31⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409931026 19327352832 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 185209 (mod 1048576): B = 3413783314 (mod 19327352832), clock 31, endpoint 205289822 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨3413783314, 19327352832⟩, 31, [], 31⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3413783314 19327352832 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 185388 (mod 1048576): B = 3417082642 (mod 19327352832), clock 31, endpoint 68496077 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨3417082642, 19327352832⟩, 31, [], 31⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417082642 19327352832 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 185475 (mod 1048576): B = 3418686226 (mod 19327352832), clock 31, endpoint 205584662 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨3418686226, 19327352832⟩, 31, [], 31⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418686226 19327352832 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 185589 (mod 1048576): B = 3420787474 (mod 19327352832), clock 31, endpoint 205711022 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨3420787474, 19327352832⟩, 31, [], 31⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420787474 19327352832 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 185598 (mod 1048576): B = 3420953362 (mod 19327352832), clock 31, endpoint 2539766 + 14348907 z. -/
def route869 : Chain :=
  ⟨⟨3420953362, 19327352832⟩, 31, [], 31⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420953362 19327352832 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 185900 (mod 1048576): B = 3426519826 (mod 19327352832), clock 31, endpoint 206055740 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨3426519826, 19327352832⟩, 31, [], 31⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3426519826 19327352832 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 185985 (mod 1048576): B = 3428086546 (mod 19327352832), clock 31, endpoint 22905551 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨3428086546, 19327352832⟩, 31, [], 31⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428086546 19327352832 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 186188 (mod 1048576): B = 3431828242 (mod 19327352832), clock 31, endpoint 22930553 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨3431828242, 19327352832⟩, 31, [], 31⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3431828242 19327352832 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 186212 (mod 1048576): B = 3432270610 (mod 19327352832), clock 31, endpoint 7644503 + 43046721 z. -/
def route873 : Chain :=
  ⟨⟨3432270610, 19327352832⟩, 31, [], 31⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432270610 19327352832 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 186676 (mod 1048576): B = 3440823058 (mod 19327352832), clock 31, endpoint 22990655 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨3440823058, 19327352832⟩, 31, [], 31⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440823058 19327352832 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 186873 (mod 1048576): B = 3444454162 (mod 19327352832), clock 31, endpoint 69044744 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨3444454162, 19327352832⟩, 31, [], 31⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3444454162 19327352832 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 187234 (mod 1048576): B = 3451108114 (mod 19327352832), clock 31, endpoint 69178124 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨3451108114, 19327352832⟩, 31, [], 31⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451108114 19327352832 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 187577 (mod 1048576): B = 3457430290 (mod 19327352832), clock 31, endpoint 69304853 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨3457430290, 19327352832⟩, 31, [], 31⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457430290 19327352832 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 187678 (mod 1048576): B = 3459291922 (mod 19327352832), clock 31, endpoint 7704686 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨3459291922, 19327352832⟩, 31, [], 31⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3459291922 19327352832 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 187983 (mod 1048576): B = 3464913682 (mod 19327352832), clock 31, endpoint 23151620 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨3464913682, 19327352832⟩, 31, [], 31⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464913682 19327352832 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 188376 (mod 1048576): B = 3472157458 (mod 19327352832), clock 31, endpoint 69600062 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨3472157458, 19327352832⟩, 31, [], 31⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472157458 19327352832 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 188396 (mod 1048576): B = 3472526098 (mod 19327352832), clock 31, endpoint 626467061 + 3486784401 z. -/
def route881 : Chain :=
  ⟨⟨3472526098, 19327352832⟩, 31, [], 31⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472526098 19327352832 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 188461 (mod 1048576): B = 3473724178 (mod 19327352832), clock 31, endpoint 208894403 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨3473724178, 19327352832⟩, 31, [], 31⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473724178 19327352832 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 188496 (mod 1048576): B = 3474369298 (mod 19327352832), clock 31, endpoint 23214800 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨3474369298, 19327352832⟩, 31, [], 31⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474369298 19327352832 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 188529 (mod 1048576): B = 3474977554 (mod 19327352832), clock 31, endpoint 1880727950 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨3474977554, 19327352832⟩, 31, [], 31⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474977554 19327352832 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 189289 (mod 1048576): B = 3488985874 (mod 19327352832), clock 31, endpoint 69937391 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨3488985874, 19327352832⟩, 31, [], 31⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488985874 19327352832 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 189423 (mod 1048576): B = 3491455762 (mod 19327352832), clock 31, endpoint 69986900 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨3491455762, 19327352832⟩, 31, [], 31⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3491455762 19327352832 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 189486 (mod 1048576): B = 3492616978 (mod 19327352832), clock 31, endpoint 7778909 + 43046721 z. -/
def route887 : Chain :=
  ⟨⟨3492616978, 19327352832⟩, 31, [], 31⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492616978 19327352832 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 189876 (mod 1048576): B = 3499805458 (mod 19327352832), clock 31, endpoint 7794920 + 43046721 z. -/
def route888 : Chain :=
  ⟨⟨3499805458, 19327352832⟩, 31, [], 31⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499805458 19327352832 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 189943 (mod 1048576): B = 3501040402 (mod 19327352832), clock 31, endpoint 23393009 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨3501040402, 19327352832⟩, 31, [], 31⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501040402 19327352832 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 189974 (mod 1048576): B = 3501611794 (mod 19327352832), clock 31, endpoint 7798943 + 43046721 z. -/
def route890 : Chain :=
  ⟨⟨3501611794, 19327352832⟩, 31, [], 31⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501611794 19327352832 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 190585 (mod 1048576): B = 3512873746 (mod 19327352832), clock 31, endpoint 633746045 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨3512873746, 19327352832⟩, 31, [], 31⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512873746 19327352832 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 190740 (mod 1048576): B = 3515730706 (mod 19327352832), clock 31, endpoint 7830389 + 43046721 z. -/
def route892 : Chain :=
  ⟨⟨3515730706, 19327352832⟩, 31, [], 31⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515730706 19327352832 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 190937 (mod 1048576): B = 3519361810 (mod 19327352832), clock 31, endpoint 1904749607 + 10460353203 z. -/
def route893 : Chain :=
  ⟨⟨3519361810, 19327352832⟩, 31, [], 31⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519361810 19327352832 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 191012 (mod 1048576): B = 3520744210 (mod 19327352832), clock 31, endpoint 211721978 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨3520744210, 19327352832⟩, 31, [], 31⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520744210 19327352832 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 191287 (mod 1048576): B = 3525813010 (mod 19327352832), clock 31, endpoint 70675598 + 387420489 z. -/
def route895 : Chain :=
  ⟨⟨3525813010, 19327352832⟩, 31, [], 31⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525813010 19327352832 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 191459 (mod 1048576): B = 3528983314 (mod 19327352832), clock 31, endpoint 70739147 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨3528983314, 19327352832⟩, 31, [], 31⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3528983314 19327352832 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 191516 (mod 1048576): B = 3530033938 (mod 19327352832), clock 31, endpoint 70760207 + 387420489 z. -/
def route897 : Chain :=
  ⟨⟨3530033938, 19327352832⟩, 31, [], 31⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530033938 19327352832 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 191630 (mod 1048576): B = 3532135186 (mod 19327352832), clock 31, endpoint 70802327 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨3532135186, 19327352832⟩, 31, [], 31⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532135186 19327352832 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 191710 (mod 1048576): B = 3533609746 (mod 19327352832), clock 31, endpoint 23610629 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨3533609746, 19327352832⟩, 31, [], 31⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3533609746 19327352832 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 191849 (mod 1048576): B = 3536171794 (mod 19327352832), clock 31, endpoint 212649725 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨3536171794, 19327352832⟩, 31, [], 31⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3536171794 19327352832 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 192100 (mod 1048576): B = 3540798226 (mod 19327352832), clock 31, endpoint 23658662 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨3540798226, 19327352832⟩, 31, [], 31⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540798226 19327352832 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 192264 (mod 1048576): B = 3543821074 (mod 19327352832), clock 31, endpoint 23678858 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨3543821074, 19327352832⟩, 31, [], 31⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543821074 19327352832 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 192454 (mod 1048576): B = 3547323154 (mod 19327352832), clock 31, endpoint 23702258 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨3547323154, 19327352832⟩, 31, [], 31⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547323154 19327352832 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 192932 (mod 1048576): B = 3556133650 (mod 19327352832), clock 31, endpoint 213850145 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨3556133650, 19327352832⟩, 31, [], 31⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556133650 19327352832 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 193201 (mod 1048576): B = 3561091858 (mod 19327352832), clock 31, endpoint 1927334756 + 10460353203 z. -/
def route905 : Chain :=
  ⟨⟨3561091858, 19327352832⟩, 31, [], 31⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561091858 19327352832 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 193518 (mod 1048576): B = 3566934802 (mod 19327352832), clock 31, endpoint 23833298 + 129140163 z. -/
def route906 : Chain :=
  ⟨⟨3566934802, 19327352832⟩, 31, [], 31⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566934802 19327352832 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 193615 (mod 1048576): B = 3568722706 (mod 19327352832), clock 31, endpoint 7948415 + 43046721 z. -/
def route907 : Chain :=
  ⟨⟨3568722706, 19327352832⟩, 31, [], 31⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568722706 19327352832 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 194108 (mod 1048576): B = 3577809682 (mod 19327352832), clock 31, endpoint 215153642 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨3577809682, 19327352832⟩, 31, [], 31⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577809682 19327352832 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 194808 (mod 1048576): B = 3590712082 (mod 19327352832), clock 31, endpoint 71976512 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨3590712082, 19327352832⟩, 31, [], 31⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590712082 19327352832 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 194832 (mod 1048576): B = 3591154450 (mod 19327352832), clock 31, endpoint 23995127 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨3591154450, 19327352832⟩, 31, [], 31⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591154450 19327352832 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 194960 (mod 1048576): B = 3593513746 (mod 19327352832), clock 31, endpoint 648294050 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨3593513746, 19327352832⟩, 31, [], 31⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593513746 19327352832 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 195304 (mod 1048576): B = 3599854354 (mod 19327352832), clock 31, endpoint 649437932 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨3599854354, 19327352832⟩, 31, [], 31⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599854354 19327352832 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 195804 (mod 1048576): B = 3609070354 (mod 19327352832), clock 31, endpoint 24114836 + 129140163 z. -/
def route913 : Chain :=
  ⟨⟨3609070354, 19327352832⟩, 31, [], 31⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609070354 19327352832 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 196013 (mod 1048576): B = 3612922642 (mod 19327352832), clock 31, endpoint 24140576 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨3612922642, 19327352832⟩, 31, [], 31⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612922642 19327352832 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 196241 (mod 1048576): B = 3617125138 (mod 19327352832), clock 31, endpoint 24168656 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨3617125138, 19327352832⟩, 31, [], 31⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3617125138 19327352832 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 196385 (mod 1048576): B = 3619779346 (mod 19327352832), clock 31, endpoint 72559172 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨3619779346, 19327352832⟩, 31, [], 31⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3619779346 19327352832 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 196788 (mod 1048576): B = 3627207442 (mod 19327352832), clock 31, endpoint 2692892 + 14348907 z. -/
def route917 : Chain :=
  ⟨⟨3627207442, 19327352832⟩, 31, [], 31⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627207442 19327352832 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 197413 (mod 1048576): B = 3638727442 (mod 19327352832), clock 31, endpoint 218816966 + 1162261467 z. -/
def route918 : Chain :=
  ⟨⟨3638727442, 19327352832⟩, 31, [], 31⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638727442 19327352832 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 197453 (mod 1048576): B = 3639464722 (mod 19327352832), clock 31, endpoint 72953768 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨3639464722, 19327352832⟩, 31, [], 31⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639464722 19327352832 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 197774 (mod 1048576): B = 3645381394 (mod 19327352832), clock 31, endpoint 219217106 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨3645381394, 19327352832⟩, 31, [], 31⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3645381394 19327352832 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 198049 (mod 1048576): B = 3650450194 (mod 19327352832), clock 31, endpoint 24391325 + 129140163 z. -/
def route921 : Chain :=
  ⟨⟨3650450194, 19327352832⟩, 31, [], 31⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650450194 19327352832 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 198193 (mod 1048576): B = 3653104402 (mod 19327352832), clock 31, endpoint 73227179 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨3653104402, 19327352832⟩, 31, [], 31⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3653104402 19327352832 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 198575 (mod 1048576): B = 3660145426 (mod 19327352832), clock 31, endpoint 24456107 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨3660145426, 19327352832⟩, 31, [], 31⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660145426 19327352832 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 198676 (mod 1048576): B = 3662007058 (mod 19327352832), clock 31, endpoint 24468545 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨3662007058, 19327352832⟩, 31, [], 31⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3662007058 19327352832 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 199203 (mod 1048576): B = 3671720722 (mod 19327352832), clock 31, endpoint 73600346 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨3671720722, 19327352832⟩, 31, [], 31⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671720722 19327352832 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 199747 (mod 1048576): B = 3681747730 (mod 19327352832), clock 31, endpoint 221404016 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨3681747730, 19327352832⟩, 31, [], 31⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681747730 19327352832 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 199912 (mod 1048576): B = 3684789010 (mod 19327352832), clock 31, endpoint 221586905 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨3684789010, 19327352832⟩, 31, [], 31⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3684789010 19327352832 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 200028 (mod 1048576): B = 3686927122 (mod 19327352832), clock 31, endpoint 24635054 + 129140163 z. -/
def route928 : Chain :=
  ⟨⟨3686927122, 19327352832⟩, 31, [], 31⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686927122 19327352832 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 200172 (mod 1048576): B = 3689581330 (mod 19327352832), clock 31, endpoint 73958366 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨3689581330, 19327352832⟩, 31, [], 31⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3689581330 19327352832 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 200689 (mod 1048576): B = 3699110674 (mod 19327352832), clock 31, endpoint 667344440 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨3699110674, 19327352832⟩, 31, [], 31⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699110674 19327352832 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 200889 (mod 1048576): B = 3702797074 (mod 19327352832), clock 31, endpoint 2004028472 + 10460353203 z. -/
def route931 : Chain :=
  ⟨⟨3702797074, 19327352832⟩, 31, [], 31⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702797074 19327352832 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 201284 (mod 1048576): B = 3710077714 (mod 19327352832), clock 31, endpoint 2754416 + 14348907 z. -/
def route932 : Chain :=
  ⟨⟨3710077714, 19327352832⟩, 31, [], 31⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710077714 19327352832 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 201296 (mod 1048576): B = 3710298898 (mod 19327352832), clock 31, endpoint 74373653 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨3710298898, 19327352832⟩, 31, [], 31⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710298898 19327352832 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 201741 (mod 1048576): B = 3718501138 (mod 19327352832), clock 31, endpoint 24846023 + 129140163 z. -/
def route934 : Chain :=
  ⟨⟨3718501138, 19327352832⟩, 31, [], 31⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718501138 19327352832 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 201760 (mod 1048576): B = 3718851346 (mod 19327352832), clock 31, endpoint 24848363 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨3718851346, 19327352832⟩, 31, [], 31⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718851346 19327352832 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 201817 (mod 1048576): B = 3719901970 (mod 19327352832), clock 31, endpoint 24855383 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨3719901970, 19327352832⟩, 31, [], 31⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719901970 19327352832 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 202094 (mod 1048576): B = 3725007634 (mod 19327352832), clock 31, endpoint 74668493 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨3725007634, 19327352832⟩, 31, [], 31⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3725007634 19327352832 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 202614 (mod 1048576): B = 3734592274 (mod 19327352832), clock 31, endpoint 8317847 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨3734592274, 19327352832⟩, 31, [], 31⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3734592274 19327352832 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 202629 (mod 1048576): B = 3734868754 (mod 19327352832), clock 31, endpoint 74866160 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨3734868754, 19327352832⟩, 31, [], 31⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3734868754 19327352832 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 203335 (mod 1048576): B = 3747881746 (mod 19327352832), clock 31, endpoint 225381023 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨3747881746, 19327352832⟩, 31, [], 31⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747881746 19327352832 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 203430 (mod 1048576): B = 3749632786 (mod 19327352832), clock 31, endpoint 225486323 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨3749632786, 19327352832⟩, 31, [], 31⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749632786 19327352832 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 203535 (mod 1048576): B = 3751568146 (mod 19327352832), clock 31, endpoint 75200906 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨3751568146, 19327352832⟩, 31, [], 31⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751568146 19327352832 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 203656 (mod 1048576): B = 3753798418 (mod 19327352832), clock 31, endpoint 75245609 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨3753798418, 19327352832⟩, 31, [], 31⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3753798418 19327352832 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 203872 (mod 1048576): B = 3757779730 (mod 19327352832), clock 31, endpoint 25108472 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨3757779730, 19327352832⟩, 31, [], 31⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757779730 19327352832 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 204065 (mod 1048576): B = 3761337106 (mod 19327352832), clock 31, endpoint 226190171 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨3761337106, 19327352832⟩, 31, [], 31⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3761337106 19327352832 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 204340 (mod 1048576): B = 3766405906 (mod 19327352832), clock 31, endpoint 8388704 + 43046721 z. -/
def route946 : Chain :=
  ⟨⟨3766405906, 19327352832⟩, 31, [], 31⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766405906 19327352832 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 204409 (mod 1048576): B = 3767677714 (mod 19327352832), clock 31, endpoint 226571465 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨3767677714, 19327352832⟩, 31, [], 31⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767677714 19327352832 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 204855 (mod 1048576): B = 3775898386 (mod 19327352832), clock 31, endpoint 681197465 + 3486784401 z. -/
def route948 : Chain :=
  ⟨⟨3775898386, 19327352832⟩, 31, [], 31⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3775898386 19327352832 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 205436 (mod 1048576): B = 3786607378 (mod 19327352832), clock 31, endpoint 227709812 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨3786607378, 19327352832⟩, 31, [], 31⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786607378 19327352832 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 205677 (mod 1048576): B = 3791049490 (mod 19327352832), clock 31, endpoint 25330772 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨3791049490, 19327352832⟩, 31, [], 31⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791049490 19327352832 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 205965 (mod 1048576): B = 3796357906 (mod 19327352832), clock 31, endpoint 25366241 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨3796357906, 19327352832⟩, 31, [], 31⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796357906 19327352832 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 206230 (mod 1048576): B = 3801242386 (mod 19327352832), clock 31, endpoint 8466293 + 43046721 z. -/
def route952 : Chain :=
  ⟨⟨3801242386, 19327352832⟩, 31, [], 31⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3801242386 19327352832 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 206280 (mod 1048576): B = 3802163986 (mod 19327352832), clock 31, endpoint 76215107 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨3802163986, 19327352832⟩, 31, [], 31⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802163986 19327352832 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 206532 (mod 1048576): B = 3806808850 (mod 19327352832), clock 31, endpoint 25436072 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨3806808850, 19327352832⟩, 31, [], 31⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3806808850 19327352832 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 206569 (mod 1048576): B = 3807490834 (mod 19327352832), clock 31, endpoint 686896949 + 3486784401 z. -/
def route955 : Chain :=
  ⟨⟨3807490834, 19327352832⟩, 31, [], 31⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807490834 19327352832 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 207085 (mod 1048576): B = 3817001746 (mod 19327352832), clock 31, endpoint 8501393 + 43046721 z. -/
def route956 : Chain :=
  ⟨⟨3817001746, 19327352832⟩, 31, [], 31⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817001746 19327352832 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 207294 (mod 1048576): B = 3820854034 (mod 19327352832), clock 31, endpoint 2836658 + 14348907 z. -/
def route957 : Chain :=
  ⟨⟨3820854034, 19327352832⟩, 31, [], 31⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3820854034 19327352832 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 207354 (mod 1048576): B = 3821959954 (mod 19327352832), clock 31, endpoint 8512436 + 43046721 z. -/
def route958 : Chain :=
  ⟨⟨3821959954, 19327352832⟩, 31, [], 31⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821959954 19327352832 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 207388 (mod 1048576): B = 3822586642 (mod 19327352832), clock 31, endpoint 229873445 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨3822586642, 19327352832⟩, 31, [], 31⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822586642 19327352832 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 207481 (mod 1048576): B = 3824300818 (mod 19327352832), clock 31, endpoint 76658843 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨3824300818, 19327352832⟩, 31, [], 31⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824300818 19327352832 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 207542 (mod 1048576): B = 3825425170 (mod 19327352832), clock 31, endpoint 25560461 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨3825425170, 19327352832⟩, 31, [], 31⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825425170 19327352832 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 207830 (mod 1048576): B = 3830733586 (mod 19327352832), clock 31, endpoint 25595930 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨3830733586, 19327352832⟩, 31, [], 31⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830733586 19327352832 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 207852 (mod 1048576): B = 3831139090 (mod 19327352832), clock 31, endpoint 230387753 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨3831139090, 19327352832⟩, 31, [], 31⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831139090 19327352832 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 208088 (mod 1048576): B = 3835489042 (mod 19327352832), clock 31, endpoint 76883114 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨3835489042, 19327352832⟩, 31, [], 31⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3835489042 19327352832 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 208661 (mod 1048576): B = 3846050578 (mod 19327352832), clock 31, endpoint 77094821 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨3846050578, 19327352832⟩, 31, [], 31⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846050578 19327352832 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 208772 (mod 1048576): B = 3848096530 (mod 19327352832), clock 31, endpoint 77135834 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨3848096530, 19327352832⟩, 31, [], 31⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848096530 19327352832 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 208881 (mod 1048576): B = 3850105618 (mod 19327352832), clock 31, endpoint 2083754828 + 10460353203 z. -/
def route967 : Chain :=
  ⟨⟨3850105618, 19327352832⟩, 31, [], 31⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3850105618 19327352832 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 209212 (mod 1048576): B = 3856206610 (mod 19327352832), clock 31, endpoint 77298401 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨3856206610, 19327352832⟩, 31, [], 31⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856206610 19327352832 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 209217 (mod 1048576): B = 3856298770 (mod 19327352832), clock 31, endpoint 231900743 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨3856298770, 19327352832⟩, 31, [], 31⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856298770 19327352832 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 209299 (mod 1048576): B = 3857810194 (mod 19327352832), clock 31, endpoint 231991634 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨3857810194, 19327352832⟩, 31, [], 31⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857810194 19327352832 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 209337 (mod 1048576): B = 3858510610 (mod 19327352832), clock 31, endpoint 232033754 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨3858510610, 19327352832⟩, 31, [], 31⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3858510610 19327352832 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 209477 (mod 1048576): B = 3861091090 (mod 19327352832), clock 31, endpoint 232188932 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨3861091090, 19327352832⟩, 31, [], 31⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861091090 19327352832 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 209489 (mod 1048576): B = 3861312274 (mod 19327352832), clock 31, endpoint 232202234 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨3861312274, 19327352832⟩, 31, [], 31⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861312274 19327352832 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 209592 (mod 1048576): B = 3863210770 (mod 19327352832), clock 31, endpoint 77438801 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨3863210770, 19327352832⟩, 31, [], 31⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863210770 19327352832 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 209660 (mod 1048576): B = 3864464146 (mod 19327352832), clock 31, endpoint 232391774 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨3864464146, 19327352832⟩, 31, [], 31⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864464146 19327352832 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 209688 (mod 1048576): B = 3864980242 (mod 19327352832), clock 31, endpoint 77474270 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨3864980242, 19327352832⟩, 31, [], 31⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864980242 19327352832 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 209843 (mod 1048576): B = 3867837202 (mod 19327352832), clock 31, endpoint 232594613 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨3867837202, 19327352832⟩, 31, [], 31⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867837202 19327352832 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 209936 (mod 1048576): B = 3869551378 (mod 19327352832), clock 31, endpoint 25855301 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨3869551378, 19327352832⟩, 31, [], 31⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869551378 19327352832 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 210165 (mod 1048576): B = 3873772306 (mod 19327352832), clock 31, endpoint 698854574 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨3873772306, 19327352832⟩, 31, [], 31⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3873772306 19327352832 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 210170 (mod 1048576): B = 3873864466 (mod 19327352832), clock 31, endpoint 25884119 + 129140163 z. -/
def route980 : Chain :=
  ⟨⟨3873864466, 19327352832⟩, 31, [], 31⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3873864466 19327352832 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 211252 (mod 1048576): B = 3893807890 (mod 19327352832), clock 31, endpoint 2890820 + 14348907 z. -/
def route981 : Chain :=
  ⟨⟨3893807890, 19327352832⟩, 31, [], 31⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893807890 19327352832 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 211496 (mod 1048576): B = 3898305298 (mod 19327352832), clock 31, endpoint 78142277 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨3898305298, 19327352832⟩, 31, [], 31⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898305298 19327352832 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 211655 (mod 1048576): B = 3901235986 (mod 19327352832), clock 31, endpoint 26067008 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨3901235986, 19327352832⟩, 31, [], 31⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3901235986 19327352832 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 211727 (mod 1048576): B = 3902563090 (mod 19327352832), clock 31, endpoint 8691959 + 43046721 z. -/
def route984 : Chain :=
  ⟨⟨3902563090, 19327352832⟩, 31, [], 31⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3902563090 19327352832 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 213325 (mod 1048576): B = 3932017426 (mod 19327352832), clock 31, endpoint 236454128 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨3932017426, 19327352832⟩, 31, [], 31⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932017426 19327352832 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 213960 (mod 1048576): B = 3943721746 (mod 19327352832), clock 31, endpoint 237157976 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨3943721746, 19327352832⟩, 31, [], 31⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3943721746 19327352832 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 213968 (mod 1048576): B = 3943869202 (mod 19327352832), clock 31, endpoint 79055615 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨3943869202, 19327352832⟩, 31, [], 31⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3943869202 19327352832 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 213976 (mod 1048576): B = 3944016658 (mod 19327352832), clock 31, endpoint 26352857 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨3944016658, 19327352832⟩, 31, [], 31⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944016658 19327352832 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 213999 (mod 1048576): B = 3944440594 (mod 19327352832), clock 31, endpoint 237201203 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨3944440594, 19327352832⟩, 31, [], 31⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944440594 19327352832 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 214057 (mod 1048576): B = 3945509650 (mod 19327352832), clock 31, endpoint 2135389412 + 10460353203 z. -/
def route990 : Chain :=
  ⟨⟨3945509650, 19327352832⟩, 31, [], 31⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945509650 19327352832 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 214608 (mod 1048576): B = 3955665682 (mod 19327352832), clock 31, endpoint 237876230 + 1162261467 z. -/
def route991 : Chain :=
  ⟨⟨3955665682, 19327352832⟩, 31, [], 31⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955665682 19327352832 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 214622 (mod 1048576): B = 3955923730 (mod 19327352832), clock 31, endpoint 26432417 + 129140163 z. -/
def route992 : Chain :=
  ⟨⟨3955923730, 19327352832⟩, 31, [], 31⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955923730 19327352832 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 214643 (mod 1048576): B = 3956310802 (mod 19327352832), clock 31, endpoint 713745071 + 3486784401 z. -/
def route993 : Chain :=
  ⟨⟨3956310802, 19327352832⟩, 31, [], 31⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3956310802 19327352832 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 214761 (mod 1048576): B = 3958485778 (mod 19327352832), clock 31, endpoint 2142412355 + 10460353203 z. -/
def route994 : Chain :=
  ⟨⟨3958485778, 19327352832⟩, 31, [], 31⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3958485778 19327352832 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 214769 (mod 1048576): B = 3958633234 (mod 19327352832), clock 31, endpoint 79351562 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨3958633234, 19327352832⟩, 31, [], 31⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3958633234 19327352832 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 215445 (mod 1048576): B = 3971093266 (mod 19327352832), clock 31, endpoint 238803977 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨3971093266, 19327352832⟩, 31, [], 31⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971093266 19327352832 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 215572 (mod 1048576): B = 3973434130 (mod 19327352832), clock 31, endpoint 26549417 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨3973434130, 19327352832⟩, 31, [], 31⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3973434130 19327352832 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 215606 (mod 1048576): B = 3974060818 (mod 19327352832), clock 31, endpoint 79660811 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨3974060818, 19327352832⟩, 31, [], 31⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974060818 19327352832 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 215633 (mod 1048576): B = 3974558482 (mod 19327352832), clock 31, endpoint 717037076 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨3974558482, 19327352832⟩, 31, [], 31⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974558482 19327352832 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 215678 (mod 1048576): B = 3975387922 (mod 19327352832), clock 31, endpoint 79687415 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨3975387922, 19327352832⟩, 31, [], 31⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975387922 19327352832 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 215932 (mod 1048576): B = 3980069650 (mod 19327352832), clock 31, endpoint 239343776 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨3980069650, 19327352832⟩, 31, [], 31⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980069650 19327352832 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 216088 (mod 1048576): B = 3982945042 (mod 19327352832), clock 31, endpoint 26612966 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨3982945042, 19327352832⟩, 31, [], 31⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3982945042 19327352832 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 216185 (mod 1048576): B = 3984732946 (mod 19327352832), clock 31, endpoint 718872617 + 3486784401 z. -/
def route1003 : Chain :=
  ⟨⟨3984732946, 19327352832⟩, 31, [], 31⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3984732946 19327352832 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 216676 (mod 1048576): B = 3993783058 (mod 19327352832), clock 31, endpoint 2965043 + 14348907 z. -/
def route1004 : Chain :=
  ⟨⟨3993783058, 19327352832⟩, 31, [], 31⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3993783058 19327352832 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 216824 (mod 1048576): B = 3996510994 (mod 19327352832), clock 31, endpoint 80110829 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨3996510994, 19327352832⟩, 31, [], 31⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996510994 19327352832 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 217108 (mod 1048576): B = 4001745682 (mod 19327352832), clock 31, endpoint 80215760 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨4001745682, 19327352832⟩, 31, [], 31⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001745682 19327352832 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 217185 (mod 1048576): B = 4003164946 (mod 19327352832), clock 31, endpoint 80244209 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨4003164946, 19327352832⟩, 31, [], 31⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4003164946 19327352832 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 217317 (mod 1048576): B = 4005597970 (mod 19327352832), clock 31, endpoint 240878936 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨4005597970, 19327352832⟩, 31, [], 31⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005597970 19327352832 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 217319 (mod 1048576): B = 4005634834 (mod 19327352832), clock 31, endpoint 80293718 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨4005634834, 19327352832⟩, 31, [], 31⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005634834 19327352832 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 218078 (mod 1048576): B = 4019624722 (mod 19327352832), clock 31, endpoint 80574149 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨4019624722, 19327352832⟩, 31, [], 31⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4019624722 19327352832 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 218481 (mod 1048576): B = 4027052818 (mod 19327352832), clock 31, endpoint 726507407 + 3486784401 z. -/
def route1011 : Chain :=
  ⟨⟨4027052818, 19327352832⟩, 31, [], 31⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027052818 19327352832 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 218488 (mod 1048576): B = 4027181842 (mod 19327352832), clock 31, endpoint 242176898 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨4027181842, 19327352832⟩, 31, [], 31⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027181842 19327352832 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 218632 (mod 1048576): B = 4029836050 (mod 19327352832), clock 31, endpoint 80778836 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨4029836050, 19327352832⟩, 31, [], 31⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4029836050 19327352832 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 219164 (mod 1048576): B = 4039641874 (mod 19327352832), clock 31, endpoint 80975396 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨4039641874, 19327352832⟩, 31, [], 31⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4039641874 19327352832 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 219315 (mod 1048576): B = 4042425106 (mod 19327352832), clock 31, endpoint 243093557 + 1162261467 z. -/
def route1015 : Chain :=
  ⟨⟨4042425106, 19327352832⟩, 31, [], 31⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4042425106 19327352832 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 219336 (mod 1048576): B = 4042812178 (mod 19327352832), clock 31, endpoint 81038945 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨4042812178, 19327352832⟩, 31, [], 31⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4042812178 19327352832 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 219384 (mod 1048576): B = 4043696914 (mod 19327352832), clock 31, endpoint 243170039 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨4043696914, 19327352832⟩, 31, [], 31⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043696914 19327352832 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 219544 (mod 1048576): B = 4046646034 (mod 19327352832), clock 31, endpoint 81115796 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨4046646034, 19327352832⟩, 31, [], 31⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046646034 19327352832 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 219636 (mod 1048576): B = 4048341778 (mod 19327352832), clock 31, endpoint 81149789 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨4048341778, 19327352832⟩, 31, [], 31⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4048341778 19327352832 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 219816 (mod 1048576): B = 4051659538 (mod 19327352832), clock 31, endpoint 243648875 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨4051659538, 19327352832⟩, 31, [], 31⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051659538 19327352832 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 219873 (mod 1048576): B = 4052710162 (mod 19327352832), clock 31, endpoint 243712055 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨4052710162, 19327352832⟩, 31, [], 31⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052710162 19327352832 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 220488 (mod 1048576): B = 4064045842 (mod 19327352832), clock 31, endpoint 244393733 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨4064045842, 19327352832⟩, 31, [], 31⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064045842 19327352832 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 220559 (mod 1048576): B = 4065354514 (mod 19327352832), clock 31, endpoint 27163604 + 129140163 z. -/
def route1023 : Chain :=
  ⟨⟨4065354514, 19327352832⟩, 31, [], 31⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065354514 19327352832 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 220596 (mod 1048576): B = 4066036498 (mod 19327352832), clock 31, endpoint 9056054 + 43046721 z. -/
def route1024 : Chain :=
  ⟨⟨4066036498, 19327352832⟩, 31, [], 31⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4066036498 19327352832 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 220638 (mod 1048576): B = 4066810642 (mod 19327352832), clock 31, endpoint 244559999 + 1162261467 z. -/
def route1025 : Chain :=
  ⟨⟨4066810642, 19327352832⟩, 31, [], 31⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4066810642 19327352832 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 221036 (mod 1048576): B = 4074146578 (mod 19327352832), clock 31, endpoint 9074117 + 43046721 z. -/
def route1026 : Chain :=
  ⟨⟨4074146578, 19327352832⟩, 31, [], 31⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074146578 19327352832 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 221203 (mod 1048576): B = 4077224722 (mod 19327352832), clock 31, endpoint 245186252 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨4077224722, 19327352832⟩, 31, [], 31⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4077224722 19327352832 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 221257 (mod 1048576): B = 4078220050 (mod 19327352832), clock 31, endpoint 81748703 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨4078220050, 19327352832⟩, 31, [], 31⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4078220050 19327352832 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 221315 (mod 1048576): B = 4079289106 (mod 19327352832), clock 31, endpoint 81770132 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨4079289106, 19327352832⟩, 31, [], 31⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4079289106 19327352832 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 221580 (mod 1048576): B = 4084173586 (mod 19327352832), clock 31, endpoint 81868043 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨4084173586, 19327352832⟩, 31, [], 31⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084173586 19327352832 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 222505 (mod 1048576): B = 4101223186 (mod 19327352832), clock 31, endpoint 246629414 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨4101223186, 19327352832⟩, 31, [], 31⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4101223186 19327352832 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 222524 (mod 1048576): B = 4101573394 (mod 19327352832), clock 31, endpoint 246650474 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨4101573394, 19327352832⟩, 31, [], 31⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4101573394 19327352832 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 222860 (mod 1048576): B = 4107766546 (mod 19327352832), clock 31, endpoint 9148997 + 43046721 z. -/
def route1033 : Chain :=
  ⟨⟨4107766546, 19327352832⟩, 31, [], 31⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107766546 19327352832 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 223300 (mod 1048576): B = 4115876626 (mod 19327352832), clock 31, endpoint 9167060 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨4115876626, 19327352832⟩, 31, [], 31⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115876626 19327352832 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 223304 (mod 1048576): B = 4115950354 (mod 19327352832), clock 31, endpoint 247515041 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨4115950354, 19327352832⟩, 31, [], 31⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115950354 19327352832 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 223361 (mod 1048576): B = 4117000978 (mod 19327352832), clock 31, endpoint 247578221 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨4117000978, 19327352832⟩, 31, [], 31⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117000978 19327352832 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 223383 (mod 1048576): B = 4117406482 (mod 19327352832), clock 31, endpoint 82534202 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨4117406482, 19327352832⟩, 31, [], 31⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117406482 19327352832 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 223400 (mod 1048576): B = 4117719826 (mod 19327352832), clock 31, endpoint 2228593034 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨4117719826, 19327352832⟩, 31, [], 31⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117719826 19327352832 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 223605 (mod 1048576): B = 4121498386 (mod 19327352832), clock 31, endpoint 27538742 + 129140163 z. -/
def route1039 : Chain :=
  ⟨⟨4121498386, 19327352832⟩, 31, [], 31⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121498386 19327352832 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 223798 (mod 1048576): B = 4125055762 (mod 19327352832), clock 31, endpoint 248062601 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨4125055762, 19327352832⟩, 31, [], 31⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4125055762 19327352832 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 223870 (mod 1048576): B = 4126382866 (mod 19327352832), clock 31, endpoint 9190460 + 43046721 z. -/
def route1041 : Chain :=
  ⟨⟨4126382866, 19327352832⟩, 31, [], 31⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126382866 19327352832 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 223920 (mod 1048576): B = 4127304466 (mod 19327352832), clock 31, endpoint 82732610 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨4127304466, 19327352832⟩, 31, [], 31⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127304466 19327352832 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 223928 (mod 1048576): B = 4127451922 (mod 19327352832), clock 31, endpoint 27578522 + 129140163 z. -/
def route1043 : Chain :=
  ⟨⟨4127451922, 19327352832⟩, 31, [], 31⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127451922 19327352832 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 224091 (mod 1048576): B = 4130456338 (mod 19327352832), clock 31, endpoint 82795790 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨4130456338, 19327352832⟩, 31, [], 31⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4130456338 19327352832 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 224346 (mod 1048576): B = 4135156498 (mod 19327352832), clock 31, endpoint 27630002 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨4135156498, 19327352832⟩, 31, [], 31⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135156498 19327352832 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 224465 (mod 1048576): B = 4137349906 (mod 19327352832), clock 31, endpoint 248801915 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨4137349906, 19327352832⟩, 31, [], 31⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137349906 19327352832 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 224644 (mod 1048576): B = 4140649234 (mod 19327352832), clock 31, endpoint 27666704 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨4140649234, 19327352832⟩, 31, [], 31⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140649234 19327352832 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 224808 (mod 1048576): B = 4143672082 (mod 19327352832), clock 31, endpoint 2242638920 + 10460353203 z. -/
def route1048 : Chain :=
  ⟨⟨4143672082, 19327352832⟩, 31, [], 31⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143672082 19327352832 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 225101 (mod 1048576): B = 4149072658 (mod 19327352832), clock 31, endpoint 83168957 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨4149072658, 19327352832⟩, 31, [], 31⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4149072658 19327352832 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 225340 (mod 1048576): B = 4153477906 (mod 19327352832), clock 31, endpoint 249771782 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨4153477906, 19327352832⟩, 31, [], 31⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153477906 19327352832 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 225424 (mod 1048576): B = 4155026194 (mod 19327352832), clock 31, endpoint 83288297 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨4155026194, 19327352832⟩, 31, [], 31⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4155026194 19327352832 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 225425 (mod 1048576): B = 4155044626 (mod 19327352832), clock 31, endpoint 83288666 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨4155044626, 19327352832⟩, 31, [], 31⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4155044626 19327352832 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 225698 (mod 1048576): B = 4160076562 (mod 19327352832), clock 31, endpoint 27796511 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨4160076562, 19327352832⟩, 31, [], 31⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160076562 19327352832 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 225720 (mod 1048576): B = 4160482066 (mod 19327352832), clock 31, endpoint 250192982 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨4160482066, 19327352832⟩, 31, [], 31⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160482066 19327352832 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 225753 (mod 1048576): B = 4161090322 (mod 19327352832), clock 31, endpoint 250229558 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨4161090322, 19327352832⟩, 31, [], 31⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161090322 19327352832 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 226097 (mod 1048576): B = 4167430930 (mod 19327352832), clock 31, endpoint 27845651 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨4167430930, 19327352832⟩, 31, [], 31⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167430930 19327352832 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 226362 (mod 1048576): B = 4172315410 (mod 19327352832), clock 31, endpoint 9292763 + 43046721 z. -/
def route1057 : Chain :=
  ⟨⟨4172315410, 19327352832⟩, 31, [], 31⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172315410 19327352832 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 226387 (mod 1048576): B = 4172776210 (mod 19327352832), clock 31, endpoint 250932296 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨4172776210, 19327352832⟩, 31, [], 31⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172776210 19327352832 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 227139 (mod 1048576): B = 4186637074 (mod 19327352832), clock 31, endpoint 755297480 + 3486784401 z. -/
def route1059 : Chain :=
  ⟨⟨4186637074, 19327352832⟩, 31, [], 31⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186637074 19327352832 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 227734 (mod 1048576): B = 4197604114 (mod 19327352832), clock 31, endpoint 28047260 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨4197604114, 19327352832⟩, 31, [], 31⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4197604114 19327352832 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 227747 (mod 1048576): B = 4197843730 (mod 19327352832), clock 31, endpoint 28048862 + 129140163 z. -/
def route1061 : Chain :=
  ⟨⟨4197843730, 19327352832⟩, 31, [], 31⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4197843730 19327352832 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 227808 (mod 1048576): B = 4198968082 (mod 19327352832), clock 31, endpoint 252507359 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨4198968082, 19327352832⟩, 31, [], 31⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198968082 19327352832 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 227828 (mod 1048576): B = 4199336722 (mod 19327352832), clock 31, endpoint 9352946 + 43046721 z. -/
def route1063 : Chain :=
  ⟨⟨4199336722, 19327352832⟩, 31, [], 31⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199336722 19327352832 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 228260 (mod 1048576): B = 4207299346 (mod 19327352832), clock 31, endpoint 28112042 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨4207299346, 19327352832⟩, 31, [], 31⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207299346 19327352832 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 228304 (mod 1048576): B = 4208110354 (mod 19327352832), clock 31, endpoint 28117460 + 129140163 z. -/
def route1065 : Chain :=
  ⟨⟨4208110354, 19327352832⟩, 31, [], 31⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208110354 19327352832 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 228328 (mod 1048576): B = 4208552722 (mod 19327352832), clock 31, endpoint 253083737 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨4208552722, 19327352832⟩, 31, [], 31⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208552722 19327352832 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 228432 (mod 1048576): B = 4210469650 (mod 19327352832), clock 31, endpoint 759597041 + 3486784401 z. -/
def route1067 : Chain :=
  ⟨⟨4210469650, 19327352832⟩, 31, [], 31⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210469650 19327352832 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 228873 (mod 1048576): B = 4218598162 (mod 19327352832), clock 31, endpoint 761063474 + 3486784401 z. -/
def route1068 : Chain :=
  ⟨⟨4218598162, 19327352832⟩, 31, [], 31⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218598162 19327352832 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 229211 (mod 1048576): B = 4224828178 (mod 19327352832), clock 31, endpoint 84687491 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨4224828178, 19327352832⟩, 31, [], 31⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224828178 19327352832 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 229884 (mod 1048576): B = 4237232914 (mod 19327352832), clock 31, endpoint 28312049 + 129140163 z. -/
def route1070 : Chain :=
  ⟨⟨4237232914, 19327352832⟩, 31, [], 31⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4237232914 19327352832 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 230068 (mod 1048576): B = 4240624402 (mod 19327352832), clock 31, endpoint 28334711 + 129140163 z. -/
def route1071 : Chain :=
  ⟨⟨4240624402, 19327352832⟩, 31, [], 31⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240624402 19327352832 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 230320 (mod 1048576): B = 4245269266 (mod 19327352832), clock 31, endpoint 9455249 + 43046721 z. -/
def route1072 : Chain :=
  ⟨⟨4245269266, 19327352832⟩, 31, [], 31⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245269266 19327352832 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 230393 (mod 1048576): B = 4246614802 (mod 19327352832), clock 31, endpoint 766117865 + 3486784401 z. -/
def route1073 : Chain :=
  ⟨⟨4246614802, 19327352832⟩, 31, [], 31⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4246614802 19327352832 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 230580 (mod 1048576): B = 4250061586 (mod 19327352832), clock 31, endpoint 9465923 + 43046721 z. -/
def route1074 : Chain :=
  ⟨⟨4250061586, 19327352832⟩, 31, [], 31⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250061586 19327352832 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 230696 (mod 1048576): B = 4252199698 (mod 19327352832), clock 31, endpoint 85236158 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨4252199698, 19327352832⟩, 31, [], 31⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4252199698 19327352832 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 231216 (mod 1048576): B = 4261784338 (mod 19327352832), clock 31, endpoint 9492032 + 43046721 z. -/
def route1076 : Chain :=
  ⟨⟨4261784338, 19327352832⟩, 31, [], 31⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261784338 19327352832 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 231779 (mod 1048576): B = 4272161554 (mod 19327352832), clock 31, endpoint 85636298 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨4272161554, 19327352832⟩, 31, [], 31⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272161554 19327352832 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 231917 (mod 1048576): B = 4274705170 (mod 19327352832), clock 31, endpoint 28562429 + 129140163 z. -/
def route1078 : Chain :=
  ⟨⟨4274705170, 19327352832⟩, 31, [], 31⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274705170 19327352832 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 232034 (mod 1048576): B = 4276861714 (mod 19327352832), clock 31, endpoint 28576838 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨4276861714, 19327352832⟩, 31, [], 31⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4276861714 19327352832 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 232262 (mod 1048576): B = 4281064210 (mod 19327352832), clock 31, endpoint 28604918 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨4281064210, 19327352832⟩, 31, [], 31⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281064210 19327352832 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 232388 (mod 1048576): B = 4283386642 (mod 19327352832), clock 31, endpoint 9540146 + 43046721 z. -/
def route1081 : Chain :=
  ⟨⟨4283386642, 19327352832⟩, 31, [], 31⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283386642 19327352832 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 232390 (mod 1048576): B = 4283423506 (mod 19327352832), clock 31, endpoint 772758407 + 3486784401 z. -/
def route1082 : Chain :=
  ⟨⟨4283423506, 19327352832⟩, 31, [], 31⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283423506 19327352832 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 232476 (mod 1048576): B = 4285008658 (mod 19327352832), clock 31, endpoint 257681459 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨4285008658, 19327352832⟩, 31, [], 31⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285008658 19327352832 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 232584 (mod 1048576): B = 4286999314 (mod 19327352832), clock 31, endpoint 257801168 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨4286999314, 19327352832⟩, 31, [], 31⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4286999314 19327352832 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 232910 (mod 1048576): B = 4293008146 (mod 19327352832), clock 31, endpoint 9561575 + 43046721 z. -/
def route1085 : Chain :=
  ⟨⟨4293008146, 19327352832⟩, 31, [], 31⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4293008146 19327352832 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 232952 (mod 1048576): B = 4293782290 (mod 19327352832), clock 31, endpoint 2323881596 + 10460353203 z. -/
def route1086 : Chain :=
  ⟨⟨4293782290, 19327352832⟩, 31, [], 31⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4293782290 19327352832 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 233113 (mod 1048576): B = 4296749842 (mod 19327352832), clock 31, endpoint 86129174 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨4296749842, 19327352832⟩, 31, [], 31⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4296749842 19327352832 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 233191 (mod 1048576): B = 4298187538 (mod 19327352832), clock 31, endpoint 258473978 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨4298187538, 19327352832⟩, 31, [], 31⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298187538 19327352832 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 233454 (mod 1048576): B = 4303035154 (mod 19327352832), clock 31, endpoint 86255165 + 387420489 z. -/
def route1089 : Chain :=
  ⟨⟨4303035154, 19327352832⟩, 31, [], 31⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303035154 19327352832 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 233557 (mod 1048576): B = 4304933650 (mod 19327352832), clock 31, endpoint 28764407 + 129140163 z. -/
def route1090 : Chain :=
  ⟨⟨4304933650, 19327352832⟩, 31, [], 31⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304933650 19327352832 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 233791 (mod 1048576): B = 4309246738 (mod 19327352832), clock 31, endpoint 86379677 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨4309246738, 19327352832⟩, 31, [], 31⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309246738 19327352832 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 233800 (mod 1048576): B = 4309412626 (mod 19327352832), clock 31, endpoint 259149005 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨4309412626, 19327352832⟩, 31, [], 31⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309412626 19327352832 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 234328 (mod 1048576): B = 4319144722 (mod 19327352832), clock 31, endpoint 86578085 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨4319144722, 19327352832⟩, 31, [], 31⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319144722 19327352832 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 234734 (mod 1048576): B = 4326628114 (mod 19327352832), clock 31, endpoint 9636455 + 43046721 z. -/
def route1094 : Chain :=
  ⟨⟨4326628114, 19327352832⟩, 31, [], 31⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4326628114 19327352832 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 235281 (mod 1048576): B = 4336710418 (mod 19327352832), clock 31, endpoint 86930192 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨4336710418, 19327352832⟩, 31, [], 31⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336710418 19327352832 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 235319 (mod 1048576): B = 4337410834 (mod 19327352832), clock 31, endpoint 86944232 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨4337410834, 19327352832⟩, 31, [], 31⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337410834 19327352832 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 235320 (mod 1048576): B = 4337429266 (mod 19327352832), clock 31, endpoint 86944601 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨4337429266, 19327352832⟩, 31, [], 31⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337429266 19327352832 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 235452 (mod 1048576): B = 4339862290 (mod 19327352832), clock 31, endpoint 86993372 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨4339862290, 19327352832⟩, 31, [], 31⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339862290 19327352832 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 235705 (mod 1048576): B = 4344525586 (mod 19327352832), clock 31, endpoint 261260543 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨4344525586, 19327352832⟩, 31, [], 31⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4344525586 19327352832 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 235779 (mod 1048576): B = 4345889554 (mod 19327352832), clock 31, endpoint 261342566 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨4345889554, 19327352832⟩, 31, [], 31⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345889554 19327352832 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 235916 (mod 1048576): B = 4348414738 (mod 19327352832), clock 31, endpoint 29054936 + 129140163 z. -/
def route1101 : Chain :=
  ⟨⟨4348414738, 19327352832⟩, 31, [], 31⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348414738 19327352832 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 235992 (mod 1048576): B = 4349815570 (mod 19327352832), clock 31, endpoint 29064296 + 129140163 z. -/
def route1102 : Chain :=
  ⟨⟨4349815570, 19327352832⟩, 31, [], 31⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4349815570 19327352832 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 236000 (mod 1048576): B = 4349963026 (mod 19327352832), clock 31, endpoint 784762580 + 3486784401 z. -/
def route1103 : Chain :=
  ⟨⟨4349963026, 19327352832⟩, 31, [], 31⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4349963026 19327352832 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 236220 (mod 1048576): B = 4354018066 (mod 19327352832), clock 31, endpoint 29092376 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨4354018066, 19327352832⟩, 31, [], 31⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4354018066 19327352832 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 236348 (mod 1048576): B = 4356377362 (mod 19327352832), clock 31, endpoint 785919773 + 3486784401 z. -/
def route1105 : Chain :=
  ⟨⟨4356377362, 19327352832⟩, 31, [], 31⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356377362 19327352832 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 236388 (mod 1048576): B = 4357114642 (mod 19327352832), clock 31, endpoint 29113067 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨4357114642, 19327352832⟩, 31, [], 31⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357114642 19327352832 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 236428 (mod 1048576): B = 4357851922 (mod 19327352832), clock 31, endpoint 9705998 + 43046721 z. -/
def route1107 : Chain :=
  ⟨⟨4357851922, 19327352832⟩, 31, [], 31⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357851922 19327352832 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 236982 (mod 1048576): B = 4368063250 (mod 19327352832), clock 31, endpoint 9728741 + 43046721 z. -/
def route1108 : Chain :=
  ⟨⟨4368063250, 19327352832⟩, 31, [], 31⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368063250 19327352832 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 237246 (mod 1048576): B = 4372929298 (mod 19327352832), clock 31, endpoint 3246527 + 14348907 z. -/
def route1109 : Chain :=
  ⟨⟨4372929298, 19327352832⟩, 31, [], 31⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4372929298 19327352832 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 237854 (mod 1048576): B = 4384135954 (mod 19327352832), clock 31, endpoint 29293616 + 129140163 z. -/
def route1110 : Chain :=
  ⟨⟨4384135954, 19327352832⟩, 31, [], 31⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384135954 19327352832 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 238022 (mod 1048576): B = 4387232530 (mod 19327352832), clock 31, endpoint 87942917 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨4387232530, 19327352832⟩, 31, [], 31⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387232530 19327352832 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 238351 (mod 1048576): B = 4393296658 (mod 19327352832), clock 31, endpoint 264193427 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨4393296658, 19327352832⟩, 31, [], 31⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4393296658 19327352832 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 238413 (mod 1048576): B = 4394439442 (mod 19327352832), clock 31, endpoint 264262142 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨4394439442, 19327352832⟩, 31, [], 31⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394439442 19327352832 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 238432 (mod 1048576): B = 4394789650 (mod 19327352832), clock 31, endpoint 264283202 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨4394789650, 19327352832⟩, 31, [], 31⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394789650 19327352832 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 239345 (mod 1048576): B = 4411618066 (mod 19327352832), clock 31, endpoint 265295189 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨4411618066, 19327352832⟩, 31, [], 31⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411618066 19327352832 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 239699 (mod 1048576): B = 4418142994 (mod 19327352832), clock 31, endpoint 265687568 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨4418142994, 19327352832⟩, 31, [], 31⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418142994 19327352832 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 240021 (mod 1048576): B = 4424078098 (mod 19327352832), clock 31, endpoint 798133439 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨4424078098, 19327352832⟩, 31, [], 31⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424078098 19327352832 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 240094 (mod 1048576): B = 4425423634 (mod 19327352832), clock 31, endpoint 88708466 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨4425423634, 19327352832⟩, 31, [], 31⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425423634 19327352832 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 240329 (mod 1048576): B = 4429755154 (mod 19327352832), clock 31, endpoint 266385872 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨4429755154, 19327352832⟩, 31, [], 31⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429755154 19327352832 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 240345 (mod 1048576): B = 4430050066 (mod 19327352832), clock 31, endpoint 799210820 + 3486784401 z. -/
def route1120 : Chain :=
  ⟨⟨4430050066, 19327352832⟩, 31, [], 31⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4430050066 19327352832 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 240428 (mod 1048576): B = 4431579922 (mod 19327352832), clock 31, endpoint 266495609 + 1162261467 z. -/
def route1121 : Chain :=
  ⟨⟨4431579922, 19327352832⟩, 31, [], 31⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4431579922 19327352832 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 241238 (mod 1048576): B = 4446509842 (mod 19327352832), clock 31, endpoint 89131142 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨4446509842, 19327352832⟩, 31, [], 31⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446509842 19327352832 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 242016 (mod 1048576): B = 4460849938 (mod 19327352832), clock 31, endpoint 89418593 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨4460849938, 19327352832⟩, 31, [], 31⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460849938 19327352832 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 242157 (mod 1048576): B = 4463448850 (mod 19327352832), clock 31, endpoint 29823563 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨4463448850, 19327352832⟩, 31, [], 31⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463448850 19327352832 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 243009 (mod 1048576): B = 4479152914 (mod 19327352832), clock 31, endpoint 808069304 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨4479152914, 19327352832⟩, 31, [], 31⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4479152914 19327352832 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 243164 (mod 1048576): B = 4482009874 (mod 19327352832), clock 31, endpoint 29947583 + 129140163 z. -/
def route1126 : Chain :=
  ⟨⟨4482009874, 19327352832⟩, 31, [], 31⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482009874 19327352832 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 243265 (mod 1048576): B = 4483871506 (mod 19327352832), clock 31, endpoint 269640191 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨4483871506, 19327352832⟩, 31, [], 31⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483871506 19327352832 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 243464 (mod 1048576): B = 4487539474 (mod 19327352832), clock 31, endpoint 89953589 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨4487539474, 19327352832⟩, 31, [], 31⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487539474 19327352832 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 243547 (mod 1048576): B = 4489069330 (mod 19327352832), clock 31, endpoint 29994752 + 129140163 z. -/
def route1129 : Chain :=
  ⟨⟨4489069330, 19327352832⟩, 31, [], 31⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4489069330 19327352832 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 243791 (mod 1048576): B = 4493566738 (mod 19327352832), clock 31, endpoint 30024803 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨4493566738, 19327352832⟩, 31, [], 31⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4493566738 19327352832 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 243908 (mod 1048576): B = 4495723282 (mod 19327352832), clock 31, endpoint 30039212 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨4495723282, 19327352832⟩, 31, [], 31⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4495723282 19327352832 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 244532 (mod 1048576): B = 4507224850 (mod 19327352832), clock 31, endpoint 30116063 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨4507224850, 19327352832⟩, 31, [], 31⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507224850 19327352832 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 245100 (mod 1048576): B = 4517694226 (mod 19327352832), clock 31, endpoint 90558047 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨4517694226, 19327352832⟩, 31, [], 31⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517694226 19327352832 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 245118 (mod 1048576): B = 4518026002 (mod 19327352832), clock 31, endpoint 30188234 + 129140163 z. -/
def route1134 : Chain :=
  ⟨⟨4518026002, 19327352832⟩, 31, [], 31⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4518026002 19327352832 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 245244 (mod 1048576): B = 4520348434 (mod 19327352832), clock 31, endpoint 271833752 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨4520348434, 19327352832⟩, 31, [], 31⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520348434 19327352832 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 245825 (mod 1048576): B = 4531057426 (mod 19327352832), clock 31, endpoint 817433228 + 3486784401 z. -/
def route1136 : Chain :=
  ⟨⟨4531057426, 19327352832⟩, 31, [], 31⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531057426 19327352832 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 245900 (mod 1048576): B = 4532439826 (mod 19327352832), clock 31, endpoint 30284543 + 129140163 z. -/
def route1137 : Chain :=
  ⟨⟨4532439826, 19327352832⟩, 31, [], 31⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4532439826 19327352832 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 246628 (mod 1048576): B = 4545858322 (mod 19327352832), clock 31, endpoint 30374201 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨4545858322, 19327352832⟩, 31, [], 31⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545858322 19327352832 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 246805 (mod 1048576): B = 4549120786 (mod 19327352832), clock 31, endpoint 2462075939 + 10460353203 z. -/
def route1139 : Chain :=
  ⟨⟨4549120786, 19327352832⟩, 31, [], 31⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549120786 19327352832 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 246836 (mod 1048576): B = 4549692178 (mod 19327352832), clock 31, endpoint 10133273 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨4549692178, 19327352832⟩, 31, [], 31⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549692178 19327352832 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 246984 (mod 1048576): B = 4552420114 (mod 19327352832), clock 31, endpoint 91254134 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨4552420114, 19327352832⟩, 31, [], 31⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552420114 19327352832 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 247000 (mod 1048576): B = 4552715026 (mod 19327352832), clock 31, endpoint 91260047 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨4552715026, 19327352832⟩, 31, [], 31⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552715026 19327352832 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 247065 (mod 1048576): B = 4553913106 (mod 19327352832), clock 31, endpoint 30428021 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨4553913106, 19327352832⟩, 31, [], 31⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4553913106 19327352832 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 247223 (mod 1048576): B = 4556825362 (mod 19327352832), clock 31, endpoint 274027313 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨4556825362, 19327352832⟩, 31, [], 31⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556825362 19327352832 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 247249 (mod 1048576): B = 4557304594 (mod 19327352832), clock 31, endpoint 274056131 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨4557304594, 19327352832⟩, 31, [], 31⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557304594 19327352832 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 247617 (mod 1048576): B = 4564087570 (mod 19327352832), clock 31, endpoint 274464029 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨4564087570, 19327352832⟩, 31, [], 31⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564087570 19327352832 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 247753 (mod 1048576): B = 4566594322 (mod 19327352832), clock 31, endpoint 823844321 + 3486784401 z. -/
def route1147 : Chain :=
  ⟨⟨4566594322, 19327352832⟩, 31, [], 31⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566594322 19327352832 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 247790 (mod 1048576): B = 4567276306 (mod 19327352832), clock 31, endpoint 30517310 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨4567276306, 19327352832⟩, 31, [], 31⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567276306 19327352832 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 247937 (mod 1048576): B = 4569985810 (mod 19327352832), clock 31, endpoint 824456171 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨4569985810, 19327352832⟩, 31, [], 31⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569985810 19327352832 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 248302 (mod 1048576): B = 4576713490 (mod 19327352832), clock 31, endpoint 10193456 + 43046721 z. -/
def route1150 : Chain :=
  ⟨⟨4576713490, 19327352832⟩, 31, [], 31⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576713490 19327352832 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 248777 (mod 1048576): B = 4585468690 (mod 19327352832), clock 31, endpoint 827249384 + 3486784401 z. -/
def route1151 : Chain :=
  ⟨⟨4585468690, 19327352832⟩, 31, [], 31⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585468690 19327352832 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 248894 (mod 1048576): B = 4587625234 (mod 19327352832), clock 31, endpoint 1135307 + 4782969 z. -/
def route1152 : Chain :=
  ⟨⟨4587625234, 19327352832⟩, 31, [], 31⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4587625234 19327352832 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 248963 (mod 1048576): B = 4588897042 (mod 19327352832), clock 31, endpoint 91985321 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨4588897042, 19327352832⟩, 31, [], 31⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588897042 19327352832 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 249058 (mod 1048576): B = 4590648082 (mod 19327352832), clock 31, endpoint 92020421 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨4590648082, 19327352832⟩, 31, [], 31⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4590648082 19327352832 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 249101 (mod 1048576): B = 4591440658 (mod 19327352832), clock 31, endpoint 30678770 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨4591440658, 19327352832⟩, 31, [], 31⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591440658 19327352832 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 249540 (mod 1048576): B = 4599532306 (mod 19327352832), clock 31, endpoint 10244279 + 43046721 z. -/
def route1156 : Chain :=
  ⟨⟨4599532306, 19327352832⟩, 31, [], 31⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4599532306 19327352832 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 249621 (mod 1048576): B = 4601025298 (mod 19327352832), clock 31, endpoint 276685301 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨4601025298, 19327352832⟩, 31, [], 31⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601025298 19327352832 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 249623 (mod 1048576): B = 4601062162 (mod 19327352832), clock 31, endpoint 92229173 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨4601062162, 19327352832⟩, 31, [], 31⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601062162 19327352832 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 249839 (mod 1048576): B = 4605043474 (mod 19327352832), clock 31, endpoint 92308979 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨4605043474, 19327352832⟩, 31, [], 31⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4605043474 19327352832 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 250110 (mod 1048576): B = 4610038546 (mod 19327352832), clock 31, endpoint 10267679 + 43046721 z. -/
def route1160 : Chain :=
  ⟨⟨4610038546, 19327352832⟩, 31, [], 31⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610038546 19327352832 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 251094 (mod 1048576): B = 4628175634 (mod 19327352832), clock 31, endpoint 92772668 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨4628175634, 19327352832⟩, 31, [], 31⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628175634 19327352832 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 251113 (mod 1048576): B = 4628525842 (mod 19327352832), clock 31, endpoint 92779688 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨4628525842, 19327352832⟩, 31, [], 31⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628525842 19327352832 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 251209 (mod 1048576): B = 4630295314 (mod 19327352832), clock 31, endpoint 92815157 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨4630295314, 19327352832⟩, 31, [], 31⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630295314 19327352832 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 251228 (mod 1048576): B = 4630645522 (mod 19327352832), clock 31, endpoint 92822177 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨4630645522, 19327352832⟩, 31, [], 31⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630645522 19327352832 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 251437 (mod 1048576): B = 4634497810 (mod 19327352832), clock 31, endpoint 92899397 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨4634497810, 19327352832⟩, 31, [], 31⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634497810 19327352832 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 251705 (mod 1048576): B = 4639437586 (mod 19327352832), clock 31, endpoint 836985737 + 3486784401 z. -/
def route1166 : Chain :=
  ⟨⟨4639437586, 19327352832⟩, 31, [], 31⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639437586 19327352832 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 251740 (mod 1048576): B = 4640082706 (mod 19327352832), clock 31, endpoint 93011348 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨4640082706, 19327352832⟩, 31, [], 31⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640082706 19327352832 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 253572 (mod 1048576): B = 4673850130 (mod 19327352832), clock 31, endpoint 31229408 + 129140163 z. -/
def route1168 : Chain :=
  ⟨⟨4673850130, 19327352832⟩, 31, [], 31⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673850130 19327352832 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 253686 (mod 1048576): B = 4675951378 (mod 19327352832), clock 31, endpoint 31243448 + 129140163 z. -/
def route1169 : Chain :=
  ⟨⟨4675951378, 19327352832⟩, 31, [], 31⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675951378 19327352832 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 253700 (mod 1048576): B = 4676209426 (mod 19327352832), clock 31, endpoint 93735515 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨4676209426, 19327352832⟩, 31, [], 31⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676209426 19327352832 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 253974 (mod 1048576): B = 4681259794 (mod 19327352832), clock 31, endpoint 31278917 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨4681259794, 19327352832⟩, 31, [], 31⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681259794 19327352832 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 254028 (mod 1048576): B = 4682255122 (mod 19327352832), clock 31, endpoint 31285568 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨4682255122, 19327352832⟩, 31, [], 31⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682255122 19327352832 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 254031 (mod 1048576): B = 4682310418 (mod 19327352832), clock 31, endpoint 31285937 + 129140163 z. -/
def route1173 : Chain :=
  ⟨⟨4682310418, 19327352832⟩, 31, [], 31⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682310418 19327352832 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 254145 (mod 1048576): B = 4684411666 (mod 19327352832), clock 31, endpoint 31299977 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨4684411666, 19327352832⟩, 31, [], 31⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684411666 19327352832 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 254275 (mod 1048576): B = 4686807826 (mod 19327352832), clock 31, endpoint 281843882 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨4686807826, 19327352832⟩, 31, [], 31⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686807826 19327352832 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 254321 (mod 1048576): B = 4687655698 (mod 19327352832), clock 31, endpoint 281894870 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨4687655698, 19327352832⟩, 31, [], 31⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687655698 19327352832 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 255192 (mod 1048576): B = 4703709970 (mod 19327352832), clock 31, endpoint 10476308 + 43046721 z. -/
def route1177 : Chain :=
  ⟨⟨4703709970, 19327352832⟩, 31, [], 31⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4703709970 19327352832 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 255534 (mod 1048576): B = 4710013714 (mod 19327352832), clock 31, endpoint 10490348 + 43046721 z. -/
def route1178 : Chain :=
  ⟨⟨4710013714, 19327352832⟩, 31, [], 31⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4710013714 19327352832 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 255609 (mod 1048576): B = 4711396114 (mod 19327352832), clock 31, endpoint 283322513 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨4711396114, 19327352832⟩, 31, [], 31⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4711396114 19327352832 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 255720 (mod 1048576): B = 4713442066 (mod 19327352832), clock 31, endpoint 850336643 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨4713442066, 19327352832⟩, 31, [], 31⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4713442066 19327352832 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 255809 (mod 1048576): B = 4715082514 (mod 19327352832), clock 31, endpoint 850632590 + 3486784401 z. -/
def route1181 : Chain :=
  ⟨⟨4715082514, 19327352832⟩, 31, [], 31⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4715082514 19327352832 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 255990 (mod 1048576): B = 4718418706 (mod 19327352832), clock 31, endpoint 10509068 + 43046721 z. -/
def route1182 : Chain :=
  ⟨⟨4718418706, 19327352832⟩, 31, [], 31⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718418706 19327352832 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 255993 (mod 1048576): B = 4718474002 (mod 19327352832), clock 31, endpoint 851244437 + 3486784401 z. -/
def route1183 : Chain :=
  ⟨⟨4718474002, 19327352832⟩, 31, [], 31⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718474002 19327352832 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 256224 (mod 1048576): B = 4722731794 (mod 19327352832), clock 31, endpoint 284004191 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨4722731794, 19327352832⟩, 31, [], 31⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722731794 19327352832 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 256389 (mod 1048576): B = 4725773074 (mod 19327352832), clock 31, endpoint 284187080 + 1162261467 z. -/
def route1185 : Chain :=
  ⟨⟨4725773074, 19327352832⟩, 31, [], 31⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725773074 19327352832 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 256529 (mod 1048576): B = 4728353554 (mod 19327352832), clock 31, endpoint 23031722918 + 94143178827 z. -/
def route1186 : Chain :=
  ⟨⟨4728353554, 19327352832⟩, 31, [], 31⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728353554 19327352832 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 256632 (mod 1048576): B = 4730252050 (mod 19327352832), clock 31, endpoint 94818809 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨4730252050, 19327352832⟩, 31, [], 31⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730252050 19327352832 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 256917 (mod 1048576): B = 4735505170 (mod 19327352832), clock 31, endpoint 94924109 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨4735505170, 19327352832⟩, 31, [], 31⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735505170 19327352832 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 257165 (mod 1048576): B = 4740076306 (mod 19327352832), clock 31, endpoint 95015738 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨4740076306, 19327352832⟩, 31, [], 31⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740076306 19327352832 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 257260 (mod 1048576): B = 4741827346 (mod 19327352832), clock 31, endpoint 95050838 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨4741827346, 19327352832⟩, 31, [], 31⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741827346 19327352832 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 257677 (mod 1048576): B = 4749513490 (mod 19327352832), clock 31, endpoint 95204909 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨4749513490, 19327352832⟩, 31, [], 31⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4749513490 19327352832 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 257734 (mod 1048576): B = 4750564114 (mod 19327352832), clock 31, endpoint 95225969 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨4750564114, 19327352832⟩, 31, [], 31⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750564114 19327352832 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 257773 (mod 1048576): B = 4751282962 (mod 19327352832), clock 31, endpoint 10582265 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨4751282962, 19327352832⟩, 31, [], 31⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751282962 19327352832 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 257774 (mod 1048576): B = 4751301394 (mod 19327352832), clock 31, endpoint 31746917 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨4751301394, 19327352832⟩, 31, [], 31⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751301394 19327352832 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 257932 (mod 1048576): B = 4754213650 (mod 19327352832), clock 31, endpoint 31766375 + 129140163 z. -/
def route1195 : Chain :=
  ⟨⟨4754213650, 19327352832⟩, 31, [], 31⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754213650 19327352832 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 258419 (mod 1048576): B = 4763190034 (mod 19327352832), clock 31, endpoint 286437170 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨4763190034, 19327352832⟩, 31, [], 31⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4763190034 19327352832 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 258751 (mod 1048576): B = 4769309458 (mod 19327352832), clock 31, endpoint 10622414 + 43046721 z. -/
def route1197 : Chain :=
  ⟨⟨4769309458, 19327352832⟩, 31, [], 31⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4769309458 19327352832 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 259011 (mod 1048576): B = 4774101778 (mod 19327352832), clock 31, endpoint 95697785 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨4774101778, 19327352832⟩, 31, [], 31⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774101778 19327352832 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 259372 (mod 1048576): B = 4780755730 (mod 19327352832), clock 31, endpoint 95831165 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨4780755730, 19327352832⟩, 31, [], 31⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780755730 19327352832 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 259477 (mod 1048576): B = 4782691090 (mod 19327352832), clock 31, endpoint 287609879 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨4782691090, 19327352832⟩, 31, [], 31⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782691090 19327352832 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 259624 (mod 1048576): B = 4785400594 (mod 19327352832), clock 31, endpoint 287772815 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨4785400594, 19327352832⟩, 31, [], 31⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785400594 19327352832 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 259713 (mod 1048576): B = 4787041042 (mod 19327352832), clock 31, endpoint 95957156 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨4787041042, 19327352832⟩, 31, [], 31⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4787041042 19327352832 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 260296 (mod 1048576): B = 4797786898 (mod 19327352832), clock 31, endpoint 288517673 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨4797786898, 19327352832⟩, 31, [], 31⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797786898 19327352832 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 260367 (mod 1048576): B = 4799095570 (mod 19327352832), clock 31, endpoint 32066264 + 129140163 z. -/
def route1204 : Chain :=
  ⟨⟨4799095570, 19327352832⟩, 31, [], 31⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4799095570 19327352832 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 260448 (mod 1048576): B = 4800588562 (mod 19327352832), clock 31, endpoint 288686153 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨4800588562, 19327352832⟩, 31, [], 31⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800588562 19327352832 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 260780 (mod 1048576): B = 4806707986 (mod 19327352832), clock 31, endpoint 867162449 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨4806707986, 19327352832⟩, 31, [], 31⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806707986 19327352832 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 261217 (mod 1048576): B = 4814762770 (mod 19327352832), clock 31, endpoint 96512843 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨4814762770, 19327352832⟩, 31, [], 31⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814762770 19327352832 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 261256 (mod 1048576): B = 4815481618 (mod 19327352832), clock 31, endpoint 96527252 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨4815481618, 19327352832⟩, 31, [], 31⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815481618 19327352832 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 261313 (mod 1048576): B = 4816532242 (mod 19327352832), clock 31, endpoint 96548312 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨4816532242, 19327352832⟩, 31, [], 31⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816532242 19327352832 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 261390 (mod 1048576): B = 4817951506 (mod 19327352832), clock 31, endpoint 32192255 + 129140163 z. -/
def route1210 : Chain :=
  ⟨⟨4817951506, 19327352832⟩, 31, [], 31⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817951506 19327352832 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 261602 (mod 1048576): B = 4821859090 (mod 19327352832), clock 31, endpoint 32218364 + 129140163 z. -/
def route1211 : Chain :=
  ⟨⟨4821859090, 19327352832⟩, 31, [], 31⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821859090 19327352832 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 262232 (mod 1048576): B = 4833471250 (mod 19327352832), clock 31, endpoint 32295953 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨4833471250, 19327352832⟩, 31, [], 31⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4833471250 19327352832 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 262275 (mod 1048576): B = 4834263826 (mod 19327352832), clock 31, endpoint 290711234 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨4834263826, 19327352832⟩, 31, [], 31⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834263826 19327352832 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 262832 (mod 1048576): B = 4844530450 (mod 19327352832), clock 31, endpoint 97109543 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨4844530450, 19327352832⟩, 31, [], 31⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4844530450 19327352832 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 263025 (mod 1048576): B = 4848087826 (mod 19327352832), clock 31, endpoint 97180850 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨4848087826, 19327352832⟩, 31, [], 31⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848087826 19327352832 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 263052 (mod 1048576): B = 4848585490 (mod 19327352832), clock 31, endpoint 291572480 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨4848585490, 19327352832⟩, 31, [], 31⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848585490 19327352832 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 263121 (mod 1048576): B = 4849857298 (mod 19327352832), clock 31, endpoint 97216319 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨4849857298, 19327352832⟩, 31, [], 31⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4849857298 19327352832 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 263330 (mod 1048576): B = 4853709586 (mod 19327352832), clock 31, endpoint 97293539 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨4853709586, 19327352832⟩, 31, [], 31⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4853709586 19327352832 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 263622 (mod 1048576): B = 4859091730 (mod 19327352832), clock 31, endpoint 32467142 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨4859091730, 19327352832⟩, 31, [], 31⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859091730 19327352832 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 263671 (mod 1048576): B = 4859994898 (mod 19327352832), clock 31, endpoint 97419530 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨4859994898, 19327352832⟩, 31, [], 31⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859994898 19327352832 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 263906 (mod 1048576): B = 4864326418 (mod 19327352832), clock 31, endpoint 10834040 + 43046721 z. -/
def route1221 : Chain :=
  ⟨⟨4864326418, 19327352832⟩, 31, [], 31⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864326418 19327352832 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 264197 (mod 1048576): B = 4869690130 (mod 19327352832), clock 31, endpoint 292841615 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨4869690130, 19327352832⟩, 31, [], 31⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869690130 19327352832 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 264436 (mod 1048576): B = 4874095378 (mod 19327352832), clock 31, endpoint 32567393 + 129140163 z. -/
def route1223 : Chain :=
  ⟨⟨4874095378, 19327352832⟩, 31, [], 31⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4874095378 19327352832 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 264638 (mod 1048576): B = 4877818642 (mod 19327352832), clock 31, endpoint 10864091 + 43046721 z. -/
def route1224 : Chain :=
  ⟨⟨4877818642, 19327352832⟩, 31, [], 31⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877818642 19327352832 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 264884 (mod 1048576): B = 4882352914 (mod 19327352832), clock 31, endpoint 97867703 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨4882352914, 19327352832⟩, 31, [], 31⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4882352914 19327352832 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 264908 (mod 1048576): B = 4882795282 (mod 19327352832), clock 31, endpoint 32625524 + 129140163 z. -/
def route1226 : Chain :=
  ⟨⟨4882795282, 19327352832⟩, 31, [], 31⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4882795282 19327352832 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 264967 (mod 1048576): B = 4883882770 (mod 19327352832), clock 31, endpoint 97898366 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨4883882770, 19327352832⟩, 31, [], 31⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4883882770 19327352832 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 265430 (mod 1048576): B = 4892416786 (mod 19327352832), clock 31, endpoint 32689811 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨4892416786, 19327352832⟩, 31, [], 31⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4892416786 19327352832 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 265470 (mod 1048576): B = 4893154066 (mod 19327352832), clock 31, endpoint 98084216 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨4893154066, 19327352832⟩, 31, [], 31⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4893154066 19327352832 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 265518 (mod 1048576): B = 4894038802 (mod 19327352832), clock 31, endpoint 10900217 + 43046721 z. -/
def route1230 : Chain :=
  ⟨⟨4894038802, 19327352832⟩, 31, [], 31⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894038802 19327352832 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 266281 (mod 1048576): B = 4908102418 (mod 19327352832), clock 31, endpoint 885454679 + 3486784401 z. -/
def route1231 : Chain :=
  ⟨⟨4908102418, 19327352832⟩, 31, [], 31⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908102418 19327352832 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 266641 (mod 1048576): B = 4914737938 (mod 19327352832), clock 31, endpoint 98516864 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨4914737938, 19327352832⟩, 31, [], 31⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914737938 19327352832 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 266945 (mod 1048576): B = 4920341266 (mod 19327352832), clock 31, endpoint 98629184 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨4920341266, 19327352832⟩, 31, [], 31⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4920341266 19327352832 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 267040 (mod 1048576): B = 4922092306 (mod 19327352832), clock 31, endpoint 98664284 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨4922092306, 19327352832⟩, 31, [], 31⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4922092306 19327352832 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 267155 (mod 1048576): B = 4924211986 (mod 19327352832), clock 31, endpoint 98706773 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨4924211986, 19327352832⟩, 31, [], 31⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924211986 19327352832 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 267174 (mod 1048576): B = 4924562194 (mod 19327352832), clock 31, endpoint 98713793 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨4924562194, 19327352832⟩, 31, [], 31⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924562194 19327352832 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 267180 (mod 1048576): B = 4924672786 (mod 19327352832), clock 31, endpoint 10968446 + 43046721 z. -/
def route1237 : Chain :=
  ⟨⟨4924672786, 19327352832⟩, 31, [], 31⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924672786 19327352832 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 267254 (mod 1048576): B = 4926036754 (mod 19327352832), clock 31, endpoint 32914451 + 129140163 z. -/
def route1238 : Chain :=
  ⟨⟨4926036754, 19327352832⟩, 31, [], 31⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926036754 19327352832 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 267564 (mod 1048576): B = 4931750674 (mod 19327352832), clock 31, endpoint 296573663 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨4931750674, 19327352832⟩, 31, [], 31⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931750674 19327352832 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 267668 (mod 1048576): B = 4933667602 (mod 19327352832), clock 31, endpoint 10988480 + 43046721 z. -/
def route1240 : Chain :=
  ⟨⟨4933667602, 19327352832⟩, 31, [], 31⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933667602 19327352832 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 267841 (mod 1048576): B = 4936856338 (mod 19327352832), clock 31, endpoint 890642081 + 3486784401 z. -/
def route1241 : Chain :=
  ⟨⟨4936856338, 19327352832⟩, 31, [], 31⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936856338 19327352832 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 268055 (mod 1048576): B = 4940800786 (mod 19327352832), clock 31, endpoint 33013100 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨4940800786, 19327352832⟩, 31, [], 31⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4940800786 19327352832 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 268136 (mod 1048576): B = 4942293778 (mod 19327352832), clock 31, endpoint 297207677 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨4942293778, 19327352832⟩, 31, [], 31⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942293778 19327352832 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 268142 (mod 1048576): B = 4942404370 (mod 19327352832), clock 31, endpoint 99071444 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨4942404370, 19327352832⟩, 31, [], 31⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942404370 19327352832 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 268596 (mod 1048576): B = 4950772498 (mod 19327352832), clock 31, endpoint 11026577 + 43046721 z. -/
def route1245 : Chain :=
  ⟨⟨4950772498, 19327352832⟩, 31, [], 31⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950772498 19327352832 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 269001 (mod 1048576): B = 4958237458 (mod 19327352832), clock 31, endpoint 99388820 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨4958237458, 19327352832⟩, 31, [], 31⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958237458 19327352832 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 269372 (mod 1048576): B = 4965075730 (mod 19327352832), clock 31, endpoint 298577684 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨4965075730, 19327352832⟩, 31, [], 31⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4965075730 19327352832 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 269806 (mod 1048576): B = 4973075218 (mod 19327352832), clock 31, endpoint 33228749 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨4973075218, 19327352832⟩, 31, [], 31⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973075218 19327352832 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 270113 (mod 1048576): B = 4978733842 (mod 19327352832), clock 31, endpoint 299399024 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨4978733842, 19327352832⟩, 31, [], 31⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4978733842 19327352832 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 270201 (mod 1048576): B = 4980355858 (mod 19327352832), clock 31, endpoint 898489685 + 3486784401 z. -/
def route1250 : Chain :=
  ⟨⟨4980355858, 19327352832⟩, 31, [], 31⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980355858 19327352832 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 270998 (mod 1048576): B = 4995046162 (mod 19327352832), clock 31, endpoint 100126658 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨4995046162, 19327352832⟩, 31, [], 31⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4995046162 19327352832 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 271024 (mod 1048576): B = 4995525394 (mod 19327352832), clock 31, endpoint 11126252 + 43046721 z. -/
def route1252 : Chain :=
  ⟨⟨4995525394, 19327352832⟩, 31, [], 31⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4995525394 19327352832 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 271112 (mod 1048576): B = 4997147410 (mod 19327352832), clock 31, endpoint 100168778 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨4997147410, 19327352832⟩, 31, [], 31⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997147410 19327352832 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 271246 (mod 1048576): B = 4999617298 (mod 19327352832), clock 31, endpoint 100218287 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨4999617298, 19327352832⟩, 31, [], 31⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4999617298 19327352832 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 271358 (mod 1048576): B = 5001681682 (mod 19327352832), clock 31, endpoint 33419891 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨5001681682, 19327352832⟩, 31, [], 31⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5001681682 19327352832 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 271609 (mod 1048576): B = 5006308114 (mod 19327352832), clock 31, endpoint 903171647 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨5006308114, 19327352832⟩, 31, [], 31⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006308114 19327352832 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 271842 (mod 1048576): B = 5010602770 (mod 19327352832), clock 31, endpoint 33479498 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨5010602770, 19327352832⟩, 31, [], 31⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010602770 19327352832 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 272392 (mod 1048576): B = 5020740370 (mod 19327352832), clock 31, endpoint 301925108 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨5020740370, 19327352832⟩, 31, [], 31⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5020740370 19327352832 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 273076 (mod 1048576): B = 5033347858 (mod 19327352832), clock 31, endpoint 11210492 + 43046721 z. -/
def route1259 : Chain :=
  ⟨⟨5033347858, 19327352832⟩, 31, [], 31⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033347858 19327352832 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 273148 (mod 1048576): B = 5034674962 (mod 19327352832), clock 31, endpoint 100921025 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨5034674962, 19327352832⟩, 31, [], 31⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034674962 19327352832 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 273240 (mod 1048576): B = 5036370706 (mod 19327352832), clock 31, endpoint 100955018 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨5036370706, 19327352832⟩, 31, [], 31⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036370706 19327352832 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 273262 (mod 1048576): B = 5036776210 (mod 19327352832), clock 31, endpoint 100963145 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨5036776210, 19327352832⟩, 31, [], 31⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036776210 19327352832 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 273318 (mod 1048576): B = 5037808402 (mod 19327352832), clock 31, endpoint 302951504 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨5037808402, 19327352832⟩, 31, [], 31⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5037808402 19327352832 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 273460 (mod 1048576): B = 5040425746 (mod 19327352832), clock 31, endpoint 303108905 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨5040425746, 19327352832⟩, 31, [], 31⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040425746 19327352832 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 273476 (mod 1048576): B = 5040720658 (mod 19327352832), clock 31, endpoint 33680738 + 129140163 z. -/
def route1265 : Chain :=
  ⟨⟨5040720658, 19327352832⟩, 31, [], 31⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040720658 19327352832 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 273858 (mod 1048576): B = 5047761682 (mod 19327352832), clock 31, endpoint 11242595 + 43046721 z. -/
def route1266 : Chain :=
  ⟨⟨5047761682, 19327352832⟩, 31, [], 31⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047761682 19327352832 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 273908 (mod 1048576): B = 5048683282 (mod 19327352832), clock 31, endpoint 101201825 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨5048683282, 19327352832⟩, 31, [], 31⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5048683282 19327352832 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 274020 (mod 1048576): B = 5050747666 (mod 19327352832), clock 31, endpoint 11249246 + 43046721 z. -/
def route1268 : Chain :=
  ⟨⟨5050747666, 19327352832⟩, 31, [], 31⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5050747666 19327352832 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 274120 (mod 1048576): B = 5052590866 (mod 19327352832), clock 31, endpoint 911521370 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨5052590866, 19327352832⟩, 31, [], 31⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052590866 19327352832 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 274168 (mod 1048576): B = 5053475602 (mod 19327352832), clock 31, endpoint 303893660 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨5053475602, 19327352832⟩, 31, [], 31⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053475602 19327352832 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 274473 (mod 1048576): B = 5059097362 (mod 19327352832), clock 31, endpoint 2738085545 + 10460353203 z. -/
def route1271 : Chain :=
  ⟨⟨5059097362, 19327352832⟩, 31, [], 31⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059097362 19327352832 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 274884 (mod 1048576): B = 5066672914 (mod 19327352832), clock 31, endpoint 11284715 + 43046721 z. -/
def route1272 : Chain :=
  ⟨⟨5066672914, 19327352832⟩, 31, [], 31⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5066672914 19327352832 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 274926 (mod 1048576): B = 5067447058 (mod 19327352832), clock 31, endpoint 304733846 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨5067447058, 19327352832⟩, 31, [], 31⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5067447058 19327352832 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 275052 (mod 1048576): B = 5069769490 (mod 19327352832), clock 31, endpoint 101624501 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨5069769490, 19327352832⟩, 31, [], 31⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069769490 19327352832 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 275537 (mod 1048576): B = 5078709010 (mod 19327352832), clock 31, endpoint 305411087 + 1162261467 z. -/
def route1275 : Chain :=
  ⟨⟨5078709010, 19327352832⟩, 31, [], 31⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078709010 19327352832 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 275545 (mod 1048576): B = 5078856466 (mod 19327352832), clock 31, endpoint 101806652 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨5078856466, 19327352832⟩, 31, [], 31⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078856466 19327352832 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 275553 (mod 1048576): B = 5079003922 (mod 19327352832), clock 31, endpoint 33936536 + 129140163 z. -/
def route1277 : Chain :=
  ⟨⟨5079003922, 19327352832⟩, 31, [], 31⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079003922 19327352832 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 275681 (mod 1048576): B = 5081363218 (mod 19327352832), clock 31, endpoint 916712093 + 3486784401 z. -/
def route1278 : Chain :=
  ⟨⟨5081363218, 19327352832⟩, 31, [], 31⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081363218 19327352832 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 275887 (mod 1048576): B = 5085160210 (mod 19327352832), clock 31, endpoint 101933012 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨5085160210, 19327352832⟩, 31, [], 31⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5085160210 19327352832 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 276001 (mod 1048576): B = 5087261458 (mod 19327352832), clock 31, endpoint 101975132 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨5087261458, 19327352832⟩, 31, [], 31⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087261458 19327352832 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 276350 (mod 1048576): B = 5093694226 (mod 19327352832), clock 31, endpoint 11344898 + 43046721 z. -/
def route1281 : Chain :=
  ⟨⟨5093694226, 19327352832⟩, 31, [], 31⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093694226 19327352832 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 276878 (mod 1048576): B = 5103426322 (mod 19327352832), clock 31, endpoint 102299159 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨5103426322, 19327352832⟩, 31, [], 31⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103426322 19327352832 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 277031 (mod 1048576): B = 5106246418 (mod 19327352832), clock 31, endpoint 102355688 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨5106246418, 19327352832⟩, 31, [], 31⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5106246418 19327352832 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 277126 (mod 1048576): B = 5107997458 (mod 19327352832), clock 31, endpoint 102390788 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨5107997458, 19327352832⟩, 31, [], 31⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107997458 19327352832 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 277509 (mod 1048576): B = 5115056914 (mod 19327352832), clock 31, endpoint 307596887 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨5115056914, 19327352832⟩, 31, [], 31⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5115056914 19327352832 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 277776 (mod 1048576): B = 5119978258 (mod 19327352832), clock 31, endpoint 34210316 + 129140163 z. -/
def route1286 : Chain :=
  ⟨⟨5119978258, 19327352832⟩, 31, [], 31⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5119978258 19327352832 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 277779 (mod 1048576): B = 5120033554 (mod 19327352832), clock 31, endpoint 34210685 + 129140163 z. -/
def route1287 : Chain :=
  ⟨⟨5120033554, 19327352832⟩, 31, [], 31⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120033554 19327352832 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 278344 (mod 1048576): B = 5130447634 (mod 19327352832), clock 31, endpoint 102840806 + 387420489 z. -/
def route1288 : Chain :=
  ⟨⟨5130447634, 19327352832⟩, 31, [], 31⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5130447634 19327352832 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 278821 (mod 1048576): B = 5139239698 (mod 19327352832), clock 31, endpoint 927153398 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨5139239698, 19327352832⟩, 31, [], 31⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5139239698 19327352832 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 278876 (mod 1048576): B = 5140253458 (mod 19327352832), clock 31, endpoint 103037366 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨5140253458, 19327352832⟩, 31, [], 31⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140253458 19327352832 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 279029 (mod 1048576): B = 5143073554 (mod 19327352832), clock 31, endpoint 103093895 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨5143073554, 19327352832⟩, 31, [], 31⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143073554 19327352832 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 279128 (mod 1048576): B = 5144898322 (mod 19327352832), clock 31, endpoint 34376825 + 129140163 z. -/
def route1292 : Chain :=
  ⟨⟨5144898322, 19327352832⟩, 31, [], 31⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5144898322 19327352832 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 279332 (mod 1048576): B = 5148658450 (mod 19327352832), clock 31, endpoint 103205846 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨5148658450, 19327352832⟩, 31, [], 31⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148658450 19327352832 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 279433 (mod 1048576): B = 5150520082 (mod 19327352832), clock 31, endpoint 309729485 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨5150520082, 19327352832⟩, 31, [], 31⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150520082 19327352832 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 279438 (mod 1048576): B = 5150612242 (mod 19327352832), clock 31, endpoint 309735029 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨5150612242, 19327352832⟩, 31, [], 31⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150612242 19327352832 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 279544 (mod 1048576): B = 5152566034 (mod 19327352832), clock 31, endpoint 8366018033 + 31381059609 z. -/
def route1296 : Chain :=
  ⟨⟨5152566034, 19327352832⟩, 31, [], 31⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5152566034 19327352832 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 280008 (mod 1048576): B = 5161118482 (mod 19327352832), clock 31, endpoint 310366829 + 1162261467 z. -/
def route1297 : Chain :=
  ⟨⟨5161118482, 19327352832⟩, 31, [], 31⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5161118482 19327352832 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 280137 (mod 1048576): B = 5163496210 (mod 19327352832), clock 31, endpoint 310509812 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨5163496210, 19327352832⟩, 31, [], 31⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163496210 19327352832 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 280268 (mod 1048576): B = 5165910802 (mod 19327352832), clock 31, endpoint 34517225 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨5165910802, 19327352832⟩, 31, [], 31⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165910802 19327352832 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 280308 (mod 1048576): B = 5166648082 (mod 19327352832), clock 31, endpoint 11507384 + 43046721 z. -/
def route1300 : Chain :=
  ⟨⟨5166648082, 19327352832⟩, 31, [], 31⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166648082 19327352832 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 280716 (mod 1048576): B = 5174168338 (mod 19327352832), clock 31, endpoint 103717199 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨5174168338, 19327352832⟩, 31, [], 31⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5174168338 19327352832 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 281050 (mod 1048576): B = 5180324626 (mod 19327352832), clock 31, endpoint 34613534 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨5180324626, 19327352832⟩, 31, [], 31⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180324626 19327352832 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 281065 (mod 1048576): B = 5180601106 (mod 19327352832), clock 31, endpoint 103846142 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨5180601106, 19327352832⟩, 31, [], 31⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180601106 19327352832 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 281208 (mod 1048576): B = 5183236882 (mod 19327352832), clock 31, endpoint 311696930 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨5183236882, 19327352832⟩, 31, [], 31⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183236882 19327352832 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 281265 (mod 1048576): B = 5184287506 (mod 19327352832), clock 31, endpoint 311760110 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨5184287506, 19327352832⟩, 31, [], 31⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5184287506 19327352832 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 281432 (mod 1048576): B = 5187365650 (mod 19327352832), clock 31, endpoint 11553527 + 43046721 z. -/
def route1306 : Chain :=
  ⟨⟨5187365650, 19327352832⟩, 31, [], 31⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5187365650 19327352832 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 281561 (mod 1048576): B = 5189743378 (mod 19327352832), clock 31, endpoint 936264602 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨5189743378, 19327352832⟩, 31, [], 31⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189743378 19327352832 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 281656 (mod 1048576): B = 5191494418 (mod 19327352832), clock 31, endpoint 936580502 + 3486784401 z. -/
def route1308 : Chain :=
  ⟨⟨5191494418, 19327352832⟩, 31, [], 31⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191494418 19327352832 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 281680 (mod 1048576): B = 5191936786 (mod 19327352832), clock 31, endpoint 34691123 + 129140163 z. -/
def route1309 : Chain :=
  ⟨⟨5191936786, 19327352832⟩, 31, [], 31⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191936786 19327352832 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 282245 (mod 1048576): B = 5202350866 (mod 19327352832), clock 31, endpoint 104282120 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨5202350866, 19327352832⟩, 31, [], 31⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5202350866 19327352832 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 282500 (mod 1048576): B = 5207051026 (mod 19327352832), clock 31, endpoint 313129010 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨5207051026, 19327352832⟩, 31, [], 31⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207051026 19327352832 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 282872 (mod 1048576): B = 5213907730 (mod 19327352832), clock 31, endpoint 104513780 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨5213907730, 19327352832⟩, 31, [], 31⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213907730 19327352832 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 283017 (mod 1048576): B = 5216580370 (mod 19327352832), clock 31, endpoint 2823318524 + 10460353203 z. -/
def route1313 : Chain :=
  ⟨⟨5216580370, 19327352832⟩, 31, [], 31⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216580370 19327352832 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 283073 (mod 1048576): B = 5217612562 (mod 19327352832), clock 31, endpoint 313764131 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨5217612562, 19327352832⟩, 31, [], 31⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217612562 19327352832 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 283234 (mod 1048576): B = 5220580114 (mod 19327352832), clock 31, endpoint 104647529 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨5220580114, 19327352832⟩, 31, [], 31⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5220580114 19327352832 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 283270 (mod 1048576): B = 5221243666 (mod 19327352832), clock 31, endpoint 313982489 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨5221243666, 19327352832⟩, 31, [], 31⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221243666 19327352832 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 283501 (mod 1048576): B = 5225501458 (mod 19327352832), clock 31, endpoint 34915394 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨5225501458, 19327352832⟩, 31, [], 31⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5225501458 19327352832 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 283582 (mod 1048576): B = 5226994450 (mod 19327352832), clock 31, endpoint 11641790 + 43046721 z. -/
def route1318 : Chain :=
  ⟨⟨5226994450, 19327352832⟩, 31, [], 31⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5226994450 19327352832 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 284001 (mod 1048576): B = 5234717458 (mod 19327352832), clock 31, endpoint 34976972 + 129140163 z. -/
def route1319 : Chain :=
  ⟨⟨5234717458, 19327352832⟩, 31, [], 31⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5234717458 19327352832 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 284025 (mod 1048576): B = 5235159826 (mod 19327352832), clock 31, endpoint 314819345 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨5235159826, 19327352832⟩, 31, [], 31⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5235159826 19327352832 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 284286 (mod 1048576): B = 5239970578 (mod 19327352832), clock 31, endpoint 35012072 + 129140163 z. -/
def route1321 : Chain :=
  ⟨⟨5239970578, 19327352832⟩, 31, [], 31⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5239970578 19327352832 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 284813 (mod 1048576): B = 5249684242 (mod 19327352832), clock 31, endpoint 105230927 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨5249684242, 19327352832⟩, 31, [], 31⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249684242 19327352832 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 284943 (mod 1048576): B = 5252080402 (mod 19327352832), clock 31, endpoint 105278960 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨5252080402, 19327352832⟩, 31, [], 31⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5252080402 19327352832 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 284947 (mod 1048576): B = 5252154130 (mod 19327352832), clock 31, endpoint 105280436 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨5252154130, 19327352832⟩, 31, [], 31⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5252154130 19327352832 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 285137 (mod 1048576): B = 5255656210 (mod 19327352832), clock 31, endpoint 105350636 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨5255656210, 19327352832⟩, 31, [], 31⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255656210 19327352832 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 285448 (mod 1048576): B = 5261388562 (mod 19327352832), clock 31, endpoint 35155181 + 129140163 z. -/
def route1326 : Chain :=
  ⟨⟨5261388562, 19327352832⟩, 31, [], 31⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261388562 19327352832 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 285557 (mod 1048576): B = 5263397650 (mod 19327352832), clock 31, endpoint 949552328 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨5263397650, 19327352832⟩, 31, [], 31⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263397650 19327352832 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 285611 (mod 1048576): B = 5264392978 (mod 19327352832), clock 31, endpoint 316577297 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨5264392978, 19327352832⟩, 31, [], 31⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264392978 19327352832 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 285633 (mod 1048576): B = 5264798482 (mod 19327352832), clock 31, endpoint 949805048 + 3486784401 z. -/
def route1329 : Chain :=
  ⟨⟨5264798482, 19327352832⟩, 31, [], 31⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264798482 19327352832 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 285638 (mod 1048576): B = 5264890642 (mod 19327352832), clock 31, endpoint 35178581 + 129140163 z. -/
def route1330 : Chain :=
  ⟨⟨5264890642, 19327352832⟩, 31, [], 31⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264890642 19327352832 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 286792 (mod 1048576): B = 5286161170 (mod 19327352832), clock 31, endpoint 105962114 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨5286161170, 19327352832⟩, 31, [], 31⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286161170 19327352832 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 286887 (mod 1048576): B = 5287912210 (mod 19327352832), clock 31, endpoint 105997214 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨5287912210, 19327352832⟩, 31, [], 31⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287912210 19327352832 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 286917 (mod 1048576): B = 5288465170 (mod 19327352832), clock 31, endpoint 318024893 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨5288465170, 19327352832⟩, 31, [], 31⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288465170 19327352832 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 286970 (mod 1048576): B = 5289442066 (mod 19327352832), clock 31, endpoint 11780876 + 43046721 z. -/
def route1334 : Chain :=
  ⟨⟨5289442066, 19327352832⟩, 31, [], 31⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289442066 19327352832 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 287145 (mod 1048576): B = 5292667666 (mod 19327352832), clock 31, endpoint 318277613 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨5292667666, 19327352832⟩, 31, [], 31⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5292667666 19327352832 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 287598 (mod 1048576): B = 5301017362 (mod 19327352832), clock 31, endpoint 35419970 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨5301017362, 19327352832⟩, 31, [], 31⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5301017362 19327352832 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 287704 (mod 1048576): B = 5302971154 (mod 19327352832), clock 31, endpoint 106299074 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨5302971154, 19327352832⟩, 31, [], 31⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5302971154 19327352832 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 287788 (mod 1048576): B = 5304519442 (mod 19327352832), clock 31, endpoint 35443370 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨5304519442, 19327352832⟩, 31, [], 31⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304519442 19327352832 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 287906 (mod 1048576): B = 5306694418 (mod 19327352832), clock 31, endpoint 319121120 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨5306694418, 19327352832⟩, 31, [], 31⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5306694418 19327352832 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 287932 (mod 1048576): B = 5307173650 (mod 19327352832), clock 31, endpoint 106383314 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨5307173650, 19327352832⟩, 31, [], 31⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5307173650 19327352832 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 288040 (mod 1048576): B = 5309164306 (mod 19327352832), clock 31, endpoint 319269647 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨5309164306, 19327352832⟩, 31, [], 31⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309164306 19327352832 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 288649 (mod 1048576): B = 5320389394 (mod 19327352832), clock 31, endpoint 319944674 + 1162261467 z. -/
def route1342 : Chain :=
  ⟨⟨5320389394, 19327352832⟩, 31, [], 31⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5320389394 19327352832 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 288833 (mod 1048576): B = 5323780882 (mod 19327352832), clock 31, endpoint 320148623 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨5323780882, 19327352832⟩, 31, [], 31⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323780882 19327352832 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 288890 (mod 1048576): B = 5324831506 (mod 19327352832), clock 31, endpoint 35579090 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨5324831506, 19327352832⟩, 31, [], 31⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5324831506 19327352832 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 288908 (mod 1048576): B = 5325163282 (mod 19327352832), clock 31, endpoint 11860436 + 43046721 z. -/
def route1345 : Chain :=
  ⟨⟨5325163282, 19327352832⟩, 31, [], 31⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5325163282 19327352832 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 289304 (mod 1048576): B = 5332462354 (mod 19327352832), clock 31, endpoint 106890230 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨5332462354, 19327352832⟩, 31, [], 31⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5332462354 19327352832 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 289596 (mod 1048576): B = 5337844498 (mod 19327352832), clock 31, endpoint 35666039 + 129140163 z. -/
def route1347 : Chain :=
  ⟨⟨5337844498, 19327352832⟩, 31, [], 31⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5337844498 19327352832 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 290465 (mod 1048576): B = 5353861906 (mod 19327352832), clock 31, endpoint 965872694 + 3486784401 z. -/
def route1348 : Chain :=
  ⟨⟨5353861906, 19327352832⟩, 31, [], 31⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353861906 19327352832 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 291112 (mod 1048576): B = 5365787410 (mod 19327352832), clock 31, endpoint 107558237 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨5365787410, 19327352832⟩, 31, [], 31⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365787410 19327352832 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 291116 (mod 1048576): B = 5365861138 (mod 19327352832), clock 31, endpoint 35853239 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨5365861138, 19327352832⟩, 31, [], 31⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365861138 19327352832 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 291426 (mod 1048576): B = 5371575058 (mod 19327352832), clock 31, endpoint 323022755 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨5371575058, 19327352832⟩, 31, [], 31⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371575058 19327352832 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 291513 (mod 1048576): B = 5373178642 (mod 19327352832), clock 31, endpoint 969357557 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨5373178642, 19327352832⟩, 31, [], 31⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373178642 19327352832 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 291860 (mod 1048576): B = 5379574546 (mod 19327352832), clock 31, endpoint 35944868 + 129140163 z. -/
def route1353 : Chain :=
  ⟨⟨5379574546, 19327352832⟩, 31, [], 31⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5379574546 19327352832 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 292169 (mod 1048576): B = 5385270034 (mod 19327352832), clock 31, endpoint 323846309 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨5385270034, 19327352832⟩, 31, [], 31⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5385270034 19327352832 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 292400 (mod 1048576): B = 5389527826 (mod 19327352832), clock 31, endpoint 108034118 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨5389527826, 19327352832⟩, 31, [], 31⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5389527826 19327352832 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 292444 (mod 1048576): B = 5390338834 (mod 19327352832), clock 31, endpoint 972453377 + 3486784401 z. -/
def route1356 : Chain :=
  ⟨⟨5390338834, 19327352832⟩, 31, [], 31⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390338834 19327352832 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 292590 (mod 1048576): B = 5393029906 (mod 19327352832), clock 31, endpoint 108104321 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨5393029906, 19327352832⟩, 31, [], 31⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393029906 19327352832 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 292622 (mod 1048576): B = 5393619730 (mod 19327352832), clock 31, endpoint 12012905 + 43046721 z. -/
def route1358 : Chain :=
  ⟨⟨5393619730, 19327352832⟩, 31, [], 31⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393619730 19327352832 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 293072 (mod 1048576): B = 5401914130 (mod 19327352832), clock 31, endpoint 108282404 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨5401914130, 19327352832⟩, 31, [], 31⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401914130 19327352832 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 293396 (mod 1048576): B = 5407886098 (mod 19327352832), clock 31, endpoint 36134039 + 129140163 z. -/
def route1360 : Chain :=
  ⟨⟨5407886098, 19327352832⟩, 31, [], 31⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5407886098 19327352832 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 293625 (mod 1048576): B = 5412107026 (mod 19327352832), clock 31, endpoint 976380500 + 3486784401 z. -/
def route1361 : Chain :=
  ⟨⟨5412107026, 19327352832⟩, 31, [], 31⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412107026 19327352832 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 293776 (mod 1048576): B = 5414890258 (mod 19327352832), clock 31, endpoint 108542513 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨5414890258, 19327352832⟩, 31, [], 31⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5414890258 19327352832 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 293869 (mod 1048576): B = 5416604434 (mod 19327352832), clock 31, endpoint 108576875 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨5416604434, 19327352832⟩, 31, [], 31⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5416604434 19327352832 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 293939 (mod 1048576): B = 5417894674 (mod 19327352832), clock 31, endpoint 325808210 + 1162261467 z. -/
def route1364 : Chain :=
  ⟨⟨5417894674, 19327352832⟩, 31, [], 31⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5417894674 19327352832 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 294120 (mod 1048576): B = 5421230866 (mod 19327352832), clock 31, endpoint 978026501 + 3486784401 z. -/
def route1365 : Chain :=
  ⟨⟨5421230866, 19327352832⟩, 31, [], 31⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5421230866 19327352832 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 294860 (mod 1048576): B = 5434870546 (mod 19327352832), clock 31, endpoint 108943022 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨5434870546, 19327352832⟩, 31, [], 31⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434870546 19327352832 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 295469 (mod 1048576): B = 5446095634 (mod 19327352832), clock 31, endpoint 109168031 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨5446095634, 19327352832⟩, 31, [], 31⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446095634 19327352832 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 295612 (mod 1048576): B = 5448731410 (mod 19327352832), clock 31, endpoint 327662597 + 1162261467 z. -/
def route1368 : Chain :=
  ⟨⟨5448731410, 19327352832⟩, 31, [], 31⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448731410 19327352832 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 295648 (mod 1048576): B = 5449394962 (mod 19327352832), clock 31, endpoint 983107493 + 3486784401 z. -/
def route1369 : Chain :=
  ⟨⟨5449394962, 19327352832⟩, 31, [], 31⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5449394962 19327352832 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 295704 (mod 1048576): B = 5450427154 (mod 19327352832), clock 31, endpoint 36418286 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨5450427154, 19327352832⟩, 31, [], 31⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450427154 19327352832 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 296193 (mod 1048576): B = 5459440402 (mod 19327352832), clock 31, endpoint 109435529 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨5459440402, 19327352832⟩, 31, [], 31⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459440402 19327352832 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 297036 (mod 1048576): B = 5474978578 (mod 19327352832), clock 31, endpoint 12194111 + 43046721 z. -/
def route1372 : Chain :=
  ⟨⟨5474978578, 19327352832⟩, 31, [], 31⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474978578 19327352832 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 297452 (mod 1048576): B = 5482646290 (mod 19327352832), clock 31, endpoint 36633566 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨5482646290, 19327352832⟩, 31, [], 31⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482646290 19327352832 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 297566 (mod 1048576): B = 5484747538 (mod 19327352832), clock 31, endpoint 36647606 + 129140163 z. -/
def route1374 : Chain :=
  ⟨⟨5484747538, 19327352832⟩, 31, [], 31⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5484747538 19327352832 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 297656 (mod 1048576): B = 5486406418 (mod 19327352832), clock 31, endpoint 109976069 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨5486406418, 19327352832⟩, 31, [], 31⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5486406418 19327352832 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 297819 (mod 1048576): B = 5489410834 (mod 19327352832), clock 31, endpoint 330108878 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨5489410834, 19327352832⟩, 31, [], 31⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5489410834 19327352832 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 297897 (mod 1048576): B = 5490848530 (mod 19327352832), clock 31, endpoint 330195332 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨5490848530, 19327352832⟩, 31, [], 31⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5490848530 19327352832 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 298381 (mod 1048576): B = 5499769618 (mod 19327352832), clock 31, endpoint 992195426 + 3486784401 z. -/
def route1378 : Chain :=
  ⟨⟨5499769618, 19327352832⟩, 31, [], 31⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499769618 19327352832 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 298796 (mod 1048576): B = 5507418898 (mod 19327352832), clock 31, endpoint 110397269 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨5507418898, 19327352832⟩, 31, [], 31⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507418898 19327352832 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 298876 (mod 1048576): B = 5508893458 (mod 19327352832), clock 31, endpoint 110426825 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨5508893458, 19327352832⟩, 31, [], 31⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5508893458 19327352832 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 298935 (mod 1048576): B = 5509980946 (mod 19327352832), clock 31, endpoint 331345871 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨5509980946, 19327352832⟩, 31, [], 31⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5509980946 19327352832 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 299216 (mod 1048576): B = 5515160338 (mod 19327352832), clock 31, endpoint 331657337 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨5515160338, 19327352832⟩, 31, [], 31⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515160338 19327352832 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 299285 (mod 1048576): B = 5516432146 (mod 19327352832), clock 31, endpoint 331733819 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨5516432146, 19327352832⟩, 31, [], 31⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5516432146 19327352832 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 299316 (mod 1048576): B = 5517003538 (mod 19327352832), clock 31, endpoint 12287711 + 43046721 z. -/
def route1384 : Chain :=
  ⟨⟨5517003538, 19327352832⟩, 31, [], 31⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517003538 19327352832 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 299716 (mod 1048576): B = 5524376338 (mod 19327352832), clock 31, endpoint 36912395 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨5524376338, 19327352832⟩, 31, [], 31⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524376338 19327352832 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 299971 (mod 1048576): B = 5529076498 (mod 19327352832), clock 31, endpoint 332494193 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨5529076498, 19327352832⟩, 31, [], 31⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529076498 19327352832 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 300152 (mod 1048576): B = 5532412690 (mod 19327352832), clock 31, endpoint 998084450 + 3486784401 z. -/
def route1387 : Chain :=
  ⟨⟨5532412690, 19327352832⟩, 31, [], 31⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5532412690 19327352832 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 300269 (mod 1048576): B = 5534569234 (mod 19327352832), clock 31, endpoint 12326834 + 43046721 z. -/
def route1388 : Chain :=
  ⟨⟨5534569234, 19327352832⟩, 31, [], 31⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534569234 19327352832 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 300284 (mod 1048576): B = 5534845714 (mod 19327352832), clock 31, endpoint 110947043 + 387420489 z. -/
def route1389 : Chain :=
  ⟨⟨5534845714, 19327352832⟩, 31, [], 31⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534845714 19327352832 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 300580 (mod 1048576): B = 5540301586 (mod 19327352832), clock 31, endpoint 26986706840 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨5540301586, 19327352832⟩, 31, [], 31⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540301586 19327352832 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 300745 (mod 1048576): B = 5543342866 (mod 19327352832), clock 31, endpoint 333352109 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨5543342866, 19327352832⟩, 31, [], 31⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543342866 19327352832 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 300779 (mod 1048576): B = 5543969554 (mod 19327352832), clock 31, endpoint 111129932 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨5543969554, 19327352832⟩, 31, [], 31⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543969554 19327352832 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 300782 (mod 1048576): B = 5544024850 (mod 19327352832), clock 31, endpoint 12347894 + 43046721 z. -/
def route1393 : Chain :=
  ⟨⟨5544024850, 19327352832⟩, 31, [], 31⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544024850 19327352832 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 300819 (mod 1048576): B = 5544706834 (mod 19327352832), clock 31, endpoint 333434132 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨5544706834, 19327352832⟩, 31, [], 31⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544706834 19327352832 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 300897 (mod 1048576): B = 5546144530 (mod 19327352832), clock 31, endpoint 37057844 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨5546144530, 19327352832⟩, 31, [], 31⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5546144530 19327352832 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 301064 (mod 1048576): B = 5549222674 (mod 19327352832), clock 31, endpoint 111235232 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨5549222674, 19327352832⟩, 31, [], 31⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549222674 19327352832 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 301182 (mod 1048576): B = 5551397650 (mod 19327352832), clock 31, endpoint 37092944 + 129140163 z. -/
def route1397 : Chain :=
  ⟨⟨5551397650, 19327352832⟩, 31, [], 31⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551397650 19327352832 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 301223 (mod 1048576): B = 5552153362 (mod 19327352832), clock 31, endpoint 37097993 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨5552153362, 19327352832⟩, 31, [], 31⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5552153362 19327352832 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 301480 (mod 1048576): B = 5556890386 (mod 19327352832), clock 31, endpoint 1002500390 + 3486784401 z. -/
def route1399 : Chain :=
  ⟨⟨5556890386, 19327352832⟩, 31, [], 31⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556890386 19327352832 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 301804 (mod 1048576): B = 5562862354 (mod 19327352832), clock 31, endpoint 334525925 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨5562862354, 19327352832⟩, 31, [], 31⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562862354 19327352832 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 302040 (mod 1048576): B = 5567212306 (mod 19327352832), clock 31, endpoint 37198613 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨5567212306, 19327352832⟩, 31, [], 31⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567212306 19327352832 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 302168 (mod 1048576): B = 5569571602 (mod 19327352832), clock 31, endpoint 1004788172 + 3486784401 z. -/
def route1402 : Chain :=
  ⟨⟨5569571602, 19327352832⟩, 31, [], 31⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569571602 19327352832 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 302216 (mod 1048576): B = 5570456338 (mod 19327352832), clock 31, endpoint 334982594 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨5570456338, 19327352832⟩, 31, [], 31⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5570456338 19327352832 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 302718 (mod 1048576): B = 5579709202 (mod 19327352832), clock 31, endpoint 111846341 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨5579709202, 19327352832⟩, 31, [], 31⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579709202 19327352832 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 302833 (mod 1048576): B = 5581828882 (mod 19327352832), clock 31, endpoint 111888830 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨5581828882, 19327352832⟩, 31, [], 31⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581828882 19327352832 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 302871 (mod 1048576): B = 5582529298 (mod 19327352832), clock 31, endpoint 111902870 + 387420489 z. -/
def route1406 : Chain :=
  ⟨⟨5582529298, 19327352832⟩, 31, [], 31⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5582529298 19327352832 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 302891 (mod 1048576): B = 5582897938 (mod 19327352832), clock 31, endpoint 111910259 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨5582897938, 19327352832⟩, 31, [], 31⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5582897938 19327352832 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 302920 (mod 1048576): B = 5583432466 (mod 19327352832), clock 31, endpoint 335762921 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨5583432466, 19327352832⟩, 31, [], 31⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5583432466 19327352832 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 302929 (mod 1048576): B = 5583598354 (mod 19327352832), clock 31, endpoint 111924299 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨5583598354, 19327352832⟩, 31, [], 31⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5583598354 19327352832 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 302990 (mod 1048576): B = 5584722706 (mod 19327352832), clock 31, endpoint 37315613 + 129140163 z. -/
def route1410 : Chain :=
  ⟨⟨5584722706, 19327352832⟩, 31, [], 31⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5584722706 19327352832 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 303333 (mod 1048576): B = 5591044882 (mod 19327352832), clock 31, endpoint 336220697 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨5591044882, 19327352832⟩, 31, [], 31⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591044882 19327352832 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 303503 (mod 1048576): B = 5594178322 (mod 19327352832), clock 31, endpoint 37378793 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨5594178322, 19327352832⟩, 31, [], 31⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5594178322 19327352832 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 303671 (mod 1048576): B = 5597274898 (mod 19327352832), clock 31, endpoint 112198448 + 387420489 z. -/
def route1413 : Chain :=
  ⟨⟨5597274898, 19327352832⟩, 31, [], 31⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597274898 19327352832 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 303929 (mod 1048576): B = 5602030354 (mod 19327352832), clock 31, endpoint 336881315 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨5602030354, 19327352832⟩, 31, [], 31⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602030354 19327352832 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 304113 (mod 1048576): B = 5605421842 (mod 19327352832), clock 31, endpoint 337085264 + 1162261467 z. -/
def route1415 : Chain :=
  ⟨⟨5605421842, 19327352832⟩, 31, [], 31⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605421842 19327352832 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 304497 (mod 1048576): B = 5612499730 (mod 19327352832), clock 31, endpoint 1012532690 + 3486784401 z. -/
def route1416 : Chain :=
  ⟨⟨5612499730, 19327352832⟩, 31, [], 31⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5612499730 19327352832 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 304888 (mod 1048576): B = 5619706642 (mod 19327352832), clock 31, endpoint 112648097 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨5619706642, 19327352832⟩, 31, [], 31⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619706642 19327352832 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 304899 (mod 1048576): B = 5619909394 (mod 19327352832), clock 31, endpoint 337956482 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨5619909394, 19327352832⟩, 31, [], 31⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619909394 19327352832 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 304956 (mod 1048576): B = 5620960018 (mod 19327352832), clock 31, endpoint 338019662 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨5620960018, 19327352832⟩, 31, [], 31⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620960018 19327352832 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 305314 (mod 1048576): B = 5627558674 (mod 19327352832), clock 31, endpoint 37601831 + 129140163 z. -/
def route1420 : Chain :=
  ⟨⟨5627558674, 19327352832⟩, 31, [], 31⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627558674 19327352832 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 305331 (mod 1048576): B = 5627872018 (mod 19327352832), clock 31, endpoint 338435318 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨5627872018, 19327352832⟩, 31, [], 31⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627872018 19327352832 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 305548 (mod 1048576): B = 5631871762 (mod 19327352832), clock 31, endpoint 112891949 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨5631871762, 19327352832⟩, 31, [], 31⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631871762 19327352832 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 305743 (mod 1048576): B = 5635466002 (mod 19327352832), clock 31, endpoint 112963997 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨5635466002, 19327352832⟩, 31, [], 31⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5635466002 19327352832 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 305782 (mod 1048576): B = 5636184850 (mod 19327352832), clock 31, endpoint 12553157 + 43046721 z. -/
def route1424 : Chain :=
  ⟨⟨5636184850, 19327352832⟩, 31, [], 31⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5636184850 19327352832 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 305841 (mod 1048576): B = 5637272338 (mod 19327352832), clock 31, endpoint 1017001838 + 3486784401 z. -/
def route1425 : Chain :=
  ⟨⟨5637272338, 19327352832⟩, 31, [], 31⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5637272338 19327352832 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 306145 (mod 1048576): B = 5642875666 (mod 19327352832), clock 31, endpoint 113112524 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨5642875666, 19327352832⟩, 31, [], 31⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5642875666 19327352832 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 306812 (mod 1048576): B = 5655169810 (mod 19327352832), clock 31, endpoint 1020230660 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨5655169810, 19327352832⟩, 31, [], 31⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655169810 19327352832 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 306821 (mod 1048576): B = 5655335698 (mod 19327352832), clock 31, endpoint 340086863 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨5655335698, 19327352832⟩, 31, [], 31⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655335698 19327352832 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 306963 (mod 1048576): B = 5657953042 (mod 19327352832), clock 31, endpoint 113414753 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨5657953042, 19327352832⟩, 31, [], 31⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5657953042 19327352832 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 306988 (mod 1048576): B = 5658413842 (mod 19327352832), clock 31, endpoint 12602666 + 43046721 z. -/
def route1430 : Chain :=
  ⟨⟨5658413842, 19327352832⟩, 31, [], 31⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5658413842 19327352832 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 307119 (mod 1048576): B = 5660828434 (mod 19327352832), clock 31, endpoint 37824131 + 129140163 z. -/
def route1431 : Chain :=
  ⟨⟨5660828434, 19327352832⟩, 31, [], 31⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5660828434 19327352832 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 307190 (mod 1048576): B = 5662137106 (mod 19327352832), clock 31, endpoint 113498624 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨5662137106, 19327352832⟩, 31, [], 31⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662137106 19327352832 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 307417 (mod 1048576): B = 5666321170 (mod 19327352832), clock 31, endpoint 1022242439 + 3486784401 z. -/
def route1433 : Chain :=
  ⟨⟨5666321170, 19327352832⟩, 31, [], 31⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666321170 19327352832 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 307424 (mod 1048576): B = 5666450194 (mod 19327352832), clock 31, endpoint 340755239 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨5666450194, 19327352832⟩, 31, [], 31⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666450194 19327352832 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 307444 (mod 1048576): B = 5666818834 (mod 19327352832), clock 31, endpoint 12621386 + 43046721 z. -/
def route1435 : Chain :=
  ⟨⟨5666818834, 19327352832⟩, 31, [], 31⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666818834 19327352832 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 307649 (mod 1048576): B = 5670597394 (mod 19327352832), clock 31, endpoint 1023013901 + 3486784401 z. -/
def route1436 : Chain :=
  ⟨⟨5670597394, 19327352832⟩, 31, [], 31⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5670597394 19327352832 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 307806 (mod 1048576): B = 5673491218 (mod 19327352832), clock 31, endpoint 37908740 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨5673491218, 19327352832⟩, 31, [], 31⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5673491218 19327352832 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 308659 (mod 1048576): B = 5689213714 (mod 19327352832), clock 31, endpoint 342124136 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨5689213714, 19327352832⟩, 31, [], 31⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689213714 19327352832 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 308732 (mod 1048576): B = 5690559250 (mod 19327352832), clock 31, endpoint 114068351 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨5690559250, 19327352832⟩, 31, [], 31⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5690559250 19327352832 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 308809 (mod 1048576): B = 5691978514 (mod 19327352832), clock 31, endpoint 114096800 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨5691978514, 19327352832⟩, 31, [], 31⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5691978514 19327352832 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 309029 (mod 1048576): B = 5696033554 (mod 19327352832), clock 31, endpoint 342534251 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨5696033554, 19327352832⟩, 31, [], 31⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696033554 19327352832 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 309300 (mod 1048576): B = 5701028626 (mod 19327352832), clock 31, endpoint 12697580 + 43046721 z. -/
def route1442 : Chain :=
  ⟨⟨5701028626, 19327352832⟩, 31, [], 31⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701028626 19327352832 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 309956 (mod 1048576): B = 5713120018 (mod 19327352832), clock 31, endpoint 38173529 + 129140163 z. -/
def route1443 : Chain :=
  ⟨⟨5713120018, 19327352832⟩, 31, [], 31⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713120018 19327352832 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 309961 (mod 1048576): B = 5713212178 (mod 19327352832), clock 31, endpoint 343567298 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨5713212178, 19327352832⟩, 31, [], 31⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713212178 19327352832 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 309993 (mod 1048576): B = 5713802002 (mod 19327352832), clock 31, endpoint 343602767 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨5713802002, 19327352832⟩, 31, [], 31⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713802002 19327352832 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 311420 (mod 1048576): B = 5740104466 (mod 19327352832), clock 31, endpoint 345184481 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨5740104466, 19327352832⟩, 31, [], 31⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5740104466 19327352832 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 311587 (mod 1048576): B = 5743182610 (mod 19327352832), clock 31, endpoint 115123196 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨5743182610, 19327352832⟩, 31, [], 31⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5743182610 19327352832 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 311721 (mod 1048576): B = 5745652498 (mod 19327352832), clock 31, endpoint 1036554347 + 3486784401 z. -/
def route1448 : Chain :=
  ⟨⟨5745652498, 19327352832⟩, 31, [], 31⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5745652498 19327352832 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 312614 (mod 1048576): B = 5762112274 (mod 19327352832), clock 31, endpoint 115502645 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨5762112274, 19327352832⟩, 31, [], 31⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762112274 19327352832 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 312820 (mod 1048576): B = 5765909266 (mod 19327352832), clock 31, endpoint 115578758 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨5765909266, 19327352832⟩, 31, [], 31⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765909266 19327352832 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 312929 (mod 1048576): B = 5767918354 (mod 19327352832), clock 31, endpoint 346857086 + 1162261467 z. -/
def route1451 : Chain :=
  ⟨⟨5767918354, 19327352832⟩, 31, [], 31⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767918354 19327352832 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 312942 (mod 1048576): B = 5768157970 (mod 19327352832), clock 31, endpoint 38541278 + 129140163 z. -/
def route1452 : Chain :=
  ⟨⟨5768157970, 19327352832⟩, 31, [], 31⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768157970 19327352832 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 313061 (mod 1048576): B = 5770351378 (mod 19327352832), clock 31, endpoint 347003396 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨5770351378, 19327352832⟩, 31, [], 31⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770351378 19327352832 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 313177 (mod 1048576): B = 5772489490 (mod 19327352832), clock 31, endpoint 347131973 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨5772489490, 19327352832⟩, 31, [], 31⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5772489490 19327352832 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 313523 (mod 1048576): B = 5778866962 (mod 19327352832), clock 31, endpoint 1042546457 + 3486784401 z. -/
def route1455 : Chain :=
  ⟨⟨5778866962, 19327352832⟩, 31, [], 31⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5778866962 19327352832 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 313743 (mod 1048576): B = 5782922002 (mod 19327352832), clock 31, endpoint 38639927 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨5782922002, 19327352832⟩, 31, [], 31⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782922002 19327352832 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 314024 (mod 1048576): B = 5788101394 (mod 19327352832), clock 31, endpoint 1044212411 + 3486784401 z. -/
def route1457 : Chain :=
  ⟨⟨5788101394, 19327352832⟩, 31, [], 31⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788101394 19327352832 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 314376 (mod 1048576): B = 5794589458 (mod 19327352832), clock 31, endpoint 3136148705 + 10460353203 z. -/
def route1458 : Chain :=
  ⟨⟨5794589458, 19327352832⟩, 31, [], 31⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794589458 19327352832 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 314784 (mod 1048576): B = 5802109714 (mod 19327352832), clock 31, endpoint 116304401 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨5802109714, 19327352832⟩, 31, [], 31⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5802109714 19327352832 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 314851 (mod 1048576): B = 5803344658 (mod 19327352832), clock 31, endpoint 348987467 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨5803344658, 19327352832⟩, 31, [], 31⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803344658 19327352832 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 314936 (mod 1048576): B = 5804911378 (mod 19327352832), clock 31, endpoint 116360561 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨5804911378, 19327352832⟩, 31, [], 31⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804911378 19327352832 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 315432 (mod 1048576): B = 5814053650 (mod 19327352832), clock 31, endpoint 1048894373 + 3486784401 z. -/
def route1462 : Chain :=
  ⟨⟨5814053650, 19327352832⟩, 31, [], 31⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5814053650 19327352832 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 316763 (mod 1048576): B = 5838586642 (mod 19327352832), clock 31, endpoint 117035588 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨5838586642, 19327352832⟩, 31, [], 31⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5838586642 19327352832 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 317422 (mod 1048576): B = 5850733330 (mod 19327352832), clock 31, endpoint 117279071 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨5850733330, 19327352832⟩, 31, [], 31⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850733330 19327352832 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 317872 (mod 1048576): B = 5859027730 (mod 19327352832), clock 31, endpoint 39148445 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨5859027730, 19327352832⟩, 31, [], 31⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5859027730 19327352832 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 318317 (mod 1048576): B = 5867229970 (mod 19327352832), clock 31, endpoint 117609752 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨5867229970, 19327352832⟩, 31, [], 31⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5867229970 19327352832 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 318836 (mod 1048576): B = 5876796178 (mod 19327352832), clock 31, endpoint 117801506 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨5876796178, 19327352832⟩, 31, [], 31⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5876796178 19327352832 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 318974 (mod 1048576): B = 5879339794 (mod 19327352832), clock 31, endpoint 13094723 + 43046721 z. -/
def route1468 : Chain :=
  ⟨⟨5879339794, 19327352832⟩, 31, [], 31⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879339794 19327352832 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 319089 (mod 1048576): B = 5881459474 (mod 19327352832), clock 31, endpoint 3183164507 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨5881459474, 19327352832⟩, 31, [], 31⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881459474 19327352832 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 319336 (mod 1048576): B = 5886012178 (mod 19327352832), clock 31, endpoint 353958725 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨5886012178, 19327352832⟩, 31, [], 31⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886012178 19327352832 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 319376 (mod 1048576): B = 5886749458 (mod 19327352832), clock 31, endpoint 39333674 + 129140163 z. -/
def route1471 : Chain :=
  ⟨⟨5886749458, 19327352832⟩, 31, [], 31⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886749458 19327352832 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 319737 (mod 1048576): B = 5893403410 (mod 19327352832), clock 31, endpoint 1063209602 + 3486784401 z. -/
def route1472 : Chain :=
  ⟨⟨5893403410, 19327352832⟩, 31, [], 31⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5893403410 19327352832 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 319961 (mod 1048576): B = 5897532178 (mod 19327352832), clock 31, endpoint 1063954460 + 3486784401 z. -/
def route1473 : Chain :=
  ⟨⟨5897532178, 19327352832⟩, 31, [], 31⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897532178 19327352832 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 320250 (mod 1048576): B = 5902859026 (mod 19327352832), clock 31, endpoint 39441314 + 129140163 z. -/
def route1474 : Chain :=
  ⟨⟨5902859026, 19327352832⟩, 31, [], 31⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902859026 19327352832 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 320329 (mod 1048576): B = 5904315154 (mod 19327352832), clock 31, endpoint 1065178154 + 3486784401 z. -/
def route1475 : Chain :=
  ⟨⟨5904315154, 19327352832⟩, 31, [], 31⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5904315154 19327352832 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 320478 (mod 1048576): B = 5907061522 (mod 19327352832), clock 31, endpoint 39469394 + 129140163 z. -/
def route1476 : Chain :=
  ⟨⟨5907061522, 19327352832⟩, 31, [], 31⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5907061522 19327352832 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 320742 (mod 1048576): B = 5911927570 (mod 19327352832), clock 31, endpoint 355517162 + 1162261467 z. -/
def route1477 : Chain :=
  ⟨⟨5911927570, 19327352832⟩, 31, [], 31⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5911927570 19327352832 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 320769 (mod 1048576): B = 5912425234 (mod 19327352832), clock 31, endpoint 355547090 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨5912425234, 19327352832⟩, 31, [], 31⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912425234 19327352832 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 320784 (mod 1048576): B = 5912701714 (mod 19327352832), clock 31, endpoint 13169027 + 43046721 z. -/
def route1479 : Chain :=
  ⟨⟨5912701714, 19327352832⟩, 31, [], 31⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912701714 19327352832 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 320858 (mod 1048576): B = 5914065682 (mod 19327352832), clock 31, endpoint 39516194 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨5914065682, 19327352832⟩, 31, [], 31⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914065682 19327352832 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 320902 (mod 1048576): B = 5914876690 (mod 19327352832), clock 31, endpoint 355694510 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨5914876690, 19327352832⟩, 31, [], 31⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914876690 19327352832 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 321012 (mod 1048576): B = 5916904210 (mod 19327352832), clock 31, endpoint 13178387 + 43046721 z. -/
def route1482 : Chain :=
  ⟨⟨5916904210, 19327352832⟩, 31, [], 31⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916904210 19327352832 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 321016 (mod 1048576): B = 5916977938 (mod 19327352832), clock 31, endpoint 355820870 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨5916977938, 19327352832⟩, 31, [], 31⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916977938 19327352832 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 321351 (mod 1048576): B = 5923152658 (mod 19327352832), clock 31, endpoint 356192189 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨5923152658, 19327352832⟩, 31, [], 31⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923152658 19327352832 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 321944 (mod 1048576): B = 5934082834 (mod 19327352832), clock 31, endpoint 39649943 + 129140163 z. -/
def route1485 : Chain :=
  ⟨⟨5934082834, 19327352832⟩, 31, [], 31⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934082834 19327352832 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 322025 (mod 1048576): B = 5935575826 (mod 19327352832), clock 31, endpoint 356939264 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨5935575826, 19327352832⟩, 31, [], 31⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935575826 19327352832 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 322516 (mod 1048576): B = 5944625938 (mod 19327352832), clock 31, endpoint 4413377 + 14348907 z. -/
def route1487 : Chain :=
  ⟨⟨5944625938, 19327352832⟩, 31, [], 31⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5944625938 19327352832 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 322908 (mod 1048576): B = 5951851282 (mod 19327352832), clock 31, endpoint 119306000 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨5951851282, 19327352832⟩, 31, [], 31⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951851282 19327352832 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 323276 (mod 1048576): B = 5958634258 (mod 19327352832), clock 31, endpoint 13271330 + 43046721 z. -/
def route1489 : Chain :=
  ⟨⟨5958634258, 19327352832⟩, 31, [], 31⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958634258 19327352832 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 323806 (mod 1048576): B = 5968403218 (mod 19327352832), clock 31, endpoint 39879263 + 129140163 z. -/
def route1490 : Chain :=
  ⟨⟨5968403218, 19327352832⟩, 31, [], 31⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968403218 19327352832 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 323937 (mod 1048576): B = 5970817810 (mod 19327352832), clock 31, endpoint 1077175685 + 3486784401 z. -/
def route1491 : Chain :=
  ⟨⟨5970817810, 19327352832⟩, 31, [], 31⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970817810 19327352832 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 323980 (mod 1048576): B = 5971610386 (mod 19327352832), clock 31, endpoint 39900692 + 129140163 z. -/
def route1492 : Chain :=
  ⟨⟨5971610386, 19327352832⟩, 31, [], 31⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5971610386 19327352832 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 324661 (mod 1048576): B = 5984162578 (mod 19327352832), clock 31, endpoint 1079583167 + 3486784401 z. -/
def route1493 : Chain :=
  ⟨⟨5984162578, 19327352832⟩, 31, [], 31⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5984162578 19327352832 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 324860 (mod 1048576): B = 5987830546 (mod 19327352832), clock 31, endpoint 360081632 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨5987830546, 19327352832⟩, 31, [], 31⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5987830546 19327352832 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 325036 (mod 1048576): B = 5991074578 (mod 19327352832), clock 31, endpoint 120092240 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨5991074578, 19327352832⟩, 31, [], 31⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5991074578 19327352832 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 325297 (mod 1048576): B = 5995885330 (mod 19327352832), clock 31, endpoint 360566012 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨5995885330, 19327352832⟩, 31, [], 31⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995885330 19327352832 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 325365 (mod 1048576): B = 5997138706 (mod 19327352832), clock 31, endpoint 1081924148 + 3486784401 z. -/
def route1497 : Chain :=
  ⟨⟨5997138706, 19327352832⟩, 31, [], 31⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5997138706 19327352832 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 325572 (mod 1048576): B = 6000954130 (mod 19327352832), clock 31, endpoint 13365587 + 43046721 z. -/
def route1498 : Chain :=
  ⟨⟨6000954130, 19327352832⟩, 31, [], 31⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000954130 19327352832 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 325712 (mod 1048576): B = 6003534610 (mod 19327352832), clock 31, endpoint 40114001 + 129140163 z. -/
def route1499 : Chain :=
  ⟨⟨6003534610, 19327352832⟩, 31, [], 31⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6003534610 19327352832 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 326509 (mod 1048576): B = 6018224914 (mod 19327352832), clock 31, endpoint 13404053 + 43046721 z. -/
def route1500 : Chain :=
  ⟨⟨6018224914, 19327352832⟩, 31, [], 31⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018224914 19327352832 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 326713 (mod 1048576): B = 6021985042 (mod 19327352832), clock 31, endpoint 362135531 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨6021985042, 19327352832⟩, 31, [], 31⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6021985042 19327352832 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 326752 (mod 1048576): B = 6022703890 (mod 19327352832), clock 31, endpoint 120726254 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨6022703890, 19327352832⟩, 31, [], 31⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6022703890 19327352832 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 326893 (mod 1048576): B = 6025302802 (mod 19327352832), clock 31, endpoint 362335052 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨6025302802, 19327352832⟩, 31, [], 31⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025302802 19327352832 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 327368 (mod 1048576): B = 6034058002 (mod 19327352832), clock 31, endpoint 40317950 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨6034058002, 19327352832⟩, 31, [], 31⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034058002 19327352832 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 327419 (mod 1048576): B = 6034998034 (mod 19327352832), clock 31, endpoint 120972692 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨6034998034, 19327352832⟩, 31, [], 31⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034998034 19327352832 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 327520 (mod 1048576): B = 6036859666 (mod 19327352832), clock 31, endpoint 40336670 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨6036859666, 19327352832⟩, 31, [], 31⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6036859666 19327352832 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 327646 (mod 1048576): B = 6039182098 (mod 19327352832), clock 31, endpoint 121056563 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨6039182098, 19327352832⟩, 31, [], 31⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6039182098 19327352832 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 327848 (mod 1048576): B = 6042905362 (mod 19327352832), clock 31, endpoint 363393587 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨6042905362, 19327352832⟩, 31, [], 31⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042905362 19327352832 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 328415 (mod 1048576): B = 6053356306 (mod 19327352832), clock 31, endpoint 13482299 + 43046721 z. -/
def route1509 : Chain :=
  ⟨⟨6053356306, 19327352832⟩, 31, [], 31⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6053356306 19327352832 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 328581 (mod 1048576): B = 6056416018 (mod 19327352832), clock 31, endpoint 1092618173 + 3486784401 z. -/
def route1510 : Chain :=
  ⟨⟨6056416018, 19327352832⟩, 31, [], 31⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6056416018 19327352832 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 328641 (mod 1048576): B = 6057521938 (mod 19327352832), clock 31, endpoint 364272563 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨6057521938, 19327352832⟩, 31, [], 31⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6057521938 19327352832 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 328845 (mod 1048576): B = 6061282066 (mod 19327352832), clock 31, endpoint 121499561 + 387420489 z. -/
def route1512 : Chain :=
  ⟨⟨6061282066, 19327352832⟩, 31, [], 31⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6061282066 19327352832 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 328888 (mod 1048576): B = 6062074642 (mod 19327352832), clock 31, endpoint 40505150 + 129140163 z. -/
def route1513 : Chain :=
  ⟨⟨6062074642, 19327352832⟩, 31, [], 31⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062074642 19327352832 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 328901 (mod 1048576): B = 6062314258 (mod 19327352832), clock 31, endpoint 364560752 + 1162261467 z. -/
def route1514 : Chain :=
  ⟨⟨6062314258, 19327352832⟩, 31, [], 31⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062314258 19327352832 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 329271 (mod 1048576): B = 6069134098 (mod 19327352832), clock 31, endpoint 40552319 + 129140163 z. -/
def route1515 : Chain :=
  ⟨⟨6069134098, 19327352832⟩, 31, [], 31⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069134098 19327352832 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 329475 (mod 1048576): B = 6072894226 (mod 19327352832), clock 31, endpoint 1095590954 + 3486784401 z. -/
def route1516 : Chain :=
  ⟨⟨6072894226, 19327352832⟩, 31, [], 31⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6072894226 19327352832 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 329518 (mod 1048576): B = 6073686802 (mod 19327352832), clock 31, endpoint 40582739 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨6073686802, 19327352832⟩, 31, [], 31⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6073686802 19327352832 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 329670 (mod 1048576): B = 6076488466 (mod 19327352832), clock 31, endpoint 40601459 + 129140163 z. -/
def route1518 : Chain :=
  ⟨⟨6076488466, 19327352832⟩, 31, [], 31⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076488466 19327352832 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 329913 (mod 1048576): B = 6080967442 (mod 19327352832), clock 31, endpoint 1097047415 + 3486784401 z. -/
def route1519 : Chain :=
  ⟨⟨6080967442, 19327352832⟩, 31, [], 31⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080967442 19327352832 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 330281 (mod 1048576): B = 6087750418 (mod 19327352832), clock 31, endpoint 1098271109 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨6087750418, 19327352832⟩, 31, [], 31⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087750418 19327352832 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 330569 (mod 1048576): B = 6093058834 (mod 19327352832), clock 31, endpoint 366409595 + 1162261467 z. -/
def route1521 : Chain :=
  ⟨⟨6093058834, 19327352832⟩, 31, [], 31⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6093058834 19327352832 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 330597 (mod 1048576): B = 6093574930 (mod 19327352832), clock 31, endpoint 122146877 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨6093574930, 19327352832⟩, 31, [], 31⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6093574930 19327352832 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 330710 (mod 1048576): B = 6095657746 (mod 19327352832), clock 31, endpoint 122188628 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨6095657746, 19327352832⟩, 31, [], 31⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6095657746 19327352832 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 330825 (mod 1048576): B = 6097777426 (mod 19327352832), clock 31, endpoint 122231117 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨6097777426, 19327352832⟩, 31, [], 31⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097777426 19327352832 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 331038 (mod 1048576): B = 6101703442 (mod 19327352832), clock 31, endpoint 40769939 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨6101703442, 19327352832⟩, 31, [], 31⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6101703442 19327352832 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 331380 (mod 1048576): B = 6108007186 (mod 19327352832), clock 31, endpoint 40812059 + 129140163 z. -/
def route1526 : Chain :=
  ⟨⟨6108007186, 19327352832⟩, 31, [], 31⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108007186 19327352832 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 332073 (mod 1048576): B = 6120780562 (mod 19327352832), clock 31, endpoint 29814209156 + 94143178827 z. -/
def route1527 : Chain :=
  ⟨⟨6120780562, 19327352832⟩, 31, [], 31⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120780562 19327352832 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 332373 (mod 1048576): B = 6126310162 (mod 19327352832), clock 31, endpoint 13644785 + 43046721 z. -/
def route1528 : Chain :=
  ⟨⟨6126310162, 19327352832⟩, 31, [], 31⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6126310162 19327352832 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 332633 (mod 1048576): B = 6131102482 (mod 19327352832), clock 31, endpoint 122899124 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨6131102482, 19327352832⟩, 31, [], 31⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131102482 19327352832 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 332689 (mod 1048576): B = 6132134674 (mod 19327352832), clock 31, endpoint 122919815 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨6132134674, 19327352832⟩, 31, [], 31⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6132134674 19327352832 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 332728 (mod 1048576): B = 6132853522 (mod 19327352832), clock 31, endpoint 122934224 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨6132853522, 19327352832⟩, 31, [], 31⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6132853522 19327352832 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 332846 (mod 1048576): B = 6135028498 (mod 19327352832), clock 31, endpoint 40992608 + 129140163 z. -/
def route1532 : Chain :=
  ⟨⟨6135028498, 19327352832⟩, 31, [], 31⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6135028498 19327352832 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 332860 (mod 1048576): B = 6135286546 (mod 19327352832), clock 31, endpoint 122982995 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨6135286546, 19327352832⟩, 31, [], 31⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6135286546 19327352832 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 333189 (mod 1048576): B = 6141350674 (mod 19327352832), clock 31, endpoint 369313652 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨6141350674, 19327352832⟩, 31, [], 31⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141350674 19327352832 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 333228 (mod 1048576): B = 6142069522 (mod 19327352832), clock 31, endpoint 13679885 + 43046721 z. -/
def route1535 : Chain :=
  ⟨⟨6142069522, 19327352832⟩, 31, [], 31⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142069522 19327352832 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 333265 (mod 1048576): B = 6142751506 (mod 19327352832), clock 31, endpoint 369397892 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨6142751506, 19327352832⟩, 31, [], 31⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142751506 19327352832 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 333400 (mod 1048576): B = 6145239826 (mod 19327352832), clock 31, endpoint 41060837 + 129140163 z. -/
def route1537 : Chain :=
  ⟨⟨6145239826, 19327352832⟩, 31, [], 31⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6145239826 19327352832 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 333684 (mod 1048576): B = 6150474514 (mod 19327352832), clock 31, endpoint 13698605 + 43046721 z. -/
def route1538 : Chain :=
  ⟨⟨6150474514, 19327352832⟩, 31, [], 31⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150474514 19327352832 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 333785 (mod 1048576): B = 6152336146 (mod 19327352832), clock 31, endpoint 369974270 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨6152336146, 19327352832⟩, 31, [], 31⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152336146 19327352832 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 334869 (mod 1048576): B = 6172316434 (mod 19327352832), clock 31, endpoint 371175797 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨6172316434, 19327352832⟩, 31, [], 31⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6172316434 19327352832 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 335336 (mod 1048576): B = 6180924178 (mod 19327352832), clock 31, endpoint 1115080283 + 3486784401 z. -/
def route1541 : Chain :=
  ⟨⟨6180924178, 19327352832⟩, 31, [], 31⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6180924178 19327352832 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 335854 (mod 1048576): B = 6190471954 (mod 19327352832), clock 31, endpoint 41363066 + 129140163 z. -/
def route1542 : Chain :=
  ⟨⟨6190471954, 19327352832⟩, 31, [], 31⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190471954 19327352832 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 335925 (mod 1048576): B = 6191780626 (mod 19327352832), clock 31, endpoint 124115429 + 387420489 z. -/
def route1543 : Chain :=
  ⟨⟨6191780626, 19327352832⟩, 31, [], 31⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6191780626 19327352832 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 335992 (mod 1048576): B = 6193015570 (mod 19327352832), clock 31, endpoint 372420551 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨6193015570, 19327352832⟩, 31, [], 31⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6193015570 19327352832 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 336001 (mod 1048576): B = 6193181458 (mod 19327352832), clock 31, endpoint 124143509 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨6193181458, 19327352832⟩, 31, [], 31⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6193181458 19327352832 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 336633 (mod 1048576): B = 6204830482 (mod 19327352832), clock 31, endpoint 373131047 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨6204830482, 19327352832⟩, 31, [], 31⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6204830482 19327352832 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 336838 (mod 1048576): B = 6208609042 (mod 19327352832), clock 31, endpoint 124452758 + 387420489 z. -/
def route1547 : Chain :=
  ⟨⟨6208609042, 19327352832⟩, 31, [], 31⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208609042 19327352832 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 336876 (mod 1048576): B = 6209309458 (mod 19327352832), clock 31, endpoint 124466798 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨6209309458, 19327352832⟩, 31, [], 31⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209309458 19327352832 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 336996 (mod 1048576): B = 6211521298 (mod 19327352832), clock 31, endpoint 1537175 + 4782969 z. -/
def route1549 : Chain :=
  ⟨⟨6211521298, 19327352832⟩, 31, [], 31⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211521298 19327352832 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 337171 (mod 1048576): B = 6214746898 (mod 19327352832), clock 31, endpoint 373727378 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨6214746898, 19327352832⟩, 31, [], 31⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6214746898 19327352832 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 337187 (mod 1048576): B = 6215041810 (mod 19327352832), clock 31, endpoint 41527235 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨6215041810, 19327352832⟩, 31, [], 31⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215041810 19327352832 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 337350 (mod 1048576): B = 6218046226 (mod 19327352832), clock 31, endpoint 124641929 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨6218046226, 19327352832⟩, 31, [], 31⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218046226 19327352832 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 337505 (mod 1048576): B = 6220903186 (mod 19327352832), clock 31, endpoint 1122292766 + 3486784401 z. -/
def route1553 : Chain :=
  ⟨⟨6220903186, 19327352832⟩, 31, [], 31⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220903186 19327352832 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 337800 (mod 1048576): B = 6226340626 (mod 19327352832), clock 31, endpoint 374424572 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨6226340626, 19327352832⟩, 31, [], 31⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226340626 19327352832 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 338515 (mod 1048576): B = 6239519506 (mod 19327352832), clock 31, endpoint 375217091 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨6239519506, 19327352832⟩, 31, [], 31⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239519506 19327352832 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 338665 (mod 1048576): B = 6242284306 (mod 19327352832), clock 31, endpoint 125127785 + 387420489 z. -/
def route1556 : Chain :=
  ⟨⟨6242284306, 19327352832⟩, 31, [], 31⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6242284306 19327352832 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 338968 (mod 1048576): B = 6247869202 (mod 19327352832), clock 31, endpoint 125239736 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨6247869202, 19327352832⟩, 31, [], 31⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247869202 19327352832 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 339237 (mod 1048576): B = 6252827410 (mod 19327352832), clock 31, endpoint 1128052109 + 3486784401 z. -/
def route1558 : Chain :=
  ⟨⟨6252827410, 19327352832⟩, 31, [], 31⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6252827410 19327352832 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 339240 (mod 1048576): B = 6252882706 (mod 19327352832), clock 31, endpoint 376020695 + 1162261467 z. -/
def route1559 : Chain :=
  ⟨⟨6252882706, 19327352832⟩, 31, [], 31⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6252882706 19327352832 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 339413 (mod 1048576): B = 6256071442 (mod 19327352832), clock 31, endpoint 41801384 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨6256071442, 19327352832⟩, 31, [], 31⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6256071442 19327352832 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 339638 (mod 1048576): B = 6260218642 (mod 19327352832), clock 31, endpoint 41829095 + 129140163 z. -/
def route1561 : Chain :=
  ⟨⟨6260218642, 19327352832⟩, 31, [], 31⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6260218642 19327352832 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 339817 (mod 1048576): B = 6263517970 (mod 19327352832), clock 31, endpoint 376660253 + 1162261467 z. -/
def route1562 : Chain :=
  ⟨⟨6263517970, 19327352832⟩, 31, [], 31⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263517970 19327352832 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 339836 (mod 1048576): B = 6263868178 (mod 19327352832), clock 31, endpoint 376681313 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨6263868178, 19327352832⟩, 31, [], 31⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263868178 19327352832 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 340521 (mod 1048576): B = 6276494098 (mod 19327352832), clock 31, endpoint 377440580 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨6276494098, 19327352832⟩, 31, [], 31⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6276494098 19327352832 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 340553 (mod 1048576): B = 6277083922 (mod 19327352832), clock 31, endpoint 377476049 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨6277083922, 19327352832⟩, 31, [], 31⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277083922 19327352832 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 340868 (mod 1048576): B = 6282890002 (mod 19327352832), clock 31, endpoint 125941736 + 387420489 z. -/
def route1566 : Chain :=
  ⟨⟨6282890002, 19327352832⟩, 31, [], 31⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6282890002 19327352832 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 341339 (mod 1048576): B = 6291571474 (mod 19327352832), clock 31, endpoint 378347267 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨6291571474, 19327352832⟩, 31, [], 31⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6291571474 19327352832 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 341392 (mod 1048576): B = 6292548370 (mod 19327352832), clock 31, endpoint 42045113 + 129140163 z. -/
def route1568 : Chain :=
  ⟨⟨6292548370, 19327352832⟩, 31, [], 31⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292548370 19327352832 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 341620 (mod 1048576): B = 6296750866 (mod 19327352832), clock 31, endpoint 42073193 + 129140163 z. -/
def route1569 : Chain :=
  ⟨⟨6296750866, 19327352832⟩, 31, [], 31⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6296750866 19327352832 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 341870 (mod 1048576): B = 6301358866 (mod 19327352832), clock 31, endpoint 378935840 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨6301358866, 19327352832⟩, 31, [], 31⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6301358866 19327352832 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 342584 (mod 1048576): B = 6314519314 (mod 19327352832), clock 31, endpoint 126575750 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨6314519314, 19327352832⟩, 31, [], 31⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6314519314 19327352832 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 342610 (mod 1048576): B = 6314998546 (mod 19327352832), clock 31, endpoint 14065040 + 43046721 z. -/
def route1572 : Chain :=
  ⟨⟨6314998546, 19327352832⟩, 31, [], 31⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6314998546 19327352832 :=
  path (face J) hinv route1572 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth20A
