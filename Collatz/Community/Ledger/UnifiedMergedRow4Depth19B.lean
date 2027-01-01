import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 19 part B: 1469 of 2938 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14, UnifiedMergedRow4Depth15,
UnifiedMergedRow4Depth16, UnifiedMergedRow4Depth17,
UnifiedMergedRow4Depth18); these are the
minimal equal-clock merged classes at depth 19, excluding largest
subclasses:
n = 266658, 266677, 266927, 267253, 267486, 267597, 268023, 268389, 268428, 268713, 268715, 268859, 269087, 269269, 269501, 269522, 269603, 269639, 269725, 269867, 269934, 269961, 270393, 270597, 270727, 270739, 270906, 270914, 270952, 271015, 271085, 271377, 271444, 271506, 271558, 271633, 271700, 271710, 271890, 271981, 272538, 273266, 273413, 273480, 273534, 273669, 273721, 273742, 274051, 274113, 274404, 274568, 274607, 274631, 274650, 275081, 275449, 275497, 275499, 275601, 275654, 275727, 275940, 276069, 276296, 276496, 276552, 276946, 277022, 277257, 277649, 277751, 277838, 277918, 278089, 278442, 278826, 279436, 279901, 280050, 280099, 280273, 280378, 280733, 281375, 281386, 281434, 281835, 282093, 282233, 282290, 282400, 282450, 282508, 282645, 282666, 282784, 283101, 283346, 283365, 283432, 284453, 284802, 284858, 285045, 285268, 285344, 285354, 285785, 286305, 286434, 286457, 286533, 286546, 286596, 286697, 286727, 286784, 286917, 287373, 287528, 287745, 287813, 288030, 288554, 289141, 289902, 290002, 290051, 290113, 290263, 290449, 290529, 290722, 291001, 291353, 291410, 291572, 291661, 292512, 292550, 292577, 292666, 292718, 292949, 293310, 293332, 293367, 293545, 293754, 294459, 294540, 295467, 295737, 296306, 296314, 296386, 296413, 296457, 296914, 297207, 297275, 297499, 297573, 297594, 297598, 297602, 297642, 298343, 298453, 298555, 298738, 299159, 299304, 299368, 299482, 299505, 300577, 300847, 300933, 301103, 301151, 301272, 301303, 301883, 302549, 302673, 303379, 303469, 303482, 303598, 303744, 303775, 303859, 304541, 304829, 305021, 305248, 305377, 305518, 305929, 306222, 306338, 306361, 306403, 306500, 306631, 306745, 307113, 307227, 307284, 307341, 307541, 307694, 307778, 308201, 308295, 308338, 308610, 308617, 308781, 308895, 309067, 309105, 309273, 309406, 309457, 309541, 309906, 310144, 310281, 310291, 310307, 310405, 310586, 310680, 311178, 311185, 311252, 311314, 311346, 311366, 311476, 311573, 311691, 311711, 312270, 312811, 312957, 313278, 313391, 313426, 313643, 313871, 314068, 314182, 314306, 314333, 314395, 314438, 314468, 314501, 314509, 314718, 314765, 315177, 315267, 315329, 315371, 315457, 315562, 315641, 315669, 315690, 315932, 316161, 316231, 316349, 316366, 316526, 316598, 316703, 316765, 317289, 317601, 317673, 317730, 318505, 318676, 319363, 319449, 319627, 319648, 320233, 320259, 320446, 320632, 320702, 320747, 321280, 321289, 321298, 321337, 321428, 321730, 322041, 322108, 322319, 322433, 322539, 323226, 323392, 323538, 323565, 323602, 324164, 324442, 324613, 325348, 325485, 325517, 326113, 326159, 326162, 326277, 326293, 326341, 326389, 326525, 326941, 326981, 327184, 327234, 327397, 327401, 327568, 327617, 327759, 328077, 328130, 328140, 328223, 328354, 328637, 328749, 329120, 329140, 329502, 329589, 329642, 329703, 329753, 329921, 330117, 330128, 330176, 330195, 330618, 331165, 331317, 331330, 331408, 331422, 331454, 331511, 331565, 331732, 332146, 332735, 333195, 333289, 333509, 333600, 334014, 334096, 334115, 334158, 334213, 334396, 334429, 334466, 334686, 334786, 335161, 335211, 335233, 335560, 335785, 335858, 336114, 336115, 336194, 336264, 336441, 336814, 337074, 337296, 337345, 337397, 337502, 337505, 337733, 338351, 338513, 338542, 338549, 338709, 338777, 339092, 339197, 339314, 340194, 340247, 340511, 340521, 340850, 341159, 341317, 341408, 341415, 341474, 341634, 341698, 341722, 341849, 341945, 341991, 342126, 342145, 342382, 342445, 342483, 342496, 342565, 342709, 342823, 343144, 343261, 343717, 344257, 344365, 344604, 344751, 345048, 345056, 345069, 345114, 345170, 345217, 345554, 345935, 345960, 346336, 346384, 346450, 346458, 346541, 346584, 346667, 347012, 347178, 347207, 347240, 347463, 347521, 348082, 348224, 348247, 348382, 348395, 348475, 348559, 349265, 349305, 349325, 349550, 349557, 349675, 349949, 350194, 350302, 350537, 350913, 351006, 351122, 351145, 351154, 351529, 351593, 351988, 352078, 352197, 352224, 352325, 352478, 352765, 352915, 353029, 353207, 353250, 353462, 353990, 354233, 354325, 354409, 354469, 354537, 354607, 355111, 355150, 355262, 355373, 355418, 355912, 355960, 356036, 356098, 356444, 356495, 356850, 357017, 357029, 357070, 357080, 357301, 357309, 357352, 357530, 358165, 358210, 358283, 358541, 359016, 359033, 359052, 359108, 359257, 359328, 359403, 359920, 360098, 360346, 360482, 360669, 360938, 360993, 361012, 361310, 361487, 361903, 362002, 362106, 362261, 362385, 362613, 363105, 363410, 364014, 364084, 364304, 364432, 364478, 364485, 364691, 364970, 365618, 365714, 365864, 365999, 366120, 366121, 366197, 366199, 366343, 366362, 366916, 366969, 367022, 367063, 367201, 367209, 367351, 367490, 368321, 368322, 368370, 368493, 368597, 369170, 369183, 369194, 369369, 369397, 369932, 370040, 370063, 370157, 370184, 370373, 370888, 370897, 370945, 370964, 370969, 371021, 371061, 371226, 371892, 371968, 372058, 372189, 372405, 372409, 372565, 372762, 372983, 373138, 373146, 373184, 373666, 374018, 374036, 374075, 374213, 374229, 374258, 374259, 374430, 375322, 375949, 376094, 376149, 376285, 376349, 376834, 376958, 377090, 377313, 377319, 377389, 377966, 378051, 378171, 378217, 378384, 378981, 379351, 379360, 379513, 379945, 379992, 380050, 380253, 380642, 380921, 380951, 380973, 381001, 381225, 381229, 381324, 381625, 381753, 381844, 381886, 381934, 381981, 382517, 382735, 382892, 383077, 383309, 383326, 384097, 384122, 384154, 384968, 384978, 385006, 385112, 385545, 385618, 385768, 385882, 385954, 386205, 386521, 386706, 386729, 386910, 387166, 387284, 387337, 387556, 388055, 388139, 388397, 388461, 388794, 388953, 389149, 389246, 389874, 389907, 389947, 389954, 389992, 390202, 390338, 390464, 390801, 390868, 391029, 391187, 391234, 391277, 391772, 391962, 392040, 392127, 392146, 392666, 392723, 392837, 392951, 393237, 393259, 393351, 393445, 393798, 393856, 394003, 394011, 394334, 394398, 394429, 394456, 394899, 394978, 395151, 395200, 395283, 395920, 396370, 396553, 396681, 396748, 396824, 396825, 396890, 396959, 397057, 397214, 397346, 397955, 398007, 398067, 398804, 398841, 399017, 399225, 399595, 399769, 399896, 399954, 400040, 400261, 400546, 400575, 400595, 400677, 400801, 400966, 401082, 401259, 401857, 401949, 402261, 402631, 402861, 403002, 403179, 403181, 403817, 403853, 403877, 404073, 404077, 404114, 404115, 404160, 404354, 404840, 404875, 404954, 405661, 405729, 405777, 405799, 405893, 405942, 405996, 406272, 406303, 406683, 407813, 407949, 408798, 409036, 409088, 409118, 409680, 409740, 409754, 409757, 409790, 409919, 410010, 410014, 410421, 410696, 410834, 410848, 410962, 410971, 411127, 411238, 411298, 411348, 411571, 412202, 412229, 412627, 412665, 412756, 412941, 413712, 413826, 413886, 414692, 414862, 414882, 414895, 414941, 415085, 415104, 415161, 415458, 415738, 416652, 416785, 416802, 416813, 416814, 416950, 417064, 417112, 417193, 417349, 417641, 417764, 417922, 417936, 418223, 418557, 418878, 419013, 419115, 419157, 419321, 419947, 419968, 420114, 420469, 420781, 420800, 420898, 421022, 421504, 421704, 421725, 421742, 421821, 421888, 421926, 422689, 422750, 422763, 422906, 422979, 423073, 423122, 423578, 423590, 423853, 423867, 423997, 424064, 424425, 424558, 424776, 425576, 425633, 425838, 425909, 426013, 426074, 426409, 426499, 426537, 426718, 426956, 427073, 427130, 427698, 427974, 428034, 428199, 428277, 428827, 428873, 429010, 429109, 429698, 429762, 429790, 430089, 430402, 430676, 430681, 430837, 430962, 430971, 430989, 431065, 431642, 431925, 432170, 432346, 432430, 432474, 432531, 432801, 432805, 432829, 432850, 432864, 432896, 432931, 433269, 433492, 433538, 433695, 433748, 433925, 433941, 434510, 434624, 434742, 434766, 434875, 434986, 435435, 436197, 436594, 436755, 436808, 436885, 436901, 436926, 436930, 436964, 436968, 437101, 437117, 437536, 437614, 437634, 437650, 438005, 438725, 438944, 439657, 439767, 439866, 440487, 440633, 440685, 440704, 440713, 440758, 440774, 440941, 440981, 441135, 441154, 441161, 441391, 441408, 441421, 441693, 441743, 442333, 442447, 442639, 442749, 443038, 443787, 444033, 444037, 444044, 444151, 444405, 444703, 444738, 445397, 445537, 445594, 445632, 445866, 446187, 446622, 446815, 446878, 447034, 447098, 447358, 447786, 447851, 448109, 448490, 448755, 448782, 448861, 449003, 449117, 449495, 449562, 449824, 449914, 449962, 449970, 450237, 450433, 450445, 451087, 451603, 451744, 452025, 452378, 452484, 452733, 452971, 453444, 453453, 453567, 453696, 453853, 453875, 454020, 454046, 454153, 454217, 454293, 454415, 454541, 455451, 455618, 455683, 455689, 455746, 456382, 456450, 456498, 456571, 456663, 456887, 456986, 457074, 457460, 457917, 458031, 458200, 458420, 458422, 458496, 458553, 458683, 458752, 458794, 458866, 458996, 459037, 459390, 459590, 459770, 459869, 459937, 459941, 459945, 460456, 460478, 460537, 460559, 460589, 460921, 460944, 460959, 461293, 461569, 461597, 461895, 462111, 462297, 462380, 462429, 462568, 462714, 463357, 463405, 463681, 463827, 463941, 464366, 464376, 464480, 464622, 464685, 464966, 465141, 465853, 465977, 466412, 466450, 466526, 466664, 466850, 466919, 467230, 467382, 467473, 467524, 467857, 467906, 468372, 468590, 468765, 469081, 469159, 469342, 469409, 469791, 470042, 470284, 470408, 470417, 470465, 470565, 470622, 470638, 470668, 470779, 470866, 471261, 471321, 471388, 471481, 471648, 471697, 471743, 471815, 472320, 472377, 472388, 472500, 473061, 473262, 473722, 473794, 473833, 473889, 473893, 474385, 474499, 474594, 474816, 475357, 475465, 475557, 475577, 475872, 475986, 476411, 476461, 476525, 476664, 476776, 477061, 477364, 477571, 477585, 477634, 477638, 477650, 477727, 478390, 478827, 479033, 479082, 479397, 479418, 479421, 479522, 479526, 479694, 479753, 480384, 480441, 480597, 480655, 480810, 480912, 481083, 481088, 481216, 481437, 481606, 481697, 482365, 482398, 482452, 482462, 482490, 482785, 483438, 483493, 483560, 483579, 483677, 483728, 483731, 483965, 484213, 484394, 484650, 484692, 485307, 485336, 485337, 485345, 485417, 485558, 485602, 485623, 485945, 486625, 486633, 486673, 486869, 486930, 487013, 487282, 487316, 487686, 487769, 487983, 487989, 488408, 488513, 488608, 488722, 489074, 489427, 489487, 490743, 490847, 491295, 491354, 491818, 492513, 492517, 492548, 492893, 492967, 493252, 493318, 493523, 493615, 493751, 494336, 494608, 494653, 495369, 495434, 495551, 495662, 495738, 495776, 495840, 495901, 496258, 496268, 496306, 496379, 496501, 496528, 496613, 496809, 497085, 497232, 497272, 497362, 497365, 497369, 497524, 497641, 498228, 498304, 498437, 498656, 498704, 498712, 498937, 498959, 499322, 499578, 499617, 499989, 500209, 500264, 500345, 500377, 500486, 500549, 500551, 501120, 501154, 501320, 501797, 501935, 502446, 502457, 503213, 503337, 503428, 503469, 503682, 504174, 504509, 504593, 504653, 504721, 505164, 505192, 505213, 505319, 505373, 505629, 505728, 505973, 506258, 506282, 506746, 506761, 506895, 507171, 507332, 507333, 507437, 507536, 507925, 508180, 508341, 508373, 508404, 508512, 508959, 508978, 509150, 509274, 509290, 509314, 509331, 509406, 509485, 509607, 510092, 510226, 510301, 510329, 510590, 510761, 511234, 511456, 512200, 512257, 512308, 512452, 512569, 512633, 513108, 513222, 513286, 513374, 513427, 513473, 514223, 514469, 514575, 514795, 515193, 515422, 515650, 515691, 516265, 516362, 516383, 516599, 517123, 517161, 517190, 517385, 517394, 517428, 517452, 517602, 517661, 518415, 518533, 518673, 518784, 518930, 519226, 519380, 519467, 519649, 520234, 520301, 520361, 520374, 520390, 520443, 520770, 521177, 521195, 521493, 521575, 521725, 521796, 521909, 522152, 522175, 522260, 522285, 522434, 522464, 522511, 522536, 522578, 522727, 523098, 523117, 523322, 523325, 523497, 523592, 523817, 523893, 524202 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 2938 classes together are
2938/524288 of row parameter, pairwise disjoint, disjoint from
depth <= 18 classes and from mali's largest paid row-4 class
`n = 239 (mod 256)` (excluded largest subclasses: 10735, 43759, 44271, 55535, 119023, 235759, 287983, 300271, 313071, 425711, 428271, 462575, 480495, 503535).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth19B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 266658 (mod 524288): B = 2457526546 (mod 4831838208), clock 29, endpoint 197046362 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨2457526546, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457526546 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 266677 (mod 524288): B = 2457701650 (mod 4831838208), clock 29, endpoint 197060402 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨2457701650, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457701650 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 266927 (mod 524288): B = 2460005650 (mod 4831838208), clock 29, endpoint 21916127 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨2460005650, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460005650 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 267253 (mod 524288): B = 2463010066 (mod 4831838208), clock 29, endpoint 592458104 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨2463010066, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2463010066 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 267486 (mod 524288): B = 2465157394 (mod 4831838208), clock 29, endpoint 197658209 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨2465157394, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465157394 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 267597 (mod 524288): B = 2466180370 (mod 4831838208), clock 29, endpoint 197740232 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨2466180370, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466180370 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 268023 (mod 524288): B = 2470106386 (mod 4831838208), clock 29, endpoint 594165071 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨2470106386, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2470106386 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 268389 (mod 524288): B = 2473479442 (mod 4831838208), clock 29, endpoint 66108494 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨2473479442, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473479442 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 268428 (mod 524288): B = 2473838866 (mod 4831838208), clock 29, endpoint 198354296 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨2473838866, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473838866 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 268713 (mod 524288): B = 2476465426 (mod 4831838208), clock 29, endpoint 198564896 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨2476465426, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476465426 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 268715 (mod 524288): B = 2476483858 (mod 4831838208), clock 29, endpoint 66188792 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨2476483858, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476483858 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 268859 (mod 524288): B = 2477810962 (mod 4831838208), clock 29, endpoint 66224261 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨2477810962, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2477810962 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 269087 (mod 524288): B = 2479912210 (mod 4831838208), clock 29, endpoint 66280421 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨2479912210, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2479912210 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 269269 (mod 524288): B = 2481589522 (mod 4831838208), clock 29, endpoint 596927252 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨2481589522, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2481589522 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 269501 (mod 524288): B = 2483727634 (mod 4831838208), clock 29, endpoint 199147187 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨2483727634, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2483727634 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 269522 (mod 524288): B = 2483921170 (mod 4831838208), clock 29, endpoint 199162703 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨2483921170, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2483921170 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 269603 (mod 524288): B = 2484667666 (mod 4831838208), clock 29, endpoint 597667673 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨2484667666, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484667666 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 269639 (mod 524288): B = 2484999442 (mod 4831838208), clock 29, endpoint 22138796 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨2484999442, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484999442 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 269725 (mod 524288): B = 2485792018 (mod 4831838208), clock 29, endpoint 66437570 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨2485792018, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485792018 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 269867 (mod 524288): B = 2487100690 (mod 4831838208), clock 29, endpoint 22157516 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨2487100690, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487100690 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 269934 (mod 524288): B = 2487718162 (mod 4831838208), clock 29, endpoint 66489050 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨2487718162, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487718162 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 269961 (mod 524288): B = 2487966994 (mod 4831838208), clock 29, endpoint 66495701 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨2487966994, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487966994 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 270393 (mod 524288): B = 2491948306 (mod 4831838208), clock 29, endpoint 5394770768 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨2491948306, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2491948306 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 270597 (mod 524288): B = 2493828370 (mod 4831838208), clock 29, endpoint 199957070 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨2493828370, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2493828370 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 270727 (mod 524288): B = 2495026450 (mod 4831838208), clock 29, endpoint 200053133 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨2495026450, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495026450 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 270739 (mod 524288): B = 2495137042 (mod 4831838208), clock 29, endpoint 200062001 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨2495137042, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495137042 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 270906 (mod 524288): B = 2496676114 (mod 4831838208), clock 29, endpoint 600556214 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨2496676114, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496676114 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 270914 (mod 524288): B = 2496749842 (mod 4831838208), clock 29, endpoint 66730439 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨2496749842, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496749842 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 270952 (mod 524288): B = 2497100050 (mod 4831838208), clock 29, endpoint 66739799 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨2497100050, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497100050 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 271015 (mod 524288): B = 2497680658 (mod 4831838208), clock 29, endpoint 22251773 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨2497680658, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497680658 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 271085 (mod 524288): B = 2498325778 (mod 4831838208), clock 29, endpoint 66772559 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2498325778, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498325778 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 271377 (mod 524288): B = 2501016850 (mod 4831838208), clock 29, endpoint 200533448 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨2501016850, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2501016850 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 271444 (mod 524288): B = 2501634322 (mod 4831838208), clock 29, endpoint 200582957 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨2501634322, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2501634322 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 271506 (mod 524288): B = 2502205714 (mod 4831838208), clock 29, endpoint 601886315 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨2502205714, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502205714 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 271558 (mod 524288): B = 2502684946 (mod 4831838208), clock 29, endpoint 200667197 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨2502684946, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502684946 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 271633 (mod 524288): B = 2503376146 (mod 4831838208), clock 29, endpoint 602167853 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨2503376146, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503376146 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 271700 (mod 524288): B = 2503993618 (mod 4831838208), clock 29, endpoint 200772128 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨2503993618, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503993618 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 271710 (mod 524288): B = 2504085778 (mod 4831838208), clock 29, endpoint 200779517 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨2504085778, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504085778 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 271890 (mod 524288): B = 2505744658 (mod 4831838208), clock 29, endpoint 602737580 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨2505744658, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505744658 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 271981 (mod 524288): B = 2506583314 (mod 4831838208), clock 29, endpoint 602939315 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨2506583314, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2506583314 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 272538 (mod 524288): B = 2511716626 (mod 4831838208), clock 29, endpoint 201391364 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨2511716626, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511716626 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 273266 (mod 524288): B = 2518425874 (mod 4831838208), clock 29, endpoint 1817363846 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨2518425874, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2518425874 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 273413 (mod 524288): B = 2519780626 (mod 4831838208), clock 29, endpoint 202037942 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨2519780626, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2519780626 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 273480 (mod 524288): B = 2520398098 (mod 4831838208), clock 29, endpoint 202087451 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨2520398098, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520398098 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 273534 (mod 524288): B = 2520895762 (mod 4831838208), clock 29, endpoint 202127354 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨2520895762, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520895762 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 273669 (mod 524288): B = 2522139922 (mod 4831838208), clock 29, endpoint 606681335 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨2522139922, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522139922 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 273721 (mod 524288): B = 2522619154 (mod 4831838208), clock 29, endpoint 67421846 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨2522619154, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522619154 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 273742 (mod 524288): B = 2522812690 (mod 4831838208), clock 29, endpoint 606843164 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨2522812690, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522812690 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 274051 (mod 524288): B = 2525660434 (mod 4831838208), clock 29, endpoint 202509389 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨2525660434, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2525660434 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 274113 (mod 524288): B = 2526231826 (mod 4831838208), clock 29, endpoint 607665611 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨2526231826, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526231826 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 274404 (mod 524288): B = 2528913682 (mod 4831838208), clock 29, endpoint 608310710 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨2528913682, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528913682 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 274568 (mod 524288): B = 2530425106 (mod 4831838208), clock 29, endpoint 67630475 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨2530425106, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530425106 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 274607 (mod 524288): B = 2530784530 (mod 4831838208), clock 29, endpoint 202920248 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨2530784530, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530784530 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 274631 (mod 524288): B = 2531005714 (mod 4831838208), clock 29, endpoint 22548665 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨2531005714, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531005714 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 274650 (mod 524288): B = 2531180818 (mod 4831838208), clock 29, endpoint 202952018 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨2531180818, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531180818 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 275081 (mod 524288): B = 2535152914 (mod 4831838208), clock 29, endpoint 67756835 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨2535152914, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2535152914 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 275449 (mod 524288): B = 2538544402 (mod 4831838208), clock 29, endpoint 203542436 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨2538544402, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538544402 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 275497 (mod 524288): B = 2538986770 (mod 4831838208), clock 29, endpoint 203577905 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨2538986770, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538986770 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 275499 (mod 524288): B = 2539005202 (mod 4831838208), clock 29, endpoint 67859795 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨2539005202, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539005202 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 275601 (mod 524288): B = 2539945234 (mod 4831838208), clock 29, endpoint 203654756 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨2539945234, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539945234 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 275654 (mod 524288): B = 2540433682 (mod 4831838208), clock 29, endpoint 611081759 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨2540433682, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540433682 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 275727 (mod 524288): B = 2541106450 (mod 4831838208), clock 29, endpoint 67915955 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨2541106450, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541106450 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 275940 (mod 524288): B = 2543069458 (mod 4831838208), clock 29, endpoint 611715773 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨2543069458, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2543069458 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 276069 (mod 524288): B = 2544258322 (mod 4831838208), clock 29, endpoint 68000195 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨2544258322, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2544258322 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 276296 (mod 524288): B = 2546350354 (mod 4831838208), clock 29, endpoint 204168323 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨2546350354, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546350354 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 276496 (mod 524288): B = 2548193554 (mod 4831838208), clock 29, endpoint 204316112 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨2548193554, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548193554 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 276552 (mod 524288): B = 2548709650 (mod 4831838208), clock 29, endpoint 613072478 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨2548709650, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548709650 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 276946 (mod 524288): B = 2552340754 (mod 4831838208), clock 29, endpoint 68216213 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨2552340754, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552340754 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 277022 (mod 524288): B = 2553041170 (mod 4831838208), clock 29, endpoint 68234933 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨2553041170, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553041170 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 277257 (mod 524288): B = 2555206930 (mod 4831838208), clock 29, endpoint 204878450 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨2555206930, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555206930 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 277649 (mod 524288): B = 2558819602 (mod 4831838208), clock 29, endpoint 68389373 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨2558819602, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558819602 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 277751 (mod 524288): B = 2559759634 (mod 4831838208), clock 29, endpoint 205243490 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨2559759634, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559759634 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 277838 (mod 524288): B = 2560561426 (mod 4831838208), clock 29, endpoint 1847769995 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨2560561426, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560561426 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 277918 (mod 524288): B = 2561298706 (mod 4831838208), clock 29, endpoint 616100681 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨2561298706, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561298706 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 278089 (mod 524288): B = 2562874642 (mod 4831838208), clock 29, endpoint 616479761 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨2562874642, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2562874642 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 278442 (mod 524288): B = 2566127890 (mod 4831838208), clock 29, endpoint 617262302 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨2566127890, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2566127890 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 278826 (mod 524288): B = 2569666834 (mod 4831838208), clock 29, endpoint 206037857 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨2569666834, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2569666834 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 279436 (mod 524288): B = 2575288594 (mod 4831838208), clock 29, endpoint 206488613 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨2575288594, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2575288594 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 279901 (mod 524288): B = 2579574034 (mod 4831838208), clock 29, endpoint 206832224 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨2579574034, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2579574034 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 280050 (mod 524288): B = 2580947218 (mod 4831838208), clock 29, endpoint 620826977 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨2580947218, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2580947218 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 280099 (mod 524288): B = 2581398802 (mod 4831838208), clock 29, endpoint 206978534 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨2581398802, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2581398802 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 280273 (mod 524288): B = 2583002386 (mod 4831838208), clock 29, endpoint 207107111 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨2583002386, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583002386 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 280378 (mod 524288): B = 2583970066 (mod 4831838208), clock 29, endpoint 207184700 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨2583970066, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583970066 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 280733 (mod 524288): B = 2587241746 (mod 4831838208), clock 29, endpoint 69149009 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨2587241746, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587241746 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 281375 (mod 524288): B = 2593158418 (mod 4831838208), clock 29, endpoint 207921431 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨2593158418, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2593158418 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 281386 (mod 524288): B = 2593259794 (mod 4831838208), clock 29, endpoint 207929558 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨2593259794, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2593259794 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 281434 (mod 524288): B = 2593702162 (mod 4831838208), clock 29, endpoint 207965027 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨2593702162, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2593702162 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 281835 (mod 524288): B = 2597397778 (mod 4831838208), clock 29, endpoint 69420449 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨2597397778, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2597397778 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 282093 (mod 524288): B = 2599775506 (mod 4831838208), clock 29, endpoint 69483998 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨2599775506, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2599775506 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 282233 (mod 524288): B = 2601065746 (mod 4831838208), clock 29, endpoint 208555445 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨2601065746, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2601065746 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 282290 (mod 524288): B = 2601591058 (mod 4831838208), clock 29, endpoint 208597565 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨2601591058, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2601591058 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 282400 (mod 524288): B = 2602604818 (mod 4831838208), clock 29, endpoint 626036546 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨2602604818, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2602604818 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 282450 (mod 524288): B = 2603065618 (mod 4831838208), clock 29, endpoint 208715798 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨2603065618, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603065618 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 282508 (mod 524288): B = 2603600146 (mod 4831838208), clock 29, endpoint 626275964 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨2603600146, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603600146 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 282645 (mod 524288): B = 2604862738 (mod 4831838208), clock 29, endpoint 23206655 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨2604862738, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604862738 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 282666 (mod 524288): B = 2605056274 (mod 4831838208), clock 29, endpoint 626626226 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨2605056274, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605056274 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 282784 (mod 524288): B = 2606143762 (mod 4831838208), clock 29, endpoint 208962605 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨2606143762, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606143762 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 283101 (mod 524288): B = 2609065234 (mod 4831838208), clock 29, endpoint 23244095 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨2609065234, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2609065234 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 283346 (mod 524288): B = 2611323154 (mod 4831838208), clock 29, endpoint 209377892 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨2611323154, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611323154 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 283365 (mod 524288): B = 2611498258 (mod 4831838208), clock 29, endpoint 209391932 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨2611498258, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611498258 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 283432 (mod 524288): B = 2612115730 (mod 4831838208), clock 29, endpoint 209441441 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨2612115730, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2612115730 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 284453 (mod 524288): B = 2621525266 (mod 4831838208), clock 29, endpoint 23355101 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨2621525266, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621525266 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 284802 (mod 524288): B = 2624741650 (mod 4831838208), clock 29, endpoint 210453797 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨2624741650, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624741650 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 284858 (mod 524288): B = 2625257746 (mod 4831838208), clock 29, endpoint 631485533 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨2625257746, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2625257746 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 285045 (mod 524288): B = 2626981138 (mod 4831838208), clock 29, endpoint 631900082 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨2626981138, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2626981138 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 285268 (mod 524288): B = 2629036306 (mod 4831838208), clock 29, endpoint 210798146 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨2629036306, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629036306 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 285344 (mod 524288): B = 2629736722 (mod 4831838208), clock 29, endpoint 210854306 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨2629736722, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629736722 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 285354 (mod 524288): B = 2629828882 (mod 4831838208), clock 29, endpoint 210861695 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨2629828882, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629828882 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 285785 (mod 524288): B = 2633800978 (mod 4831838208), clock 29, endpoint 70393394 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨2633800978, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633800978 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 286305 (mod 524288): B = 2638593298 (mod 4831838208), clock 29, endpoint 211564433 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨2638593298, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638593298 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 286434 (mod 524288): B = 2639782162 (mod 4831838208), clock 29, endpoint 634979270 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨2639782162, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639782162 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 286457 (mod 524288): B = 2639994130 (mod 4831838208), clock 29, endpoint 211676753 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨2639994130, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639994130 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 286533 (mod 524288): B = 2640694546 (mod 4831838208), clock 29, endpoint 211732913 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨2640694546, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640694546 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 286546 (mod 524288): B = 2640814354 (mod 4831838208), clock 29, endpoint 23526947 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨2640814354, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640814354 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 286596 (mod 524288): B = 2641275154 (mod 4831838208), clock 29, endpoint 635338397 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨2641275154, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641275154 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 286697 (mod 524288): B = 2642205970 (mod 4831838208), clock 29, endpoint 70618034 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨2642205970, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2642205970 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 286727 (mod 524288): B = 2642482450 (mod 4831838208), clock 29, endpoint 70625423 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨2642482450, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2642482450 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 286784 (mod 524288): B = 2643007762 (mod 4831838208), clock 29, endpoint 70639463 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨2643007762, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643007762 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 286917 (mod 524288): B = 2644233490 (mod 4831838208), clock 29, endpoint 70672223 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨2644233490, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644233490 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 287373 (mod 524288): B = 2648435986 (mod 4831838208), clock 29, endpoint 70784543 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨2648435986, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648435986 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 287528 (mod 524288): B = 2649864466 (mod 4831838208), clock 29, endpoint 637404491 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨2649864466, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649864466 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 287745 (mod 524288): B = 2651864338 (mod 4831838208), clock 29, endpoint 70876172 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨2651864338, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651864338 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 287813 (mod 524288): B = 2652491026 (mod 4831838208), clock 29, endpoint 638036291 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨2652491026, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652491026 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 288030 (mod 524288): B = 2654490898 (mod 4831838208), clock 29, endpoint 70946372 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨2654490898, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2654490898 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 288554 (mod 524288): B = 2659320082 (mod 4831838208), clock 29, endpoint 71075441 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨2659320082, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659320082 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 289141 (mod 524288): B = 2664729874 (mod 4831838208), clock 29, endpoint 1922940749 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨2664729874, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664729874 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 289902 (mod 524288): B = 2671743250 (mod 4831838208), clock 29, endpoint 1928001791 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨2671743250, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2671743250 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 290002 (mod 524288): B = 2672664850 (mod 4831838208), clock 29, endpoint 642888947 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨2672664850, 4831838208⟩, 29, [], 29⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672664850 4831838208 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 290051 (mod 524288): B = 2673116434 (mod 4831838208), clock 29, endpoint 214332524 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨2673116434, 4831838208⟩, 29, [], 29⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673116434 4831838208 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 290113 (mod 524288): B = 2673687826 (mod 4831838208), clock 29, endpoint 643135016 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨2673687826, 4831838208⟩, 29, [], 29⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673687826 4831838208 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 290263 (mod 524288): B = 2675070226 (mod 4831838208), clock 29, endpoint 214489181 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨2675070226, 4831838208⟩, 29, [], 29⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2675070226 4831838208 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 290449 (mod 524288): B = 2676784402 (mod 4831838208), clock 29, endpoint 643879874 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨2676784402, 4831838208⟩, 29, [], 29⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676784402 4831838208 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 290529 (mod 524288): B = 2677521682 (mod 4831838208), clock 29, endpoint 214685741 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨2677521682, 4831838208⟩, 29, [], 29⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677521682 4831838208 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 290722 (mod 524288): B = 2679300370 (mod 4831838208), clock 29, endpoint 644485070 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨2679300370, 4831838208⟩, 29, [], 29⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679300370 4831838208 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 291001 (mod 524288): B = 2681871634 (mod 4831838208), clock 29, endpoint 645103568 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨2681871634, 4831838208⟩, 29, [], 29⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681871634 4831838208 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 291353 (mod 524288): B = 2685115666 (mod 4831838208), clock 29, endpoint 645883895 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨2685115666, 4831838208⟩, 29, [], 29⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2685115666 4831838208 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 291410 (mod 524288): B = 2685640978 (mod 4831838208), clock 29, endpoint 646010255 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨2685640978, 4831838208⟩, 29, [], 29⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2685640978 4831838208 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 291572 (mod 524288): B = 2687133970 (mod 4831838208), clock 29, endpoint 646369382 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨2687133970, 4831838208⟩, 29, [], 29⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687133970 4831838208 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 291661 (mod 524288): B = 2687954194 (mod 4831838208), clock 29, endpoint 215522228 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨2687954194, 4831838208⟩, 29, [], 29⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687954194 4831838208 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 292512 (mod 524288): B = 2695797010 (mod 4831838208), clock 29, endpoint 72050357 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨2695797010, 4831838208⟩, 29, [], 29⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695797010 4831838208 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 292550 (mod 524288): B = 2696147218 (mod 4831838208), clock 29, endpoint 72059717 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨2696147218, 4831838208⟩, 29, [], 29⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696147218 4831838208 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 292577 (mod 524288): B = 2696396050 (mod 4831838208), clock 29, endpoint 72066368 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨2696396050, 4831838208⟩, 29, [], 29⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696396050 4831838208 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 292666 (mod 524288): B = 2697216274 (mod 4831838208), clock 29, endpoint 648794603 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨2697216274, 4831838208⟩, 29, [], 29⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2697216274 4831838208 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 292718 (mod 524288): B = 2697695506 (mod 4831838208), clock 29, endpoint 216303293 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨2697695506, 4831838208⟩, 29, [], 29⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2697695506 4831838208 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 292949 (mod 524288): B = 2699824402 (mod 4831838208), clock 29, endpoint 72157997 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨2699824402, 4831838208⟩, 29, [], 29⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2699824402 4831838208 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 293310 (mod 524288): B = 2703151378 (mod 4831838208), clock 29, endpoint 72246917 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨2703151378, 4831838208⟩, 29, [], 29⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2703151378 4831838208 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 293332 (mod 524288): B = 2703354130 (mod 4831838208), clock 29, endpoint 650271017 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨2703354130, 4831838208⟩, 29, [], 29⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2703354130 4831838208 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 293367 (mod 524288): B = 2703676690 (mod 4831838208), clock 29, endpoint 72260957 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨2703676690, 4831838208⟩, 29, [], 29⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2703676690 4831838208 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 293545 (mod 524288): B = 2705317138 (mod 4831838208), clock 29, endpoint 216914402 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨2705317138, 4831838208⟩, 29, [], 29⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705317138 4831838208 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 293754 (mod 524288): B = 2707243282 (mod 4831838208), clock 29, endpoint 217068842 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨2707243282, 4831838208⟩, 29, [], 29⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707243282 4831838208 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 294459 (mod 524288): B = 2713740562 (mod 4831838208), clock 29, endpoint 217589798 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨2713740562, 4831838208⟩, 29, [], 29⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713740562 4831838208 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 294540 (mod 524288): B = 2714487058 (mod 4831838208), clock 29, endpoint 652948958 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨2714487058, 4831838208⟩, 29, [], 29⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714487058 4831838208 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 295467 (mod 524288): B = 2723030290 (mod 4831838208), clock 29, endpoint 218334656 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨2723030290, 4831838208⟩, 29, [], 29⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723030290 4831838208 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 295737 (mod 524288): B = 2725518610 (mod 4831838208), clock 29, endpoint 72844724 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨2725518610, 4831838208⟩, 29, [], 29⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725518610 4831838208 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 296306 (mod 524288): B = 2730762514 (mod 4831838208), clock 29, endpoint 656863892 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨2730762514, 4831838208⟩, 29, [], 29⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2730762514 4831838208 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 296314 (mod 524288): B = 2730836242 (mod 4831838208), clock 29, endpoint 218960543 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨2730836242, 4831838208⟩, 29, [], 29⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2730836242 4831838208 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 296386 (mod 524288): B = 2731499794 (mod 4831838208), clock 29, endpoint 657041240 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨2731499794, 4831838208⟩, 29, [], 29⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731499794 4831838208 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 296413 (mod 524288): B = 2731748626 (mod 4831838208), clock 29, endpoint 657101099 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨2731748626, 4831838208⟩, 29, [], 29⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731748626 4831838208 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 296457 (mod 524288): B = 2732154130 (mod 4831838208), clock 29, endpoint 219066212 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨2732154130, 4831838208⟩, 29, [], 29⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732154130 4831838208 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 296914 (mod 524288): B = 2736365842 (mod 4831838208), clock 29, endpoint 1974635192 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨2736365842, 4831838208⟩, 29, [], 29⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2736365842 4831838208 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 297207 (mod 524288): B = 2739066130 (mod 4831838208), clock 29, endpoint 219620423 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨2739066130, 4831838208⟩, 29, [], 29⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2739066130 4831838208 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 297275 (mod 524288): B = 2739692818 (mod 4831838208), clock 29, endpoint 219670670 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨2739692818, 4831838208⟩, 29, [], 29⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2739692818 4831838208 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 297499 (mod 524288): B = 2741757202 (mod 4831838208), clock 29, endpoint 659508581 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨2741757202, 4831838208⟩, 29, [], 29⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741757202 4831838208 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 297573 (mod 524288): B = 2742439186 (mod 4831838208), clock 29, endpoint 24432320 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨2742439186, 4831838208⟩, 29, [], 29⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742439186 4831838208 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 297594 (mod 524288): B = 2742632722 (mod 4831838208), clock 29, endpoint 659719181 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨2742632722, 4831838208⟩, 29, [], 29⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742632722 4831838208 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 297598 (mod 524288): B = 2742669586 (mod 4831838208), clock 29, endpoint 219909350 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨2742669586, 4831838208⟩, 29, [], 29⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742669586 4831838208 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 297602 (mod 524288): B = 2742706450 (mod 4831838208), clock 29, endpoint 73304102 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨2742706450, 4831838208⟩, 29, [], 29⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742706450 4831838208 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 297642 (mod 524288): B = 2743075090 (mod 4831838208), clock 29, endpoint 659825588 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨2743075090, 4831838208⟩, 29, [], 29⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743075090 4831838208 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 298343 (mod 524288): B = 2749535506 (mod 4831838208), clock 29, endpoint 73486622 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨2749535506, 4831838208⟩, 29, [], 29⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749535506 4831838208 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 298453 (mod 524288): B = 2750549266 (mod 4831838208), clock 29, endpoint 220541150 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨2750549266, 4831838208⟩, 29, [], 29⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750549266 4831838208 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 298555 (mod 524288): B = 2751489298 (mod 4831838208), clock 29, endpoint 661849562 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨2751489298, 4831838208⟩, 29, [], 29⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751489298 4831838208 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 298738 (mod 524288): B = 2753175826 (mod 4831838208), clock 29, endpoint 1986765725 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨2753175826, 4831838208⟩, 29, [], 29⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753175826 4831838208 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 299159 (mod 524288): B = 2757055762 (mod 4831838208), clock 29, endpoint 221062844 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨2757055762, 4831838208⟩, 29, [], 29⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757055762 4831838208 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 299304 (mod 524288): B = 2758392082 (mod 4831838208), clock 29, endpoint 73723331 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨2758392082, 4831838208⟩, 29, [], 29⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758392082 4831838208 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 299368 (mod 524288): B = 2758981906 (mod 4831838208), clock 29, endpoint 221217284 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨2758981906, 4831838208⟩, 29, [], 29⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758981906 4831838208 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 299482 (mod 524288): B = 2760032530 (mod 4831838208), clock 29, endpoint 221301524 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨2760032530, 4831838208⟩, 29, [], 29⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760032530 4831838208 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 299505 (mod 524288): B = 2760244498 (mod 4831838208), clock 29, endpoint 73772840 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨2760244498, 4831838208⟩, 29, [], 29⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760244498 4831838208 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 300577 (mod 524288): B = 2770124050 (mod 4831838208), clock 29, endpoint 222110669 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨2770124050, 4831838208⟩, 29, [], 29⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2770124050 4831838208 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 300847 (mod 524288): B = 2772612370 (mod 4831838208), clock 29, endpoint 222310190 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨2772612370, 4831838208⟩, 29, [], 29⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772612370 4831838208 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 300933 (mod 524288): B = 2773404946 (mod 4831838208), clock 29, endpoint 667121204 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨2773404946, 4831838208⟩, 29, [], 29⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2773404946 4831838208 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 301103 (mod 524288): B = 2774971666 (mod 4831838208), clock 29, endpoint 74166455 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨2774971666, 4831838208⟩, 29, [], 29⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2774971666 4831838208 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 301151 (mod 524288): B = 2775414034 (mod 4831838208), clock 29, endpoint 8242031 + 14348907 z. -/
def route181 : Chain :=
  ⟨⟨2775414034, 4831838208⟩, 29, [], 29⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775414034 4831838208 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 301272 (mod 524288): B = 2776529170 (mod 4831838208), clock 29, endpoint 2003618126 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨2776529170, 4831838208⟩, 29, [], 29⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776529170 4831838208 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 301303 (mod 524288): B = 2776814866 (mod 4831838208), clock 29, endpoint 24738572 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨2776814866, 4831838208⟩, 29, [], 29⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776814866 4831838208 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 301883 (mod 524288): B = 2782160146 (mod 4831838208), clock 29, endpoint 74358578 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨2782160146, 4831838208⟩, 29, [], 29⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2782160146 4831838208 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 302549 (mod 524288): B = 2788298002 (mod 4831838208), clock 29, endpoint 24840875 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨2788298002, 4831838208⟩, 29, [], 29⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2788298002 4831838208 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 302673 (mod 524288): B = 2789440786 (mod 4831838208), clock 29, endpoint 74553167 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨2789440786, 4831838208⟩, 29, [], 29⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789440786 4831838208 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 303379 (mod 524288): B = 2795947282 (mod 4831838208), clock 29, endpoint 672543587 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨2795947282, 4831838208⟩, 29, [], 29⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2795947282 4831838208 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 303469 (mod 524288): B = 2796776722 (mod 4831838208), clock 29, endpoint 224247701 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨2796776722, 4831838208⟩, 29, [], 29⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796776722 4831838208 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 303482 (mod 524288): B = 2796896530 (mod 4831838208), clock 29, endpoint 74752436 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨2796896530, 4831838208⟩, 29, [], 29⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796896530 4831838208 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 303598 (mod 524288): B = 2797965586 (mod 4831838208), clock 29, endpoint 673029074 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨2797965586, 4831838208⟩, 29, [], 29⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797965586 4831838208 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 303744 (mod 524288): B = 2799311122 (mod 4831838208), clock 29, endpoint 673352732 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨2799311122, 4831838208⟩, 29, [], 29⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799311122 4831838208 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 303775 (mod 524288): B = 2799596818 (mod 4831838208), clock 29, endpoint 74824607 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨2799596818, 4831838208⟩, 29, [], 29⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799596818 4831838208 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 303859 (mod 524288): B = 2800370962 (mod 4831838208), clock 29, endpoint 224535890 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨2800370962, 4831838208⟩, 29, [], 29⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800370962 4831838208 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 304541 (mod 524288): B = 2806656274 (mod 4831838208), clock 29, endpoint 225039851 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨2806656274, 4831838208⟩, 29, [], 29⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806656274 4831838208 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 304829 (mod 524288): B = 2809310482 (mod 4831838208), clock 29, endpoint 25028075 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨2809310482, 4831838208⟩, 29, [], 29⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809310482 4831838208 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 305021 (mod 524288): B = 2811079954 (mod 4831838208), clock 29, endpoint 75131516 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨2811079954, 4831838208⟩, 29, [], 29⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2811079954 4831838208 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 305248 (mod 524288): B = 2813171986 (mod 4831838208), clock 29, endpoint 225562286 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨2813171986, 4831838208⟩, 29, [], 29⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813171986 4831838208 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 305377 (mod 524288): B = 2814360850 (mod 4831838208), clock 29, endpoint 676972829 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨2814360850, 4831838208⟩, 29, [], 29⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814360850 4831838208 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 305518 (mod 524288): B = 2815660306 (mod 4831838208), clock 29, endpoint 75253934 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨2815660306, 4831838208⟩, 29, [], 29⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815660306 4831838208 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 305929 (mod 524288): B = 2819448082 (mod 4831838208), clock 29, endpoint 678196523 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨2819448082, 4831838208⟩, 29, [], 29⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819448082 4831838208 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 306222 (mod 524288): B = 2822148370 (mod 4831838208), clock 29, endpoint 25142447 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨2822148370, 4831838208⟩, 29, [], 29⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822148370 4831838208 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 306338 (mod 524288): B = 2823217426 (mod 4831838208), clock 29, endpoint 679103210 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨2823217426, 4831838208⟩, 29, [], 29⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823217426 4831838208 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 306361 (mod 524288): B = 2823429394 (mod 4831838208), clock 29, endpoint 226384733 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨2823429394, 4831838208⟩, 29, [], 29⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823429394 4831838208 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 306403 (mod 524288): B = 2823816466 (mod 4831838208), clock 29, endpoint 75471923 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨2823816466, 4831838208⟩, 29, [], 29⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823816466 4831838208 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 306500 (mod 524288): B = 2824710418 (mod 4831838208), clock 29, endpoint 679462337 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨2824710418, 4831838208⟩, 29, [], 29⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824710418 4831838208 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 306631 (mod 524288): B = 2825917714 (mod 4831838208), clock 29, endpoint 75528083 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨2825917714, 4831838208⟩, 29, [], 29⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825917714 4831838208 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 306745 (mod 524288): B = 2826968338 (mod 4831838208), clock 29, endpoint 75556163 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨2826968338, 4831838208⟩, 29, [], 29⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2826968338 4831838208 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 307113 (mod 524288): B = 2830359826 (mod 4831838208), clock 29, endpoint 226940420 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨2830359826, 4831838208⟩, 29, [], 29⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2830359826 4831838208 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 307227 (mod 524288): B = 2831410450 (mod 4831838208), clock 29, endpoint 227024660 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨2831410450, 4831838208⟩, 29, [], 29⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831410450 4831838208 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 307284 (mod 524288): B = 2831935762 (mod 4831838208), clock 29, endpoint 227066780 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨2831935762, 4831838208⟩, 29, [], 29⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831935762 4831838208 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 307341 (mod 524288): B = 2832461074 (mod 4831838208), clock 29, endpoint 227108900 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨2832461074, 4831838208⟩, 29, [], 29⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832461074 4831838208 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 307541 (mod 524288): B = 2834304274 (mod 4831838208), clock 29, endpoint 227256689 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨2834304274, 4831838208⟩, 29, [], 29⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2834304274 4831838208 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 307694 (mod 524288): B = 2835714322 (mod 4831838208), clock 29, endpoint 2046327725 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨2835714322, 4831838208⟩, 29, [], 29⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2835714322 4831838208 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 307778 (mod 524288): B = 2836488466 (mod 4831838208), clock 29, endpoint 227431820 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨2836488466, 4831838208⟩, 29, [], 29⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836488466 4831838208 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 308201 (mod 524288): B = 2840386834 (mod 4831838208), clock 29, endpoint 25304933 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨2840386834, 4831838208⟩, 29, [], 29⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2840386834 4831838208 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 308295 (mod 524288): B = 2841253138 (mod 4831838208), clock 29, endpoint 75937952 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨2841253138, 4831838208⟩, 29, [], 29⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841253138 4831838208 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 308338 (mod 524288): B = 2841649426 (mod 4831838208), clock 29, endpoint 2050610654 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨2841649426, 4831838208⟩, 29, [], 29⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841649426 4831838208 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 308610 (mod 524288): B = 2844156178 (mod 4831838208), clock 29, endpoint 76015541 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨2844156178, 4831838208⟩, 29, [], 29⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844156178 4831838208 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 308617 (mod 524288): B = 2844220690 (mod 4831838208), clock 29, endpoint 18472195334 + 31381059609 z. -/
def route219 : Chain :=
  ⟨⟨2844220690, 4831838208⟩, 29, [], 29⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844220690 4831838208 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 308781 (mod 524288): B = 2845732114 (mod 4831838208), clock 29, endpoint 76057661 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨2845732114, 4831838208⟩, 29, [], 29⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845732114 4831838208 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 308895 (mod 524288): B = 2846782738 (mod 4831838208), clock 29, endpoint 76085741 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨2846782738, 4831838208⟩, 29, [], 29⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2846782738 4831838208 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 309067 (mod 524288): B = 2848367890 (mod 4831838208), clock 29, endpoint 8458679 + 14348907 z. -/
def route222 : Chain :=
  ⟨⟨2848367890, 4831838208⟩, 29, [], 29⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848367890 4831838208 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 309105 (mod 524288): B = 2848718098 (mod 4831838208), clock 29, endpoint 25379156 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨2848718098, 4831838208⟩, 29, [], 29⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848718098 4831838208 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 309273 (mod 524288): B = 2850266386 (mod 4831838208), clock 29, endpoint 228536543 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨2850266386, 4831838208⟩, 29, [], 29⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2850266386 4831838208 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 309406 (mod 524288): B = 2851492114 (mod 4831838208), clock 29, endpoint 228634823 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨2851492114, 4831838208⟩, 29, [], 29⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2851492114 4831838208 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 309457 (mod 524288): B = 2851962130 (mod 4831838208), clock 29, endpoint 76224170 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨2851962130, 4831838208⟩, 29, [], 29⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2851962130 4831838208 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 309541 (mod 524288): B = 2852736274 (mod 4831838208), clock 29, endpoint 76244861 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨2852736274, 4831838208⟩, 29, [], 29⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852736274 4831838208 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 309906 (mod 524288): B = 2856100114 (mod 4831838208), clock 29, endpoint 687012887 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨2856100114, 4831838208⟩, 29, [], 29⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2856100114 4831838208 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 310144 (mod 524288): B = 2858293522 (mod 4831838208), clock 29, endpoint 6187864448 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨2858293522, 4831838208⟩, 29, [], 29⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858293522 4831838208 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 310281 (mod 524288): B = 2859556114 (mod 4831838208), clock 29, endpoint 229281401 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨2859556114, 4831838208⟩, 29, [], 29⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859556114 4831838208 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 310291 (mod 524288): B = 2859648274 (mod 4831838208), clock 29, endpoint 229288790 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨2859648274, 4831838208⟩, 29, [], 29⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859648274 4831838208 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 310307 (mod 524288): B = 2859795730 (mod 4831838208), clock 29, endpoint 229300613 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨2859795730, 4831838208⟩, 29, [], 29⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859795730 4831838208 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 310405 (mod 524288): B = 2860698898 (mod 4831838208), clock 29, endpoint 229373030 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨2860698898, 4831838208⟩, 29, [], 29⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860698898 4831838208 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 310586 (mod 524288): B = 2862366994 (mod 4831838208), clock 29, endpoint 229506779 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨2862366994, 4831838208⟩, 29, [], 29⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2862366994 4831838208 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 310680 (mod 524288): B = 2863233298 (mod 4831838208), clock 29, endpoint 688728719 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨2863233298, 4831838208⟩, 29, [], 29⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2863233298 4831838208 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 311178 (mod 524288): B = 2867822866 (mod 4831838208), clock 29, endpoint 76648079 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨2867822866, 4831838208⟩, 29, [], 29⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867822866 4831838208 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 311185 (mod 524288): B = 2867887378 (mod 4831838208), clock 29, endpoint 229949408 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨2867887378, 4831838208⟩, 29, [], 29⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867887378 4831838208 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 311252 (mod 524288): B = 2868504850 (mod 4831838208), clock 29, endpoint 229998917 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨2868504850, 4831838208⟩, 29, [], 29⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868504850 4831838208 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 311314 (mod 524288): B = 2869076242 (mod 4831838208), clock 29, endpoint 690134195 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨2869076242, 4831838208⟩, 29, [], 29⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869076242 4831838208 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 311346 (mod 524288): B = 2869371154 (mod 4831838208), clock 29, endpoint 690205133 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨2869371154, 4831838208⟩, 29, [], 29⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869371154 4831838208 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 311366 (mod 524288): B = 2869555474 (mod 4831838208), clock 29, endpoint 230083157 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨2869555474, 4831838208⟩, 29, [], 29⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869555474 4831838208 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 311476 (mod 524288): B = 2870569234 (mod 4831838208), clock 29, endpoint 690493322 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨2870569234, 4831838208⟩, 29, [], 29⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870569234 4831838208 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 311573 (mod 524288): B = 2871463186 (mod 4831838208), clock 29, endpoint 230236121 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨2871463186, 4831838208⟩, 29, [], 29⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871463186 4831838208 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 311691 (mod 524288): B = 2872550674 (mod 4831838208), clock 29, endpoint 76774439 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨2872550674, 4831838208⟩, 29, [], 29⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872550674 4831838208 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 311711 (mod 524288): B = 2872734994 (mod 4831838208), clock 29, endpoint 25593122 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨2872734994, 4831838208⟩, 29, [], 29⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872734994 4831838208 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 312270 (mod 524288): B = 2877886738 (mod 4831838208), clock 29, endpoint 230751164 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨2877886738, 4831838208⟩, 29, [], 29⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2877886738 4831838208 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 312811 (mod 524288): B = 2882872594 (mod 4831838208), clock 29, endpoint 231150935 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨2882872594, 4831838208⟩, 29, [], 29⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882872594 4831838208 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 312957 (mod 524288): B = 2884218130 (mod 4831838208), clock 29, endpoint 25695425 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨2884218130, 4831838208⟩, 29, [], 29⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2884218130 4831838208 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 313278 (mod 524288): B = 2887176466 (mod 4831838208), clock 29, endpoint 231496022 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨2887176466, 4831838208⟩, 29, [], 29⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887176466 4831838208 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 313391 (mod 524288): B = 2888217874 (mod 4831838208), clock 29, endpoint 8577020 + 14348907 z. -/
def route250 : Chain :=
  ⟨⟨2888217874, 4831838208⟩, 29, [], 29⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888217874 4831838208 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 313426 (mod 524288): B = 2888540434 (mod 4831838208), clock 29, endpoint 694816157 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨2888540434, 4831838208⟩, 29, [], 29⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888540434 4831838208 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 313643 (mod 524288): B = 2890540306 (mod 4831838208), clock 29, endpoint 77255246 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨2890540306, 4831838208⟩, 29, [], 29⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2890540306 4831838208 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 313871 (mod 524288): B = 2892641554 (mod 4831838208), clock 29, endpoint 77311406 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨2892641554, 4831838208⟩, 29, [], 29⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892641554 4831838208 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 314068 (mod 524288): B = 2894457106 (mod 4831838208), clock 29, endpoint 232079789 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨2894457106, 4831838208⟩, 29, [], 29⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894457106 4831838208 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 314182 (mod 524288): B = 2895507730 (mod 4831838208), clock 29, endpoint 232164029 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨2895507730, 4831838208⟩, 29, [], 29⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895507730 4831838208 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 314306 (mod 524288): B = 2896650514 (mod 4831838208), clock 29, endpoint 232255658 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨2896650514, 4831838208⟩, 29, [], 29⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896650514 4831838208 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 314333 (mod 524288): B = 2896899346 (mod 4831838208), clock 29, endpoint 25808402 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨2896899346, 4831838208⟩, 29, [], 29⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896899346 4831838208 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 314395 (mod 524288): B = 2897470738 (mod 4831838208), clock 29, endpoint 77440475 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨2897470738, 4831838208⟩, 29, [], 29⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897470738 4831838208 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 314438 (mod 524288): B = 2897867026 (mod 4831838208), clock 29, endpoint 697059596 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨2897867026, 4831838208⟩, 29, [], 29⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897867026 4831838208 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 314468 (mod 524288): B = 2898143506 (mod 4831838208), clock 29, endpoint 232375367 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨2898143506, 4831838208⟩, 29, [], 29⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898143506 4831838208 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 314501 (mod 524288): B = 2898447634 (mod 4831838208), clock 29, endpoint 697199258 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨2898447634, 4831838208⟩, 29, [], 29⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898447634 4831838208 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 314509 (mod 524288): B = 2898521362 (mod 4831838208), clock 29, endpoint 77468555 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨2898521362, 4831838208⟩, 29, [], 29⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898521362 4831838208 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 314718 (mod 524288): B = 2900447506 (mod 4831838208), clock 29, endpoint 77520035 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨2900447506, 4831838208⟩, 29, [], 29⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900447506 4831838208 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 314765 (mod 524288): B = 2900880658 (mod 4831838208), clock 29, endpoint 25843871 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨2900880658, 4831838208⟩, 29, [], 29⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900880658 4831838208 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 315177 (mod 524288): B = 2904677650 (mod 4831838208), clock 29, endpoint 6288280553 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨2904677650, 4831838208⟩, 29, [], 29⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2904677650 4831838208 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 315267 (mod 524288): B = 2905507090 (mod 4831838208), clock 29, endpoint 232965785 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨2905507090, 4831838208⟩, 29, [], 29⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2905507090 4831838208 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 315329 (mod 524288): B = 2906078482 (mod 4831838208), clock 29, endpoint 699034799 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨2906078482, 4831838208⟩, 29, [], 29⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906078482 4831838208 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 315371 (mod 524288): B = 2906465554 (mod 4831838208), clock 29, endpoint 233042636 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨2906465554, 4831838208⟩, 29, [], 29⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906465554 4831838208 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 315457 (mod 524288): B = 2907258130 (mod 4831838208), clock 29, endpoint 233106185 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨2907258130, 4831838208⟩, 29, [], 29⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907258130 4831838208 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 315562 (mod 524288): B = 2908225810 (mod 4831838208), clock 29, endpoint 233183774 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨2908225810, 4831838208⟩, 29, [], 29⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908225810 4831838208 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 315641 (mod 524288): B = 2908953874 (mod 4831838208), clock 29, endpoint 77747384 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨2908953874, 4831838208⟩, 29, [], 29⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908953874 4831838208 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 315669 (mod 524288): B = 2909211922 (mod 4831838208), clock 29, endpoint 25918094 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨2909211922, 4831838208⟩, 29, [], 29⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909211922 4831838208 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 315690 (mod 524288): B = 2909405458 (mod 4831838208), clock 29, endpoint 699835079 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨2909405458, 4831838208⟩, 29, [], 29⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909405458 4831838208 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 315932 (mod 524288): B = 2911635730 (mod 4831838208), clock 29, endpoint 700371551 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨2911635730, 4831838208⟩, 29, [], 29⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911635730 4831838208 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 316161 (mod 524288): B = 2913746194 (mod 4831838208), clock 29, endpoint 233626403 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨2913746194, 4831838208⟩, 29, [], 29⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913746194 4831838208 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 316231 (mod 524288): B = 2914391314 (mod 4831838208), clock 29, endpoint 25964237 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨2914391314, 4831838208⟩, 29, [], 29⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914391314 4831838208 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 316349 (mod 524288): B = 2915478802 (mod 4831838208), clock 29, endpoint 77921777 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨2915478802, 4831838208⟩, 29, [], 29⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915478802 4831838208 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 316366 (mod 524288): B = 2915635474 (mod 4831838208), clock 29, endpoint 701333660 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨2915635474, 4831838208⟩, 29, [], 29⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915635474 4831838208 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 316526 (mod 524288): B = 2917110034 (mod 4831838208), clock 29, endpoint 77965373 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨2917110034, 4831838208⟩, 29, [], 29⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917110034 4831838208 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 316598 (mod 524288): B = 2917773586 (mod 4831838208), clock 29, endpoint 233949323 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨2917773586, 4831838208⟩, 29, [], 29⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917773586 4831838208 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 316703 (mod 524288): B = 2918741266 (mod 4831838208), clock 29, endpoint 26002991 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨2918741266, 4831838208⟩, 29, [], 29⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918741266 4831838208 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 316765 (mod 524288): B = 2919312658 (mod 4831838208), clock 29, endpoint 702218180 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨2919312658, 4831838208⟩, 29, [], 29⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2919312658 4831838208 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 317289 (mod 524288): B = 2924141842 (mod 4831838208), clock 29, endpoint 703379801 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨2924141842, 4831838208⟩, 29, [], 29⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2924141842 4831838208 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 317601 (mod 524288): B = 2927017234 (mod 4831838208), clock 29, endpoint 78230162 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨2927017234, 4831838208⟩, 29, [], 29⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927017234 4831838208 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 317673 (mod 524288): B = 2927680786 (mod 4831838208), clock 29, endpoint 234743690 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨2927680786, 4831838208⟩, 29, [], 29⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927680786 4831838208 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 317730 (mod 524288): B = 2928206098 (mod 4831838208), clock 29, endpoint 234785810 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨2928206098, 4831838208⟩, 29, [], 29⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928206098 4831838208 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 318505 (mod 524288): B = 2935348498 (mod 4831838208), clock 29, endpoint 78452831 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨2935348498, 4831838208⟩, 29, [], 29⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935348498 4831838208 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 318676 (mod 524288): B = 2936924434 (mod 4831838208), clock 29, endpoint 78494951 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨2936924434, 4831838208⟩, 29, [], 29⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936924434 4831838208 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 319363 (mod 524288): B = 2943255826 (mod 4831838208), clock 29, endpoint 707977523 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨2943255826, 4831838208⟩, 29, [], 29⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943255826 4831838208 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 319449 (mod 524288): B = 2944048402 (mod 4831838208), clock 29, endpoint 708168170 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨2944048402, 4831838208⟩, 29, [], 29⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2944048402 4831838208 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 319627 (mod 524288): B = 2945688850 (mod 4831838208), clock 29, endpoint 26243066 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨2945688850, 4831838208⟩, 29, [], 29⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945688850 4831838208 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 319648 (mod 524288): B = 2945882386 (mod 4831838208), clock 29, endpoint 708609323 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨2945882386, 4831838208⟩, 29, [], 29⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945882386 4831838208 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 320233 (mod 524288): B = 2951273746 (mod 4831838208), clock 29, endpoint 236635391 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨2951273746, 4831838208⟩, 29, [], 29⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2951273746 4831838208 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 320259 (mod 524288): B = 2951513362 (mod 4831838208), clock 29, endpoint 236654603 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨2951513362, 4831838208⟩, 29, [], 29⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2951513362 4831838208 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 320446 (mod 524288): B = 2953236754 (mod 4831838208), clock 29, endpoint 78930929 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨2953236754, 4831838208⟩, 29, [], 29⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953236754 4831838208 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 320632 (mod 524288): B = 2954950930 (mod 4831838208), clock 29, endpoint 710790689 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨2954950930, 4831838208⟩, 29, [], 29⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2954950930 4831838208 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 320702 (mod 524288): B = 2955596050 (mod 4831838208), clock 29, endpoint 26331329 + 43046721 z. -/
def route297 : Chain :=
  ⟨⟨2955596050, 4831838208⟩, 29, [], 29⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955596050 4831838208 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 320747 (mod 524288): B = 2956010770 (mod 4831838208), clock 29, endpoint 79005071 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨2956010770, 4831838208⟩, 29, [], 29⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956010770 4831838208 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 321280 (mod 524288): B = 2960922898 (mod 4831838208), clock 29, endpoint 237409067 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨2960922898, 4831838208⟩, 29, [], 29⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960922898 4831838208 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 321289 (mod 524288): B = 2961005842 (mod 4831838208), clock 29, endpoint 237415718 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨2961005842, 4831838208⟩, 29, [], 29⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961005842 4831838208 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 321298 (mod 524288): B = 2961088786 (mod 4831838208), clock 29, endpoint 712267103 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨2961088786, 4831838208⟩, 29, [], 29⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961088786 4831838208 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 321337 (mod 524288): B = 2961448210 (mod 4831838208), clock 29, endpoint 237451187 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨2961448210, 4831838208⟩, 29, [], 29⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961448210 4831838208 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 321428 (mod 524288): B = 2962286866 (mod 4831838208), clock 29, endpoint 712555292 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨2962286866, 4831838208⟩, 29, [], 29⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962286866 4831838208 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 321730 (mod 524288): B = 2965070098 (mod 4831838208), clock 29, endpoint 79247198 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨2965070098, 4831838208⟩, 29, [], 29⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2965070098 4831838208 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 322041 (mod 524288): B = 2967936274 (mod 4831838208), clock 29, endpoint 237971405 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨2967936274, 4831838208⟩, 29, [], 29⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2967936274 4831838208 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 322108 (mod 524288): B = 2968553746 (mod 4831838208), clock 29, endpoint 238020914 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨2968553746, 4831838208⟩, 29, [], 29⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2968553746 4831838208 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 322319 (mod 524288): B = 2970498322 (mod 4831838208), clock 29, endpoint 79392278 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨2970498322, 4831838208⟩, 29, [], 29⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970498322 4831838208 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 322433 (mod 524288): B = 2971548946 (mod 4831838208), clock 29, endpoint 79420358 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨2971548946, 4831838208⟩, 29, [], 29⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971548946 4831838208 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 322539 (mod 524288): B = 2972525842 (mod 4831838208), clock 29, endpoint 79446467 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨2972525842, 4831838208⟩, 29, [], 29⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972525842 4831838208 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 323226 (mod 524288): B = 2978857234 (mod 4831838208), clock 29, endpoint 716541167 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨2978857234, 4831838208⟩, 29, [], 29⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978857234 4831838208 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 323392 (mod 524288): B = 2980387090 (mod 4831838208), clock 29, endpoint 238969721 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨2980387090, 4831838208⟩, 29, [], 29⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980387090 4831838208 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 323538 (mod 524288): B = 2981732626 (mod 4831838208), clock 29, endpoint 79692536 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨2981732626, 4831838208⟩, 29, [], 29⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2981732626 4831838208 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 323565 (mod 524288): B = 2981981458 (mod 4831838208), clock 29, endpoint 79699187 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨2981981458, 4831838208⟩, 29, [], 29⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2981981458 4831838208 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 323602 (mod 524288): B = 2982322450 (mod 4831838208), clock 29, endpoint 2152124093 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨2982322450, 4831838208⟩, 29, [], 29⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982322450 4831838208 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 324164 (mod 524288): B = 2987501842 (mod 4831838208), clock 29, endpoint 718620560 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨2987501842, 4831838208⟩, 29, [], 29⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2987501842 4831838208 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 324442 (mod 524288): B = 2990063890 (mod 4831838208), clock 29, endpoint 79915205 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨2990063890, 4831838208⟩, 29, [], 29⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2990063890 4831838208 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 324613 (mod 524288): B = 2991639826 (mod 4831838208), clock 29, endpoint 79957325 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨2991639826, 4831838208⟩, 29, [], 29⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991639826 4831838208 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 325348 (mod 524288): B = 2998413586 (mod 4831838208), clock 29, endpoint 721245296 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨2998413586, 4831838208⟩, 29, [], 29⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2998413586 4831838208 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 325485 (mod 524288): B = 2999676178 (mod 4831838208), clock 29, endpoint 240516335 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨2999676178, 4831838208⟩, 29, [], 29⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999676178 4831838208 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 325517 (mod 524288): B = 2999971090 (mod 4831838208), clock 29, endpoint 80179994 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨2999971090, 4831838208⟩, 29, [], 29⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999971090 4831838208 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 326113 (mod 524288): B = 3005463826 (mod 4831838208), clock 29, endpoint 240980393 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨3005463826, 4831838208⟩, 29, [], 29⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005463826 4831838208 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 326159 (mod 524288): B = 3005887762 (mod 4831838208), clock 29, endpoint 241014386 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨3005887762, 4831838208⟩, 29, [], 29⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005887762 4831838208 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 326162 (mod 524288): B = 3005915410 (mod 4831838208), clock 29, endpoint 723049802 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨3005915410, 4831838208⟩, 29, [], 29⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005915410 4831838208 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 326277 (mod 524288): B = 3006975250 (mod 4831838208), clock 29, endpoint 80367194 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨3006975250, 4831838208⟩, 29, [], 29⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006975250 4831838208 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 326293 (mod 524288): B = 3007122706 (mod 4831838208), clock 29, endpoint 80371136 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨3007122706, 4831838208⟩, 29, [], 29⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3007122706 4831838208 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 326341 (mod 524288): B = 3007565074 (mod 4831838208), clock 29, endpoint 241148873 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨3007565074, 4831838208⟩, 29, [], 29⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3007565074 4831838208 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 326389 (mod 524288): B = 3008007442 (mod 4831838208), clock 29, endpoint 241184342 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨3008007442, 4831838208⟩, 29, [], 29⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3008007442 4831838208 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 326525 (mod 524288): B = 3009260818 (mod 4831838208), clock 29, endpoint 26809427 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨3009260818, 4831838208⟩, 29, [], 29⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009260818 4831838208 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 326941 (mod 524288): B = 3013094674 (mod 4831838208), clock 29, endpoint 2174330162 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨3013094674, 4831838208⟩, 29, [], 29⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013094674 4831838208 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 326981 (mod 524288): B = 3013463314 (mod 4831838208), clock 29, endpoint 724865393 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨3013463314, 4831838208⟩, 29, [], 29⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013463314 4831838208 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 327184 (mod 524288): B = 3015334162 (mod 4831838208), clock 29, endpoint 725315411 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨3015334162, 4831838208⟩, 29, [], 29⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015334162 4831838208 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 327234 (mod 524288): B = 3015794962 (mod 4831838208), clock 29, endpoint 241808753 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨3015794962, 4831838208⟩, 29, [], 29⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015794962 4831838208 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 327397 (mod 524288): B = 3017297170 (mod 4831838208), clock 29, endpoint 241929200 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨3017297170, 4831838208⟩, 29, [], 29⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017297170 4831838208 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 327401 (mod 524288): B = 3017334034 (mod 4831838208), clock 29, endpoint 80644052 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨3017334034, 4831838208⟩, 29, [], 29⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017334034 4831838208 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 327568 (mod 524288): B = 3018873106 (mod 4831838208), clock 29, endpoint 242055560 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨3018873106, 4831838208⟩, 29, [], 29⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018873106 4831838208 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 327617 (mod 524288): B = 3019324690 (mod 4831838208), clock 29, endpoint 2178825905 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨3019324690, 4831838208⟩, 29, [], 29⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019324690 4831838208 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 327759 (mod 524288): B = 3020633362 (mod 4831838208), clock 29, endpoint 80732234 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨3020633362, 4831838208⟩, 29, [], 29⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3020633362 4831838208 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 328077 (mod 524288): B = 3023564050 (mod 4831838208), clock 29, endpoint 727295051 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨3023564050, 4831838208⟩, 29, [], 29⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3023564050 4831838208 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 328130 (mod 524288): B = 3024052498 (mod 4831838208), clock 29, endpoint 242470847 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨3024052498, 4831838208⟩, 29, [], 29⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024052498 4831838208 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 328140 (mod 524288): B = 3024144658 (mod 4831838208), clock 29, endpoint 242478236 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨3024144658, 4831838208⟩, 29, [], 29⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024144658 4831838208 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 328223 (mod 524288): B = 3024909586 (mod 4831838208), clock 29, endpoint 80846525 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨3024909586, 4831838208⟩, 29, [], 29⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024909586 4831838208 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 328354 (mod 524288): B = 3026116882 (mod 4831838208), clock 29, endpoint 727909112 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨3026116882, 4831838208⟩, 29, [], 29⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026116882 4831838208 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 328637 (mod 524288): B = 3028725010 (mod 4831838208), clock 29, endpoint 8994278 + 14348907 z. -/
def route343 : Chain :=
  ⟨⟨3028725010, 4831838208⟩, 29, [], 29⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028725010 4831838208 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 328749 (mod 524288): B = 3029757202 (mod 4831838208), clock 29, endpoint 2186354288 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨3029757202, 4831838208⟩, 29, [], 29⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3029757202 4831838208 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 329120 (mod 524288): B = 3033176338 (mod 4831838208), clock 29, endpoint 243202403 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨3033176338, 4831838208⟩, 29, [], 29⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3033176338 4831838208 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 329140 (mod 524288): B = 3033360658 (mod 4831838208), clock 29, endpoint 729651545 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨3033360658, 4831838208⟩, 29, [], 29⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3033360658 4831838208 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 329502 (mod 524288): B = 3036696850 (mod 4831838208), clock 29, endpoint 81161561 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨3036696850, 4831838208⟩, 29, [], 29⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036696850 4831838208 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 329589 (mod 524288): B = 3037498642 (mod 4831838208), clock 29, endpoint 81182990 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨3037498642, 4831838208⟩, 29, [], 29⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037498642 4831838208 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 329642 (mod 524288): B = 3037987090 (mod 4831838208), clock 29, endpoint 730764398 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨3037987090, 4831838208⟩, 29, [], 29⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037987090 4831838208 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 329703 (mod 524288): B = 3038549266 (mod 4831838208), clock 29, endpoint 81211070 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨3038549266, 4831838208⟩, 29, [], 29⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038549266 4831838208 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 329753 (mod 524288): B = 3039010066 (mod 4831838208), clock 29, endpoint 731010467 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨3039010066, 4831838208⟩, 29, [], 29⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039010066 4831838208 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 329921 (mod 524288): B = 3040558354 (mod 4831838208), clock 29, endpoint 731382896 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨3040558354, 4831838208⟩, 29, [], 29⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040558354 4831838208 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 330117 (mod 524288): B = 3042364690 (mod 4831838208), clock 29, endpoint 243939134 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨3042364690, 4831838208⟩, 29, [], 29⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042364690 4831838208 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 330128 (mod 524288): B = 3042466066 (mod 4831838208), clock 29, endpoint 243947261 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨3042466066, 4831838208⟩, 29, [], 29⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042466066 4831838208 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 330176 (mod 524288): B = 3042908434 (mod 4831838208), clock 29, endpoint 243982730 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨3042908434, 4831838208⟩, 29, [], 29⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042908434 4831838208 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 330195 (mod 524288): B = 3043083538 (mod 4831838208), clock 29, endpoint 243996770 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨3043083538, 4831838208⟩, 29, [], 29⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043083538 4831838208 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 330618 (mod 524288): B = 3046981906 (mod 4831838208), clock 29, endpoint 732928034 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨3046981906, 4831838208⟩, 29, [], 29⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3046981906 4831838208 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 331165 (mod 524288): B = 3052023058 (mod 4831838208), clock 29, endpoint 244713548 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨3052023058, 4831838208⟩, 29, [], 29⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3052023058 4831838208 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 331317 (mod 524288): B = 3053423890 (mod 4831838208), clock 29, endpoint 244825868 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨3053423890, 4831838208⟩, 29, [], 29⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053423890 4831838208 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 331330 (mod 524288): B = 3053543698 (mod 4831838208), clock 29, endpoint 27203942 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨3053543698, 4831838208⟩, 29, [], 29⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053543698 4831838208 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 331408 (mod 524288): B = 3054262546 (mod 4831838208), clock 29, endpoint 734679335 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨3054262546, 4831838208⟩, 29, [], 29⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054262546 4831838208 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 331422 (mod 524288): B = 3054391570 (mod 4831838208), clock 29, endpoint 244903457 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨3054391570, 4831838208⟩, 29, [], 29⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054391570 4831838208 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 331454 (mod 524288): B = 3054686482 (mod 4831838208), clock 29, endpoint 81642368 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨3054686482, 4831838208⟩, 29, [], 29⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054686482 4831838208 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 331511 (mod 524288): B = 3055211794 (mod 4831838208), clock 29, endpoint 81656408 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨3055211794, 4831838208⟩, 29, [], 29⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3055211794 4831838208 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 331565 (mod 524288): B = 3055709458 (mod 4831838208), clock 29, endpoint 245009126 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨3055709458, 4831838208⟩, 29, [], 29⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3055709458 4831838208 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 331732 (mod 524288): B = 3057248530 (mod 4831838208), clock 29, endpoint 735397589 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨3057248530, 4831838208⟩, 29, [], 29⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057248530 4831838208 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 332146 (mod 524288): B = 3061063954 (mod 4831838208), clock 29, endpoint 2208946079 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨3061063954, 4831838208⟩, 29, [], 29⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061063954 4831838208 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 332735 (mod 524288): B = 3066492178 (mod 4831838208), clock 29, endpoint 245873693 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨3066492178, 4831838208⟩, 29, [], 29⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066492178 4831838208 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 333195 (mod 524288): B = 3070731538 (mod 4831838208), clock 29, endpoint 27357068 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨3070731538, 4831838208⟩, 29, [], 29⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3070731538 4831838208 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 333289 (mod 524288): B = 3071597842 (mod 4831838208), clock 29, endpoint 82094357 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨3071597842, 4831838208⟩, 29, [], 29⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071597842 4831838208 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 333509 (mod 524288): B = 3073625362 (mod 4831838208), clock 29, endpoint 82148546 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨3073625362, 4831838208⟩, 29, [], 29⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3073625362 4831838208 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 333600 (mod 524288): B = 3074464018 (mod 4831838208), clock 29, endpoint 739538642 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨3074464018, 4831838208⟩, 29, [], 29⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074464018 4831838208 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 334014 (mod 524288): B = 3078279442 (mod 4831838208), clock 29, endpoint 740456417 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨3078279442, 4831838208⟩, 29, [], 29⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078279442 4831838208 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 334096 (mod 524288): B = 3079035154 (mod 4831838208), clock 29, endpoint 246879398 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨3079035154, 4831838208⟩, 29, [], 29⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079035154 4831838208 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 334115 (mod 524288): B = 3079210258 (mod 4831838208), clock 29, endpoint 246893438 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨3079210258, 4831838208⟩, 29, [], 29⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079210258 4831838208 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 334158 (mod 524288): B = 3079606546 (mod 4831838208), clock 29, endpoint 740775638 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨3079606546, 4831838208⟩, 29, [], 29⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079606546 4831838208 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 334213 (mod 524288): B = 3080113426 (mod 4831838208), clock 29, endpoint 27440651 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨3080113426, 4831838208⟩, 29, [], 29⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080113426 4831838208 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 334396 (mod 524288): B = 3081799954 (mod 4831838208), clock 29, endpoint 741303245 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨3081799954, 4831838208⟩, 29, [], 29⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3081799954 4831838208 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 334429 (mod 524288): B = 3082104082 (mod 4831838208), clock 29, endpoint 82375157 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨3082104082, 4831838208⟩, 29, [], 29⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082104082 4831838208 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 334466 (mod 524288): B = 3082445074 (mod 4831838208), clock 29, endpoint 247152809 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨3082445074, 4831838208⟩, 29, [], 29⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082445074 4831838208 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 334686 (mod 524288): B = 3084472594 (mod 4831838208), clock 29, endpoint 2225838386 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨3084472594, 4831838208⟩, 29, [], 29⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3084472594 4831838208 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 334786 (mod 524288): B = 3085394194 (mod 4831838208), clock 29, endpoint 742167812 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨3085394194, 4831838208⟩, 29, [], 29⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085394194 4831838208 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 335161 (mod 524288): B = 3088850194 (mod 4831838208), clock 29, endpoint 247666376 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨3088850194, 4831838208⟩, 29, [], 29⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088850194 4831838208 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 335211 (mod 524288): B = 3089310994 (mod 4831838208), clock 29, endpoint 82567775 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨3089310994, 4831838208⟩, 29, [], 29⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089310994 4831838208 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 335233 (mod 524288): B = 3089513746 (mod 4831838208), clock 29, endpoint 743158739 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨3089513746, 4831838208⟩, 29, [], 29⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089513746 4831838208 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 335560 (mod 524288): B = 3092527378 (mod 4831838208), clock 29, endpoint 743883644 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨3092527378, 4831838208⟩, 29, [], 29⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092527378 4831838208 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 335785 (mod 524288): B = 3094600978 (mod 4831838208), clock 29, endpoint 744382433 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨3094600978, 4831838208⟩, 29, [], 29⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3094600978 4831838208 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 335858 (mod 524288): B = 3095273746 (mod 4831838208), clock 29, endpoint 744544262 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨3095273746, 4831838208⟩, 29, [], 29⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3095273746 4831838208 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 336114 (mod 524288): B = 3097633042 (mod 4831838208), clock 29, endpoint 745111772 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨3097633042, 4831838208⟩, 29, [], 29⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097633042 4831838208 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 336115 (mod 524288): B = 3097642258 (mod 4831838208), clock 29, endpoint 82790444 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨3097642258, 4831838208⟩, 29, [], 29⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097642258 4831838208 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 336194 (mod 524288): B = 3098370322 (mod 4831838208), clock 29, endpoint 745289120 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨3098370322, 4831838208⟩, 29, [], 29⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3098370322 4831838208 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 336264 (mod 524288): B = 3099015442 (mod 4831838208), clock 29, endpoint 745444298 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨3099015442, 4831838208⟩, 29, [], 29⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099015442 4831838208 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 336441 (mod 524288): B = 3100646674 (mod 4831838208), clock 29, endpoint 745836680 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨3100646674, 4831838208⟩, 29, [], 29⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3100646674 4831838208 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 336814 (mod 524288): B = 3104084242 (mod 4831838208), clock 29, endpoint 248887853 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨3104084242, 4831838208⟩, 29, [], 29⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104084242 4831838208 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 337074 (mod 524288): B = 3106480402 (mod 4831838208), clock 29, endpoint 249079979 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨3106480402, 4831838208⟩, 29, [], 29⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106480402 4831838208 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 337296 (mod 524288): B = 3108526354 (mod 4831838208), clock 29, endpoint 83081342 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨3108526354, 4831838208⟩, 29, [], 29⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108526354 4831838208 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 337345 (mod 524288): B = 3108977938 (mod 4831838208), clock 29, endpoint 747840701 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨3108977938, 4831838208⟩, 29, [], 29⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108977938 4831838208 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 337397 (mod 524288): B = 3109457170 (mod 4831838208), clock 29, endpoint 249318659 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨3109457170, 4831838208⟩, 29, [], 29⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109457170 4831838208 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 337502 (mod 524288): B = 3110424850 (mod 4831838208), clock 29, endpoint 249396248 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨3110424850, 4831838208⟩, 29, [], 29⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110424850 4831838208 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 337505 (mod 524288): B = 3110452498 (mod 4831838208), clock 29, endpoint 83132822 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨3110452498, 4831838208⟩, 29, [], 29⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110452498 4831838208 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 337733 (mod 524288): B = 3112553746 (mod 4831838208), clock 29, endpoint 83188982 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨3112553746, 4831838208⟩, 29, [], 29⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112553746 4831838208 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 338351 (mod 524288): B = 3118249234 (mod 4831838208), clock 29, endpoint 83341205 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨3118249234, 4831838208⟩, 29, [], 29⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118249234 4831838208 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 338513 (mod 524288): B = 3119742226 (mod 4831838208), clock 29, endpoint 27793703 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨3119742226, 4831838208⟩, 29, [], 29⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119742226 4831838208 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 338542 (mod 524288): B = 3120009490 (mod 4831838208), clock 29, endpoint 83388251 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨3120009490, 4831838208⟩, 29, [], 29⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120009490 4831838208 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 338549 (mod 524288): B = 3120074002 (mod 4831838208), clock 29, endpoint 2251529318 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨3120074002, 4831838208⟩, 29, [], 29⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120074002 4831838208 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 338709 (mod 524288): B = 3121548562 (mod 4831838208), clock 29, endpoint 250288157 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨3121548562, 4831838208⟩, 29, [], 29⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121548562 4831838208 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 338777 (mod 524288): B = 3122175250 (mod 4831838208), clock 29, endpoint 250338404 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨3122175250, 4831838208⟩, 29, [], 29⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3122175250 4831838208 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 339092 (mod 524288): B = 3125078290 (mod 4831838208), clock 29, endpoint 751713515 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨3125078290, 4831838208⟩, 29, [], 29⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125078290 4831838208 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 339197 (mod 524288): B = 3126045970 (mod 4831838208), clock 29, endpoint 27849863 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨3126045970, 4831838208⟩, 29, [], 29⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126045970 4831838208 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 339314 (mod 524288): B = 3127124242 (mod 4831838208), clock 29, endpoint 752205653 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨3127124242, 4831838208⟩, 29, [], 29⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3127124242 4831838208 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 340194 (mod 524288): B = 3135234322 (mod 4831838208), clock 29, endpoint 251385491 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨3135234322, 4831838208⟩, 29, [], 29⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135234322 4831838208 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 340247 (mod 524288): B = 3135722770 (mod 4831838208), clock 29, endpoint 754273964 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨3135722770, 4831838208⟩, 29, [], 29⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135722770 4831838208 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 340511 (mod 524288): B = 3138155794 (mod 4831838208), clock 29, endpoint 9319250 + 14348907 z. -/
def route413 : Chain :=
  ⟨⟨3138155794, 4831838208⟩, 29, [], 29⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3138155794 4831838208 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 340521 (mod 524288): B = 3138247954 (mod 4831838208), clock 29, endpoint 83875709 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨3138247954, 4831838208⟩, 29, [], 29⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3138247954 4831838208 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 340850 (mod 524288): B = 3141280018 (mod 4831838208), clock 29, endpoint 755610716 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨3141280018, 4831838208⟩, 29, [], 29⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3141280018 4831838208 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 341159 (mod 524288): B = 3144127762 (mod 4831838208), clock 29, endpoint 28010954 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨3144127762, 4831838208⟩, 29, [], 29⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144127762 4831838208 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 341317 (mod 524288): B = 3145583890 (mod 4831838208), clock 29, endpoint 252215327 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨3145583890, 4831838208⟩, 29, [], 29⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145583890 4831838208 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 341408 (mod 524288): B = 3146422546 (mod 4831838208), clock 29, endpoint 756847712 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨3146422546, 4831838208⟩, 29, [], 29⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146422546 4831838208 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 341415 (mod 524288): B = 3146487058 (mod 4831838208), clock 29, endpoint 9343991 + 14348907 z. -/
def route419 : Chain :=
  ⟨⟨3146487058, 4831838208⟩, 29, [], 29⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146487058 4831838208 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 341474 (mod 524288): B = 3147030802 (mod 4831838208), clock 29, endpoint 756994025 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨3147030802, 4831838208⟩, 29, [], 29⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147030802 4831838208 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 341634 (mod 524288): B = 3148505362 (mod 4831838208), clock 29, endpoint 84149858 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨3148505362, 4831838208⟩, 29, [], 29⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3148505362 4831838208 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 341698 (mod 524288): B = 3149095186 (mod 4831838208), clock 29, endpoint 2272471787 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨3149095186, 4831838208⟩, 29, [], 29⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149095186 4831838208 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 341722 (mod 524288): B = 3149316370 (mod 4831838208), clock 29, endpoint 757543799 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨3149316370, 4831838208⟩, 29, [], 29⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149316370 4831838208 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 341849 (mod 524288): B = 3150486802 (mod 4831838208), clock 29, endpoint 757825337 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨3150486802, 4831838208⟩, 29, [], 29⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150486802 4831838208 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 341945 (mod 524288): B = 3151371538 (mod 4831838208), clock 29, endpoint 252679385 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨3151371538, 4831838208⟩, 29, [], 29⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151371538 4831838208 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 341991 (mod 524288): B = 3151795474 (mod 4831838208), clock 29, endpoint 252713378 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨3151795474, 4831838208⟩, 29, [], 29⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151795474 4831838208 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 342126 (mod 524288): B = 3153039634 (mod 4831838208), clock 29, endpoint 252813134 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨3153039634, 4831838208⟩, 29, [], 29⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153039634 4831838208 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 342145 (mod 524288): B = 3153214738 (mod 4831838208), clock 29, endpoint 252827174 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨3153214738, 4831838208⟩, 29, [], 29⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153214738 4831838208 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 342382 (mod 524288): B = 3155398930 (mod 4831838208), clock 29, endpoint 253002305 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨3155398930, 4831838208⟩, 29, [], 29⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155398930 4831838208 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 342445 (mod 524288): B = 3155979538 (mod 4831838208), clock 29, endpoint 759146573 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨3155979538, 4831838208⟩, 29, [], 29⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155979538 4831838208 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 342483 (mod 524288): B = 3156329746 (mod 4831838208), clock 29, endpoint 759230813 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨3156329746, 4831838208⟩, 29, [], 29⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156329746 4831838208 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 342496 (mod 524288): B = 3156449554 (mod 4831838208), clock 29, endpoint 253086545 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨3156449554, 4831838208⟩, 29, [], 29⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156449554 4831838208 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 342565 (mod 524288): B = 3157085458 (mod 4831838208), clock 29, endpoint 84379178 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨3157085458, 4831838208⟩, 29, [], 29⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157085458 4831838208 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 342709 (mod 524288): B = 3158412562 (mod 4831838208), clock 29, endpoint 84414647 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨3158412562, 4831838208⟩, 29, [], 29⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158412562 4831838208 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 342823 (mod 524288): B = 3159463186 (mod 4831838208), clock 29, endpoint 84442727 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨3159463186, 4831838208⟩, 29, [], 29⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3159463186 4831838208 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 343144 (mod 524288): B = 3162421522 (mod 4831838208), clock 29, endpoint 253565381 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨3162421522, 4831838208⟩, 29, [], 29⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162421522 4831838208 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 343261 (mod 524288): B = 3163499794 (mod 4831838208), clock 29, endpoint 28183538 + 43046721 z. -/
def route437 : Chain :=
  ⟨⟨3163499794, 4831838208⟩, 29, [], 29⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163499794 4831838208 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 343717 (mod 524288): B = 3167702290 (mod 4831838208), clock 29, endpoint 28220978 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨3167702290, 4831838208⟩, 29, [], 29⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167702290 4831838208 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 344257 (mod 524288): B = 3172678930 (mod 4831838208), clock 29, endpoint 254387828 + 387420489 z. -/
def route439 : Chain :=
  ⟨⟨3172678930, 4831838208⟩, 29, [], 29⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3172678930 4831838208 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 344365 (mod 524288): B = 3173674258 (mod 4831838208), clock 29, endpoint 84822545 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨3173674258, 4831838208⟩, 29, [], 29⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173674258 4831838208 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 344604 (mod 524288): B = 3175876882 (mod 4831838208), clock 29, endpoint 763932725 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨3175876882, 4831838208⟩, 29, [], 29⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175876882 4831838208 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 344751 (mod 524288): B = 3177231634 (mod 4831838208), clock 29, endpoint 28305875 + 43046721 z. -/
def route442 : Chain :=
  ⟨⟨3177231634, 4831838208⟩, 29, [], 29⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177231634 4831838208 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 345048 (mod 524288): B = 3179968786 (mod 4831838208), clock 29, endpoint 764917001 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨3179968786, 4831838208⟩, 29, [], 29⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179968786 4831838208 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 345056 (mod 524288): B = 3180042514 (mod 4831838208), clock 29, endpoint 254978246 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨3180042514, 4831838208⟩, 29, [], 29⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3180042514 4831838208 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 345069 (mod 524288): B = 3180162322 (mod 4831838208), clock 29, endpoint 28331984 + 43046721 z. -/
def route445 : Chain :=
  ⟨⟨3180162322, 4831838208⟩, 29, [], 29⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3180162322 4831838208 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 345114 (mod 524288): B = 3180577042 (mod 4831838208), clock 29, endpoint 2295189938 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨3180577042, 4831838208⟩, 29, [], 29⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3180577042 4831838208 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 345170 (mod 524288): B = 3181093138 (mod 4831838208), clock 29, endpoint 255062486 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨3181093138, 4831838208⟩, 29, [], 29⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181093138 4831838208 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 345217 (mod 524288): B = 3181526290 (mod 4831838208), clock 29, endpoint 765291647 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨3181526290, 4831838208⟩, 29, [], 29⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181526290 4831838208 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 345554 (mod 524288): B = 3184632082 (mod 4831838208), clock 29, endpoint 85115414 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨3184632082, 4831838208⟩, 29, [], 29⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184632082 4831838208 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 345935 (mod 524288): B = 3188143378 (mod 4831838208), clock 29, endpoint 9467696 + 14348907 z. -/
def route450 : Chain :=
  ⟨⟨3188143378, 4831838208⟩, 29, [], 29⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188143378 4831838208 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 345960 (mod 524288): B = 3188373778 (mod 4831838208), clock 29, endpoint 255646253 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨3188373778, 4831838208⟩, 29, [], 29⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188373778 4831838208 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 346336 (mod 524288): B = 3191838994 (mod 4831838208), clock 29, endpoint 767772290 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨3191838994, 4831838208⟩, 29, [], 29⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191838994 4831838208 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 346384 (mod 524288): B = 3192281362 (mod 4831838208), clock 29, endpoint 767878697 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨3192281362, 4831838208⟩, 29, [], 29⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192281362 4831838208 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 346450 (mod 524288): B = 3192889618 (mod 4831838208), clock 29, endpoint 768025010 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨3192889618, 4831838208⟩, 29, [], 29⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192889618 4831838208 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 346458 (mod 524288): B = 3192963346 (mod 4831838208), clock 29, endpoint 85338083 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨3192963346, 4831838208⟩, 29, [], 29⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192963346 4831838208 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 346541 (mod 524288): B = 3193728274 (mod 4831838208), clock 29, endpoint 2304680222 + 3486784401 z. -/
def route456 : Chain :=
  ⟨⟨3193728274, 4831838208⟩, 29, [], 29⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3193728274 4831838208 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 346584 (mod 524288): B = 3194124562 (mod 4831838208), clock 29, endpoint 768322064 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨3194124562, 4831838208⟩, 29, [], 29⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194124562 4831838208 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 346667 (mod 524288): B = 3194889490 (mod 4831838208), clock 29, endpoint 85389563 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨3194889490, 4831838208⟩, 29, [], 29⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194889490 4831838208 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 347012 (mod 524288): B = 3198069010 (mod 4831838208), clock 29, endpoint 769270871 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨3198069010, 4831838208⟩, 29, [], 29⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198069010 4831838208 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 347178 (mod 524288): B = 3199598866 (mod 4831838208), clock 29, endpoint 256546289 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨3199598866, 4831838208⟩, 29, [], 29⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199598866 4831838208 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 347207 (mod 524288): B = 3199866130 (mod 4831838208), clock 29, endpoint 85522574 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨3199866130, 4831838208⟩, 29, [], 29⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199866130 4831838208 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 347240 (mod 524288): B = 3200170258 (mod 4831838208), clock 29, endpoint 769776311 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨3200170258, 4831838208⟩, 29, [], 29⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200170258 4831838208 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 347463 (mod 524288): B = 3202225426 (mod 4831838208), clock 29, endpoint 28528544 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨3202225426, 4831838208⟩, 29, [], 29⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3202225426 4831838208 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 347521 (mod 524288): B = 3202759954 (mod 4831838208), clock 29, endpoint 2311197725 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨3202759954, 4831838208⟩, 29, [], 29⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3202759954 4831838208 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 348082 (mod 524288): B = 3207930130 (mod 4831838208), clock 29, endpoint 257214296 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨3207930130, 4831838208⟩, 29, [], 29⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207930130 4831838208 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 348224 (mod 524288): B = 3209238802 (mod 4831838208), clock 29, endpoint 257319227 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨3209238802, 4831838208⟩, 29, [], 29⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209238802 4831838208 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 348247 (mod 524288): B = 3209450770 (mod 4831838208), clock 29, endpoint 85778741 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨3209450770, 4831838208⟩, 29, [], 29⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209450770 4831838208 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 348382 (mod 524288): B = 3210694930 (mod 4831838208), clock 29, endpoint 772307939 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨3210694930, 4831838208⟩, 29, [], 29⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210694930 4831838208 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 348395 (mod 524288): B = 3210814738 (mod 4831838208), clock 29, endpoint 257445587 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨3210814738, 4831838208⟩, 29, [], 29⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210814738 4831838208 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 348475 (mod 524288): B = 3211552018 (mod 4831838208), clock 29, endpoint 85834901 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨3211552018, 4831838208⟩, 29, [], 29⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211552018 4831838208 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 348559 (mod 524288): B = 3212326162 (mod 4831838208), clock 29, endpoint 85855592 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨3212326162, 4831838208⟩, 29, [], 29⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3212326162 4831838208 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 349265 (mod 524288): B = 3218832658 (mod 4831838208), clock 29, endpoint 86029490 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨3218832658, 4831838208⟩, 29, [], 29⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218832658 4831838208 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 349305 (mod 524288): B = 3219201298 (mod 4831838208), clock 29, endpoint 774354080 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨3219201298, 4831838208⟩, 29, [], 29⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219201298 4831838208 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 349325 (mod 524288): B = 3219385618 (mod 4831838208), clock 29, endpoint 258132806 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨3219385618, 4831838208⟩, 29, [], 29⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219385618 4831838208 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 349550 (mod 524288): B = 3221459218 (mod 4831838208), clock 29, endpoint 86099690 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨3221459218, 4831838208⟩, 29, [], 29⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221459218 4831838208 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 349557 (mod 524288): B = 3221523730 (mod 4831838208), clock 29, endpoint 2324738171 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨3221523730, 4831838208⟩, 29, [], 29⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221523730 4831838208 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 349675 (mod 524288): B = 3222611218 (mod 4831838208), clock 29, endpoint 775174313 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨3222611218, 4831838208⟩, 29, [], 29⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222611218 4831838208 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 349949 (mod 524288): B = 3225136402 (mod 4831838208), clock 29, endpoint 86197970 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨3225136402, 4831838208⟩, 29, [], 29⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225136402 4831838208 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 350194 (mod 524288): B = 3227394322 (mod 4831838208), clock 29, endpoint 258774950 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨3227394322, 4831838208⟩, 29, [], 29⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227394322 4831838208 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 350302 (mod 524288): B = 3228389650 (mod 4831838208), clock 29, endpoint 86284919 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨3228389650, 4831838208⟩, 29, [], 29⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228389650 4831838208 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 350537 (mod 524288): B = 3230555410 (mod 4831838208), clock 29, endpoint 2331255674 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨3230555410, 4831838208⟩, 29, [], 29⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3230555410 4831838208 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 350913 (mod 524288): B = 3234020626 (mod 4831838208), clock 29, endpoint 7001268797 + 10460353203 z. -/
def route482 : Chain :=
  ⟨⟨3234020626, 4831838208⟩, 29, [], 29⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234020626 4831838208 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 351006 (mod 524288): B = 3234877714 (mod 4831838208), clock 29, endpoint 28819442 + 43046721 z. -/
def route483 : Chain :=
  ⟨⟨3234877714, 4831838208⟩, 29, [], 29⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234877714 4831838208 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 351122 (mod 524288): B = 3235946770 (mod 4831838208), clock 29, endpoint 778382075 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨3235946770, 4831838208⟩, 29, [], 29⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235946770 4831838208 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 351145 (mod 524288): B = 3236158738 (mod 4831838208), clock 29, endpoint 259477688 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨3236158738, 4831838208⟩, 29, [], 29⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236158738 4831838208 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 351154 (mod 524288): B = 3236241682 (mod 4831838208), clock 29, endpoint 778453013 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨3236241682, 4831838208⟩, 29, [], 29⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236241682 4831838208 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 351529 (mod 524288): B = 3239697682 (mod 4831838208), clock 29, endpoint 86587148 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨3239697682, 4831838208⟩, 29, [], 29⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3239697682 4831838208 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 351593 (mod 524288): B = 3240287506 (mod 4831838208), clock 29, endpoint 2338278617 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨3240287506, 4831838208⟩, 29, [], 29⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3240287506 4831838208 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 351988 (mod 524288): B = 3243927826 (mod 4831838208), clock 29, endpoint 780301856 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨3243927826, 4831838208⟩, 29, [], 29⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243927826 4831838208 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 352078 (mod 524288): B = 3244757266 (mod 4831838208), clock 29, endpoint 260167124 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨3244757266, 4831838208⟩, 29, [], 29⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244757266 4831838208 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 352197 (mod 524288): B = 3245853970 (mod 4831838208), clock 29, endpoint 780765176 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨3245853970, 4831838208⟩, 29, [], 29⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245853970 4831838208 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 352224 (mod 524288): B = 3246102802 (mod 4831838208), clock 29, endpoint 86758337 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨3246102802, 4831838208⟩, 29, [], 29⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246102802 4831838208 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 352325 (mod 524288): B = 3247033618 (mod 4831838208), clock 29, endpoint 260349644 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨3247033618, 4831838208⟩, 29, [], 29⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247033618 4831838208 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 352478 (mod 524288): B = 3248443666 (mod 4831838208), clock 29, endpoint 2344164320 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨3248443666, 4831838208⟩, 29, [], 29⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3248443666 4831838208 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 352765 (mod 524288): B = 3251088658 (mod 4831838208), clock 29, endpoint 28963865 + 43046721 z. -/
def route495 : Chain :=
  ⟨⟨3251088658, 4831838208⟩, 29, [], 29⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3251088658 4831838208 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 352915 (mod 524288): B = 3252471058 (mod 4831838208), clock 29, endpoint 260785622 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨3252471058, 4831838208⟩, 29, [], 29⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252471058 4831838208 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 353029 (mod 524288): B = 3253521682 (mod 4831838208), clock 29, endpoint 260869862 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨3253521682, 4831838208⟩, 29, [], 29⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253521682 4831838208 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 353207 (mod 524288): B = 3255162130 (mod 4831838208), clock 29, endpoint 261001394 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨3255162130, 4831838208⟩, 29, [], 29⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255162130 4831838208 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 353250 (mod 524288): B = 3255558418 (mod 4831838208), clock 29, endpoint 87011057 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨3255558418, 4831838208⟩, 29, [], 29⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255558418 4831838208 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 353462 (mod 524288): B = 3257512210 (mod 4831838208), clock 29, endpoint 783569477 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨3257512210, 4831838208⟩, 29, [], 29⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257512210 4831838208 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 353990 (mod 524288): B = 3262378258 (mod 4831838208), clock 29, endpoint 261579989 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨3262378258, 4831838208⟩, 29, [], 29⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262378258 4831838208 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 354233 (mod 524288): B = 3264617746 (mod 4831838208), clock 29, endpoint 785278658 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨3264617746, 4831838208⟩, 29, [], 29⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264617746 4831838208 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 354325 (mod 524288): B = 3265465618 (mod 4831838208), clock 29, endpoint 87275846 + 129140163 z. -/
def route503 : Chain :=
  ⟨⟨3265465618, 4831838208⟩, 29, [], 29⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3265465618 4831838208 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 354409 (mod 524288): B = 3266239762 (mod 4831838208), clock 29, endpoint 261889607 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨3266239762, 4831838208⟩, 29, [], 29⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266239762 4831838208 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 354469 (mod 524288): B = 3266792722 (mod 4831838208), clock 29, endpoint 87311315 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨3266792722, 4831838208⟩, 29, [], 29⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266792722 4831838208 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 354537 (mod 524288): B = 3267419410 (mod 4831838208), clock 29, endpoint 785952578 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨3267419410, 4831838208⟩, 29, [], 29⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3267419410 4831838208 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 354607 (mod 524288): B = 3268064530 (mod 4831838208), clock 29, endpoint 9705035 + 14348907 z. -/
def route507 : Chain :=
  ⟨⟨3268064530, 4831838208⟩, 29, [], 29⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3268064530 4831838208 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 355111 (mod 524288): B = 3272709394 (mod 4831838208), clock 29, endpoint 262408349 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨3272709394, 4831838208⟩, 29, [], 29⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272709394 4831838208 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 355150 (mod 524288): B = 3273068818 (mod 4831838208), clock 29, endpoint 787311497 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨3273068818, 4831838208⟩, 29, [], 29⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273068818 4831838208 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 355262 (mod 524288): B = 3274101010 (mod 4831838208), clock 29, endpoint 262519928 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨3274101010, 4831838208⟩, 29, [], 29⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274101010 4831838208 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 355373 (mod 524288): B = 3275123986 (mod 4831838208), clock 29, endpoint 87533984 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨3275123986, 4831838208⟩, 29, [], 29⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275123986 4831838208 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 355418 (mod 524288): B = 3275538706 (mod 4831838208), clock 29, endpoint 2363716829 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨3275538706, 4831838208⟩, 29, [], 29⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275538706 4831838208 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 355912 (mod 524288): B = 3280091410 (mod 4831838208), clock 29, endpoint 263000243 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨3280091410, 4831838208⟩, 29, [], 29⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280091410 4831838208 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 355960 (mod 524288): B = 3280533778 (mod 4831838208), clock 29, endpoint 263035712 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨3280533778, 4831838208⟩, 29, [], 29⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280533778 4831838208 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 356036 (mod 524288): B = 3281234194 (mod 4831838208), clock 29, endpoint 263091872 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨3281234194, 4831838208⟩, 29, [], 29⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281234194 4831838208 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 356098 (mod 524288): B = 3281805586 (mod 4831838208), clock 29, endpoint 789413060 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨3281805586, 4831838208⟩, 29, [], 29⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281805586 4831838208 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 356444 (mod 524288): B = 3284994322 (mod 4831838208), clock 29, endpoint 790180085 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨3284994322, 4831838208⟩, 29, [], 29⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3284994322 4831838208 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 356495 (mod 524288): B = 3285464338 (mod 4831838208), clock 29, endpoint 29270117 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨3285464338, 4831838208⟩, 29, [], 29⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285464338 4831838208 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 356850 (mod 524288): B = 3288736018 (mod 4831838208), clock 29, endpoint 7119721091 + 10460353203 z. -/
def route519 : Chain :=
  ⟨⟨3288736018, 4831838208⟩, 29, [], 29⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3288736018 4831838208 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 357017 (mod 524288): B = 3290275090 (mod 4831838208), clock 29, endpoint 791450333 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨3290275090, 4831838208⟩, 29, [], 29⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290275090 4831838208 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 357029 (mod 524288): B = 3290385682 (mod 4831838208), clock 29, endpoint 791476940 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨3290385682, 4831838208⟩, 29, [], 29⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290385682 4831838208 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 357070 (mod 524288): B = 3290763538 (mod 4831838208), clock 29, endpoint 263855942 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨3290763538, 4831838208⟩, 29, [], 29⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290763538 4831838208 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 357080 (mod 524288): B = 3290855698 (mod 4831838208), clock 29, endpoint 2374769981 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨3290855698, 4831838208⟩, 29, [], 29⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290855698 4831838208 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 357301 (mod 524288): B = 3292892434 (mod 4831838208), clock 29, endpoint 264026639 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨3292892434, 4831838208⟩, 29, [], 29⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292892434 4831838208 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 357309 (mod 524288): B = 3292966162 (mod 4831838208), clock 29, endpoint 29336951 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨3292966162, 4831838208⟩, 29, [], 29⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292966162 4831838208 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 357352 (mod 524288): B = 3293362450 (mod 4831838208), clock 29, endpoint 88021442 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨3293362450, 4831838208⟩, 29, [], 29⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293362450 4831838208 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 357530 (mod 524288): B = 3295002898 (mod 4831838208), clock 29, endpoint 2377762715 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨3295002898, 4831838208⟩, 29, [], 29⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3295002898 4831838208 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 358165 (mod 524288): B = 3300855058 (mod 4831838208), clock 29, endpoint 264665090 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨3300855058, 4831838208⟩, 29, [], 29⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300855058 4831838208 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 358210 (mod 524288): B = 3301269778 (mod 4831838208), clock 29, endpoint 794095022 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨3301269778, 4831838208⟩, 29, [], 29⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301269778 4831838208 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 358283 (mod 524288): B = 3301942546 (mod 4831838208), clock 29, endpoint 88250762 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨3301942546, 4831838208⟩, 29, [], 29⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301942546 4831838208 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 358541 (mod 524288): B = 3304320274 (mod 4831838208), clock 29, endpoint 88314311 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨3304320274, 4831838208⟩, 29, [], 29⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304320274 4831838208 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 359016 (mod 524288): B = 3308697874 (mod 4831838208), clock 29, endpoint 88431311 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨3308697874, 4831838208⟩, 29, [], 29⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3308697874 4831838208 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 359033 (mod 524288): B = 3308854546 (mod 4831838208), clock 29, endpoint 265306493 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨3308854546, 4831838208⟩, 29, [], 29⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3308854546 4831838208 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 359052 (mod 524288): B = 3309029650 (mod 4831838208), clock 29, endpoint 265320533 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨3309029650, 4831838208⟩, 29, [], 29⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309029650 4831838208 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 359108 (mod 524288): B = 3309545746 (mod 4831838208), clock 29, endpoint 796085741 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨3309545746, 4831838208⟩, 29, [], 29⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309545746 4831838208 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 359257 (mod 524288): B = 3310918930 (mod 4831838208), clock 29, endpoint 796416050 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨3310918930, 4831838208⟩, 29, [], 29⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310918930 4831838208 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 359328 (mod 524288): B = 3311573266 (mod 4831838208), clock 29, endpoint 265524482 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨3311573266, 4831838208⟩, 29, [], 29⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311573266 4831838208 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 359403 (mod 524288): B = 3312264466 (mod 4831838208), clock 29, endpoint 265579904 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨3312264466, 4831838208⟩, 29, [], 29⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312264466 4831838208 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 359920 (mod 524288): B = 3317029138 (mod 4831838208), clock 29, endpoint 88653980 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨3317029138, 4831838208⟩, 29, [], 29⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3317029138 4831838208 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 360098 (mod 524288): B = 3318669586 (mod 4831838208), clock 29, endpoint 266093471 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨3318669586, 4831838208⟩, 29, [], 29⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318669586 4831838208 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 360346 (mod 524288): B = 3320955154 (mod 4831838208), clock 29, endpoint 266276729 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨3320955154, 4831838208⟩, 29, [], 29⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320955154 4831838208 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 360482 (mod 524288): B = 3322208530 (mod 4831838208), clock 29, endpoint 88792409 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨3322208530, 4831838208⟩, 29, [], 29⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3322208530 4831838208 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 360669 (mod 524288): B = 3323931922 (mod 4831838208), clock 29, endpoint 88838471 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨3323931922, 4831838208⟩, 29, [], 29⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323931922 4831838208 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 360938 (mod 524288): B = 3326411026 (mod 4831838208), clock 29, endpoint 88904729 + 129140163 z. -/
def route544 : Chain :=
  ⟨⟨3326411026, 4831838208⟩, 29, [], 29⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326411026 4831838208 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 360993 (mod 524288): B = 3326917906 (mod 4831838208), clock 29, endpoint 266754827 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨3326917906, 4831838208⟩, 29, [], 29⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326917906 4831838208 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 361012 (mod 524288): B = 3327093010 (mod 4831838208), clock 29, endpoint 266768867 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨3327093010, 4831838208⟩, 29, [], 29⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327093010 4831838208 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 361310 (mod 524288): B = 3329839378 (mod 4831838208), clock 29, endpoint 88996358 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨3329839378, 4831838208⟩, 29, [], 29⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329839378 4831838208 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 361487 (mod 524288): B = 3331470610 (mod 4831838208), clock 29, endpoint 29679986 + 43046721 z. -/
def route548 : Chain :=
  ⟨⟨3331470610, 4831838208⟩, 29, [], 29⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331470610 4831838208 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 361903 (mod 524288): B = 3335304466 (mod 4831838208), clock 29, endpoint 267427271 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨3335304466, 4831838208⟩, 29, [], 29⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335304466 4831838208 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 362002 (mod 524288): B = 3336216850 (mod 4831838208), clock 29, endpoint 2407503809 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨3336216850, 4831838208⟩, 29, [], 29⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336216850 4831838208 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 362106 (mod 524288): B = 3337175314 (mod 4831838208), clock 29, endpoint 267577274 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨3337175314, 4831838208⟩, 29, [], 29⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337175314 4831838208 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 362261 (mod 524288): B = 3338603794 (mod 4831838208), clock 29, endpoint 29743535 + 43046721 z. -/
def route552 : Chain :=
  ⟨⟨3338603794, 4831838208⟩, 29, [], 29⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338603794 4831838208 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 362385 (mod 524288): B = 3339746578 (mod 4831838208), clock 29, endpoint 89261147 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨3339746578, 4831838208⟩, 29, [], 29⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339746578 4831838208 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 362613 (mod 524288): B = 3341847826 (mod 4831838208), clock 29, endpoint 2411567273 + 3486784401 z. -/
def route554 : Chain :=
  ⟨⟨3341847826, 4831838208⟩, 29, [], 29⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341847826 4831838208 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 363105 (mod 524288): B = 3346382098 (mod 4831838208), clock 29, endpoint 268315481 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨3346382098, 4831838208⟩, 29, [], 29⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346382098 4831838208 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 363410 (mod 524288): B = 3349192978 (mod 4831838208), clock 29, endpoint 2416867733 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨3349192978, 4831838208⟩, 29, [], 29⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3349192978 4831838208 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 364014 (mod 524288): B = 3354759442 (mod 4831838208), clock 29, endpoint 806961548 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨3354759442, 4831838208⟩, 29, [], 29⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354759442 4831838208 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 364084 (mod 524288): B = 3355404562 (mod 4831838208), clock 29, endpoint 807116726 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨3355404562, 4831838208⟩, 29, [], 29⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355404562 4831838208 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 364304 (mod 524288): B = 3357432082 (mod 4831838208), clock 29, endpoint 269201477 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨3357432082, 4831838208⟩, 29, [], 29⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357432082 4831838208 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 364432 (mod 524288): B = 3358611730 (mod 4831838208), clock 29, endpoint 807888188 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨3358611730, 4831838208⟩, 29, [], 29⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3358611730 4831838208 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 364478 (mod 524288): B = 3359035666 (mod 4831838208), clock 29, endpoint 89776685 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨3359035666, 4831838208⟩, 29, [], 29⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359035666 4831838208 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 364485 (mod 524288): B = 3359100178 (mod 4831838208), clock 29, endpoint 2424017036 + 3486784401 z. -/
def route562 : Chain :=
  ⟨⟨3359100178, 4831838208⟩, 29, [], 29⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359100178 4831838208 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 364691 (mod 524288): B = 3360998674 (mod 4831838208), clock 29, endpoint 269487449 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨3360998674, 4831838208⟩, 29, [], 29⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360998674 4831838208 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 364970 (mod 524288): B = 3363569938 (mod 4831838208), clock 29, endpoint 269693615 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨3363569938, 4831838208⟩, 29, [], 29⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3363569938 4831838208 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 365618 (mod 524288): B = 3369541906 (mod 4831838208), clock 29, endpoint 810517355 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨3369541906, 4831838208⟩, 29, [], 29⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369541906 4831838208 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 365714 (mod 524288): B = 3370426642 (mod 4831838208), clock 29, endpoint 810730172 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨3370426642, 4831838208⟩, 29, [], 29⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370426642 4831838208 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 365864 (mod 524288): B = 3371809042 (mod 4831838208), clock 29, endpoint 270354233 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨3371809042, 4831838208⟩, 29, [], 29⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371809042 4831838208 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 365999 (mod 524288): B = 3373053202 (mod 4831838208), clock 29, endpoint 30050444 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨3373053202, 4831838208⟩, 29, [], 29⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3373053202 4831838208 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 366120 (mod 524288): B = 3374168338 (mod 4831838208), clock 29, endpoint 811630208 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨3374168338, 4831838208⟩, 29, [], 29⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374168338 4831838208 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 366121 (mod 524288): B = 3374177554 (mod 4831838208), clock 29, endpoint 270544142 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨3374177554, 4831838208⟩, 29, [], 29⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374177554 4831838208 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 366197 (mod 524288): B = 3374877970 (mod 4831838208), clock 29, endpoint 270600302 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨3374877970, 4831838208⟩, 29, [], 29⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374877970 4831838208 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 366199 (mod 524288): B = 3374896402 (mod 4831838208), clock 29, endpoint 90200594 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨3374896402, 4831838208⟩, 29, [], 29⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374896402 4831838208 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 366343 (mod 524288): B = 3376223506 (mod 4831838208), clock 29, endpoint 90236063 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨3376223506, 4831838208⟩, 29, [], 29⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376223506 4831838208 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 366362 (mod 524288): B = 3376398610 (mod 4831838208), clock 29, endpoint 90240743 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨3376398610, 4831838208⟩, 29, [], 29⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376398610 4831838208 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 366916 (mod 524288): B = 3381504274 (mod 4831838208), clock 29, endpoint 813394811 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨3381504274, 4831838208⟩, 29, [], 29⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3381504274 4831838208 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 366969 (mod 524288): B = 3381992722 (mod 4831838208), clock 29, endpoint 813512303 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨3381992722, 4831838208⟩, 29, [], 29⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3381992722 4831838208 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 367022 (mod 524288): B = 3382481170 (mod 4831838208), clock 29, endpoint 271209932 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨3382481170, 4831838208⟩, 29, [], 29⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382481170 4831838208 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 367063 (mod 524288): B = 3382859026 (mod 4831838208), clock 29, endpoint 271240229 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨3382859026, 4831838208⟩, 29, [], 29⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382859026 4831838208 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 367201 (mod 524288): B = 3384130834 (mod 4831838208), clock 29, endpoint 814026611 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨3384130834, 4831838208⟩, 29, [], 29⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384130834 4831838208 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 367209 (mod 524288): B = 3384204562 (mod 4831838208), clock 29, endpoint 90449372 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨3384204562, 4831838208⟩, 29, [], 29⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384204562 4831838208 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 367351 (mod 524288): B = 3385513234 (mod 4831838208), clock 29, endpoint 30161450 + 43046721 z. -/
def route581 : Chain :=
  ⟨⟨3385513234, 4831838208⟩, 29, [], 29⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385513234 4831838208 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 367490 (mod 524288): B = 3386794258 (mod 4831838208), clock 29, endpoint 271555760 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨3386794258, 4831838208⟩, 29, [], 29⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386794258 4831838208 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 368321 (mod 524288): B = 3394452754 (mod 4831838208), clock 29, endpoint 816509468 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨3394452754, 4831838208⟩, 29, [], 29⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394452754 4831838208 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 368322 (mod 524288): B = 3394461970 (mod 4831838208), clock 29, endpoint 90723521 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨3394461970, 4831838208⟩, 29, [], 29⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394461970 4831838208 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 368370 (mod 524288): B = 3394904338 (mod 4831838208), clock 29, endpoint 2449854278 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨3394904338, 4831838208⟩, 29, [], 29⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394904338 4831838208 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 368493 (mod 524288): B = 3396037906 (mod 4831838208), clock 29, endpoint 90765641 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨3396037906, 4831838208⟩, 29, [], 29⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396037906 4831838208 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 368597 (mod 524288): B = 3396996370 (mod 4831838208), clock 29, endpoint 30263753 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨3396996370, 4831838208⟩, 29, [], 29⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396996370 4831838208 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 369170 (mod 524288): B = 3402277138 (mod 4831838208), clock 29, endpoint 818391563 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨3402277138, 4831838208⟩, 29, [], 29⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402277138 4831838208 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 369183 (mod 524288): B = 3402396946 (mod 4831838208), clock 29, endpoint 30311867 + 43046721 z. -/
def route589 : Chain :=
  ⟨⟨3402396946, 4831838208⟩, 29, [], 29⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402396946 4831838208 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 369194 (mod 524288): B = 3402498322 (mod 4831838208), clock 29, endpoint 272814923 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨3402498322, 4831838208⟩, 29, [], 29⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402498322 4831838208 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 369369 (mod 524288): B = 3404111122 (mod 4831838208), clock 29, endpoint 2456498141 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨3404111122, 4831838208⟩, 29, [], 29⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3404111122 4831838208 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 369397 (mod 524288): B = 3404369170 (mod 4831838208), clock 29, endpoint 90988310 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨3404369170, 4831838208⟩, 29, [], 29⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3404369170 4831838208 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 369932 (mod 524288): B = 3409299730 (mod 4831838208), clock 29, endpoint 820080794 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨3409299730, 4831838208⟩, 29, [], 29⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409299730 4831838208 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 370040 (mod 524288): B = 3410295058 (mod 4831838208), clock 29, endpoint 820320212 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨3410295058, 4831838208⟩, 29, [], 29⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410295058 4831838208 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 370063 (mod 524288): B = 3410507026 (mod 4831838208), clock 29, endpoint 30384119 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨3410507026, 4831838208⟩, 29, [], 29⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410507026 4831838208 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 370157 (mod 524288): B = 3411373330 (mod 4831838208), clock 29, endpoint 91175510 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨3411373330, 4831838208⟩, 29, [], 29⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411373330 4831838208 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 370184 (mod 524288): B = 3411622162 (mod 4831838208), clock 29, endpoint 273546479 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨3411622162, 4831838208⟩, 29, [], 29⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411622162 4831838208 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 370373 (mod 524288): B = 3413363986 (mod 4831838208), clock 29, endpoint 273686141 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨3413363986, 4831838208⟩, 29, [], 29⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3413363986 4831838208 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 370888 (mod 524288): B = 3418110226 (mod 4831838208), clock 29, endpoint 274066697 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨3418110226, 4831838208⟩, 29, [], 29⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418110226 4831838208 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 370897 (mod 524288): B = 3418193170 (mod 4831838208), clock 29, endpoint 274073348 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨3418193170, 4831838208⟩, 29, [], 29⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418193170 4831838208 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 370945 (mod 524288): B = 3418635538 (mod 4831838208), clock 29, endpoint 274108817 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨3418635538, 4831838208⟩, 29, [], 29⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418635538 4831838208 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 370964 (mod 524288): B = 3418810642 (mod 4831838208), clock 29, endpoint 274122857 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨3418810642, 4831838208⟩, 29, [], 29⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418810642 4831838208 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 370969 (mod 524288): B = 3418856722 (mod 4831838208), clock 29, endpoint 822379655 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨3418856722, 4831838208⟩, 29, [], 29⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418856722 4831838208 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 371021 (mod 524288): B = 3419335954 (mod 4831838208), clock 29, endpoint 274164977 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨3419335954, 4831838208⟩, 29, [], 29⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3419335954 4831838208 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 371061 (mod 524288): B = 3419704594 (mod 4831838208), clock 29, endpoint 822583604 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨3419704594, 4831838208⟩, 29, [], 29⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3419704594 4831838208 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 371226 (mod 524288): B = 3421225234 (mod 4831838208), clock 29, endpoint 822949382 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨3421225234, 4831838208⟩, 29, [], 29⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421225234 4831838208 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 371892 (mod 524288): B = 3427363090 (mod 4831838208), clock 29, endpoint 824425796 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨3427363090, 4831838208⟩, 29, [], 29⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427363090 4831838208 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 371968 (mod 524288): B = 3428063506 (mod 4831838208), clock 29, endpoint 824594276 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨3428063506, 4831838208⟩, 29, [], 29⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428063506 4831838208 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 372058 (mod 524288): B = 3428892946 (mod 4831838208), clock 29, endpoint 274931264 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨3428892946, 4831838208⟩, 29, [], 29⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428892946 4831838208 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 372189 (mod 524288): B = 3430100242 (mod 4831838208), clock 29, endpoint 275028068 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨3430100242, 4831838208⟩, 29, [], 29⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430100242 4831838208 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 372405 (mod 524288): B = 3432090898 (mod 4831838208), clock 29, endpoint 825563036 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨3432090898, 4831838208⟩, 29, [], 29⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432090898 4831838208 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 372409 (mod 524288): B = 3432127762 (mod 4831838208), clock 29, endpoint 275190635 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨3432127762, 4831838208⟩, 29, [], 29⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432127762 4831838208 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 372565 (mod 524288): B = 3433565458 (mod 4831838208), clock 29, endpoint 91768637 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨3433565458, 4831838208⟩, 29, [], 29⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3433565458 4831838208 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 372762 (mod 524288): B = 3435381010 (mod 4831838208), clock 29, endpoint 275451482 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨3435381010, 4831838208⟩, 29, [], 29⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3435381010 4831838208 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 372983 (mod 524288): B = 3437417746 (mod 4831838208), clock 29, endpoint 91871597 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨3437417746, 4831838208⟩, 29, [], 29⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437417746 4831838208 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 373138 (mod 524288): B = 3438846226 (mod 4831838208), clock 29, endpoint 827187977 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨3438846226, 4831838208⟩, 29, [], 29⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438846226 4831838208 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 373146 (mod 524288): B = 3438919954 (mod 4831838208), clock 29, endpoint 91911746 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨3438919954, 4831838208⟩, 29, [], 29⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438919954 4831838208 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 373184 (mod 524288): B = 3439270162 (mod 4831838208), clock 29, endpoint 91921106 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨3439270162, 4831838208⟩, 29, [], 29⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439270162 4831838208 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 373666 (mod 524288): B = 3443712274 (mod 4831838208), clock 29, endpoint 276119489 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨3443712274, 4831838208⟩, 29, [], 29⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3443712274 4831838208 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 374018 (mod 524288): B = 3446956306 (mod 4831838208), clock 29, endpoint 276379598 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨3446956306, 4831838208⟩, 29, [], 29⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446956306 4831838208 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 374036 (mod 524288): B = 3447122194 (mod 4831838208), clock 29, endpoint 829178696 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨3447122194, 4831838208⟩, 29, [], 29⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447122194 4831838208 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 374075 (mod 524288): B = 3447481618 (mod 4831838208), clock 29, endpoint 276421718 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨3447481618, 4831838208⟩, 29, [], 29⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447481618 4831838208 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 374213 (mod 524288): B = 3448753426 (mod 4831838208), clock 29, endpoint 829571078 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨3448753426, 4831838208⟩, 29, [], 29⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448753426 4831838208 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 374229 (mod 524288): B = 3448900882 (mod 4831838208), clock 29, endpoint 92178506 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨3448900882, 4831838208⟩, 29, [], 29⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448900882 4831838208 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 374258 (mod 524288): B = 3449168146 (mod 4831838208), clock 29, endpoint 829670834 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨3449168146, 4831838208⟩, 29, [], 29⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449168146 4831838208 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 374259 (mod 524288): B = 3449177362 (mod 4831838208), clock 29, endpoint 92185895 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨3449177362, 4831838208⟩, 29, [], 29⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449177362 4831838208 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 374430 (mod 524288): B = 3450753298 (mod 4831838208), clock 29, endpoint 92228015 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨3450753298, 4831838208⟩, 29, [], 29⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450753298 4831838208 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 375322 (mod 524288): B = 3458973970 (mod 4831838208), clock 29, endpoint 2496088649 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨3458973970, 4831838208⟩, 29, [], 29⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458973970 4831838208 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 375949 (mod 524288): B = 3464752402 (mod 4831838208), clock 29, endpoint 277806503 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨3464752402, 4831838208⟩, 29, [], 29⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464752402 4831838208 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 376094 (mod 524288): B = 3466088722 (mod 4831838208), clock 29, endpoint 92637884 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨3466088722, 4831838208⟩, 29, [], 29⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3466088722 4831838208 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 376149 (mod 524288): B = 3466595602 (mod 4831838208), clock 29, endpoint 277954292 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨3466595602, 4831838208⟩, 29, [], 29⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3466595602 4831838208 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 376285 (mod 524288): B = 3467848978 (mod 4831838208), clock 29, endpoint 30894977 + 43046721 z. -/
def route632 : Chain :=
  ⟨⟨3467848978, 4831838208⟩, 29, [], 29⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467848978 4831838208 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 376349 (mod 524288): B = 3468438802 (mod 4831838208), clock 29, endpoint 278102081 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨3468438802, 4831838208⟩, 29, [], 29⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468438802 4831838208 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 376834 (mod 524288): B = 3472908562 (mod 4831838208), clock 29, endpoint 278460470 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨3472908562, 4831838208⟩, 29, [], 29⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472908562 4831838208 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 376958 (mod 524288): B = 3474051346 (mod 4831838208), clock 29, endpoint 278552099 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨3474051346, 4831838208⟩, 29, [], 29⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474051346 4831838208 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 377090 (mod 524288): B = 3475267858 (mod 4831838208), clock 29, endpoint 835948919 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨3475267858, 4831838208⟩, 29, [], 29⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475267858 4831838208 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 377313 (mod 524288): B = 3477323026 (mod 4831838208), clock 29, endpoint 92938142 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨3477323026, 4831838208⟩, 29, [], 29⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477323026 4831838208 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 377319 (mod 524288): B = 3477378322 (mod 4831838208), clock 29, endpoint 30979874 + 43046721 z. -/
def route638 : Chain :=
  ⟨⟨3477378322, 4831838208⟩, 29, [], 29⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477378322 4831838208 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 377389 (mod 524288): B = 3478023442 (mod 4831838208), clock 29, endpoint 92956862 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨3478023442, 4831838208⟩, 29, [], 29⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3478023442 4831838208 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 377966 (mod 524288): B = 3483341074 (mod 4831838208), clock 29, endpoint 279296957 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨3483341074, 4831838208⟩, 29, [], 29⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483341074 4831838208 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 378051 (mod 524288): B = 3484124434 (mod 4831838208), clock 29, endpoint 838079300 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨3484124434, 4831838208⟩, 29, [], 29⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484124434 4831838208 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 378171 (mod 524288): B = 3485230354 (mod 4831838208), clock 29, endpoint 838345322 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨3485230354, 4831838208⟩, 29, [], 29⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485230354 4831838208 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 378217 (mod 524288): B = 3485654290 (mod 4831838208), clock 29, endpoint 93160811 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨3485654290, 4831838208⟩, 29, [], 29⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485654290 4831838208 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 378384 (mod 524288): B = 3487193362 (mod 4831838208), clock 29, endpoint 838817507 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨3487193362, 4831838208⟩, 29, [], 29⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487193362 4831838208 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 378981 (mod 524288): B = 3492695314 (mod 4831838208), clock 29, endpoint 280046990 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨3492695314, 4831838208⟩, 29, [], 29⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492695314 4831838208 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 379351 (mod 524288): B = 3496105234 (mod 4831838208), clock 29, endpoint 840961190 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨3496105234, 4831838208⟩, 29, [], 29⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496105234 4831838208 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 379360 (mod 524288): B = 3496188178 (mod 4831838208), clock 29, endpoint 840981143 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨3496188178, 4831838208⟩, 29, [], 29⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496188178 4831838208 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 379513 (mod 524288): B = 3497598226 (mod 4831838208), clock 29, endpoint 841320317 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨3497598226, 4831838208⟩, 29, [], 29⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3497598226 4831838208 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 379945 (mod 524288): B = 3501579538 (mod 4831838208), clock 29, endpoint 280759331 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨3501579538, 4831838208⟩, 29, [], 29⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501579538 4831838208 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 379992 (mod 524288): B = 3502012690 (mod 4831838208), clock 29, endpoint 842382182 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨3502012690, 4831838208⟩, 29, [], 29⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3502012690 4831838208 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 380050 (mod 524288): B = 3502547218 (mod 4831838208), clock 29, endpoint 280836920 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨3502547218, 4831838208⟩, 29, [], 29⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3502547218 4831838208 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 380253 (mod 524288): B = 3504418066 (mod 4831838208), clock 29, endpoint 93662309 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨3504418066, 4831838208⟩, 29, [], 29⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3504418066 4831838208 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 380642 (mod 524288): B = 3508003090 (mod 4831838208), clock 29, endpoint 843823127 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨3508003090, 4831838208⟩, 29, [], 29⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508003090 4831838208 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 380921 (mod 524288): B = 3510574354 (mod 4831838208), clock 29, endpoint 844441625 + 1162261467 z. -/
def route654 : Chain :=
  ⟨⟨3510574354, 4831838208⟩, 29, [], 29⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510574354 4831838208 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 380951 (mod 524288): B = 3510850834 (mod 4831838208), clock 29, endpoint 281502710 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨3510850834, 4831838208⟩, 29, [], 29⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510850834 4831838208 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 380973 (mod 524288): B = 3511053586 (mod 4831838208), clock 29, endpoint 281518967 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨3511053586, 4831838208⟩, 29, [], 29⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511053586 4831838208 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 381001 (mod 524288): B = 3511311634 (mod 4831838208), clock 29, endpoint 281539658 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨3511311634, 4831838208⟩, 29, [], 29⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511311634 4831838208 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 381225 (mod 524288): B = 3513376018 (mod 4831838208), clock 29, endpoint 845115545 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨3513376018, 4831838208⟩, 29, [], 29⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513376018 4831838208 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 381229 (mod 524288): B = 3513412882 (mod 4831838208), clock 29, endpoint 281708138 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨3513412882, 4831838208⟩, 29, [], 29⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513412882 4831838208 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 381324 (mod 524288): B = 3514288402 (mod 4831838208), clock 29, endpoint 845335010 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨3514288402, 4831838208⟩, 29, [], 29⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3514288402 4831838208 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 381625 (mod 524288): B = 3517062418 (mod 4831838208), clock 29, endpoint 846002279 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨3517062418, 4831838208⟩, 29, [], 29⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3517062418 4831838208 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 381753 (mod 524288): B = 3518242066 (mod 4831838208), clock 29, endpoint 282095345 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨3518242066, 4831838208⟩, 29, [], 29⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3518242066 4831838208 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 381844 (mod 524288): B = 3519080722 (mod 4831838208), clock 29, endpoint 846487766 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨3519080722, 4831838208⟩, 29, [], 29⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519080722 4831838208 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 381886 (mod 524288): B = 3519467794 (mod 4831838208), clock 29, endpoint 282193625 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨3519467794, 4831838208⟩, 29, [], 29⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519467794 4831838208 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 381934 (mod 524288): B = 3519910162 (mod 4831838208), clock 29, endpoint 282229094 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨3519910162, 4831838208⟩, 29, [], 29⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519910162 4831838208 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 381981 (mod 524288): B = 3520343314 (mod 4831838208), clock 29, endpoint 282263825 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨3520343314, 4831838208⟩, 29, [], 29⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520343314 4831838208 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 382517 (mod 524288): B = 3525283090 (mod 4831838208), clock 29, endpoint 94219967 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨3525283090, 4831838208⟩, 29, [], 29⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525283090 4831838208 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 382735 (mod 524288): B = 3527292178 (mod 4831838208), clock 29, endpoint 31424555 + 43046721 z. -/
def route668 : Chain :=
  ⟨⟨3527292178, 4831838208⟩, 29, [], 29⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527292178 4831838208 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 382892 (mod 524288): B = 3528739090 (mod 4831838208), clock 29, endpoint 282937004 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨3528739090, 4831838208⟩, 29, [], 29⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3528739090 4831838208 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 383077 (mod 524288): B = 3530444050 (mod 4831838208), clock 29, endpoint 31452635 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨3530444050, 4831838208⟩, 29, [], 29⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530444050 4831838208 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 383309 (mod 524288): B = 3532582162 (mod 4831838208), clock 29, endpoint 849735434 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨3532582162, 4831838208⟩, 29, [], 29⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532582162 4831838208 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 383326 (mod 524288): B = 3532738834 (mod 4831838208), clock 29, endpoint 94419236 + 129140163 z. -/
def route672 : Chain :=
  ⟨⟨3532738834, 4831838208⟩, 29, [], 29⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532738834 4831838208 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 384097 (mod 524288): B = 3539844370 (mod 4831838208), clock 29, endpoint 94609145 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨3539844370, 4831838208⟩, 29, [], 29⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3539844370 4831838208 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 384122 (mod 524288): B = 3540074770 (mod 4831838208), clock 29, endpoint 283845908 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨3540074770, 4831838208⟩, 29, [], 29⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540074770 4831838208 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 384154 (mod 524288): B = 3540369682 (mod 4831838208), clock 29, endpoint 94623185 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨3540369682, 4831838208⟩, 29, [], 29⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540369682 4831838208 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 384968 (mod 524288): B = 3547871506 (mod 4831838208), clock 29, endpoint 853413167 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨3547871506, 4831838208⟩, 29, [], 29⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547871506 4831838208 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 384978 (mod 524288): B = 3547963666 (mod 4831838208), clock 29, endpoint 284478446 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨3547963666, 4831838208⟩, 29, [], 29⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547963666 4831838208 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 385006 (mod 524288): B = 3548221714 (mod 4831838208), clock 29, endpoint 853497407 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨3548221714, 4831838208⟩, 29, [], 29⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548221714 4831838208 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 385112 (mod 524288): B = 3549198610 (mod 4831838208), clock 29, endpoint 284577464 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨3549198610, 4831838208⟩, 29, [], 29⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549198610 4831838208 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 385545 (mod 524288): B = 3553189138 (mod 4831838208), clock 29, endpoint 854692283 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨3553189138, 4831838208⟩, 29, [], 29⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553189138 4831838208 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 385618 (mod 524288): B = 3553861906 (mod 4831838208), clock 29, endpoint 854854112 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨3553861906, 4831838208⟩, 29, [], 29⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553861906 4831838208 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 385768 (mod 524288): B = 3555244306 (mod 4831838208), clock 29, endpoint 285062213 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨3555244306, 4831838208⟩, 29, [], 29⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3555244306 4831838208 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 385882 (mod 524288): B = 3556294930 (mod 4831838208), clock 29, endpoint 285146453 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨3556294930, 4831838208⟩, 29, [], 29⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556294930 4831838208 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 385954 (mod 524288): B = 3556958482 (mod 4831838208), clock 29, endpoint 855598970 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨3556958482, 4831838208⟩, 29, [], 29⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556958482 4831838208 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 386205 (mod 524288): B = 3559271698 (mod 4831838208), clock 29, endpoint 285385133 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨3559271698, 4831838208⟩, 29, [], 29⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3559271698 4831838208 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 386521 (mod 524288): B = 3562183954 (mod 4831838208), clock 29, endpoint 856855916 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨3562183954, 4831838208⟩, 29, [], 29⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562183954 4831838208 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 386706 (mod 524288): B = 3563888914 (mod 4831838208), clock 29, endpoint 7715394281 + 10460353203 z. -/
def route687 : Chain :=
  ⟨⟨3563888914, 4831838208⟩, 29, [], 29⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3563888914 4831838208 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 386729 (mod 524288): B = 3564100882 (mod 4831838208), clock 29, endpoint 285772340 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨3564100882, 4831838208⟩, 29, [], 29⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3564100882 4831838208 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 386910 (mod 524288): B = 3565768978 (mod 4831838208), clock 29, endpoint 285906089 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨3565768978, 4831838208⟩, 29, [], 29⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565768978 4831838208 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 387166 (mod 524288): B = 3568128274 (mod 4831838208), clock 29, endpoint 286095260 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨3568128274, 4831838208⟩, 29, [], 29⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568128274 4831838208 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 387284 (mod 524288): B = 3569215762 (mod 4831838208), clock 29, endpoint 95394152 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨3569215762, 4831838208⟩, 29, [], 29⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569215762 4831838208 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 387337 (mod 524288): B = 3569704210 (mod 4831838208), clock 29, endpoint 286221620 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨3569704210, 4831838208⟩, 29, [], 29⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569704210 4831838208 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 387556 (mod 524288): B = 3571722514 (mod 4831838208), clock 29, endpoint 859150343 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨3571722514, 4831838208⟩, 29, [], 29⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571722514 4831838208 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 388055 (mod 524288): B = 3576321298 (mod 4831838208), clock 29, endpoint 95584061 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨3576321298, 4831838208⟩, 29, [], 29⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576321298 4831838208 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 388139 (mod 524288): B = 3577095442 (mod 4831838208), clock 29, endpoint 95604752 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨3577095442, 4831838208⟩, 29, [], 29⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577095442 4831838208 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 388397 (mod 524288): B = 3579473170 (mod 4831838208), clock 29, endpoint 95668301 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨3579473170, 4831838208⟩, 29, [], 29⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579473170 4831838208 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 388461 (mod 524288): B = 3580062994 (mod 4831838208), clock 29, endpoint 2583469748 + 3486784401 z. -/
def route697 : Chain :=
  ⟨⟨3580062994, 4831838208⟩, 29, [], 29⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580062994 4831838208 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 388794 (mod 524288): B = 3583131922 (mod 4831838208), clock 29, endpoint 287298263 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨3583131922, 4831838208⟩, 29, [], 29⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583131922 4831838208 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 388953 (mod 524288): B = 3584597266 (mod 4831838208), clock 29, endpoint 2586741797 + 3486784401 z. -/
def route699 : Chain :=
  ⟨⟨3584597266, 4831838208⟩, 29, [], 29⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3584597266 4831838208 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 389149 (mod 524288): B = 3586403602 (mod 4831838208), clock 29, endpoint 95853530 + 129140163 z. -/
def route700 : Chain :=
  ⟨⟨3586403602, 4831838208⟩, 29, [], 29⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586403602 4831838208 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 389246 (mod 524288): B = 3587297554 (mod 4831838208), clock 29, endpoint 862896800 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨3587297554, 4831838208⟩, 29, [], 29⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587297554 4831838208 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 389874 (mod 524288): B = 3593085202 (mod 4831838208), clock 29, endpoint 864288974 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨3593085202, 4831838208⟩, 29, [], 29⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593085202 4831838208 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 389907 (mod 524288): B = 3593389330 (mod 4831838208), clock 29, endpoint 288120710 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨3593389330, 4831838208⟩, 29, [], 29⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593389330 4831838208 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 389947 (mod 524288): B = 3593757970 (mod 4831838208), clock 29, endpoint 96050090 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨3593757970, 4831838208⟩, 29, [], 29⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593757970 4831838208 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 389954 (mod 524288): B = 3593822482 (mod 4831838208), clock 29, endpoint 288155441 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨3593822482, 4831838208⟩, 29, [], 29⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593822482 4831838208 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 389992 (mod 524288): B = 3594172690 (mod 4831838208), clock 29, endpoint 288183521 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨3594172690, 4831838208⟩, 29, [], 29⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594172690 4831838208 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 390202 (mod 524288): B = 3596108050 (mod 4831838208), clock 29, endpoint 288338699 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨3596108050, 4831838208⟩, 29, [], 29⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596108050 4831838208 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 390338 (mod 524288): B = 3597361426 (mod 4831838208), clock 29, endpoint 96146399 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨3597361426, 4831838208⟩, 29, [], 29⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597361426 4831838208 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 390464 (mod 524288): B = 3598522642 (mod 4831838208), clock 29, endpoint 865596908 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨3598522642, 4831838208⟩, 29, [], 29⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3598522642 4831838208 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 390801 (mod 524288): B = 3601628434 (mod 4831838208), clock 29, endpoint 288781328 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨3601628434, 4831838208⟩, 29, [], 29⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3601628434 4831838208 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 390868 (mod 524288): B = 3602245906 (mod 4831838208), clock 29, endpoint 288830837 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨3602245906, 4831838208⟩, 29, [], 29⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3602245906 4831838208 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 391029 (mod 524288): B = 3603729682 (mod 4831838208), clock 29, endpoint 288949808 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨3603729682, 4831838208⟩, 29, [], 29⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603729682 4831838208 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 391187 (mod 524288): B = 3605185810 (mod 4831838208), clock 29, endpoint 867199682 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨3605185810, 4831838208⟩, 29, [], 29⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605185810 4831838208 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 391234 (mod 524288): B = 3605618962 (mod 4831838208), clock 29, endpoint 867303875 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨3605618962, 4831838208⟩, 29, [], 29⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605618962 4831838208 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 391277 (mod 524288): B = 3606015250 (mod 4831838208), clock 29, endpoint 289133066 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨3606015250, 4831838208⟩, 29, [], 29⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606015250 4831838208 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 391772 (mod 524288): B = 3610577170 (mod 4831838208), clock 29, endpoint 289498844 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨3610577170, 4831838208⟩, 29, [], 29⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3610577170 4831838208 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 391962 (mod 524288): B = 3612328210 (mod 4831838208), clock 29, endpoint 289639244 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨3612328210, 4831838208⟩, 29, [], 29⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612328210 4831838208 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 392040 (mod 524288): B = 3613047058 (mod 4831838208), clock 29, endpoint 96565628 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨3613047058, 4831838208⟩, 29, [], 29⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613047058 4831838208 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 392127 (mod 524288): B = 3613848850 (mod 4831838208), clock 29, endpoint 96587057 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨3613848850, 4831838208⟩, 29, [], 29⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613848850 4831838208 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 392146 (mod 524288): B = 3614023954 (mod 4831838208), clock 29, endpoint 96591737 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨3614023954, 4831838208⟩, 29, [], 29⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3614023954 4831838208 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 392666 (mod 524288): B = 3618816274 (mod 4831838208), clock 29, endpoint 290159462 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨3618816274, 4831838208⟩, 29, [], 29⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618816274 4831838208 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 392723 (mod 524288): B = 3619341586 (mod 4831838208), clock 29, endpoint 290201582 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨3619341586, 4831838208⟩, 29, [], 29⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3619341586 4831838208 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 392837 (mod 524288): B = 3620392210 (mod 4831838208), clock 29, endpoint 290285822 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨3620392210, 4831838208⟩, 29, [], 29⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3620392210 4831838208 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 392951 (mod 524288): B = 3621442834 (mod 4831838208), clock 29, endpoint 290370062 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨3621442834, 4831838208⟩, 29, [], 29⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621442834 4831838208 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 393237 (mod 524288): B = 3624078610 (mod 4831838208), clock 29, endpoint 96860468 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨3624078610, 4831838208⟩, 29, [], 29⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624078610 4831838208 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 393259 (mod 524288): B = 3624281362 (mod 4831838208), clock 29, endpoint 96865886 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨3624281362, 4831838208⟩, 29, [], 29⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624281362 4831838208 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 393351 (mod 524288): B = 3625129234 (mod 4831838208), clock 29, endpoint 290665640 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨3625129234, 4831838208⟩, 29, [], 29⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3625129234 4831838208 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 393445 (mod 524288): B = 3625995538 (mod 4831838208), clock 29, endpoint 290735102 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨3625995538, 4831838208⟩, 29, [], 29⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3625995538 4831838208 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 393798 (mod 524288): B = 3629248786 (mod 4831838208), clock 29, endpoint 290995949 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨3629248786, 4831838208⟩, 29, [], 29⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629248786 4831838208 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 393856 (mod 524288): B = 3629783314 (mod 4831838208), clock 29, endpoint 2619349265 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨3629783314, 4831838208⟩, 29, [], 29⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629783314 4831838208 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 394003 (mod 524288): B = 3631138066 (mod 4831838208), clock 29, endpoint 873442298 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨3631138066, 4831838208⟩, 29, [], 29⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631138066 4831838208 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 394011 (mod 524288): B = 3631211794 (mod 4831838208), clock 29, endpoint 97051115 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨3631211794, 4831838208⟩, 29, [], 29⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631211794 4831838208 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 394334 (mod 524288): B = 3634188562 (mod 4831838208), clock 29, endpoint 97130675 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨3634188562, 4831838208⟩, 29, [], 29⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634188562 4831838208 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 394398 (mod 524288): B = 3634778386 (mod 4831838208), clock 29, endpoint 2622953846 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨3634778386, 4831838208⟩, 29, [], 29⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634778386 4831838208 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 394429 (mod 524288): B = 3635064082 (mod 4831838208), clock 29, endpoint 97154075 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨3635064082, 4831838208⟩, 29, [], 29⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635064082 4831838208 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 394456 (mod 524288): B = 3635312914 (mod 4831838208), clock 29, endpoint 874446524 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨3635312914, 4831838208⟩, 29, [], 29⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635312914 4831838208 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 394899 (mod 524288): B = 3639395602 (mod 4831838208), clock 29, endpoint 291809528 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨3639395602, 4831838208⟩, 29, [], 29⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639395602 4831838208 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 394978 (mod 524288): B = 3640123666 (mod 4831838208), clock 29, endpoint 291867905 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨3640123666, 4831838208⟩, 29, [], 29⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640123666 4831838208 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 395151 (mod 524288): B = 3641718034 (mod 4831838208), clock 29, endpoint 97331915 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨3641718034, 4831838208⟩, 29, [], 29⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641718034 4831838208 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 395200 (mod 524288): B = 3642169618 (mod 4831838208), clock 29, endpoint 97343984 + 129140163 z. -/
def route740 : Chain :=
  ⟨⟨3642169618, 4831838208⟩, 29, [], 29⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642169618 4831838208 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 395283 (mod 524288): B = 3642934546 (mod 4831838208), clock 29, endpoint 2628839549 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨3642934546, 4831838208⟩, 29, [], 29⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642934546 4831838208 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 395920 (mod 524288): B = 3648805138 (mod 4831838208), clock 29, endpoint 292563992 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨3648805138, 4831838208⟩, 29, [], 29⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3648805138 4831838208 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 396370 (mod 524288): B = 3652952338 (mod 4831838208), clock 29, endpoint 97632173 + 129140163 z. -/
def route743 : Chain :=
  ⟨⟨3652952338, 4831838208⟩, 29, [], 29⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3652952338 4831838208 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 396553 (mod 524288): B = 3654638866 (mod 4831838208), clock 29, endpoint 879095234 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨3654638866, 4831838208⟩, 29, [], 29⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654638866 4831838208 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 396681 (mod 524288): B = 3655818514 (mod 4831838208), clock 29, endpoint 293126330 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨3655818514, 4831838208⟩, 29, [], 29⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3655818514 4831838208 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 396748 (mod 524288): B = 3656435986 (mod 4831838208), clock 29, endpoint 293175839 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨3656435986, 4831838208⟩, 29, [], 29⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656435986 4831838208 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 396824 (mod 524288): B = 3657136402 (mod 4831838208), clock 29, endpoint 293231999 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨3657136402, 4831838208⟩, 29, [], 29⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657136402 4831838208 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 396825 (mod 524288): B = 3657145618 (mod 4831838208), clock 29, endpoint 879698213 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨3657145618, 4831838208⟩, 29, [], 29⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657145618 4831838208 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 396890 (mod 524288): B = 3657744658 (mod 4831838208), clock 29, endpoint 293280770 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨3657744658, 4831838208⟩, 29, [], 29⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657744658 4831838208 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 396959 (mod 524288): B = 3658380562 (mod 4831838208), clock 29, endpoint 97777253 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨3658380562, 4831838208⟩, 29, [], 29⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3658380562 4831838208 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 397057 (mod 524288): B = 3659283730 (mod 4831838208), clock 29, endpoint 880212521 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨3659283730, 4831838208⟩, 29, [], 29⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659283730 4831838208 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 397214 (mod 524288): B = 3660730642 (mod 4831838208), clock 29, endpoint 293520188 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨3660730642, 4831838208⟩, 29, [], 29⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660730642 4831838208 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 397346 (mod 524288): B = 3661947154 (mod 4831838208), clock 29, endpoint 293617730 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨3661947154, 4831838208⟩, 29, [], 29⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3661947154 4831838208 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 397955 (mod 524288): B = 3667559698 (mod 4831838208), clock 29, endpoint 882203240 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨3667559698, 4831838208⟩, 29, [], 29⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3667559698 4831838208 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 398007 (mod 524288): B = 3668038930 (mod 4831838208), clock 29, endpoint 98035391 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨3668038930, 4831838208⟩, 29, [], 29⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668038930 4831838208 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 398067 (mod 524288): B = 3668591890 (mod 4831838208), clock 29, endpoint 294150509 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨3668591890, 4831838208⟩, 29, [], 29⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668591890 4831838208 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 398804 (mod 524288): B = 3675384082 (mod 4831838208), clock 29, endpoint 884085335 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨3675384082, 4831838208⟩, 29, [], 29⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675384082 4831838208 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 398841 (mod 524288): B = 3675725074 (mod 4831838208), clock 29, endpoint 294722453 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨3675725074, 4831838208⟩, 29, [], 29⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675725074 4831838208 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 399017 (mod 524288): B = 3677347090 (mod 4831838208), clock 29, endpoint 884557523 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨3677347090, 4831838208⟩, 29, [], 29⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677347090 4831838208 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 399225 (mod 524288): B = 3679264018 (mod 4831838208), clock 29, endpoint 2655055871 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨3679264018, 4831838208⟩, 29, [], 29⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3679264018 4831838208 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 399595 (mod 524288): B = 3682673938 (mod 4831838208), clock 29, endpoint 98426540 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨3682673938, 4831838208⟩, 29, [], 29⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3682673938 4831838208 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 399769 (mod 524288): B = 3684277522 (mod 4831838208), clock 29, endpoint 886224584 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨3684277522, 4831838208⟩, 29, [], 29⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3684277522 4831838208 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 399896 (mod 524288): B = 3685447954 (mod 4831838208), clock 29, endpoint 886506122 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨3685447954, 4831838208⟩, 29, [], 29⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685447954 4831838208 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 399954 (mod 524288): B = 3685982482 (mod 4831838208), clock 29, endpoint 295544900 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨3685982482, 4831838208⟩, 29, [], 29⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685982482 4831838208 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 400040 (mod 524288): B = 3686775058 (mod 4831838208), clock 29, endpoint 295608449 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨3686775058, 4831838208⟩, 29, [], 29⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686775058 4831838208 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 400261 (mod 524288): B = 3688811794 (mod 4831838208), clock 29, endpoint 32863529 + 43046721 z. -/
def route766 : Chain :=
  ⟨⟨3688811794, 4831838208⟩, 29, [], 29⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688811794 4831838208 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 400546 (mod 524288): B = 3691438354 (mod 4831838208), clock 29, endpoint 887947067 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨3691438354, 4831838208⟩, 29, [], 29⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691438354 4831838208 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 400575 (mod 524288): B = 3691705618 (mod 4831838208), clock 29, endpoint 98667929 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨3691705618, 4831838208⟩, 29, [], 29⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691705618 4831838208 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 400595 (mod 524288): B = 3691889938 (mod 4831838208), clock 29, endpoint 32890952 + 43046721 z. -/
def route769 : Chain :=
  ⟨⟨3691889938, 4831838208⟩, 29, [], 29⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691889938 4831838208 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 400677 (mod 524288): B = 3692645650 (mod 4831838208), clock 29, endpoint 2664712424 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨3692645650, 4831838208⟩, 29, [], 29⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3692645650 4831838208 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 400801 (mod 524288): B = 3693788434 (mod 4831838208), clock 29, endpoint 296170787 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨3693788434, 4831838208⟩, 29, [], 29⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3693788434 4831838208 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 400966 (mod 524288): B = 3695309074 (mod 4831838208), clock 29, endpoint 98764238 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨3695309074, 4831838208⟩, 29, [], 29⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695309074 4831838208 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 401082 (mod 524288): B = 3696378130 (mod 4831838208), clock 29, endpoint 889135292 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨3696378130, 4831838208⟩, 29, [], 29⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696378130 4831838208 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 401259 (mod 524288): B = 3698009362 (mod 4831838208), clock 29, endpoint 98836409 + 129140163 z. -/
def route774 : Chain :=
  ⟨⟨3698009362, 4831838208⟩, 29, [], 29⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3698009362 4831838208 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 401857 (mod 524288): B = 3703520530 (mod 4831838208), clock 29, endpoint 296951114 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨3703520530, 4831838208⟩, 29, [], 29⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703520530 4831838208 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 401949 (mod 524288): B = 3704368402 (mod 4831838208), clock 29, endpoint 297019097 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨3704368402, 4831838208⟩, 29, [], 29⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704368402 4831838208 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 402261 (mod 524288): B = 3707243794 (mod 4831838208), clock 29, endpoint 891748946 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨3707243794, 4831838208⟩, 29, [], 29⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707243794 4831838208 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 402631 (mod 524288): B = 3710653714 (mod 4831838208), clock 29, endpoint 33058118 + 43046721 z. -/
def route778 : Chain :=
  ⟨⟨3710653714, 4831838208⟩, 29, [], 29⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710653714 4831838208 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 402861 (mod 524288): B = 3712773394 (mod 4831838208), clock 29, endpoint 893079047 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨3712773394, 4831838208⟩, 29, [], 29⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3712773394 4831838208 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 403002 (mod 524288): B = 3714072850 (mod 4831838208), clock 29, endpoint 99265736 + 129140163 z. -/
def route780 : Chain :=
  ⟨⟨3714072850, 4831838208⟩, 29, [], 29⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714072850 4831838208 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 403179 (mod 524288): B = 3715704082 (mod 4831838208), clock 29, endpoint 297928001 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨3715704082, 4831838208⟩, 29, [], 29⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715704082 4831838208 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 403181 (mod 524288): B = 3715722514 (mod 4831838208), clock 29, endpoint 99309827 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨3715722514, 4831838208⟩, 29, [], 29⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715722514 4831838208 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 403817 (mod 524288): B = 3721583890 (mod 4831838208), clock 29, endpoint 298399448 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨3721583890, 4831838208⟩, 29, [], 29⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721583890 4831838208 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 403853 (mod 524288): B = 3721915666 (mod 4831838208), clock 29, endpoint 298426052 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨3721915666, 4831838208⟩, 29, [], 29⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721915666 4831838208 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 403877 (mod 524288): B = 3722136850 (mod 4831838208), clock 29, endpoint 33160421 + 43046721 z. -/
def route785 : Chain :=
  ⟨⟨3722136850, 4831838208⟩, 29, [], 29⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722136850 4831838208 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 404073 (mod 524288): B = 3723943186 (mod 4831838208), clock 29, endpoint 298588619 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨3723943186, 4831838208⟩, 29, [], 29⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723943186 4831838208 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 404077 (mod 524288): B = 3723980050 (mod 4831838208), clock 29, endpoint 99530525 + 129140163 z. -/
def route787 : Chain :=
  ⟨⟨3723980050, 4831838208⟩, 29, [], 29⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723980050 4831838208 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 404114 (mod 524288): B = 3724321042 (mod 4831838208), clock 29, endpoint 895856744 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨3724321042, 4831838208⟩, 29, [], 29⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724321042 4831838208 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 404115 (mod 524288): B = 3724330258 (mod 4831838208), clock 29, endpoint 99539885 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨3724330258, 4831838208⟩, 29, [], 29⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724330258 4831838208 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 404160 (mod 524288): B = 3724744978 (mod 4831838208), clock 29, endpoint 2687876156 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨3724744978, 4831838208⟩, 29, [], 29⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724744978 4831838208 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 404354 (mod 524288): B = 3726532882 (mod 4831838208), clock 29, endpoint 896388788 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨3726532882, 4831838208⟩, 29, [], 29⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726532882 4831838208 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 404840 (mod 524288): B = 3731011858 (mod 4831838208), clock 29, endpoint 897466169 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨3731011858, 4831838208⟩, 29, [], 29⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731011858 4831838208 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 404875 (mod 524288): B = 3731334418 (mod 4831838208), clock 29, endpoint 99727085 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨3731334418, 4831838208⟩, 29, [], 29⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731334418 4831838208 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 404954 (mod 524288): B = 3732062482 (mod 4831838208), clock 29, endpoint 897718889 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨3732062482, 4831838208⟩, 29, [], 29⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732062482 4831838208 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 405661 (mod 524288): B = 3738578194 (mod 4831838208), clock 29, endpoint 299762066 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨3738578194, 4831838208⟩, 29, [], 29⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3738578194 4831838208 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 405729 (mod 524288): B = 3739204882 (mod 4831838208), clock 29, endpoint 299812313 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨3739204882, 4831838208⟩, 29, [], 29⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739204882 4831838208 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 405777 (mod 524288): B = 3739647250 (mod 4831838208), clock 29, endpoint 299847782 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨3739647250, 4831838208⟩, 29, [], 29⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739647250 4831838208 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 405799 (mod 524288): B = 3739850002 (mod 4831838208), clock 29, endpoint 33318227 + 43046721 z. -/
def route798 : Chain :=
  ⟨⟨3739850002, 4831838208⟩, 29, [], 29⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739850002 4831838208 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 405893 (mod 524288): B = 3740716306 (mod 4831838208), clock 29, endpoint 99977834 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨3740716306, 4831838208⟩, 29, [], 29⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740716306 4831838208 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 405942 (mod 524288): B = 3741167890 (mod 4831838208), clock 29, endpoint 99989903 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨3741167890, 4831838208⟩, 29, [], 29⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741167890 4831838208 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 405996 (mod 524288): B = 3741665554 (mod 4831838208), clock 29, endpoint 300009611 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨3741665554, 4831838208⟩, 29, [], 29⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741665554 4831838208 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 406272 (mod 524288): B = 3744209170 (mod 4831838208), clock 29, endpoint 2701922042 + 3486784401 z. -/
def route802 : Chain :=
  ⟨⟨3744209170, 4831838208⟩, 29, [], 29⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744209170 4831838208 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 406303 (mod 524288): B = 3744494866 (mod 4831838208), clock 29, endpoint 100078823 + 129140163 z. -/
def route803 : Chain :=
  ⟨⟨3744494866, 4831838208⟩, 29, [], 29⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744494866 4831838208 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 406683 (mod 524288): B = 3747996946 (mod 4831838208), clock 29, endpoint 100172423 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨3747996946, 4831838208⟩, 29, [], 29⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747996946 4831838208 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 407813 (mod 524288): B = 3758411026 (mod 4831838208), clock 29, endpoint 301352276 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3758411026, 4831838208⟩, 29, [], 29⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758411026 4831838208 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 407949 (mod 524288): B = 3759664402 (mod 4831838208), clock 29, endpoint 33494753 + 43046721 z. -/
def route806 : Chain :=
  ⟨⟨3759664402, 4831838208⟩, 29, [], 29⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759664402 4831838208 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 408798 (mod 524288): B = 3767488786 (mod 4831838208), clock 29, endpoint 906240413 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨3767488786, 4831838208⟩, 29, [], 29⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767488786 4831838208 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 409036 (mod 524288): B = 3769682194 (mod 4831838208), clock 29, endpoint 906768020 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨3769682194, 4831838208⟩, 29, [], 29⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769682194 4831838208 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 409088 (mod 524288): B = 3770161426 (mod 4831838208), clock 29, endpoint 302294432 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨3770161426, 4831838208⟩, 29, [], 29⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770161426 4831838208 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 409118 (mod 524288): B = 3770437906 (mod 4831838208), clock 29, endpoint 100772201 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨3770437906, 4831838208⟩, 29, [], 29⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770437906 4831838208 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 409680 (mod 524288): B = 3775617298 (mod 4831838208), clock 29, endpoint 100910630 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨3775617298, 4831838208⟩, 29, [], 29⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3775617298 4831838208 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 409740 (mod 524288): B = 3776170258 (mod 4831838208), clock 29, endpoint 908328674 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨3776170258, 4831838208⟩, 29, [], 29⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776170258 4831838208 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 409754 (mod 524288): B = 3776299282 (mod 4831838208), clock 29, endpoint 302786570 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨3776299282, 4831838208⟩, 29, [], 29⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776299282 4831838208 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 409757 (mod 524288): B = 3776326930 (mod 4831838208), clock 29, endpoint 33643199 + 43046721 z. -/
def route814 : Chain :=
  ⟨⟨3776326930, 4831838208⟩, 29, [], 29⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776326930 4831838208 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 409790 (mod 524288): B = 3776631058 (mod 4831838208), clock 29, endpoint 302813174 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨3776631058, 4831838208⟩, 29, [], 29⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776631058 4831838208 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 409919 (mod 524288): B = 3777819922 (mod 4831838208), clock 29, endpoint 100969499 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨3777819922, 4831838208⟩, 29, [], 29⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777819922 4831838208 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 410010 (mod 524288): B = 3778658578 (mod 4831838208), clock 29, endpoint 302975741 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨3778658578, 4831838208⟩, 29, [], 29⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3778658578 4831838208 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 410014 (mod 524288): B = 3778695442 (mod 4831838208), clock 29, endpoint 100992899 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨3778695442, 4831838208⟩, 29, [], 29⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3778695442 4831838208 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 410421 (mod 524288): B = 3782446354 (mod 4831838208), clock 29, endpoint 101093150 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨3782446354, 4831838208⟩, 29, [], 29⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782446354 4831838208 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 410696 (mod 524288): B = 3784980754 (mod 4831838208), clock 29, endpoint 303482657 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨3784980754, 4831838208⟩, 29, [], 29⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784980754 4831838208 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 410834 (mod 524288): B = 3786252562 (mod 4831838208), clock 29, endpoint 910753895 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨3786252562, 4831838208⟩, 29, [], 29⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786252562 4831838208 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 410848 (mod 524288): B = 3786381586 (mod 4831838208), clock 29, endpoint 303594977 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨3786381586, 4831838208⟩, 29, [], 29⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786381586 4831838208 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 410962 (mod 524288): B = 3787432210 (mod 4831838208), clock 29, endpoint 303679217 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨3787432210, 4831838208⟩, 29, [], 29⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787432210 4831838208 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 410971 (mod 524288): B = 3787515154 (mod 4831838208), clock 29, endpoint 303685868 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨3787515154, 4831838208⟩, 29, [], 29⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787515154 4831838208 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 411127 (mod 524288): B = 3788952850 (mod 4831838208), clock 29, endpoint 101267048 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨3788952850, 4831838208⟩, 29, [], 29⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3788952850 4831838208 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 411238 (mod 524288): B = 3789975826 (mod 4831838208), clock 29, endpoint 303883166 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨3789975826, 4831838208⟩, 29, [], 29⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789975826 4831838208 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 411298 (mod 524288): B = 3790528786 (mod 4831838208), clock 29, endpoint 101309168 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨3790528786, 4831838208⟩, 29, [], 29⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790528786 4831838208 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 411348 (mod 524288): B = 3790989586 (mod 4831838208), clock 29, endpoint 911893349 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨3790989586, 4831838208⟩, 29, [], 29⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790989586 4831838208 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 411571 (mod 524288): B = 3793044754 (mod 4831838208), clock 29, endpoint 304129235 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨3793044754, 4831838208⟩, 29, [], 29⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793044754 4831838208 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 412202 (mod 524288): B = 3798860050 (mod 4831838208), clock 29, endpoint 101531837 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨3798860050, 4831838208⟩, 29, [], 29⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3798860050 4831838208 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 412229 (mod 524288): B = 3799108882 (mod 4831838208), clock 29, endpoint 101538488 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨3799108882, 4831838208⟩, 29, [], 29⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3799108882 4831838208 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 412627 (mod 524288): B = 3802776850 (mod 4831838208), clock 29, endpoint 304909562 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨3802776850, 4831838208⟩, 29, [], 29⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802776850 4831838208 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 412665 (mod 524288): B = 3803127058 (mod 4831838208), clock 29, endpoint 304937642 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨3803127058, 4831838208⟩, 29, [], 29⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3803127058 4831838208 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 412756 (mod 524288): B = 3803965714 (mod 4831838208), clock 29, endpoint 915014657 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨3803965714, 4831838208⟩, 29, [], 29⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3803965714 4831838208 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 412941 (mod 524288): B = 3805670674 (mod 4831838208), clock 29, endpoint 33904622 + 43046721 z. -/
def route835 : Chain :=
  ⟨⟨3805670674, 4831838208⟩, 29, [], 29⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805670674 4831838208 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 413712 (mod 524288): B = 3812776210 (mod 4831838208), clock 29, endpoint 305711318 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨3812776210, 4831838208⟩, 29, [], 29⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3812776210 4831838208 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 413826 (mod 524288): B = 3813826834 (mod 4831838208), clock 29, endpoint 305795558 + 387420489 z. -/
def route837 : Chain :=
  ⟨⟨3813826834, 4831838208⟩, 29, [], 29⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813826834 4831838208 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 413886 (mod 524288): B = 3814379794 (mod 4831838208), clock 29, endpoint 33982211 + 43046721 z. -/
def route838 : Chain :=
  ⟨⟨3814379794, 4831838208⟩, 29, [], 29⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814379794 4831838208 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 414692 (mod 524288): B = 3821807890 (mod 4831838208), clock 29, endpoint 306435485 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨3821807890, 4831838208⟩, 29, [], 29⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821807890 4831838208 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 414862 (mod 524288): B = 3823374610 (mod 4831838208), clock 29, endpoint 919683317 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨3823374610, 4831838208⟩, 29, [], 29⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823374610 4831838208 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 414882 (mod 524288): B = 3823558930 (mod 4831838208), clock 29, endpoint 306575885 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨3823558930, 4831838208⟩, 29, [], 29⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823558930 4831838208 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 414895 (mod 524288): B = 3823678738 (mod 4831838208), clock 29, endpoint 34065056 + 43046721 z. -/
def route842 : Chain :=
  ⟨⟨3823678738, 4831838208⟩, 29, [], 29⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823678738 4831838208 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 414941 (mod 524288): B = 3824102674 (mod 4831838208), clock 29, endpoint 102206495 + 129140163 z. -/
def route843 : Chain :=
  ⟨⟨3824102674, 4831838208⟩, 29, [], 29⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824102674 4831838208 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 415085 (mod 524288): B = 3825429778 (mod 4831838208), clock 29, endpoint 102241964 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨3825429778, 4831838208⟩, 29, [], 29⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825429778 4831838208 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 415104 (mod 524288): B = 3825604882 (mod 4831838208), clock 29, endpoint 102246644 + 129140163 z. -/
def route845 : Chain :=
  ⟨⟨3825604882, 4831838208⟩, 29, [], 29⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825604882 4831838208 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 415161 (mod 524288): B = 3826130194 (mod 4831838208), clock 29, endpoint 102260684 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨3826130194, 4831838208⟩, 29, [], 29⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826130194 4831838208 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 415458 (mod 524288): B = 3828867346 (mod 4831838208), clock 29, endpoint 921004553 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨3828867346, 4831838208⟩, 29, [], 29⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828867346 4831838208 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 415738 (mod 524288): B = 3831447826 (mod 4831838208), clock 29, endpoint 307208423 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨3831447826, 4831838208⟩, 29, [], 29⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831447826 4831838208 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 416652 (mod 524288): B = 3839871250 (mod 4831838208), clock 29, endpoint 307883819 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨3839871250, 4831838208⟩, 29, [], 29⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3839871250 4831838208 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 416785 (mod 524288): B = 3841096978 (mod 4831838208), clock 29, endpoint 307982099 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨3841096978, 4831838208⟩, 29, [], 29⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841096978 4831838208 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 416802 (mod 524288): B = 3841253650 (mod 4831838208), clock 29, endpoint 307994663 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨3841253650, 4831838208⟩, 29, [], 29⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841253650 4831838208 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 416813 (mod 524288): B = 3841355026 (mod 4831838208), clock 29, endpoint 308002790 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨3841355026, 4831838208⟩, 29, [], 29⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841355026 4831838208 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 416814 (mod 524288): B = 3841364242 (mod 4831838208), clock 29, endpoint 102667844 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨3841364242, 4831838208⟩, 29, [], 29⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841364242 4831838208 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 416950 (mod 524288): B = 3842617618 (mod 4831838208), clock 29, endpoint 102701342 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨3842617618, 4831838208⟩, 29, [], 29⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842617618 4831838208 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 417064 (mod 524288): B = 3843668242 (mod 4831838208), clock 29, endpoint 102729422 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨3843668242, 4831838208⟩, 29, [], 29⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843668242 4831838208 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 417112 (mod 524288): B = 3844110610 (mod 4831838208), clock 29, endpoint 2774013605 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨3844110610, 4831838208⟩, 29, [], 29⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844110610 4831838208 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 417193 (mod 524288): B = 3844857106 (mod 4831838208), clock 29, endpoint 308283590 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨3844857106, 4831838208⟩, 29, [], 29⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844857106 4831838208 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 417349 (mod 524288): B = 3846294802 (mod 4831838208), clock 29, endpoint 102799622 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨3846294802, 4831838208⟩, 29, [], 29⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846294802 4831838208 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 417641 (mod 524288): B = 3848985874 (mod 4831838208), clock 29, endpoint 308614637 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨3848985874, 4831838208⟩, 29, [], 29⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848985874 4831838208 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 417764 (mod 524288): B = 3850119442 (mod 4831838208), clock 29, endpoint 926116580 + 1162261467 z. -/
def route860 : Chain :=
  ⟨⟨3850119442, 4831838208⟩, 29, [], 29⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3850119442 4831838208 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 417922 (mod 524288): B = 3851575570 (mod 4831838208), clock 29, endpoint 926466842 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨3851575570, 4831838208⟩, 29, [], 29⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851575570 4831838208 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 417936 (mod 524288): B = 3851704594 (mod 4831838208), clock 29, endpoint 308832626 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨3851704594, 4831838208⟩, 29, [], 29⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851704594 4831838208 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 418223 (mod 524288): B = 3854349586 (mod 4831838208), clock 29, endpoint 103014902 + 129140163 z. -/
def route863 : Chain :=
  ⟨⟨3854349586, 4831838208⟩, 29, [], 29⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3854349586 4831838208 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 418557 (mod 524288): B = 3857427730 (mod 4831838208), clock 29, endpoint 103097171 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨3857427730, 4831838208⟩, 29, [], 29⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857427730 4831838208 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 418878 (mod 524288): B = 3860386066 (mod 4831838208), clock 29, endpoint 34392080 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨3860386066, 4831838208⟩, 29, [], 29⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860386066 4831838208 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 419013 (mod 524288): B = 3861630226 (mod 4831838208), clock 29, endpoint 103209491 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨3861630226, 4831838208⟩, 29, [], 29⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861630226 4831838208 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 419115 (mod 524288): B = 3862570258 (mod 4831838208), clock 29, endpoint 309703844 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨3862570258, 4831838208⟩, 29, [], 29⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862570258 4831838208 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 419157 (mod 524288): B = 3862957330 (mod 4831838208), clock 29, endpoint 103244960 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨3862957330, 4831838208⟩, 29, [], 29⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862957330 4831838208 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 419321 (mod 524288): B = 3864468754 (mod 4831838208), clock 29, endpoint 929568197 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨3864468754, 4831838208⟩, 29, [], 29⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864468754 4831838208 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 419947 (mod 524288): B = 3870237970 (mod 4831838208), clock 29, endpoint 103439549 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨3870237970, 4831838208⟩, 29, [], 29⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870237970 4831838208 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 419968 (mod 524288): B = 3870431506 (mod 4831838208), clock 29, endpoint 931002491 + 1162261467 z. -/
def route871 : Chain :=
  ⟨⟨3870431506, 4831838208⟩, 29, [], 29⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870431506 4831838208 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 420114 (mod 524288): B = 3871777042 (mod 4831838208), clock 29, endpoint 931326149 + 1162261467 z. -/
def route872 : Chain :=
  ⟨⟨3871777042, 4831838208⟩, 29, [], 29⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3871777042 4831838208 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 420469 (mod 524288): B = 3875048722 (mod 4831838208), clock 29, endpoint 932113127 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨3875048722, 4831838208⟩, 29, [], 29⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875048722 4831838208 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 420781 (mod 524288): B = 3877924114 (mod 4831838208), clock 29, endpoint 310934927 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨3877924114, 4831838208⟩, 29, [], 29⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877924114 4831838208 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 420800 (mod 524288): B = 3878099218 (mod 4831838208), clock 29, endpoint 310948967 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨3878099218, 4831838208⟩, 29, [], 29⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878099218 4831838208 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 420898 (mod 524288): B = 3879002386 (mod 4831838208), clock 29, endpoint 34557932 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨3879002386, 4831838208⟩, 29, [], 29⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3879002386 4831838208 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 421022 (mod 524288): B = 3880145170 (mod 4831838208), clock 29, endpoint 103704338 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨3880145170, 4831838208⟩, 29, [], 29⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880145170 4831838208 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 421504 (mod 524288): B = 3884587282 (mod 4831838208), clock 29, endpoint 311469185 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨3884587282, 4831838208⟩, 29, [], 29⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3884587282 4831838208 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 421704 (mod 524288): B = 3886430482 (mod 4831838208), clock 29, endpoint 311616974 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨3886430482, 4831838208⟩, 29, [], 29⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886430482 4831838208 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 421725 (mod 524288): B = 3886624018 (mod 4831838208), clock 29, endpoint 103877498 + 129140163 z. -/
def route880 : Chain :=
  ⟨⟨3886624018, 4831838208⟩, 29, [], 29⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886624018 4831838208 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 421742 (mod 524288): B = 3886780690 (mod 4831838208), clock 29, endpoint 311645054 + 387420489 z. -/
def route881 : Chain :=
  ⟨⟨3886780690, 4831838208⟩, 29, [], 29⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886780690 4831838208 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 421821 (mod 524288): B = 3887508754 (mod 4831838208), clock 29, endpoint 11544572 + 14348907 z. -/
def route882 : Chain :=
  ⟨⟨3887508754, 4831838208⟩, 29, [], 29⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887508754 4831838208 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 421888 (mod 524288): B = 3888126226 (mod 4831838208), clock 29, endpoint 103917647 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨3888126226, 4831838208⟩, 29, [], 29⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888126226 4831838208 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 421926 (mod 524288): B = 3888476434 (mod 4831838208), clock 29, endpoint 103927007 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨3888476434, 4831838208⟩, 29, [], 29⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888476434 4831838208 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 422689 (mod 524288): B = 3895508242 (mod 4831838208), clock 29, endpoint 937034507 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨3895508242, 4831838208⟩, 29, [], 29⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3895508242 4831838208 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 422750 (mod 524288): B = 3896070418 (mod 4831838208), clock 29, endpoint 312389912 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨3896070418, 4831838208⟩, 29, [], 29⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896070418 4831838208 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 422763 (mod 524288): B = 3896190226 (mod 4831838208), clock 29, endpoint 34711058 + 43046721 z. -/
def route887 : Chain :=
  ⟨⟨3896190226, 4831838208⟩, 29, [], 29⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896190226 4831838208 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 422906 (mod 524288): B = 3897508114 (mod 4831838208), clock 29, endpoint 104168396 + 129140163 z. -/
def route888 : Chain :=
  ⟨⟨3897508114, 4831838208⟩, 29, [], 29⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897508114 4831838208 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 422979 (mod 524288): B = 3898180882 (mod 4831838208), clock 29, endpoint 312559130 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨3898180882, 4831838208⟩, 29, [], 29⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898180882 4831838208 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 423073 (mod 524288): B = 3899047186 (mod 4831838208), clock 29, endpoint 312628592 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨3899047186, 4831838208⟩, 29, [], 29⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899047186 4831838208 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 423122 (mod 524288): B = 3899498770 (mod 4831838208), clock 29, endpoint 2813983193 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨3899498770, 4831838208⟩, 29, [], 29⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899498770 4831838208 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 423578 (mod 524288): B = 3903701266 (mod 4831838208), clock 29, endpoint 313001759 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨3903701266, 4831838208⟩, 29, [], 29⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903701266 4831838208 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 423590 (mod 524288): B = 3903811858 (mod 4831838208), clock 29, endpoint 104336876 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨3903811858, 4831838208⟩, 29, [], 29⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903811858 4831838208 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 423853 (mod 524288): B = 3906235666 (mod 4831838208), clock 29, endpoint 939614906 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨3906235666, 4831838208⟩, 29, [], 29⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906235666 4831838208 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 423867 (mod 524288): B = 3906364690 (mod 4831838208), clock 29, endpoint 104405105 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨3906364690, 4831838208⟩, 29, [], 29⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906364690 4831838208 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 423997 (mod 524288): B = 3907562770 (mod 4831838208), clock 29, endpoint 104437127 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨3907562770, 4831838208⟩, 29, [], 29⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3907562770 4831838208 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 424064 (mod 524288): B = 3908180242 (mod 4831838208), clock 29, endpoint 2820247976 + 3486784401 z. -/
def route897 : Chain :=
  ⟨⟨3908180242, 4831838208⟩, 29, [], 29⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3908180242 4831838208 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 424425 (mod 524288): B = 3911507218 (mod 4831838208), clock 29, endpoint 2822648816 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨3911507218, 4831838208⟩, 29, [], 29⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3911507218 4831838208 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 424558 (mod 524288): B = 3912732946 (mod 4831838208), clock 29, endpoint 313725926 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨3912732946, 4831838208⟩, 29, [], 29⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3912732946 4831838208 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 424776 (mod 524288): B = 3914742034 (mod 4831838208), clock 29, endpoint 941661047 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨3914742034, 4831838208⟩, 29, [], 29⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3914742034 4831838208 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 425576 (mod 524288): B = 3922114834 (mod 4831838208), clock 29, endpoint 314478173 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨3922114834, 4831838208⟩, 29, [], 29⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922114834 4831838208 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 425633 (mod 524288): B = 3922640146 (mod 4831838208), clock 29, endpoint 314520293 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨3922640146, 4831838208⟩, 29, [], 29⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922640146 4831838208 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 425838 (mod 524288): B = 3924529426 (mod 4831838208), clock 29, endpoint 944015330 + 1162261467 z. -/
def route903 : Chain :=
  ⟨⟨3924529426, 4831838208⟩, 29, [], 29⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3924529426 4831838208 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 425909 (mod 524288): B = 3925183762 (mod 4831838208), clock 29, endpoint 314724242 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨3925183762, 4831838208⟩, 29, [], 29⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925183762 4831838208 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 426013 (mod 524288): B = 3926142226 (mod 4831838208), clock 29, endpoint 314801093 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨3926142226, 4831838208⟩, 29, [], 29⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926142226 4831838208 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 426074 (mod 524288): B = 3926704402 (mod 4831838208), clock 29, endpoint 104948723 + 129140163 z. -/
def route906 : Chain :=
  ⟨⟨3926704402, 4831838208⟩, 29, [], 29⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926704402 4831838208 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 426409 (mod 524288): B = 3929791762 (mod 4831838208), clock 29, endpoint 945281144 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨3929791762, 4831838208⟩, 29, [], 29⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929791762 4831838208 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 426499 (mod 524288): B = 3930621202 (mod 4831838208), clock 29, endpoint 315160220 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨3930621202, 4831838208⟩, 29, [], 29⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930621202 4831838208 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 426537 (mod 524288): B = 3930971410 (mod 4831838208), clock 29, endpoint 315188300 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨3930971410, 4831838208⟩, 29, [], 29⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930971410 4831838208 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 426718 (mod 524288): B = 3932639506 (mod 4831838208), clock 29, endpoint 315322049 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨3932639506, 4831838208⟩, 29, [], 29⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932639506 4831838208 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 426956 (mod 524288): B = 3934832914 (mod 4831838208), clock 29, endpoint 315497918 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨3934832914, 4831838208⟩, 29, [], 29⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934832914 4831838208 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 427073 (mod 524288): B = 3935911186 (mod 4831838208), clock 29, endpoint 105194792 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨3935911186, 4831838208⟩, 29, [], 29⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3935911186 4831838208 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 427130 (mod 524288): B = 3936436498 (mod 4831838208), clock 29, endpoint 105208832 + 129140163 z. -/
def route913 : Chain :=
  ⟨⟨3936436498, 4831838208⟩, 29, [], 29⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936436498 4831838208 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 427698 (mod 524288): B = 3941671186 (mod 4831838208), clock 29, endpoint 316046216 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨3941671186, 4831838208⟩, 29, [], 29⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941671186 4831838208 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 427974 (mod 524288): B = 3944214802 (mod 4831838208), clock 29, endpoint 316250165 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨3944214802, 4831838208⟩, 29, [], 29⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944214802 4831838208 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 428034 (mod 524288): B = 3944767762 (mod 4831838208), clock 29, endpoint 105431501 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨3944767762, 4831838208⟩, 29, [], 29⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944767762 4831838208 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 428199 (mod 524288): B = 3946288402 (mod 4831838208), clock 29, endpoint 105472145 + 129140163 z. -/
def route917 : Chain :=
  ⟨⟨3946288402, 4831838208⟩, 29, [], 29⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946288402 4831838208 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 428277 (mod 524288): B = 3947007250 (mod 4831838208), clock 29, endpoint 316474067 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨3947007250, 4831838208⟩, 29, [], 29⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947007250 4831838208 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 428827 (mod 524288): B = 3952076050 (mod 4831838208), clock 29, endpoint 316880486 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨3952076050, 4831838208⟩, 29, [], 29⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952076050 4831838208 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 428873 (mod 524288): B = 3952499986 (mod 4831838208), clock 29, endpoint 950743433 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨3952499986, 4831838208⟩, 29, [], 29⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952499986 4831838208 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 429010 (mod 524288): B = 3953762578 (mod 4831838208), clock 29, endpoint 317015714 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨3953762578, 4831838208⟩, 29, [], 29⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953762578 4831838208 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 429109 (mod 524288): B = 3954674962 (mod 4831838208), clock 29, endpoint 105696290 + 129140163 z. -/
def route922 : Chain :=
  ⟨⟨3954674962, 4831838208⟩, 29, [], 29⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954674962 4831838208 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 429698 (mod 524288): B = 3960103186 (mod 4831838208), clock 29, endpoint 105841370 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨3960103186, 4831838208⟩, 29, [], 29⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960103186 4831838208 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 429762 (mod 524288): B = 3960693010 (mod 4831838208), clock 29, endpoint 317571401 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨3960693010, 4831838208⟩, 29, [], 29⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960693010 4831838208 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 429790 (mod 524288): B = 3960951058 (mod 4831838208), clock 29, endpoint 952776272 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨3960951058, 4831838208⟩, 29, [], 29⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960951058 4831838208 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 430089 (mod 524288): B = 3963706642 (mod 4831838208), clock 29, endpoint 105937679 + 129140163 z. -/
def route926 : Chain :=
  ⟨⟨3963706642, 4831838208⟩, 29, [], 29⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963706642 4831838208 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 430402 (mod 524288): B = 3966591250 (mod 4831838208), clock 29, endpoint 954132977 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨3966591250, 4831838208⟩, 29, [], 29⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3966591250 4831838208 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 430676 (mod 524288): B = 3969116434 (mod 4831838208), clock 29, endpoint 318246797 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨3969116434, 4831838208⟩, 29, [], 29⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969116434 4831838208 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 430681 (mod 524288): B = 3969162514 (mod 4831838208), clock 29, endpoint 954751475 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨3969162514, 4831838208⟩, 29, [], 29⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969162514 4831838208 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 430837 (mod 524288): B = 3970600210 (mod 4831838208), clock 29, endpoint 318365768 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨3970600210, 4831838208⟩, 29, [], 29⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3970600210 4831838208 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 430962 (mod 524288): B = 3971752210 (mod 4831838208), clock 29, endpoint 2866123217 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨3971752210, 4831838208⟩, 29, [], 29⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971752210 4831838208 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 430971 (mod 524288): B = 3971835154 (mod 4831838208), clock 29, endpoint 318464786 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨3971835154, 4831838208⟩, 29, [], 29⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971835154 4831838208 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 430989 (mod 524288): B = 3972001042 (mod 4831838208), clock 29, endpoint 318478088 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨3972001042, 4831838208⟩, 29, [], 29⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972001042 4831838208 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 431065 (mod 524288): B = 3972701458 (mod 4831838208), clock 29, endpoint 955602740 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨3972701458, 4831838208⟩, 29, [], 29⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972701458 4831838208 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 431642 (mod 524288): B = 3978019090 (mod 4831838208), clock 29, endpoint 956881856 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨3978019090, 4831838208⟩, 29, [], 29⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978019090 4831838208 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 431925 (mod 524288): B = 3980627218 (mod 4831838208), clock 29, endpoint 35463305 + 43046721 z. -/
def route936 : Chain :=
  ⟨⟨3980627218, 4831838208⟩, 29, [], 29⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980627218 4831838208 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 432170 (mod 524288): B = 3982885138 (mod 4831838208), clock 29, endpoint 2874157040 + 3486784401 z. -/
def route937 : Chain :=
  ⟨⟨3982885138, 4831838208⟩, 29, [], 29⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3982885138 4831838208 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 432346 (mod 524288): B = 3984507154 (mod 4831838208), clock 29, endpoint 958442510 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨3984507154, 4831838208⟩, 29, [], 29⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3984507154 4831838208 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 432430 (mod 524288): B = 3985281298 (mod 4831838208), clock 29, endpoint 35504768 + 43046721 z. -/
def route939 : Chain :=
  ⟨⟨3985281298, 4831838208⟩, 29, [], 29⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3985281298 4831838208 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 432474 (mod 524288): B = 3985686802 (mod 4831838208), clock 29, endpoint 319575422 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨3985686802, 4831838208⟩, 29, [], 29⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3985686802 4831838208 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 432531 (mod 524288): B = 3986212114 (mod 4831838208), clock 29, endpoint 319617542 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨3986212114, 4831838208⟩, 29, [], 29⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3986212114 4831838208 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 432801 (mod 524288): B = 3988700434 (mod 4831838208), clock 29, endpoint 106605686 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨3988700434, 4831838208⟩, 29, [], 29⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988700434 4831838208 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 432805 (mod 524288): B = 3988737298 (mod 4831838208), clock 29, endpoint 319820015 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨3988737298, 4831838208⟩, 29, [], 29⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988737298 4831838208 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 432829 (mod 524288): B = 3988958482 (mod 4831838208), clock 29, endpoint 35537528 + 43046721 z. -/
def route944 : Chain :=
  ⟨⟨3988958482, 4831838208⟩, 29, [], 29⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988958482 4831838208 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 432850 (mod 524288): B = 3989152018 (mod 4831838208), clock 29, endpoint 959559797 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨3989152018, 4831838208⟩, 29, [], 29⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989152018 4831838208 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 432864 (mod 524288): B = 3989281042 (mod 4831838208), clock 29, endpoint 319863611 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨3989281042, 4831838208⟩, 29, [], 29⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989281042 4831838208 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 432896 (mod 524288): B = 3989575954 (mod 4831838208), clock 29, endpoint 106629086 + 129140163 z. -/
def route947 : Chain :=
  ⟨⟨3989575954, 4831838208⟩, 29, [], 29⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989575954 4831838208 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 432931 (mod 524288): B = 3989898514 (mod 4831838208), clock 29, endpoint 319913120 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨3989898514, 4831838208⟩, 29, [], 29⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989898514 4831838208 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 433269 (mod 524288): B = 3993013522 (mod 4831838208), clock 29, endpoint 960488651 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨3993013522, 4831838208⟩, 29, [], 29⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3993013522 4831838208 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 433492 (mod 524288): B = 3995068690 (mod 4831838208), clock 29, endpoint 320327669 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨3995068690, 4831838208⟩, 29, [], 29⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995068690 4831838208 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 433538 (mod 524288): B = 3995492626 (mod 4831838208), clock 29, endpoint 320361662 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨3995492626, 4831838208⟩, 29, [], 29⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995492626 4831838208 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 433695 (mod 524288): B = 3996939538 (mod 4831838208), clock 29, endpoint 11869544 + 14348907 z. -/
def route952 : Chain :=
  ⟨⟨3996939538, 4831838208⟩, 29, [], 29⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996939538 4831838208 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 433748 (mod 524288): B = 3997427986 (mod 4831838208), clock 29, endpoint 961550516 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨3997427986, 4831838208⟩, 29, [], 29⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997427986 4831838208 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 433925 (mod 524288): B = 3999059218 (mod 4831838208), clock 29, endpoint 961942898 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨3999059218, 4831838208⟩, 29, [], 29⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999059218 4831838208 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 433941 (mod 524288): B = 3999206674 (mod 4831838208), clock 29, endpoint 106886486 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨3999206674, 4831838208⟩, 29, [], 29⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999206674 4831838208 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 434510 (mod 524288): B = 4004450578 (mod 4831838208), clock 29, endpoint 321079916 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨4004450578, 4831838208⟩, 29, [], 29⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4004450578 4831838208 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 434624 (mod 524288): B = 4005501202 (mod 4831838208), clock 29, endpoint 321164156 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨4005501202, 4831838208⟩, 29, [], 29⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005501202 4831838208 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 434742 (mod 524288): B = 4006588690 (mod 4831838208), clock 29, endpoint 107083784 + 129140163 z. -/
def route958 : Chain :=
  ⟨⟨4006588690, 4831838208⟩, 29, [], 29⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006588690 4831838208 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 434766 (mod 524288): B = 4006809874 (mod 4831838208), clock 29, endpoint 963807257 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨4006809874, 4831838208⟩, 29, [], 29⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006809874 4831838208 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 434875 (mod 524288): B = 4007814418 (mod 4831838208), clock 29, endpoint 107116544 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨4007814418, 4831838208⟩, 29, [], 29⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007814418 4831838208 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 434986 (mod 524288): B = 4008837394 (mod 4831838208), clock 29, endpoint 321431654 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨4008837394, 4831838208⟩, 29, [], 29⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008837394 4831838208 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 435435 (mod 524288): B = 4012975378 (mod 4831838208), clock 29, endpoint 35751494 + 43046721 z. -/
def route962 : Chain :=
  ⟨⟨4012975378, 4831838208⟩, 29, [], 29⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012975378 4831838208 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 436197 (mod 524288): B = 4019997970 (mod 4831838208), clock 29, endpoint 107442173 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨4019997970, 4831838208⟩, 29, [], 29⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4019997970 4831838208 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 436594 (mod 524288): B = 4023656722 (mod 4831838208), clock 29, endpoint 322619879 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨4023656722, 4831838208⟩, 29, [], 29⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023656722 4831838208 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 436755 (mod 524288): B = 4025140498 (mod 4831838208), clock 29, endpoint 322738850 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨4025140498, 4831838208⟩, 29, [], 29⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4025140498 4831838208 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 436808 (mod 524288): B = 4025628946 (mod 4831838208), clock 29, endpoint 968334041 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨4025628946, 4831838208⟩, 29, [], 29⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4025628946 4831838208 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 436885 (mod 524288): B = 4026338578 (mod 4831838208), clock 29, endpoint 322834916 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨4026338578, 4831838208⟩, 29, [], 29⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026338578 4831838208 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 436901 (mod 524288): B = 4026486034 (mod 4831838208), clock 29, endpoint 35871860 + 43046721 z. -/
def route968 : Chain :=
  ⟨⟨4026486034, 4831838208⟩, 29, [], 29⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026486034 4831838208 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 436926 (mod 524288): B = 4026716434 (mod 4831838208), clock 29, endpoint 322865210 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨4026716434, 4831838208⟩, 29, [], 29⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026716434 4831838208 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 436930 (mod 524288): B = 4026753298 (mod 4831838208), clock 29, endpoint 107622722 + 129140163 z. -/
def route970 : Chain :=
  ⟨⟨4026753298, 4831838208⟩, 29, [], 29⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026753298 4831838208 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 436964 (mod 524288): B = 4027066642 (mod 4831838208), clock 29, endpoint 968679866 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨4027066642, 4831838208⟩, 29, [], 29⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027066642 4831838208 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 436968 (mod 524288): B = 4027103506 (mod 4831838208), clock 29, endpoint 107632082 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨4027103506, 4831838208⟩, 29, [], 29⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027103506 4831838208 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 437101 (mod 524288): B = 4028329234 (mod 4831838208), clock 29, endpoint 107664842 + 129140163 z. -/
def route973 : Chain :=
  ⟨⟨4028329234, 4831838208⟩, 29, [], 29⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4028329234 4831838208 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 437117 (mod 524288): B = 4028476690 (mod 4831838208), clock 29, endpoint 107668784 + 129140163 z. -/
def route974 : Chain :=
  ⟨⟨4028476690, 4831838208⟩, 29, [], 29⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4028476690 4831838208 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 437536 (mod 524288): B = 4032338194 (mod 4831838208), clock 29, endpoint 323315966 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨4032338194, 4831838208⟩, 29, [], 29⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032338194 4831838208 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 437614 (mod 524288): B = 4033057042 (mod 4831838208), clock 29, endpoint 107791202 + 129140163 z. -/
def route976 : Chain :=
  ⟨⟨4033057042, 4831838208⟩, 29, [], 29⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033057042 4831838208 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 437634 (mod 524288): B = 4033241362 (mod 4831838208), clock 29, endpoint 35932043 + 43046721 z. -/
def route977 : Chain :=
  ⟨⟨4033241362, 4831838208⟩, 29, [], 29⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033241362 4831838208 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 437650 (mod 524288): B = 4033388818 (mod 4831838208), clock 29, endpoint 323400206 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨4033388818, 4831838208⟩, 29, [], 29⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033388818 4831838208 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 438005 (mod 524288): B = 4036660498 (mod 4831838208), clock 29, endpoint 107887511 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨4036660498, 4831838208⟩, 29, [], 29⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036660498 4831838208 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 438725 (mod 524288): B = 4043296018 (mod 4831838208), clock 29, endpoint 324194573 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨4043296018, 4831838208⟩, 29, [], 29⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043296018 4831838208 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 438944 (mod 524288): B = 4045314322 (mod 4831838208), clock 29, endpoint 324356402 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨4045314322, 4831838208⟩, 29, [], 29⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045314322 4831838208 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 439657 (mod 524288): B = 4051885330 (mod 4831838208), clock 29, endpoint 324883271 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨4051885330, 4831838208⟩, 29, [], 29⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051885330 4831838208 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 439767 (mod 524288): B = 4052899090 (mod 4831838208), clock 29, endpoint 974893664 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨4052899090, 4831838208⟩, 29, [], 29⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052899090 4831838208 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 439866 (mod 524288): B = 4053811474 (mod 4831838208), clock 29, endpoint 325037711 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨4053811474, 4831838208⟩, 29, [], 29⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053811474 4831838208 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 440487 (mod 524288): B = 4059534610 (mod 4831838208), clock 29, endpoint 12055430 + 14348907 z. -/
def route985 : Chain :=
  ⟨⟨4059534610, 4831838208⟩, 29, [], 29⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059534610 4831838208 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 440633 (mod 524288): B = 4060880146 (mod 4831838208), clock 29, endpoint 976813445 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨4060880146, 4831838208⟩, 29, [], 29⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4060880146 4831838208 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 440685 (mod 524288): B = 4061359378 (mod 4831838208), clock 29, endpoint 325642907 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨4061359378, 4831838208⟩, 29, [], 29⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4061359378 4831838208 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 440704 (mod 524288): B = 4061534482 (mod 4831838208), clock 29, endpoint 325656947 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨4061534482, 4831838208⟩, 29, [], 29⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4061534482 4831838208 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 440713 (mod 524288): B = 4061617426 (mod 4831838208), clock 29, endpoint 325663598 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨4061617426, 4831838208⟩, 29, [], 29⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4061617426 4831838208 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 440758 (mod 524288): B = 4062032146 (mod 4831838208), clock 29, endpoint 325696850 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨4062032146, 4831838208⟩, 29, [], 29⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062032146 4831838208 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 440774 (mod 524288): B = 4062179602 (mod 4831838208), clock 29, endpoint 108569558 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨4062179602, 4831838208⟩, 29, [], 29⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062179602 4831838208 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 440941 (mod 524288): B = 4063718674 (mod 4831838208), clock 29, endpoint 325832078 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨4063718674, 4831838208⟩, 29, [], 29⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063718674 4831838208 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 440981 (mod 524288): B = 4064087314 (mod 4831838208), clock 29, endpoint 36206849 + 43046721 z. -/
def route993 : Chain :=
  ⟨⟨4064087314, 4831838208⟩, 29, [], 29⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064087314 4831838208 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 441135 (mod 524288): B = 4065506578 (mod 4831838208), clock 29, endpoint 36219494 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨4065506578, 4831838208⟩, 29, [], 29⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065506578 4831838208 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 441154 (mod 524288): B = 4065681682 (mod 4831838208), clock 29, endpoint 108663158 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨4065681682, 4831838208⟩, 29, [], 29⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065681682 4831838208 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 441161 (mod 524288): B = 4065746194 (mod 4831838208), clock 29, endpoint 2933951807 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨4065746194, 4831838208⟩, 29, [], 29⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065746194 4831838208 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 441391 (mod 524288): B = 4067865874 (mod 4831838208), clock 29, endpoint 12080171 + 14348907 z. -/
def route997 : Chain :=
  ⟨⟨4067865874, 4831838208⟩, 29, [], 29⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4067865874 4831838208 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 441408 (mod 524288): B = 4068022546 (mod 4831838208), clock 29, endpoint 326177165 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨4068022546, 4831838208⟩, 29, [], 29⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068022546 4831838208 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 441421 (mod 524288): B = 4068142354 (mod 4831838208), clock 29, endpoint 36242975 + 43046721 z. -/
def route999 : Chain :=
  ⟨⟨4068142354, 4831838208⟩, 29, [], 29⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068142354 4831838208 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 441693 (mod 524288): B = 4070649106 (mod 4831838208), clock 29, endpoint 326387765 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨4070649106, 4831838208⟩, 29, [], 29⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070649106 4831838208 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 441743 (mod 524288): B = 4071109906 (mod 4831838208), clock 29, endpoint 108808238 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨4071109906, 4831838208⟩, 29, [], 29⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071109906 4831838208 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 442333 (mod 524288): B = 4076547346 (mod 4831838208), clock 29, endpoint 36317855 + 43046721 z. -/
def route1002 : Chain :=
  ⟨⟨4076547346, 4831838208⟩, 29, [], 29⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076547346 4831838208 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 442447 (mod 524288): B = 4077597970 (mod 4831838208), clock 29, endpoint 36327215 + 43046721 z. -/
def route1003 : Chain :=
  ⟨⟨4077597970, 4831838208⟩, 29, [], 29⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4077597970 4831838208 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 442639 (mod 524288): B = 4079367442 (mod 4831838208), clock 29, endpoint 981260426 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨4079367442, 4831838208⟩, 29, [], 29⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4079367442 4831838208 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 442749 (mod 524288): B = 4080381202 (mod 4831838208), clock 29, endpoint 2944512830 + 3486784401 z. -/
def route1005 : Chain :=
  ⟨⟨4080381202, 4831838208⟩, 29, [], 29⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080381202 4831838208 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 443038 (mod 524288): B = 4083044626 (mod 4831838208), clock 29, endpoint 109127216 + 129140163 z. -/
def route1006 : Chain :=
  ⟨⟨4083044626, 4831838208⟩, 29, [], 29⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083044626 4831838208 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 443787 (mod 524288): B = 4089947410 (mod 4831838208), clock 29, endpoint 109311707 + 129140163 z. -/
def route1007 : Chain :=
  ⟨⟨4089947410, 4831838208⟩, 29, [], 29⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089947410 4831838208 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 444033 (mod 524288): B = 4092214546 (mod 4831838208), clock 29, endpoint 984350693 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨4092214546, 4831838208⟩, 29, [], 29⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092214546 4831838208 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 444037 (mod 524288): B = 4092251410 (mod 4831838208), clock 29, endpoint 109373285 + 129140163 z. -/
def route1009 : Chain :=
  ⟨⟨4092251410, 4831838208⟩, 29, [], 29⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092251410 4831838208 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 444044 (mod 524288): B = 4092315922 (mod 4831838208), clock 29, endpoint 2953125236 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨4092315922, 4831838208⟩, 29, [], 29⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092315922 4831838208 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 444151 (mod 524288): B = 4093302034 (mod 4831838208), clock 29, endpoint 109401365 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨4093302034, 4831838208⟩, 29, [], 29⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093302034 4831838208 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 444405 (mod 524288): B = 4095642898 (mod 4831838208), clock 29, endpoint 328391786 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨4095642898, 4831838208⟩, 29, [], 29⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4095642898 4831838208 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 444703 (mod 524288): B = 4098389266 (mod 4831838208), clock 29, endpoint 36512444 + 43046721 z. -/
def route1013 : Chain :=
  ⟨⟨4098389266, 4831838208⟩, 29, [], 29⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098389266 4831838208 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 444738 (mod 524288): B = 4098711826 (mod 4831838208), clock 29, endpoint 328637855 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨4098711826, 4831838208⟩, 29, [], 29⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098711826 4831838208 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 445397 (mod 524288): B = 4104785170 (mod 4831838208), clock 29, endpoint 109708274 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨4104785170, 4831838208⟩, 29, [], 29⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4104785170 4831838208 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 445537 (mod 524288): B = 4106075410 (mod 4831838208), clock 29, endpoint 329228273 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨4106075410, 4831838208⟩, 29, [], 29⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106075410 4831838208 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 445594 (mod 524288): B = 4106600722 (mod 4831838208), clock 29, endpoint 329270393 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨4106600722, 4831838208⟩, 29, [], 29⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106600722 4831838208 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 445632 (mod 524288): B = 4106950930 (mod 4831838208), clock 29, endpoint 329298473 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨4106950930, 4831838208⟩, 29, [], 29⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106950930 4831838208 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 445866 (mod 524288): B = 4109107474 (mod 4831838208), clock 29, endpoint 988414157 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨4109107474, 4831838208⟩, 29, [], 29⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109107474 4831838208 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 446187 (mod 524288): B = 4112065810 (mod 4831838208), clock 29, endpoint 109902863 + 129140163 z. -/
def route1020 : Chain :=
  ⟨⟨4112065810, 4831838208⟩, 29, [], 29⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4112065810 4831838208 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 446622 (mod 524288): B = 4116074770 (mod 4831838208), clock 29, endpoint 330030029 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨4116074770, 4831838208⟩, 29, [], 29⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4116074770 4831838208 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 446815 (mod 524288): B = 4117853458 (mod 4831838208), clock 29, endpoint 12228617 + 14348907 z. -/
def route1022 : Chain :=
  ⟨⟨4117853458, 4831838208⟩, 29, [], 29⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117853458 4831838208 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 446878 (mod 524288): B = 4118434066 (mod 4831838208), clock 29, endpoint 330219200 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨4118434066, 4831838208⟩, 29, [], 29⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4118434066 4831838208 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 447034 (mod 524288): B = 4119871762 (mod 4831838208), clock 29, endpoint 110111492 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨4119871762, 4831838208⟩, 29, [], 29⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4119871762 4831838208 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 447098 (mod 524288): B = 4120461586 (mod 4831838208), clock 29, endpoint 2973435905 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨4120461586, 4831838208⟩, 29, [], 29⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4120461586 4831838208 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 447358 (mod 524288): B = 4122857746 (mod 4831838208), clock 29, endpoint 36730433 + 43046721 z. -/
def route1026 : Chain :=
  ⟨⟨4122857746, 4831838208⟩, 29, [], 29⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122857746 4831838208 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 447786 (mod 524288): B = 4126802194 (mod 4831838208), clock 29, endpoint 110296721 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨4126802194, 4831838208⟩, 29, [], 29⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126802194 4831838208 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 447851 (mod 524288): B = 4127401234 (mod 4831838208), clock 29, endpoint 110312732 + 129140163 z. -/
def route1028 : Chain :=
  ⟨⟨4127401234, 4831838208⟩, 29, [], 29⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127401234 4831838208 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 448109 (mod 524288): B = 4129778962 (mod 4831838208), clock 29, endpoint 110376281 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨4129778962, 4831838208⟩, 29, [], 29⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4129778962 4831838208 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 448490 (mod 524288): B = 4133290258 (mod 4831838208), clock 29, endpoint 36823376 + 43046721 z. -/
def route1030 : Chain :=
  ⟨⟨4133290258, 4831838208⟩, 29, [], 29⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4133290258 4831838208 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 448755 (mod 524288): B = 4135732498 (mod 4831838208), clock 29, endpoint 110535401 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨4135732498, 4831838208⟩, 29, [], 29⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135732498 4831838208 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 448782 (mod 524288): B = 4135981330 (mod 4831838208), clock 29, endpoint 331626152 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨4135981330, 4831838208⟩, 29, [], 29⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135981330 4831838208 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 448861 (mod 524288): B = 4136709394 (mod 4831838208), clock 29, endpoint 110561510 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨4136709394, 4831838208⟩, 29, [], 29⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136709394 4831838208 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 449003 (mod 524288): B = 4138018066 (mod 4831838208), clock 29, endpoint 36865496 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨4138018066, 4831838208⟩, 29, [], 29⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4138018066 4831838208 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 449117 (mod 524288): B = 4139068690 (mod 4831838208), clock 29, endpoint 36874856 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨4139068690, 4831838208⟩, 29, [], 29⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4139068690 4831838208 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 449495 (mod 524288): B = 4142552338 (mod 4831838208), clock 29, endpoint 332153021 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨4142552338, 4831838208⟩, 29, [], 29⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4142552338 4831838208 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 449562 (mod 524288): B = 4143169810 (mod 4831838208), clock 29, endpoint 332202530 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨4143169810, 4831838208⟩, 29, [], 29⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143169810 4831838208 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 449824 (mod 524288): B = 4145584402 (mod 4831838208), clock 29, endpoint 997188401 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨4145584402, 4831838208⟩, 29, [], 29⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145584402 4831838208 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 449914 (mod 524288): B = 4146413842 (mod 4831838208), clock 29, endpoint 332462639 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨4146413842, 4831838208⟩, 29, [], 29⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146413842 4831838208 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 449962 (mod 524288): B = 4146856210 (mod 4831838208), clock 29, endpoint 2992482974 + 3486784401 z. -/
def route1040 : Chain :=
  ⟨⟨4146856210, 4831838208⟩, 29, [], 29⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146856210 4831838208 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 449970 (mod 524288): B = 4146929938 (mod 4831838208), clock 29, endpoint 997512059 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨4146929938, 4831838208⟩, 29, [], 29⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146929938 4831838208 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 450237 (mod 524288): B = 4149390610 (mod 4831838208), clock 29, endpoint 110900441 + 129140163 z. -/
def route1042 : Chain :=
  ⟨⟨4149390610, 4831838208⟩, 29, [], 29⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4149390610 4831838208 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 450433 (mod 524288): B = 4151196946 (mod 4831838208), clock 29, endpoint 8986846097 + 10460353203 z. -/
def route1043 : Chain :=
  ⟨⟨4151196946, 4831838208⟩, 29, [], 29⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151196946 4831838208 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 450445 (mod 524288): B = 4151307538 (mod 4831838208), clock 29, endpoint 332855021 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨4151307538, 4831838208⟩, 29, [], 29⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151307538 4831838208 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 451087 (mod 524288): B = 4157224210 (mod 4831838208), clock 29, endpoint 111109808 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨4157224210, 4831838208⟩, 29, [], 29⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4157224210 4831838208 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 451603 (mod 524288): B = 4161979666 (mod 4831838208), clock 29, endpoint 1001132156 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨4161979666, 4831838208⟩, 29, [], 29⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161979666 4831838208 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 451744 (mod 524288): B = 4163279122 (mod 4831838208), clock 29, endpoint 111271637 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨4163279122, 4831838208⟩, 29, [], 29⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163279122 4831838208 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 452025 (mod 524288): B = 4165868818 (mod 4831838208), clock 29, endpoint 334022555 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨4165868818, 4831838208⟩, 29, [], 29⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4165868818 4831838208 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 452378 (mod 524288): B = 4169122066 (mod 4831838208), clock 29, endpoint 334283402 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨4169122066, 4831838208⟩, 29, [], 29⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169122066 4831838208 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 452484 (mod 524288): B = 4170098962 (mod 4831838208), clock 29, endpoint 1003085189 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨4170098962, 4831838208⟩, 29, [], 29⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4170098962 4831838208 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 452733 (mod 524288): B = 4172393746 (mod 4831838208), clock 29, endpoint 37171748 + 43046721 z. -/
def route1051 : Chain :=
  ⟨⟨4172393746, 4831838208⟩, 29, [], 29⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172393746 4831838208 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 452971 (mod 524288): B = 4174587154 (mod 4831838208), clock 29, endpoint 111573866 + 129140163 z. -/
def route1052 : Chain :=
  ⟨⟨4174587154, 4831838208⟩, 29, [], 29⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174587154 4831838208 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 453444 (mod 524288): B = 4178946322 (mod 4831838208), clock 29, endpoint 335071118 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨4178946322, 4831838208⟩, 29, [], 29⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4178946322 4831838208 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 453453 (mod 524288): B = 4179029266 (mod 4831838208), clock 29, endpoint 335077769 + 387420489 z. -/
def route1054 : Chain :=
  ⟨⟨4179029266, 4831838208⟩, 29, [], 29⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4179029266 4831838208 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 453567 (mod 524288): B = 4180079890 (mod 4831838208), clock 29, endpoint 335162009 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨4180079890, 4831838208⟩, 29, [], 29⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180079890 4831838208 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 453696 (mod 524288): B = 4181268754 (mod 4831838208), clock 29, endpoint 1005771998 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨4181268754, 4831838208⟩, 29, [], 29⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181268754 4831838208 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 453853 (mod 524288): B = 4182715666 (mod 4831838208), clock 29, endpoint 111791117 + 129140163 z. -/
def route1057 : Chain :=
  ⟨⟨4182715666, 4831838208⟩, 29, [], 29⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182715666 4831838208 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 453875 (mod 524288): B = 4182918418 (mod 4831838208), clock 29, endpoint 111796535 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨4182918418, 4831838208⟩, 29, [], 29⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182918418 4831838208 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 454020 (mod 524288): B = 4184254738 (mod 4831838208), clock 29, endpoint 1006490252 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨4184254738, 4831838208⟩, 29, [], 29⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184254738 4831838208 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 454046 (mod 524288): B = 4184494354 (mod 4831838208), clock 29, endpoint 111838655 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨4184494354, 4831838208⟩, 29, [], 29⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184494354 4831838208 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 454153 (mod 524288): B = 4185480466 (mod 4831838208), clock 29, endpoint 1006785092 + 1162261467 z. -/
def route1061 : Chain :=
  ⟨⟨4185480466, 4831838208⟩, 29, [], 29⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185480466 4831838208 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 454217 (mod 524288): B = 4186070290 (mod 4831838208), clock 29, endpoint 111880775 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨4186070290, 4831838208⟩, 29, [], 29⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186070290 4831838208 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 454293 (mod 524288): B = 4186770706 (mod 4831838208), clock 29, endpoint 1007095457 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨4186770706, 4831838208⟩, 29, [], 29⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186770706 4831838208 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 454415 (mod 524288): B = 4187895058 (mod 4831838208), clock 29, endpoint 111929546 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨4187895058, 4831838208⟩, 29, [], 29⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187895058 4831838208 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 454541 (mod 524288): B = 4189056274 (mod 4831838208), clock 29, endpoint 37320194 + 43046721 z. -/
def route1065 : Chain :=
  ⟨⟨4189056274, 4831838208⟩, 29, [], 29⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189056274 4831838208 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 455451 (mod 524288): B = 4197442834 (mod 4831838208), clock 29, endpoint 336554183 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨4197442834, 4831838208⟩, 29, [], 29⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4197442834 4831838208 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 455618 (mod 524288): B = 4198981906 (mod 4831838208), clock 29, endpoint 1010032760 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨4198981906, 4831838208⟩, 29, [], 29⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198981906 4831838208 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 455683 (mod 524288): B = 4199580946 (mod 4831838208), clock 29, endpoint 112241873 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨4199580946, 4831838208⟩, 29, [], 29⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199580946 4831838208 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 455689 (mod 524288): B = 4199636242 (mod 4831838208), clock 29, endpoint 336730052 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨4199636242, 4831838208⟩, 29, [], 29⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199636242 4831838208 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 455746 (mod 524288): B = 4200161554 (mod 4831838208), clock 29, endpoint 336772172 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨4200161554, 4831838208⟩, 29, [], 29⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4200161554 4831838208 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 456382 (mod 524288): B = 4206022930 (mod 4831838208), clock 29, endpoint 337242143 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨4206022930, 4831838208⟩, 29, [], 29⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4206022930 4831838208 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 456450 (mod 524288): B = 4206649618 (mod 4831838208), clock 29, endpoint 337292390 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨4206649618, 4831838208⟩, 29, [], 29⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4206649618 4831838208 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 456498 (mod 524288): B = 4207091986 (mod 4831838208), clock 29, endpoint 337327859 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨4207091986, 4831838208⟩, 29, [], 29⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207091986 4831838208 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 456571 (mod 524288): B = 4207764754 (mod 4831838208), clock 29, endpoint 337381802 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨4207764754, 4831838208⟩, 29, [], 29⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207764754 4831838208 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 456663 (mod 524288): B = 4208612626 (mod 4831838208), clock 29, endpoint 112483262 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨4208612626, 4831838208⟩, 29, [], 29⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208612626 4831838208 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 456887 (mod 524288): B = 4210677010 (mod 4831838208), clock 29, endpoint 337615310 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨4210677010, 4831838208⟩, 29, [], 29⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210677010 4831838208 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 456986 (mod 524288): B = 4211589394 (mod 4831838208), clock 29, endpoint 112562822 + 129140163 z. -/
def route1077 : Chain :=
  ⟨⟨4211589394, 4831838208⟩, 29, [], 29⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4211589394 4831838208 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 457074 (mod 524288): B = 4212400402 (mod 4831838208), clock 29, endpoint 1013260475 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨4212400402, 4831838208⟩, 29, [], 29⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212400402 4831838208 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 457460 (mod 524288): B = 4215957778 (mod 4831838208), clock 29, endpoint 1014116174 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨4215957778, 4831838208⟩, 29, [], 29⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215957778 4831838208 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 457917 (mod 524288): B = 4220169490 (mod 4831838208), clock 29, endpoint 112792142 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨4220169490, 4831838208⟩, 29, [], 29⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4220169490 4831838208 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 458031 (mod 524288): B = 4221220114 (mod 4831838208), clock 29, endpoint 1015382000 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨4221220114, 4831838208⟩, 29, [], 29⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4221220114 4831838208 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 458200 (mod 524288): B = 4222777618 (mod 4831838208), clock 29, endpoint 1015756634 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨4222777618, 4831838208⟩, 29, [], 29⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222777618 4831838208 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 458420 (mod 524288): B = 4224805138 (mod 4831838208), clock 29, endpoint 338748113 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨4224805138, 4831838208⟩, 29, [], 29⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224805138 4831838208 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 458422 (mod 524288): B = 4224823570 (mod 4831838208), clock 29, endpoint 112916531 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨4224823570, 4831838208⟩, 29, [], 29⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224823570 4831838208 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 458496 (mod 524288): B = 4225505554 (mod 4831838208), clock 29, endpoint 338804273 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨4225505554, 4831838208⟩, 29, [], 29⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4225505554 4831838208 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 458553 (mod 524288): B = 4226030866 (mod 4831838208), clock 29, endpoint 338846393 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨4226030866, 4831838208⟩, 29, [], 29⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226030866 4831838208 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 458683 (mod 524288): B = 4227228946 (mod 4831838208), clock 29, endpoint 338942456 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨4227228946, 4831838208⟩, 29, [], 29⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227228946 4831838208 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 458752 (mod 524288): B = 4227864850 (mod 4831838208), clock 29, endpoint 338993444 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨4227864850, 4831838208⟩, 29, [], 29⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227864850 4831838208 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 458794 (mod 524288): B = 4228251922 (mod 4831838208), clock 29, endpoint 113008160 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨4228251922, 4831838208⟩, 29, [], 29⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228251922 4831838208 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 458866 (mod 524288): B = 4228915474 (mod 4831838208), clock 29, endpoint 1017233048 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨4228915474, 4831838208⟩, 29, [], 29⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228915474 4831838208 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 458996 (mod 524288): B = 4230113554 (mod 4831838208), clock 29, endpoint 1017521237 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨4230113554, 4831838208⟩, 29, [], 29⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230113554 4831838208 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 459037 (mod 524288): B = 4230491410 (mod 4831838208), clock 29, endpoint 339204044 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨4230491410, 4831838208⟩, 29, [], 29⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230491410 4831838208 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 459390 (mod 524288): B = 4233744658 (mod 4831838208), clock 29, endpoint 339464891 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨4233744658, 4831838208⟩, 29, [], 29⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233744658 4831838208 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 459590 (mod 524288): B = 4235587858 (mod 4831838208), clock 29, endpoint 339612680 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨4235587858, 4831838208⟩, 29, [], 29⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4235587858 4831838208 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 459770 (mod 524288): B = 4237246738 (mod 4831838208), clock 29, endpoint 339745691 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨4237246738, 4831838208⟩, 29, [], 29⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4237246738 4831838208 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 459869 (mod 524288): B = 4238159122 (mod 4831838208), clock 29, endpoint 113272949 + 129140163 z. -/
def route1096 : Chain :=
  ⟨⟨4238159122, 4831838208⟩, 29, [], 29⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238159122 4831838208 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 459937 (mod 524288): B = 4238785810 (mod 4831838208), clock 29, endpoint 1019607284 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨4238785810, 4831838208⟩, 29, [], 29⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238785810 4831838208 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 459941 (mod 524288): B = 4238822674 (mod 4831838208), clock 29, endpoint 339872051 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨4238822674, 4831838208⟩, 29, [], 29⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238822674 4831838208 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 459945 (mod 524288): B = 4238859538 (mod 4831838208), clock 29, endpoint 113291669 + 129140163 z. -/
def route1099 : Chain :=
  ⟨⟨4238859538, 4831838208⟩, 29, [], 29⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238859538 4831838208 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 460456 (mod 524288): B = 4243568914 (mod 4831838208), clock 29, endpoint 340252607 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨4243568914, 4831838208⟩, 29, [], 29⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4243568914 4831838208 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 460478 (mod 524288): B = 4243771666 (mod 4831838208), clock 29, endpoint 37807652 + 43046721 z. -/
def route1101 : Chain :=
  ⟨⟨4243771666, 4831838208⟩, 29, [], 29⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4243771666 4831838208 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 460537 (mod 524288): B = 4244315410 (mod 4831838208), clock 29, endpoint 1020937385 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨4244315410, 4831838208⟩, 29, [], 29⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244315410 4831838208 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 460559 (mod 524288): B = 4244518162 (mod 4831838208), clock 29, endpoint 37814303 + 43046721 z. -/
def route1103 : Chain :=
  ⟨⟨4244518162, 4831838208⟩, 29, [], 29⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244518162 4831838208 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 460589 (mod 524288): B = 4244794642 (mod 4831838208), clock 29, endpoint 340350887 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨4244794642, 4831838208⟩, 29, [], 29⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244794642 4831838208 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 460921 (mod 524288): B = 4247854354 (mod 4831838208), clock 29, endpoint 1021788650 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨4247854354, 4831838208⟩, 29, [], 29⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247854354 4831838208 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 460944 (mod 524288): B = 4248066322 (mod 4831838208), clock 29, endpoint 113537738 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨4248066322, 4831838208⟩, 29, [], 29⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248066322 4831838208 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 460959 (mod 524288): B = 4248204562 (mod 4831838208), clock 29, endpoint 340624298 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨4248204562, 4831838208⟩, 29, [], 29⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248204562 4831838208 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 461293 (mod 524288): B = 4251282706 (mod 4831838208), clock 29, endpoint 3067839947 + 3486784401 z. -/
def route1108 : Chain :=
  ⟨⟨4251282706, 4831838208⟩, 29, [], 29⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251282706 4831838208 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 461569 (mod 524288): B = 4253826322 (mod 4831838208), clock 29, endpoint 341075054 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨4253826322, 4831838208⟩, 29, [], 29⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253826322 4831838208 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 461597 (mod 524288): B = 4254084370 (mod 4831838208), clock 29, endpoint 341095745 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨4254084370, 4831838208⟩, 29, [], 29⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254084370 4831838208 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 461895 (mod 524288): B = 4256830738 (mod 4831838208), clock 29, endpoint 37923995 + 43046721 z. -/
def route1111 : Chain :=
  ⟨⟨4256830738, 4831838208⟩, 29, [], 29⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256830738 4831838208 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 462111 (mod 524288): B = 4258821394 (mod 4831838208), clock 29, endpoint 113825189 + 129140163 z. -/
def route1112 : Chain :=
  ⟨⟨4258821394, 4831838208⟩, 29, [], 29⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4258821394 4831838208 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 462297 (mod 524288): B = 4260535570 (mod 4831838208), clock 29, endpoint 3074517056 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨4260535570, 4831838208⟩, 29, [], 29⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260535570 4831838208 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 462380 (mod 524288): B = 4261300498 (mod 4831838208), clock 29, endpoint 113891447 + 129140163 z. -/
def route1114 : Chain :=
  ⟨⟨4261300498, 4831838208⟩, 29, [], 29⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261300498 4831838208 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 462429 (mod 524288): B = 4261752082 (mod 4831838208), clock 29, endpoint 1025131646 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨4261752082, 4831838208⟩, 29, [], 29⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261752082 4831838208 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 462568 (mod 524288): B = 4263033106 (mod 4831838208), clock 29, endpoint 341813261 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨4263033106, 4831838208⟩, 29, [], 29⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263033106 4831838208 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 462714 (mod 524288): B = 4264378642 (mod 4831838208), clock 29, endpoint 113973716 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨4264378642, 4831838208⟩, 29, [], 29⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264378642 4831838208 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 463357 (mod 524288): B = 4270304530 (mod 4831838208), clock 29, endpoint 114132098 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨4270304530, 4831838208⟩, 29, [], 29⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270304530 4831838208 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 463405 (mod 524288): B = 4270746898 (mod 4831838208), clock 29, endpoint 342431759 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨4270746898, 4831838208⟩, 29, [], 29⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270746898 4831838208 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 463681 (mod 524288): B = 4273290514 (mod 4831838208), clock 29, endpoint 342635708 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨4273290514, 4831838208⟩, 29, [], 29⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273290514 4831838208 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 463827 (mod 524288): B = 4274636050 (mod 4831838208), clock 29, endpoint 114247865 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨4274636050, 4831838208⟩, 29, [], 29⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274636050 4831838208 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 463941 (mod 524288): B = 4275686674 (mod 4831838208), clock 29, endpoint 114275945 + 129140163 z. -/
def route1122 : Chain :=
  ⟨⟨4275686674, 4831838208⟩, 29, [], 29⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275686674 4831838208 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 464366 (mod 524288): B = 4279603474 (mod 4831838208), clock 29, endpoint 343141886 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨4279603474, 4831838208⟩, 29, [], 29⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279603474 4831838208 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 464376 (mod 524288): B = 4279695634 (mod 4831838208), clock 29, endpoint 343149275 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨4279695634, 4831838208⟩, 29, [], 29⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279695634 4831838208 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 464480 (mod 524288): B = 4280654098 (mod 4831838208), clock 29, endpoint 343226126 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨4280654098, 4831838208⟩, 29, [], 29⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280654098 4831838208 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 464622 (mod 524288): B = 4281962770 (mod 4831838208), clock 29, endpoint 1029993167 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨4281962770, 4831838208⟩, 29, [], 29⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281962770 4831838208 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 464685 (mod 524288): B = 4282543378 (mod 4831838208), clock 29, endpoint 1030132829 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨4282543378, 4831838208⟩, 29, [], 29⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282543378 4831838208 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 464966 (mod 524288): B = 4285133074 (mod 4831838208), clock 29, endpoint 3092267279 + 3486784401 z. -/
def route1128 : Chain :=
  ⟨⟨4285133074, 4831838208⟩, 29, [], 29⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285133074 4831838208 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 465141 (mod 524288): B = 4286745874 (mod 4831838208), clock 29, endpoint 1031143709 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨4286745874, 4831838208⟩, 29, [], 29⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4286745874 4831838208 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 465853 (mod 524288): B = 4293307666 (mod 4831838208), clock 29, endpoint 38248967 + 43046721 z. -/
def route1130 : Chain :=
  ⟨⟨4293307666, 4831838208⟩, 29, [], 29⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4293307666 4831838208 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 465977 (mod 524288): B = 4294450450 (mod 4831838208), clock 29, endpoint 114777443 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨4294450450, 4831838208⟩, 29, [], 29⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294450450 4831838208 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 466412 (mod 524288): B = 4298459410 (mod 4831838208), clock 29, endpoint 344653769 + 387420489 z. -/
def route1132 : Chain :=
  ⟨⟨4298459410, 4831838208⟩, 29, [], 29⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298459410 4831838208 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 466450 (mod 524288): B = 4298809618 (mod 4831838208), clock 29, endpoint 344681849 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨4298809618, 4831838208⟩, 29, [], 29⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298809618 4831838208 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 466526 (mod 524288): B = 4299510034 (mod 4831838208), clock 29, endpoint 344738009 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨4299510034, 4831838208⟩, 29, [], 29⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4299510034 4831838208 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 466664 (mod 524288): B = 4300781842 (mod 4831838208), clock 29, endpoint 1034519951 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨4300781842, 4831838208⟩, 29, [], 29⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300781842 4831838208 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 466850 (mod 524288): B = 4302496018 (mod 4831838208), clock 29, endpoint 3104796845 + 3486784401 z. -/
def route1136 : Chain :=
  ⟨⟨4302496018, 4831838208⟩, 29, [], 29⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4302496018 4831838208 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 466919 (mod 524288): B = 4303131922 (mod 4831838208), clock 29, endpoint 115009472 + 129140163 z. -/
def route1137 : Chain :=
  ⟨⟨4303131922, 4831838208⟩, 29, [], 29⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303131922 4831838208 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 467230 (mod 524288): B = 4305998098 (mod 4831838208), clock 29, endpoint 3107324045 + 3486784401 z. -/
def route1138 : Chain :=
  ⟨⟨4305998098, 4831838208⟩, 29, [], 29⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305998098 4831838208 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 467382 (mod 524288): B = 4307398930 (mod 4831838208), clock 29, endpoint 345370547 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨4307398930, 4831838208⟩, 29, [], 29⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4307398930 4831838208 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 467473 (mod 524288): B = 4308237586 (mod 4831838208), clock 29, endpoint 1036313372 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨4308237586, 4831838208⟩, 29, [], 29⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308237586 4831838208 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 467524 (mod 524288): B = 4308707602 (mod 4831838208), clock 29, endpoint 1036426430 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨4308707602, 4831838208⟩, 29, [], 29⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308707602 4831838208 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 467857 (mod 524288): B = 4311776530 (mod 4831838208), clock 29, endpoint 345721547 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨4311776530, 4831838208⟩, 29, [], 29⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4311776530 4831838208 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 467906 (mod 524288): B = 4312228114 (mod 4831838208), clock 29, endpoint 3111819788 + 3486784401 z. -/
def route1143 : Chain :=
  ⟨⟨4312228114, 4831838208⟩, 29, [], 29⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312228114 4831838208 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 468372 (mod 524288): B = 4316522770 (mod 4831838208), clock 29, endpoint 346102103 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨4316522770, 4831838208⟩, 29, [], 29⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4316522770 4831838208 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 468590 (mod 524288): B = 4318531858 (mod 4831838208), clock 29, endpoint 346263194 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨4318531858, 4831838208⟩, 29, [], 29⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318531858 4831838208 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 468765 (mod 524288): B = 4320144658 (mod 4831838208), clock 29, endpoint 115464170 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨4320144658, 4831838208⟩, 29, [], 29⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320144658 4831838208 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 469081 (mod 524288): B = 4323056914 (mod 4831838208), clock 29, endpoint 1039878047 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨4323056914, 4831838208⟩, 29, [], 29⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323056914 4831838208 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 469159 (mod 524288): B = 4323775762 (mod 4831838208), clock 29, endpoint 38520407 + 43046721 z. -/
def route1148 : Chain :=
  ⟨⟨4323775762, 4831838208⟩, 29, [], 29⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323775762 4831838208 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 469342 (mod 524288): B = 4325462290 (mod 4831838208), clock 29, endpoint 346818881 + 387420489 z. -/
def route1149 : Chain :=
  ⟨⟨4325462290, 4831838208⟩, 29, [], 29⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325462290 4831838208 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 469409 (mod 524288): B = 4326079762 (mod 4831838208), clock 29, endpoint 346868390 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨4326079762, 4831838208⟩, 29, [], 29⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4326079762 4831838208 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 469791 (mod 524288): B = 4329600274 (mod 4831838208), clock 29, endpoint 115716890 + 129140163 z. -/
def route1151 : Chain :=
  ⟨⟨4329600274, 4831838208⟩, 29, [], 29⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4329600274 4831838208 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 470042 (mod 524288): B = 4331913490 (mod 4831838208), clock 29, endpoint 1042008428 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨4331913490, 4831838208⟩, 29, [], 29⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4331913490 4831838208 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 470284 (mod 524288): B = 4334143762 (mod 4831838208), clock 29, endpoint 347514968 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨4334143762, 4831838208⟩, 29, [], 29⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334143762 4831838208 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 470408 (mod 524288): B = 4335286546 (mod 4831838208), clock 29, endpoint 347606597 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨4335286546, 4831838208⟩, 29, [], 29⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4335286546 4831838208 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 470417 (mod 524288): B = 4335369490 (mod 4831838208), clock 29, endpoint 347613248 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨4335369490, 4831838208⟩, 29, [], 29⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4335369490 4831838208 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 470465 (mod 524288): B = 4335811858 (mod 4831838208), clock 29, endpoint 347648717 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨4335811858, 4831838208⟩, 29, [], 29⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4335811858 4831838208 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 470565 (mod 524288): B = 4336733458 (mod 4831838208), clock 29, endpoint 9388510517 + 10460353203 z. -/
def route1157 : Chain :=
  ⟨⟨4336733458, 4831838208⟩, 29, [], 29⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336733458 4831838208 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 470622 (mod 524288): B = 4337258770 (mod 4831838208), clock 29, endpoint 1043294195 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨4337258770, 4831838208⟩, 29, [], 29⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337258770 4831838208 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 470638 (mod 524288): B = 4337406226 (mod 4831838208), clock 29, endpoint 115925519 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨4337406226, 4831838208⟩, 29, [], 29⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337406226 4831838208 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 470668 (mod 524288): B = 4337682706 (mod 4831838208), clock 29, endpoint 115932908 + 129140163 z. -/
def route1160 : Chain :=
  ⟨⟨4337682706, 4831838208⟩, 29, [], 29⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337682706 4831838208 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 470779 (mod 524288): B = 4338705682 (mod 4831838208), clock 29, endpoint 347880746 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨4338705682, 4831838208⟩, 29, [], 29⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338705682 4831838208 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 470866 (mod 524288): B = 4339507474 (mod 4831838208), clock 29, endpoint 115981679 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨4339507474, 4831838208⟩, 29, [], 29⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339507474 4831838208 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 471261 (mod 524288): B = 4343147794 (mod 4831838208), clock 29, endpoint 348236921 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨4343147794, 4831838208⟩, 29, [], 29⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4343147794 4831838208 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 471321 (mod 524288): B = 4343700754 (mod 4831838208), clock 29, endpoint 348281255 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨4343700754, 4831838208⟩, 29, [], 29⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4343700754 4831838208 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 471388 (mod 524288): B = 4344318226 (mod 4831838208), clock 29, endpoint 348330764 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨4344318226, 4831838208⟩, 29, [], 29⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4344318226 4831838208 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 471481 (mod 524288): B = 4345175314 (mod 4831838208), clock 29, endpoint 348399488 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨4345175314, 4831838208⟩, 29, [], 29⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345175314 4831838208 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 471648 (mod 524288): B = 4346714386 (mod 4831838208), clock 29, endpoint 116174297 + 129140163 z. -/
def route1167 : Chain :=
  ⟨⟨4346714386, 4831838208⟩, 29, [], 29⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346714386 4831838208 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 471697 (mod 524288): B = 4347165970 (mod 4831838208), clock 29, endpoint 1045677296 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨4347165970, 4831838208⟩, 29, [], 29⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347165970 4831838208 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 471743 (mod 524288): B = 4347589906 (mod 4831838208), clock 29, endpoint 116197697 + 129140163 z. -/
def route1169 : Chain :=
  ⟨⟨4347589906, 4831838208⟩, 29, [], 29⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347589906 4831838208 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 471815 (mod 524288): B = 4348253458 (mod 4831838208), clock 29, endpoint 348646295 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨4348253458, 4831838208⟩, 29, [], 29⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348253458 4831838208 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 472320 (mod 524288): B = 4352907538 (mod 4831838208), clock 29, endpoint 349019462 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨4352907538, 4831838208⟩, 29, [], 29⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4352907538 4831838208 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 472377 (mod 524288): B = 4353432850 (mod 4831838208), clock 29, endpoint 349061582 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨4353432850, 4831838208⟩, 29, [], 29⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4353432850 4831838208 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 472388 (mod 524288): B = 4353534226 (mod 4831838208), clock 29, endpoint 1047209129 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨4353534226, 4831838208⟩, 29, [], 29⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4353534226 4831838208 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 472500 (mod 524288): B = 4354566418 (mod 4831838208), clock 29, endpoint 1047457415 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨4354566418, 4831838208⟩, 29, [], 29⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4354566418 4831838208 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 473061 (mod 524288): B = 4359736594 (mod 4831838208), clock 29, endpoint 349567022 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨4359736594, 4831838208⟩, 29, [], 29⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4359736594 4831838208 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 473262 (mod 524288): B = 4361589010 (mod 4831838208), clock 29, endpoint 349715549 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨4361589010, 4831838208⟩, 29, [], 29⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361589010 4831838208 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 473722 (mod 524288): B = 4365828370 (mod 4831838208), clock 29, endpoint 116685155 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨4365828370, 4831838208⟩, 29, [], 29⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365828370 4831838208 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 473794 (mod 524288): B = 4366491922 (mod 4831838208), clock 29, endpoint 350108669 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨4366491922, 4831838208⟩, 29, [], 29⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366491922 4831838208 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 473833 (mod 524288): B = 4366851346 (mod 4831838208), clock 29, endpoint 350137487 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨4366851346, 4831838208⟩, 29, [], 29⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366851346 4831838208 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 473889 (mod 524288): B = 4367367442 (mod 4831838208), clock 29, endpoint 1050536603 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨4367367442, 4831838208⟩, 29, [], 29⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367367442 4831838208 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 473893 (mod 524288): B = 4367404306 (mod 4831838208), clock 29, endpoint 116727275 + 129140163 z. -/
def route1181 : Chain :=
  ⟨⟨4367404306, 4831838208⟩, 29, [], 29⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367404306 4831838208 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 474385 (mod 524288): B = 4371938578 (mod 4831838208), clock 29, endpoint 350545385 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨4371938578, 4831838208⟩, 29, [], 29⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371938578 4831838208 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 474499 (mod 524288): B = 4372989202 (mod 4831838208), clock 29, endpoint 350629625 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨4372989202, 4831838208⟩, 29, [], 29⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4372989202 4831838208 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 474594 (mod 524288): B = 4373864722 (mod 4831838208), clock 29, endpoint 350699825 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨4373864722, 4831838208⟩, 29, [], 29⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4373864722 4831838208 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 474816 (mod 524288): B = 4375910674 (mod 4831838208), clock 29, endpoint 116954624 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨4375910674, 4831838208⟩, 29, [], 29⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375910674 4831838208 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 475357 (mod 524288): B = 4380896530 (mod 4831838208), clock 29, endpoint 39029294 + 43046721 z. -/
def route1186 : Chain :=
  ⟨⟨4380896530, 4831838208⟩, 29, [], 29⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380896530 4831838208 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 475465 (mod 524288): B = 4381891858 (mod 4831838208), clock 29, endpoint 1054030340 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨4381891858, 4831838208⟩, 29, [], 29⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381891858 4831838208 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 475557 (mod 524288): B = 4382739730 (mod 4831838208), clock 29, endpoint 117137144 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨4382739730, 4831838208⟩, 29, [], 29⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382739730 4831838208 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 475577 (mod 524288): B = 4382924050 (mod 4831838208), clock 29, endpoint 39047357 + 43046721 z. -/
def route1189 : Chain :=
  ⟨⟨4382924050, 4831838208⟩, 29, [], 29⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382924050 4831838208 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 475872 (mod 524288): B = 4385642770 (mod 4831838208), clock 29, endpoint 117214733 + 129140163 z. -/
def route1190 : Chain :=
  ⟨⟨4385642770, 4831838208⟩, 29, [], 29⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385642770 4831838208 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 475986 (mod 524288): B = 4386693394 (mod 4831838208), clock 29, endpoint 117242813 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨4386693394, 4831838208⟩, 29, [], 29⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386693394 4831838208 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 476411 (mod 524288): B = 4390610194 (mod 4831838208), clock 29, endpoint 352042490 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨4390610194, 4831838208⟩, 29, [], 29⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390610194 4831838208 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 476461 (mod 524288): B = 4391070994 (mod 4831838208), clock 29, endpoint 117359813 + 129140163 z. -/
def route1193 : Chain :=
  ⟨⟨4391070994, 4831838208⟩, 29, [], 29⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391070994 4831838208 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 476525 (mod 524288): B = 4391660818 (mod 4831838208), clock 29, endpoint 352126730 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨4391660818, 4831838208⟩, 29, [], 29⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391660818 4831838208 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 476664 (mod 524288): B = 4392941842 (mod 4831838208), clock 29, endpoint 1056688328 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨4392941842, 4831838208⟩, 29, [], 29⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392941842 4831838208 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 476776 (mod 524288): B = 4393974034 (mod 4831838208), clock 29, endpoint 117437402 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨4393974034, 4831838208⟩, 29, [], 29⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4393974034 4831838208 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 477061 (mod 524288): B = 4396600594 (mod 4831838208), clock 29, endpoint 117507602 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨4396600594, 4831838208⟩, 29, [], 29⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4396600594 4831838208 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 477364 (mod 524288): B = 4399393042 (mod 4831838208), clock 29, endpoint 1058240114 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨4399393042, 4831838208⟩, 29, [], 29⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4399393042 4831838208 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 477571 (mod 524288): B = 4401300754 (mod 4831838208), clock 29, endpoint 1058699000 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨4401300754, 4831838208⟩, 29, [], 29⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401300754 4831838208 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 477585 (mod 524288): B = 4401429778 (mod 4831838208), clock 29, endpoint 117636671 + 129140163 z. -/
def route1200 : Chain :=
  ⟨⟨4401429778, 4831838208⟩, 29, [], 29⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401429778 4831838208 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 477634 (mod 524288): B = 4401881362 (mod 4831838208), clock 29, endpoint 1058838662 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨4401881362, 4831838208⟩, 29, [], 29⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401881362 4831838208 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 477638 (mod 524288): B = 4401918226 (mod 4831838208), clock 29, endpoint 352949177 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨4401918226, 4831838208⟩, 29, [], 29⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401918226 4831838208 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 477650 (mod 524288): B = 4402028818 (mod 4831838208), clock 29, endpoint 117652682 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨4402028818, 4831838208⟩, 29, [], 29⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402028818 4831838208 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 477727 (mod 524288): B = 4402738450 (mod 4831838208), clock 29, endpoint 39223883 + 43046721 z. -/
def route1204 : Chain :=
  ⟨⟨4402738450, 4831838208⟩, 29, [], 29⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402738450 4831838208 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 478390 (mod 524288): B = 4408848658 (mod 4831838208), clock 29, endpoint 353504864 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨4408848658, 4831838208⟩, 29, [], 29⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4408848658 4831838208 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 478827 (mod 524288): B = 4412876050 (mod 4831838208), clock 29, endpoint 353827784 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨4412876050, 4831838208⟩, 29, [], 29⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412876050 4831838208 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 479033 (mod 524288): B = 4414774546 (mod 4831838208), clock 29, endpoint 1061940017 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨4414774546, 4831838208⟩, 29, [], 29⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414774546 4831838208 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 479082 (mod 524288): B = 4415226130 (mod 4831838208), clock 29, endpoint 354016214 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨4415226130, 4831838208⟩, 29, [], 29⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4415226130 4831838208 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 479397 (mod 524288): B = 4418129170 (mod 4831838208), clock 29, endpoint 354248984 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨4418129170, 4831838208⟩, 29, [], 29⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418129170 4831838208 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 479418 (mod 524288): B = 4418322706 (mod 4831838208), clock 29, endpoint 354264500 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨4418322706, 4831838208⟩, 29, [], 29⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418322706 4831838208 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 479421 (mod 524288): B = 4418350354 (mod 4831838208), clock 29, endpoint 39362969 + 43046721 z. -/
def route1211 : Chain :=
  ⟨⟨4418350354, 4831838208⟩, 29, [], 29⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418350354 4831838208 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 479522 (mod 524288): B = 4419281170 (mod 4831838208), clock 29, endpoint 354341351 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨4419281170, 4831838208⟩, 29, [], 29⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419281170 4831838208 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 479526 (mod 524288): B = 4419318034 (mod 4831838208), clock 29, endpoint 118114769 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨4419318034, 4831838208⟩, 29, [], 29⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419318034 4831838208 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 479694 (mod 524288): B = 4420866322 (mod 4831838208), clock 29, endpoint 354468449 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨4420866322, 4831838208⟩, 29, [], 29⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4420866322 4831838208 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 479753 (mod 524288): B = 4421410066 (mod 4831838208), clock 29, endpoint 1063536140 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨4421410066, 4831838208⟩, 29, [], 29⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4421410066 4831838208 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 480384 (mod 524288): B = 4427225362 (mod 4831838208), clock 29, endpoint 1064934965 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨4427225362, 4831838208⟩, 29, [], 29⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4427225362 4831838208 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 480441 (mod 524288): B = 4427750674 (mod 4831838208), clock 29, endpoint 1065061325 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨4427750674, 4831838208⟩, 29, [], 29⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4427750674 4831838208 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 480597 (mod 524288): B = 4429188370 (mod 4831838208), clock 29, endpoint 355135718 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨4429188370, 4831838208⟩, 29, [], 29⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429188370 4831838208 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 480655 (mod 524288): B = 4429722898 (mod 4831838208), clock 29, endpoint 118392860 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨4429722898, 4831838208⟩, 29, [], 29⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429722898 4831838208 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 480810 (mod 524288): B = 4431151378 (mod 4831838208), clock 29, endpoint 118431038 + 129140163 z. -/
def route1220 : Chain :=
  ⟨⟨4431151378, 4831838208⟩, 29, [], 29⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4431151378 4831838208 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 480912 (mod 524288): B = 4432091410 (mod 4831838208), clock 29, endpoint 3198316367 + 3486784401 z. -/
def route1221 : Chain :=
  ⟨⟨4432091410, 4831838208⟩, 29, [], 29⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4432091410 4831838208 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 481083 (mod 524288): B = 4433667346 (mod 4831838208), clock 29, endpoint 3199453607 + 3486784401 z. -/
def route1222 : Chain :=
  ⟨⟨4433667346, 4831838208⟩, 29, [], 29⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433667346 4831838208 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 481088 (mod 524288): B = 4433713426 (mod 4831838208), clock 29, endpoint 1066495619 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨4433713426, 4831838208⟩, 29, [], 29⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433713426 4831838208 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 481216 (mod 524288): B = 4434893074 (mod 4831838208), clock 29, endpoint 355593125 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨4434893074, 4831838208⟩, 29, [], 29⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4434893074 4831838208 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 481437 (mod 524288): B = 4436929810 (mod 4831838208), clock 29, endpoint 118585478 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨4436929810, 4831838208⟩, 29, [], 29⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436929810 4831838208 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 481606 (mod 524288): B = 4438487314 (mod 4831838208), clock 29, endpoint 355881314 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨4438487314, 4831838208⟩, 29, [], 29⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438487314 4831838208 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 481697 (mod 524288): B = 4439325970 (mod 4831838208), clock 29, endpoint 1067845673 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨4439325970, 4831838208⟩, 29, [], 29⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4439325970 4831838208 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 482365 (mod 524288): B = 4445482258 (mod 4831838208), clock 29, endpoint 118814060 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨4445482258, 4831838208⟩, 29, [], 29⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4445482258 4831838208 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 482398 (mod 524288): B = 4445786386 (mod 4831838208), clock 29, endpoint 118822187 + 129140163 z. -/
def route1229 : Chain :=
  ⟨⟨4445786386, 4831838208⟩, 29, [], 29⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4445786386 4831838208 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 482452 (mod 524288): B = 4446284050 (mod 4831838208), clock 29, endpoint 1069519385 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨4446284050, 4831838208⟩, 29, [], 29⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446284050 4831838208 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 482462 (mod 524288): B = 4446376210 (mod 4831838208), clock 29, endpoint 356513852 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨4446376210, 4831838208⟩, 29, [], 29⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446376210 4831838208 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 482490 (mod 524288): B = 4446634258 (mod 4831838208), clock 29, endpoint 1069603625 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨4446634258, 4831838208⟩, 29, [], 29⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446634258 4831838208 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 482785 (mod 524288): B = 4449352978 (mod 4831838208), clock 29, endpoint 356752532 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨4449352978, 4831838208⟩, 29, [], 29⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449352978 4831838208 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 483438 (mod 524288): B = 4455371026 (mod 4831838208), clock 29, endpoint 1071705188 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨4455371026, 4831838208⟩, 29, [], 29⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455371026 4831838208 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 483493 (mod 524288): B = 4455877906 (mod 4831838208), clock 29, endpoint 39697301 + 43046721 z. -/
def route1235 : Chain :=
  ⟨⟨4455877906, 4831838208⟩, 29, [], 29⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455877906 4831838208 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 483560 (mod 524288): B = 4456495378 (mod 4831838208), clock 29, endpoint 119108405 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨4456495378, 4831838208⟩, 29, [], 29⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456495378 4831838208 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 483579 (mod 524288): B = 4456670482 (mod 4831838208), clock 29, endpoint 119113085 + 129140163 z. -/
def route1237 : Chain :=
  ⟨⟨4456670482, 4831838208⟩, 29, [], 29⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456670482 4831838208 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 483677 (mod 524288): B = 4457573650 (mod 4831838208), clock 29, endpoint 357411671 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨4457573650, 4831838208⟩, 29, [], 29⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457573650 4831838208 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 483728 (mod 524288): B = 4458043666 (mod 4831838208), clock 29, endpoint 357449357 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨4458043666, 4831838208⟩, 29, [], 29⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4458043666 4831838208 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 483731 (mod 524288): B = 4458071314 (mod 4831838208), clock 29, endpoint 119150525 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨4458071314, 4831838208⟩, 29, [], 29⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4458071314 4831838208 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 483965 (mod 524288): B = 4460227858 (mod 4831838208), clock 29, endpoint 39736055 + 43046721 z. -/
def route1241 : Chain :=
  ⟨⟨4460227858, 4831838208⟩, 29, [], 29⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460227858 4831838208 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 484213 (mod 524288): B = 4462513426 (mod 4831838208), clock 29, endpoint 357807746 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨4462513426, 4831838208⟩, 29, [], 29⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4462513426 4831838208 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 484394 (mod 524288): B = 4464181522 (mod 4831838208), clock 29, endpoint 357941495 + 387420489 z. -/
def route1243 : Chain :=
  ⟨⟨4464181522, 4831838208⟩, 29, [], 29⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464181522 4831838208 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 484650 (mod 524288): B = 4466540818 (mod 4831838208), clock 29, endpoint 358130666 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨4466540818, 4831838208⟩, 29, [], 29⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466540818 4831838208 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 484692 (mod 524288): B = 4466927890 (mod 4831838208), clock 29, endpoint 119387234 + 129140163 z. -/
def route1245 : Chain :=
  ⟨⟨4466927890, 4831838208⟩, 29, [], 29⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466927890 4831838208 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 485307 (mod 524288): B = 4472595730 (mod 4831838208), clock 29, endpoint 358616153 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨4472595730, 4831838208⟩, 29, [], 29⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472595730 4831838208 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 485336 (mod 524288): B = 4472862994 (mod 4831838208), clock 29, endpoint 358637582 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨4472862994, 4831838208⟩, 29, [], 29⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472862994 4831838208 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 485337 (mod 524288): B = 4472872210 (mod 4831838208), clock 29, endpoint 1075914962 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨4472872210, 4831838208⟩, 29, [], 29⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472872210 4831838208 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 485345 (mod 524288): B = 4472945938 (mod 4831838208), clock 29, endpoint 358644233 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨4472945938, 4831838208⟩, 29, [], 29⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472945938 4831838208 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 485417 (mod 524288): B = 4473609490 (mod 4831838208), clock 29, endpoint 1076092310 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨4473609490, 4831838208⟩, 29, [], 29⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473609490 4831838208 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 485558 (mod 524288): B = 4474908946 (mod 4831838208), clock 29, endpoint 119600543 + 129140163 z. -/
def route1251 : Chain :=
  ⟨⟨4474908946, 4831838208⟩, 29, [], 29⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4474908946 4831838208 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 485602 (mod 524288): B = 4475314450 (mod 4831838208), clock 29, endpoint 358834142 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨4475314450, 4831838208⟩, 29, [], 29⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475314450 4831838208 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 485623 (mod 524288): B = 4475507986 (mod 4831838208), clock 29, endpoint 119616554 + 129140163 z. -/
def route1253 : Chain :=
  ⟨⟨4475507986, 4831838208⟩, 29, [], 29⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475507986 4831838208 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 485945 (mod 524288): B = 4478475538 (mod 4831838208), clock 29, endpoint 3231788402 + 3486784401 z. -/
def route1254 : Chain :=
  ⟨⟨4478475538, 4831838208⟩, 29, [], 29⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478475538 4831838208 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 486625 (mod 524288): B = 4484742418 (mod 4831838208), clock 29, endpoint 1078770251 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨4484742418, 4831838208⟩, 29, [], 29⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484742418 4831838208 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 486633 (mod 524288): B = 4484816146 (mod 4831838208), clock 29, endpoint 119865332 + 129140163 z. -/
def route1256 : Chain :=
  ⟨⟨4484816146, 4831838208⟩, 29, [], 29⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484816146 4831838208 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 486673 (mod 524288): B = 4485184786 (mod 4831838208), clock 29, endpoint 1078876658 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨4485184786, 4831838208⟩, 29, [], 29⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485184786 4831838208 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 486869 (mod 524288): B = 4486991122 (mod 4831838208), clock 29, endpoint 119923463 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨4486991122, 4831838208⟩, 29, [], 29⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486991122 4831838208 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 486930 (mod 524288): B = 4487553298 (mod 4831838208), clock 29, endpoint 1079446385 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨4487553298, 4831838208⟩, 29, [], 29⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487553298 4831838208 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 487013 (mod 524288): B = 4488318226 (mod 4831838208), clock 29, endpoint 119958932 + 129140163 z. -/
def route1260 : Chain :=
  ⟨⟨4488318226, 4831838208⟩, 29, [], 29⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4488318226 4831838208 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 487282 (mod 524288): B = 4490797330 (mod 4831838208), clock 29, endpoint 1080226712 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨4490797330, 4831838208⟩, 29, [], 29⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490797330 4831838208 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 487316 (mod 524288): B = 4491110674 (mod 4831838208), clock 29, endpoint 1080302084 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨4491110674, 4831838208⟩, 29, [], 29⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4491110674 4831838208 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 487686 (mod 524288): B = 4494520594 (mod 4831838208), clock 29, endpoint 360374105 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨4494520594, 4831838208⟩, 29, [], 29⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494520594 4831838208 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 487769 (mod 524288): B = 4495285522 (mod 4831838208), clock 29, endpoint 3243918935 + 3486784401 z. -/
def route1264 : Chain :=
  ⟨⟨4495285522, 4831838208⟩, 29, [], 29⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4495285522 4831838208 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 487983 (mod 524288): B = 4497257746 (mod 4831838208), clock 29, endpoint 13355318 + 14348907 z. -/
def route1265 : Chain :=
  ⟨⟨4497257746, 4831838208⟩, 29, [], 29⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4497257746 4831838208 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 487989 (mod 524288): B = 4497313042 (mod 4831838208), clock 29, endpoint 360598007 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨4497313042, 4831838208⟩, 29, [], 29⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4497313042 4831838208 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 488408 (mod 524288): B = 4501174546 (mod 4831838208), clock 29, endpoint 1082722871 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨4501174546, 4831838208⟩, 29, [], 29⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501174546 4831838208 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 488513 (mod 524288): B = 4502142226 (mod 4831838208), clock 29, endpoint 360985214 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨4502142226, 4831838208⟩, 29, [], 29⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502142226 4831838208 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 488608 (mod 524288): B = 4503017746 (mod 4831838208), clock 29, endpoint 361055414 + 387420489 z. -/
def route1269 : Chain :=
  ⟨⟨4503017746, 4831838208⟩, 29, [], 29⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503017746 4831838208 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 488722 (mod 524288): B = 4504068370 (mod 4831838208), clock 29, endpoint 1083418958 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨4504068370, 4831838208⟩, 29, [], 29⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504068370 4831838208 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 489074 (mod 524288): B = 4507312402 (mod 4831838208), clock 29, endpoint 1084199285 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨4507312402, 4831838208⟩, 29, [], 29⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507312402 4831838208 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 489427 (mod 524288): B = 4510565650 (mod 4831838208), clock 29, endpoint 361660610 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨4510565650, 4831838208⟩, 29, [], 29⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4510565650 4831838208 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 489487 (mod 524288): B = 4511118610 (mod 4831838208), clock 29, endpoint 40189439 + 43046721 z. -/
def route1273 : Chain :=
  ⟨⟨4511118610, 4831838208⟩, 29, [], 29⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4511118610 4831838208 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 490743 (mod 524288): B = 4522693906 (mod 4831838208), clock 29, endpoint 120877688 + 129140163 z. -/
def route1274 : Chain :=
  ⟨⟨4522693906, 4831838208⟩, 29, [], 29⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522693906 4831838208 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 490847 (mod 524288): B = 4523652370 (mod 4831838208), clock 29, endpoint 40301102 + 43046721 z. -/
def route1275 : Chain :=
  ⟨⟨4523652370, 4831838208⟩, 29, [], 29⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4523652370 4831838208 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 491295 (mod 524288): B = 4527781138 (mod 4831838208), clock 29, endpoint 40337885 + 43046721 z. -/
def route1276 : Chain :=
  ⟨⟨4527781138, 4831838208⟩, 29, [], 29⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527781138 4831838208 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 491354 (mod 524288): B = 4528324882 (mod 4831838208), clock 29, endpoint 1089253676 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨4528324882, 4831838208⟩, 29, [], 29⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528324882 4831838208 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 491818 (mod 524288): B = 4532601106 (mod 4831838208), clock 29, endpoint 121142477 + 129140163 z. -/
def route1278 : Chain :=
  ⟨⟨4532601106, 4831838208⟩, 29, [], 29⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4532601106 4831838208 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 492513 (mod 524288): B = 4539006226 (mod 4831838208), clock 29, endpoint 121313666 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨4539006226, 4831838208⟩, 29, [], 29⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539006226 4831838208 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 492517 (mod 524288): B = 4539043090 (mod 4831838208), clock 29, endpoint 363943955 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨4539043090, 4831838208⟩, 29, [], 29⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539043090 4831838208 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 492548 (mod 524288): B = 4539328786 (mod 4831838208), clock 29, endpoint 363966860 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨4539328786, 4831838208⟩, 29, [], 29⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539328786 4831838208 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 492893 (mod 524288): B = 4542508306 (mod 4831838208), clock 29, endpoint 121407266 + 129140163 z. -/
def route1282 : Chain :=
  ⟨⟨4542508306, 4831838208⟩, 29, [], 29⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542508306 4831838208 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 492967 (mod 524288): B = 4543190290 (mod 4831838208), clock 29, endpoint 13491722 + 14348907 z. -/
def route1283 : Chain :=
  ⟨⟨4543190290, 4831838208⟩, 29, [], 29⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4543190290 4831838208 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 493252 (mod 524288): B = 4545816850 (mod 4831838208), clock 29, endpoint 364487078 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨4545816850, 4831838208⟩, 29, [], 29⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545816850 4831838208 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 493318 (mod 524288): B = 4546425106 (mod 4831838208), clock 29, endpoint 364535849 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨4546425106, 4831838208⟩, 29, [], 29⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546425106 4831838208 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 493523 (mod 524288): B = 4548314386 (mod 4831838208), clock 29, endpoint 1094061998 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨4548314386, 4831838208⟩, 29, [], 29⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548314386 4831838208 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 493615 (mod 524288): B = 4549162258 (mod 4831838208), clock 29, endpoint 40528370 + 43046721 z. -/
def route1287 : Chain :=
  ⟨⟨4549162258, 4831838208⟩, 29, [], 29⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549162258 4831838208 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 493751 (mod 524288): B = 4550415634 (mod 4831838208), clock 29, endpoint 1094567438 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨4550415634, 4831838208⟩, 29, [], 29⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550415634 4831838208 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 494336 (mod 524288): B = 4555806994 (mod 4831838208), clock 29, endpoint 365288096 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨4555806994, 4831838208⟩, 29, [], 29⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555806994 4831838208 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 494608 (mod 524288): B = 4558313746 (mod 4831838208), clock 29, endpoint 1096467266 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨4558313746, 4831838208⟩, 29, [], 29⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558313746 4831838208 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 494653 (mod 524288): B = 4558728466 (mod 4831838208), clock 29, endpoint 13537865 + 14348907 z. -/
def route1291 : Chain :=
  ⟨⟨4558728466, 4831838208⟩, 29, [], 29⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558728466 4831838208 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 495369 (mod 524288): B = 4565327122 (mod 4831838208), clock 29, endpoint 1098154280 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨4565327122, 4831838208⟩, 29, [], 29⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565327122 4831838208 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 495434 (mod 524288): B = 4565926162 (mod 4831838208), clock 29, endpoint 122033153 + 129140163 z. -/
def route1293 : Chain :=
  ⟨⟨4565926162, 4831838208⟩, 29, [], 29⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565926162 4831838208 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 495551 (mod 524288): B = 4567004434 (mod 4831838208), clock 29, endpoint 366185915 + 387420489 z. -/
def route1294 : Chain :=
  ⟨⟨4567004434, 4831838208⟩, 29, [], 29⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567004434 4831838208 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 495662 (mod 524288): B = 4568027410 (mod 4831838208), clock 29, endpoint 122089313 + 129140163 z. -/
def route1295 : Chain :=
  ⟨⟨4568027410, 4831838208⟩, 29, [], 29⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568027410 4831838208 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 495738 (mod 524288): B = 4568727826 (mod 4831838208), clock 29, endpoint 122108033 + 129140163 z. -/
def route1296 : Chain :=
  ⟨⟨4568727826, 4831838208⟩, 29, [], 29⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568727826 4831838208 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 495776 (mod 524288): B = 4569078034 (mod 4831838208), clock 29, endpoint 122117393 + 129140163 z. -/
def route1297 : Chain :=
  ⟨⟨4569078034, 4831838208⟩, 29, [], 29⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569078034 4831838208 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 495840 (mod 524288): B = 4569667858 (mod 4831838208), clock 29, endpoint 3297595232 + 3486784401 z. -/
def route1298 : Chain :=
  ⟨⟨4569667858, 4831838208⟩, 29, [], 29⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569667858 4831838208 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 495901 (mod 524288): B = 4570230034 (mod 4831838208), clock 29, endpoint 1099333640 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨4570230034, 4831838208⟩, 29, [], 29⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4570230034 4831838208 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 496258 (mod 524288): B = 4573520146 (mod 4831838208), clock 29, endpoint 366708350 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨4573520146, 4831838208⟩, 29, [], 29⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573520146 4831838208 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 496268 (mod 524288): B = 4573612306 (mod 4831838208), clock 29, endpoint 366715739 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨4573612306, 4831838208⟩, 29, [], 29⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573612306 4831838208 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 496306 (mod 524288): B = 4573962514 (mod 4831838208), clock 29, endpoint 366743819 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨4573962514, 4831838208⟩, 29, [], 29⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573962514 4831838208 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 496379 (mod 524288): B = 4574635282 (mod 4831838208), clock 29, endpoint 366797762 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨4574635282, 4831838208⟩, 29, [], 29⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574635282 4831838208 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 496501 (mod 524288): B = 4575759634 (mod 4831838208), clock 29, endpoint 1100663741 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨4575759634, 4831838208⟩, 29, [], 29⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575759634 4831838208 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 496528 (mod 524288): B = 4576008466 (mod 4831838208), clock 29, endpoint 122302622 + 129140163 z. -/
def route1305 : Chain :=
  ⟨⟨4576008466, 4831838208⟩, 29, [], 29⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576008466 4831838208 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 496613 (mod 524288): B = 4576791826 (mod 4831838208), clock 29, endpoint 40774520 + 43046721 z. -/
def route1306 : Chain :=
  ⟨⟨4576791826, 4831838208⟩, 29, [], 29⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576791826 4831838208 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 496809 (mod 524288): B = 4578598162 (mod 4831838208), clock 29, endpoint 367115510 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨4578598162, 4831838208⟩, 29, [], 29⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578598162 4831838208 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 497085 (mod 524288): B = 4581141778 (mod 4831838208), clock 29, endpoint 40813274 + 43046721 z. -/
def route1308 : Chain :=
  ⟨⟨4581141778, 4831838208⟩, 29, [], 29⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4581141778 4831838208 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 497232 (mod 524288): B = 4582496530 (mod 4831838208), clock 29, endpoint 40825343 + 43046721 z. -/
def route1309 : Chain :=
  ⟨⟨4582496530, 4831838208⟩, 29, [], 29⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582496530 4831838208 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 497272 (mod 524288): B = 4582865170 (mod 4831838208), clock 29, endpoint 1102372922 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨4582865170, 4831838208⟩, 29, [], 29⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582865170 4831838208 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 497362 (mod 524288): B = 4583694610 (mod 4831838208), clock 29, endpoint 367524146 + 387420489 z. -/
def route1311 : Chain :=
  ⟨⟨4583694610, 4831838208⟩, 29, [], 29⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583694610 4831838208 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 497365 (mod 524288): B = 4583722258 (mod 4831838208), clock 29, endpoint 13612088 + 14348907 z. -/
def route1312 : Chain :=
  ⟨⟨4583722258, 4831838208⟩, 29, [], 29⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583722258 4831838208 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 497369 (mod 524288): B = 4583759122 (mod 4831838208), clock 29, endpoint 3307763864 + 3486784401 z. -/
def route1313 : Chain :=
  ⟨⟨4583759122, 4831838208⟩, 29, [], 29⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583759122 4831838208 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 497524 (mod 524288): B = 4585187602 (mod 4831838208), clock 29, endpoint 367643855 + 387420489 z. -/
def route1314 : Chain :=
  ⟨⟨4585187602, 4831838208⟩, 29, [], 29⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585187602 4831838208 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 497641 (mod 524288): B = 4586265874 (mod 4831838208), clock 29, endpoint 122576771 + 129140163 z. -/
def route1315 : Chain :=
  ⟨⟨4586265874, 4831838208⟩, 29, [], 29⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586265874 4831838208 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 498228 (mod 524288): B = 4591675666 (mod 4831838208), clock 29, endpoint 368164073 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨4591675666, 4831838208⟩, 29, [], 29⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591675666 4831838208 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 498304 (mod 524288): B = 4592376082 (mod 4831838208), clock 29, endpoint 368220233 + 387420489 z. -/
def route1317 : Chain :=
  ⟨⟨4592376082, 4831838208⟩, 29, [], 29⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592376082 4831838208 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 498437 (mod 524288): B = 4593601810 (mod 4831838208), clock 29, endpoint 368318513 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨4593601810, 4831838208⟩, 29, [], 29⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593601810 4831838208 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 498656 (mod 524288): B = 4595620114 (mod 4831838208), clock 29, endpoint 368480342 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨4595620114, 4831838208⟩, 29, [], 29⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595620114 4831838208 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 498704 (mod 524288): B = 4596062482 (mod 4831838208), clock 29, endpoint 3316642301 + 3486784401 z. -/
def route1320 : Chain :=
  ⟨⟨4596062482, 4831838208⟩, 29, [], 29⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596062482 4831838208 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 498712 (mod 524288): B = 4596136210 (mod 4831838208), clock 29, endpoint 1105565168 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨4596136210, 4831838208⟩, 29, [], 29⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596136210 4831838208 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 498937 (mod 524288): B = 4598209810 (mod 4831838208), clock 29, endpoint 1106063957 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨4598209810, 4831838208⟩, 29, [], 29⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598209810 4831838208 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 498959 (mod 524288): B = 4598412562 (mod 4831838208), clock 29, endpoint 368704244 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨4598412562, 4831838208⟩, 29, [], 29⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598412562 4831838208 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 499322 (mod 524288): B = 4601757970 (mod 4831838208), clock 29, endpoint 368972480 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨4601757970, 4831838208⟩, 29, [], 29⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601757970 4831838208 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 499578 (mod 524288): B = 4604117266 (mod 4831838208), clock 29, endpoint 369161651 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨4604117266, 4831838208⟩, 29, [], 29⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604117266 4831838208 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 499617 (mod 524288): B = 4604476690 (mod 4831838208), clock 29, endpoint 369190469 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨4604476690, 4831838208⟩, 29, [], 29⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604476690 4831838208 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 499989 (mod 524288): B = 4607905042 (mod 4831838208), clock 29, endpoint 123155120 + 129140163 z. -/
def route1327 : Chain :=
  ⟨⟨4607905042, 4831838208⟩, 29, [], 29⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607905042 4831838208 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 500209 (mod 524288): B = 4609932562 (mod 4831838208), clock 29, endpoint 123209309 + 129140163 z. -/
def route1328 : Chain :=
  ⟨⟨4609932562, 4831838208⟩, 29, [], 29⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609932562 4831838208 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 500264 (mod 524288): B = 4610439442 (mod 4831838208), clock 29, endpoint 369668567 + 387420489 z. -/
def route1329 : Chain :=
  ⟨⟨4610439442, 4831838208⟩, 29, [], 29⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610439442 4831838208 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 500345 (mod 524288): B = 4611185938 (mod 4831838208), clock 29, endpoint 1109185265 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨4611185938, 4831838208⟩, 29, [], 29⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4611185938 4831838208 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 500377 (mod 524288): B = 4611480850 (mod 4831838208), clock 29, endpoint 1109256203 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨4611480850, 4831838208⟩, 29, [], 29⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4611480850 4831838208 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 500486 (mod 524288): B = 4612485394 (mod 4831838208), clock 29, endpoint 123277538 + 129140163 z. -/
def route1332 : Chain :=
  ⟨⟨4612485394, 4831838208⟩, 29, [], 29⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612485394 4831838208 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 500549 (mod 524288): B = 4613066002 (mod 4831838208), clock 29, endpoint 369879167 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨4613066002, 4831838208⟩, 29, [], 29⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4613066002 4831838208 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 500551 (mod 524288): B = 4613084434 (mod 4831838208), clock 29, endpoint 123293549 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨4613084434, 4831838208⟩, 29, [], 29⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4613084434 4831838208 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 501120 (mod 524288): B = 4618328338 (mod 4831838208), clock 29, endpoint 370301105 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨4618328338, 4831838208⟩, 29, [], 29⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618328338 4831838208 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 501154 (mod 524288): B = 4618641682 (mod 4831838208), clock 29, endpoint 9998808176 + 10460353203 z. -/
def route1336 : Chain :=
  ⟨⟨4618641682, 4831838208⟩, 29, [], 29⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618641682 4831838208 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 501320 (mod 524288): B = 4620171538 (mod 4831838208), clock 29, endpoint 370448894 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨4620171538, 4831838208⟩, 29, [], 29⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620171538 4831838208 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 501797 (mod 524288): B = 4624567570 (mod 4831838208), clock 29, endpoint 123600458 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨4624567570, 4831838208⟩, 29, [], 29⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4624567570 4831838208 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 501935 (mod 524288): B = 4625839378 (mod 4831838208), clock 29, endpoint 123634451 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨4625839378, 4831838208⟩, 29, [], 29⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625839378 4831838208 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 502446 (mod 524288): B = 4630548754 (mod 4831838208), clock 29, endpoint 123760316 + 129140163 z. -/
def route1340 : Chain :=
  ⟨⟨4630548754, 4831838208⟩, 29, [], 29⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630548754 4831838208 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 502457 (mod 524288): B = 4630650130 (mod 4831838208), clock 29, endpoint 1113867227 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨4630650130, 4831838208⟩, 29, [], 29⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630650130 4831838208 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 503213 (mod 524288): B = 4637617426 (mod 4831838208), clock 29, endpoint 371847719 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨4637617426, 4831838208⟩, 29, [], 29⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637617426 4831838208 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 503337 (mod 524288): B = 4638760210 (mod 4831838208), clock 29, endpoint 371939348 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨4638760210, 4831838208⟩, 29, [], 29⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4638760210 4831838208 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 503428 (mod 524288): B = 4639598866 (mod 4831838208), clock 29, endpoint 1116019775 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨4639598866, 4831838208⟩, 29, [], 29⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639598866 4831838208 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 503469 (mod 524288): B = 4639976722 (mod 4831838208), clock 29, endpoint 1116110666 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨4639976722, 4831838208⟩, 29, [], 29⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639976722 4831838208 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 503682 (mod 524288): B = 4641939730 (mod 4831838208), clock 29, endpoint 41354921 + 43046721 z. -/
def route1346 : Chain :=
  ⟨⟨4641939730, 4831838208⟩, 29, [], 29⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4641939730 4831838208 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 504174 (mod 524288): B = 4646474002 (mod 4831838208), clock 29, endpoint 372557846 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨4646474002, 4831838208⟩, 29, [], 29⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4646474002 4831838208 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 504509 (mod 524288): B = 4649561362 (mod 4831838208), clock 29, endpoint 124268465 + 129140163 z. -/
def route1348 : Chain :=
  ⟨⟨4649561362, 4831838208⟩, 29, [], 29⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649561362 4831838208 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 504593 (mod 524288): B = 4650335506 (mod 4831838208), clock 29, endpoint 372867464 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨4650335506, 4831838208⟩, 29, [], 29⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650335506 4831838208 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 504653 (mod 524288): B = 4650888466 (mod 4831838208), clock 29, endpoint 124303934 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨4650888466, 4831838208⟩, 29, [], 29⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650888466 4831838208 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 504721 (mod 524288): B = 4651515154 (mod 4831838208), clock 29, endpoint 1118886149 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨4651515154, 4831838208⟩, 29, [], 29⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4651515154 4831838208 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 505164 (mod 524288): B = 4655597842 (mod 4831838208), clock 29, endpoint 373289402 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨4655597842, 4831838208⟩, 29, [], 29⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655597842 4831838208 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 505192 (mod 524288): B = 4655855890 (mod 4831838208), clock 29, endpoint 373310093 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨4655855890, 4831838208⟩, 29, [], 29⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655855890 4831838208 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 505213 (mod 524288): B = 4656049426 (mod 4831838208), clock 29, endpoint 41480624 + 43046721 z. -/
def route1354 : Chain :=
  ⟨⟨4656049426, 4831838208⟩, 29, [], 29⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4656049426 4831838208 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 505319 (mod 524288): B = 4657026322 (mod 4831838208), clock 29, endpoint 41489327 + 43046721 z. -/
def route1355 : Chain :=
  ⟨⟨4657026322, 4831838208⟩, 29, [], 29⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657026322 4831838208 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 505373 (mod 524288): B = 4657523986 (mod 4831838208), clock 29, endpoint 373443842 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨4657523986, 4831838208⟩, 29, [], 29⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657523986 4831838208 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 505629 (mod 524288): B = 4659883282 (mod 4831838208), clock 29, endpoint 373633013 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨4659883282, 4831838208⟩, 29, [], 29⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659883282 4831838208 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 505728 (mod 524288): B = 4660795666 (mod 4831838208), clock 29, endpoint 124568723 + 129140163 z. -/
def route1358 : Chain :=
  ⟨⟨4660795666, 4831838208⟩, 29, [], 29⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4660795666 4831838208 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 505973 (mod 524288): B = 4663053586 (mod 4831838208), clock 29, endpoint 3364984883 + 3486784401 z. -/
def route1359 : Chain :=
  ⟨⟨4663053586, 4831838208⟩, 29, [], 29⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663053586 4831838208 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 506258 (mod 524288): B = 4665680146 (mod 4831838208), clock 29, endpoint 374097809 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨4665680146, 4831838208⟩, 29, [], 29⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665680146 4831838208 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 506282 (mod 524288): B = 4665901330 (mod 4831838208), clock 29, endpoint 1122346631 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨4665901330, 4831838208⟩, 29, [], 29⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665901330 4831838208 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 506746 (mod 524288): B = 4670177554 (mod 4831838208), clock 29, endpoint 124819472 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨4670177554, 4831838208⟩, 29, [], 29⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670177554 4831838208 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 506761 (mod 524288): B = 4670315794 (mod 4831838208), clock 29, endpoint 374469500 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨4670315794, 4831838208⟩, 29, [], 29⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670315794 4831838208 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 506895 (mod 524288): B = 4671550738 (mod 4831838208), clock 29, endpoint 124856174 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨4671550738, 4831838208⟩, 29, [], 29⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671550738 4831838208 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 507171 (mod 524288): B = 4674094354 (mod 4831838208), clock 29, endpoint 374772467 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨4674094354, 4831838208⟩, 29, [], 29⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4674094354 4831838208 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 507332 (mod 524288): B = 4675578130 (mod 4831838208), clock 29, endpoint 1124674310 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨4675578130, 4831838208⟩, 29, [], 29⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675578130 4831838208 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 507333 (mod 524288): B = 4675587346 (mod 4831838208), clock 29, endpoint 374892176 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨4675587346, 4831838208⟩, 29, [], 29⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675587346 4831838208 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 507437 (mod 524288): B = 4676545810 (mod 4831838208), clock 29, endpoint 374969027 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨4676545810, 4831838208⟩, 29, [], 29⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676545810 4831838208 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 507536 (mod 524288): B = 4677458194 (mod 4831838208), clock 29, endpoint 125014061 + 129140163 z. -/
def route1369 : Chain :=
  ⟨⟨4677458194, 4831838208⟩, 29, [], 29⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677458194 4831838208 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 507925 (mod 524288): B = 4681043218 (mod 4831838208), clock 29, endpoint 41703293 + 43046721 z. -/
def route1370 : Chain :=
  ⟨⟨4681043218, 4831838208⟩, 29, [], 29⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681043218 4831838208 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 508180 (mod 524288): B = 4683393298 (mod 4831838208), clock 29, endpoint 375518063 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨4683393298, 4831838208⟩, 29, [], 29⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4683393298 4831838208 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 508341 (mod 524288): B = 4684877074 (mod 4831838208), clock 29, endpoint 375637034 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨4684877074, 4831838208⟩, 29, [], 29⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684877074 4831838208 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 508373 (mod 524288): B = 4685171986 (mod 4831838208), clock 29, endpoint 41740076 + 43046721 z. -/
def route1373 : Chain :=
  ⟨⟨4685171986, 4831838208⟩, 29, [], 29⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685171986 4831838208 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 508404 (mod 524288): B = 4685457682 (mod 4831838208), clock 29, endpoint 1127050760 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨4685457682, 4831838208⟩, 29, [], 29⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685457682 4831838208 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 508512 (mod 524288): B = 4686453010 (mod 4831838208), clock 29, endpoint 375763394 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨4686453010, 4831838208⟩, 29, [], 29⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686453010 4831838208 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 508959 (mod 524288): B = 4690572562 (mod 4831838208), clock 29, endpoint 41788190 + 43046721 z. -/
def route1376 : Chain :=
  ⟨⟨4690572562, 4831838208⟩, 29, [], 29⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4690572562 4831838208 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 508978 (mod 524288): B = 4690747666 (mod 4831838208), clock 29, endpoint 1128323225 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨4690747666, 4831838208⟩, 29, [], 29⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4690747666 4831838208 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 509150 (mod 524288): B = 4692332818 (mod 4831838208), clock 29, endpoint 376234841 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨4692332818, 4831838208⟩, 29, [], 29⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4692332818 4831838208 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 509274 (mod 524288): B = 4693475602 (mod 4831838208), clock 29, endpoint 376326470 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨4693475602, 4831838208⟩, 29, [], 29⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693475602 4831838208 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 509290 (mod 524288): B = 4693623058 (mod 4831838208), clock 29, endpoint 376338293 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨4693623058, 4831838208⟩, 29, [], 29⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693623058 4831838208 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 509314 (mod 524288): B = 4693844242 (mod 4831838208), clock 29, endpoint 125452010 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨4693844242, 4831838208⟩, 29, [], 29⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693844242 4831838208 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 509331 (mod 524288): B = 4694000914 (mod 4831838208), clock 29, endpoint 376368590 + 387420489 z. -/
def route1382 : Chain :=
  ⟨⟨4694000914, 4831838208⟩, 29, [], 29⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694000914 4831838208 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 509406 (mod 524288): B = 4694692114 (mod 4831838208), clock 29, endpoint 1129272032 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨4694692114, 4831838208⟩, 29, [], 29⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694692114 4831838208 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 509485 (mod 524288): B = 4695420178 (mod 4831838208), clock 29, endpoint 125494130 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨4695420178, 4831838208⟩, 29, [], 29⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695420178 4831838208 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 509607 (mod 524288): B = 4696544530 (mod 4831838208), clock 29, endpoint 125524181 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨4696544530, 4831838208⟩, 29, [], 29⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696544530 4831838208 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 510092 (mod 524288): B = 4701014290 (mod 4831838208), clock 29, endpoint 376930928 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨4701014290, 4831838208⟩, 29, [], 29⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701014290 4831838208 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 510226 (mod 524288): B = 4702249234 (mod 4831838208), clock 29, endpoint 3393269516 + 3486784401 z. -/
def route1387 : Chain :=
  ⟨⟨4702249234, 4831838208⟩, 29, [], 29⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702249234 4831838208 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 510301 (mod 524288): B = 4702940434 (mod 4831838208), clock 29, endpoint 377085368 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨4702940434, 4831838208⟩, 29, [], 29⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702940434 4831838208 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 510329 (mod 524288): B = 4703198482 (mod 4831838208), clock 29, endpoint 1131318173 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨4703198482, 4831838208⟩, 29, [], 29⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4703198482 4831838208 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 510590 (mod 524288): B = 4705603858 (mod 4831838208), clock 29, endpoint 125766308 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨4705603858, 4831838208⟩, 29, [], 29⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705603858 4831838208 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 510761 (mod 524288): B = 4707179794 (mod 4831838208), clock 29, endpoint 125808428 + 129140163 z. -/
def route1391 : Chain :=
  ⟨⟨4707179794, 4831838208⟩, 29, [], 29⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4707179794 4831838208 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 511234 (mod 524288): B = 4711538962 (mod 4831838208), clock 29, endpoint 377774804 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨4711538962, 4831838208⟩, 29, [], 29⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4711538962 4831838208 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 511456 (mod 524288): B = 4713584914 (mod 4831838208), clock 29, endpoint 125979617 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨4713584914, 4831838208⟩, 29, [], 29⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4713584914 4831838208 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 512200 (mod 524288): B = 4720441618 (mod 4831838208), clock 29, endpoint 1135465877 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨4720441618, 4831838208⟩, 29, [], 29⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720441618 4831838208 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 512257 (mod 524288): B = 4720966930 (mod 4831838208), clock 29, endpoint 1135592237 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨4720966930, 4831838208⟩, 29, [], 29⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720966930 4831838208 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 512308 (mod 524288): B = 4721436946 (mod 4831838208), clock 29, endpoint 1135705295 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨4721436946, 4831838208⟩, 29, [], 29⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721436946 4831838208 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 512452 (mod 524288): B = 4722764050 (mod 4831838208), clock 29, endpoint 378674840 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨4722764050, 4831838208⟩, 29, [], 29⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722764050 4831838208 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 512569 (mod 524288): B = 4723842322 (mod 4831838208), clock 29, endpoint 126253766 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨4723842322, 4831838208⟩, 29, [], 29⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723842322 4831838208 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 512633 (mod 524288): B = 4724432146 (mod 4831838208), clock 29, endpoint 3409277303 + 3486784401 z. -/
def route1399 : Chain :=
  ⟨⟨4724432146, 4831838208⟩, 29, [], 29⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4724432146 4831838208 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 513108 (mod 524288): B = 4728809746 (mod 4831838208), clock 29, endpoint 379159589 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨4728809746, 4831838208⟩, 29, [], 29⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728809746 4831838208 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 513222 (mod 524288): B = 4729860370 (mod 4831838208), clock 29, endpoint 379243829 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨4729860370, 4831838208⟩, 29, [], 29⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729860370 4831838208 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 513286 (mod 524288): B = 4730450194 (mod 4831838208), clock 29, endpoint 379291121 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨4730450194, 4831838208⟩, 29, [], 29⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730450194 4831838208 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 513374 (mod 524288): B = 4731261202 (mod 4831838208), clock 29, endpoint 379356149 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨4731261202, 4831838208⟩, 29, [], 29⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731261202 4831838208 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 513427 (mod 524288): B = 4731749650 (mod 4831838208), clock 29, endpoint 1138185938 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨4731749650, 4831838208⟩, 29, [], 29⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731749650 4831838208 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 513473 (mod 524288): B = 4732173586 (mod 4831838208), clock 29, endpoint 126476435 + 129140163 z. -/
def route1405 : Chain :=
  ⟨⟨4732173586, 4831838208⟩, 29, [], 29⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732173586 4831838208 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 514223 (mod 524288): B = 4739085586 (mod 4831838208), clock 29, endpoint 14073464 + 14348907 z. -/
def route1406 : Chain :=
  ⟨⟨4739085586, 4831838208⟩, 29, [], 29⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739085586 4831838208 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 514469 (mod 524288): B = 4741352722 (mod 4831838208), clock 29, endpoint 126721766 + 129140163 z. -/
def route1407 : Chain :=
  ⟨⟨4741352722, 4831838208⟩, 29, [], 29⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741352722 4831838208 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 514575 (mod 524288): B = 4742329618 (mod 4831838208), clock 29, endpoint 126747875 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨4742329618, 4831838208⟩, 29, [], 29⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742329618 4831838208 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 514795 (mod 524288): B = 4744357138 (mod 4831838208), clock 29, endpoint 126802064 + 129140163 z. -/
def route1409 : Chain :=
  ⟨⟨4744357138, 4831838208⟩, 29, [], 29⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744357138 4831838208 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 515193 (mod 524288): B = 4748025106 (mod 4831838208), clock 29, endpoint 1142100872 + 1162261467 z. -/
def route1410 : Chain :=
  ⟨⟨4748025106, 4831838208⟩, 29, [], 29⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748025106 4831838208 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 515422 (mod 524288): B = 4750135570 (mod 4831838208), clock 29, endpoint 126956504 + 129140163 z. -/
def route1411 : Chain :=
  ⟨⟨4750135570, 4831838208⟩, 29, [], 29⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750135570 4831838208 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 515650 (mod 524288): B = 4752236818 (mod 4831838208), clock 29, endpoint 127012664 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨4752236818, 4831838208⟩, 29, [], 29⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752236818 4831838208 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 515691 (mod 524288): B = 4752614674 (mod 4831838208), clock 29, endpoint 1143204860 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨4752614674, 4831838208⟩, 29, [], 29⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752614674 4831838208 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 516265 (mod 524288): B = 4757904658 (mod 4831838208), clock 29, endpoint 381492443 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨4757904658, 4831838208⟩, 29, [], 29⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757904658 4831838208 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 516362 (mod 524288): B = 4758798610 (mod 4831838208), clock 29, endpoint 42396014 + 43046721 z. -/
def route1415 : Chain :=
  ⟨⟨4758798610, 4831838208⟩, 29, [], 29⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758798610 4831838208 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 516383 (mod 524288): B = 4758992146 (mod 4831838208), clock 29, endpoint 127193213 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨4758992146, 4831838208⟩, 29, [], 29⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758992146 4831838208 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 516599 (mod 524288): B = 4760982802 (mod 4831838208), clock 29, endpoint 381739250 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨4760982802, 4831838208⟩, 29, [], 29⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760982802 4831838208 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 517123 (mod 524288): B = 4765811986 (mod 4831838208), clock 29, endpoint 382126457 + 387420489 z. -/
def route1418 : Chain :=
  ⟨⟨4765811986, 4831838208⟩, 29, [], 29⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765811986 4831838208 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 517161 (mod 524288): B = 4766162194 (mod 4831838208), clock 29, endpoint 382154537 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨4766162194, 4831838208⟩, 29, [], 29⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766162194 4831838208 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 517190 (mod 524288): B = 4766429458 (mod 4831838208), clock 29, endpoint 382175966 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨4766429458, 4831838208⟩, 29, [], 29⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766429458 4831838208 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 517385 (mod 524288): B = 4768226578 (mod 4831838208), clock 29, endpoint 1146960182 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨4768226578, 4831838208⟩, 29, [], 29⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768226578 4831838208 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 517394 (mod 524288): B = 4768309522 (mod 4831838208), clock 29, endpoint 1146980132 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨4768309522, 4831838208⟩, 29, [], 29⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768309522 4831838208 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 517428 (mod 524288): B = 4768622866 (mod 4831838208), clock 29, endpoint 382351835 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨4768622866, 4831838208⟩, 29, [], 29⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768622866 4831838208 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 517452 (mod 524288): B = 4768844050 (mod 4831838208), clock 29, endpoint 1147108709 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨4768844050, 4831838208⟩, 29, [], 29⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768844050 4831838208 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 517602 (mod 524288): B = 4770226450 (mod 4831838208), clock 29, endpoint 127493471 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨4770226450, 4831838208⟩, 29, [], 29⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4770226450 4831838208 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 517661 (mod 524288): B = 4770770194 (mod 4831838208), clock 29, endpoint 1147572029 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨4770770194, 4831838208⟩, 29, [], 29⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4770770194 4831838208 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 518415 (mod 524288): B = 4777719058 (mod 4831838208), clock 29, endpoint 383081177 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨4777719058, 4831838208⟩, 29, [], 29⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777719058 4831838208 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 518533 (mod 524288): B = 4778806546 (mod 4831838208), clock 29, endpoint 127722791 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨4778806546, 4831838208⟩, 29, [], 29⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778806546 4831838208 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 518673 (mod 524288): B = 4780096786 (mod 4831838208), clock 29, endpoint 1149815468 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨4780096786, 4831838208⟩, 29, [], 29⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780096786 4831838208 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 518784 (mod 524288): B = 4781119762 (mod 4831838208), clock 29, endpoint 1150061537 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨4781119762, 4831838208⟩, 29, [], 29⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781119762 4831838208 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 518930 (mod 524288): B = 4782465298 (mod 4831838208), clock 29, endpoint 1150385195 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨4782465298, 4831838208⟩, 29, [], 29⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782465298 4831838208 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 519226 (mod 524288): B = 4785193234 (mod 4831838208), clock 29, endpoint 383680460 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨4785193234, 4831838208⟩, 29, [], 29⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785193234 4831838208 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 519380 (mod 524288): B = 4786612498 (mod 4831838208), clock 29, endpoint 127931420 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨4786612498, 4831838208⟩, 29, [], 29⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786612498 4831838208 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 519467 (mod 524288): B = 4787414290 (mod 4831838208), clock 29, endpoint 127952849 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨4787414290, 4831838208⟩, 29, [], 29⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4787414290 4831838208 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 519649 (mod 524288): B = 4789091602 (mod 4831838208), clock 29, endpoint 1151979104 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨4789091602, 4831838208⟩, 29, [], 29⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4789091602 4831838208 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 520234 (mod 524288): B = 4794482962 (mod 4831838208), clock 29, endpoint 384425318 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨4794482962, 4831838208⟩, 29, [], 29⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4794482962 4831838208 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 520301 (mod 524288): B = 4795100434 (mod 4831838208), clock 29, endpoint 384474827 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨4795100434, 4831838208⟩, 29, [], 29⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795100434 4831838208 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 520361 (mod 524288): B = 4795653394 (mod 4831838208), clock 29, endpoint 42724352 + 43046721 z. -/
def route1438 : Chain :=
  ⟨⟨4795653394, 4831838208⟩, 29, [], 29⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795653394 4831838208 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 520374 (mod 524288): B = 4795773202 (mod 4831838208), clock 29, endpoint 384528770 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨4795773202, 4831838208⟩, 29, [], 29⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795773202 4831838208 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 520390 (mod 524288): B = 4795920658 (mod 4831838208), clock 29, endpoint 128180198 + 129140163 z. -/
def route1440 : Chain :=
  ⟨⟨4795920658, 4831838208⟩, 29, [], 29⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795920658 4831838208 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 520443 (mod 524288): B = 4796409106 (mod 4831838208), clock 29, endpoint 384579758 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨4796409106, 4831838208⟩, 29, [], 29⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796409106 4831838208 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 520770 (mod 524288): B = 4799422738 (mod 4831838208), clock 29, endpoint 128273798 + 129140163 z. -/
def route1442 : Chain :=
  ⟨⟨4799422738, 4831838208⟩, 29, [], 29⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4799422738 4831838208 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 521177 (mod 524288): B = 4803173650 (mod 4831838208), clock 29, endpoint 3466099289 + 3486784401 z. -/
def route1443 : Chain :=
  ⟨⟨4803173650, 4831838208⟩, 29, [], 29⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803173650 4831838208 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 521195 (mod 524288): B = 4803339538 (mod 4831838208), clock 29, endpoint 385135445 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨4803339538, 4831838208⟩, 29, [], 29⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803339538 4831838208 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 521493 (mod 524288): B = 4806085906 (mod 4831838208), clock 29, endpoint 42817295 + 43046721 z. -/
def route1445 : Chain :=
  ⟨⟨4806085906, 4831838208⟩, 29, [], 29⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806085906 4831838208 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 521575 (mod 524288): B = 4806841618 (mod 4831838208), clock 29, endpoint 385416245 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨4806841618, 4831838208⟩, 29, [], 29⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806841618 4831838208 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 521725 (mod 524288): B = 4808224018 (mod 4831838208), clock 29, endpoint 128509031 + 129140163 z. -/
def route1447 : Chain :=
  ⟨⟨4808224018, 4831838208⟩, 29, [], 29⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808224018 4831838208 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 521796 (mod 524288): B = 4808878354 (mod 4831838208), clock 29, endpoint 1156738652 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨4808878354, 4831838208⟩, 29, [], 29⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808878354 4831838208 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 521909 (mod 524288): B = 4809919762 (mod 4831838208), clock 29, endpoint 3470967470 + 3486784401 z. -/
def route1449 : Chain :=
  ⟨⟨4809919762, 4831838208⟩, 29, [], 29⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4809919762 4831838208 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 522152 (mod 524288): B = 4812159250 (mod 4831838208), clock 29, endpoint 1157527847 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨4812159250, 4831838208⟩, 29, [], 29⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4812159250 4831838208 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 522175 (mod 524288): B = 4812371218 (mod 4831838208), clock 29, endpoint 385859612 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨4812371218, 4831838208⟩, 29, [], 29⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4812371218 4831838208 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 522260 (mod 524288): B = 4813154578 (mod 4831838208), clock 29, endpoint 1157767265 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨4813154578, 4831838208⟩, 29, [], 29⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4813154578 4831838208 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 522285 (mod 524288): B = 4813384978 (mod 4831838208), clock 29, endpoint 1157822687 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨4813384978, 4831838208⟩, 29, [], 29⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4813384978 4831838208 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 522434 (mod 524288): B = 4814758162 (mod 4831838208), clock 29, endpoint 128683667 + 129140163 z. -/
def route1454 : Chain :=
  ⟨⟨4814758162, 4831838208⟩, 29, [], 29⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814758162 4831838208 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 522464 (mod 524288): B = 4815034642 (mod 4831838208), clock 29, endpoint 128691056 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨4815034642, 4831838208⟩, 29, [], 29⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815034642 4831838208 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 522511 (mod 524288): B = 4815467794 (mod 4831838208), clock 29, endpoint 42900878 + 43046721 z. -/
def route1456 : Chain :=
  ⟨⟨4815467794, 4831838208⟩, 29, [], 29⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815467794 4831838208 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 522536 (mod 524288): B = 4815698194 (mod 4831838208), clock 29, endpoint 386126372 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨4815698194, 4831838208⟩, 29, [], 29⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815698194 4831838208 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 522578 (mod 524288): B = 4816085266 (mod 4831838208), clock 29, endpoint 128719136 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨4816085266, 4831838208⟩, 29, [], 29⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816085266 4831838208 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 522727 (mod 524288): B = 4817458450 (mod 4831838208), clock 29, endpoint 128755838 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨4817458450, 4831838208⟩, 29, [], 29⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817458450 4831838208 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 523098 (mod 524288): B = 4820877586 (mod 4831838208), clock 29, endpoint 386541659 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨4820877586, 4831838208⟩, 29, [], 29⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820877586 4831838208 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 523117 (mod 524288): B = 4821052690 (mod 4831838208), clock 29, endpoint 386555699 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨4821052690, 4831838208⟩, 29, [], 29⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821052690 4831838208 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 523322 (mod 524288): B = 4822941970 (mod 4831838208), clock 29, endpoint 1160121548 + 1162261467 z. -/
def route1462 : Chain :=
  ⟨⟨4822941970, 4831838208⟩, 29, [], 29⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822941970 4831838208 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 523325 (mod 524288): B = 4822969618 (mod 4831838208), clock 29, endpoint 42967712 + 43046721 z. -/
def route1463 : Chain :=
  ⟨⟨4822969618, 4831838208⟩, 29, [], 29⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822969618 4831838208 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 523497 (mod 524288): B = 4824554770 (mod 4831838208), clock 29, endpoint 386836499 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨4824554770, 4831838208⟩, 29, [], 29⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4824554770 4831838208 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 523592 (mod 524288): B = 4825430290 (mod 4831838208), clock 29, endpoint 1160720093 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨4825430290, 4831838208⟩, 29, [], 29⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4825430290 4831838208 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 523817 (mod 524288): B = 4827503890 (mod 4831838208), clock 29, endpoint 1161218882 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨4827503890, 4831838208⟩, 29, [], 29⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827503890 4831838208 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 523893 (mod 524288): B = 4828204306 (mod 4831838208), clock 29, endpoint 1161387362 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨4828204306, 4831838208⟩, 29, [], 29⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828204306 4831838208 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 524202 (mod 524288): B = 4831052050 (mod 4831838208), clock 29, endpoint 387357455 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨4831052050, 4831838208⟩, 29, [], 29⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831052050 4831838208 :=
  path (face J) hinv route1468 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth19B
