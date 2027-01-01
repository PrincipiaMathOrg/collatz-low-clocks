import Collatz.Community.Ledger.Paper206Prefix

/-! A separate budget interface for @svenullrich's Paper206Prefix.
The original source, public declarations and ownership are preserved.
Its private finite certificate data and auxiliary proofs are reproduced
with credit solely to expose individual ceilings to the sharper-growth
client. The original rise-row, lattice and physical authors retain credit.
No mathematical claim of novelty is made for copied helper proofs.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Paper206CertifiedBudget
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough Paper206Prefix
open Finset Fin.CommRing
set_option exponentiation.threshold 25000
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private theorem delta_bound : delta ≤ (24727:ℝ)/15601 := by
  have hp : (3:ℕ)^15601 ≤ 2^24727 := by decide
  have hpR : (3:ℝ)^15601 ≤ 2^24727 := by exact_mod_cast hp
  have hl := Real.log_le_log (by positivity) hpR
  rw [Real.log_pow, Real.log_pow] at hl
  unfold delta
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply (div_le_iff₀ h2).mpr
  norm_num at hl ⊢
  linarith

private def caps96 : Array ℕ := #[
  96000000000, 152156400231, 157760912764, 159100762773, 161025575285,
  161780462792, 163120312802, 180254150376, 262903788222, 265413563236,
  269678225758, 285057175825, 302191013399, 431052688935, 442921863988,
  467660214093, 488888789184, 527666239348, 713269277617, 753216652784,
  784974552919, 845980578174, 1140971604392, 1208412217172, 1265323504911,
  1356162617788, 1947144670221, 2037983783100, 2166260496131, 2478215434917,
  3287388500748, 3477086276531, 3994363053661, 5226464008730, 5532569322491,
  6442355938734, 8317330683945, 8807699185963, 10341640792271, 13242639766698,
  14027829369927, 16557962117829, 21088081661450, 22347090891626, 26461302096037,
  33588655150330, 35599341196095, 42242345298397, 53511817832211, 56716997307884,
  75481594384996, 86751066918810, 89956246394483, 128143353438904, 139412825972718,
  142618005448391, 220007544516401, 227282893083800, 234482196525888, 365192237612998,
  372391541055086, 385456848471278, 597031520928173, 620512670662164, 633577978078356,
  999269796231039, 1012335103647231, 1041354678353981, 1620536166271423, 1758709158964199,
  1787728733670949, 2804480892186430, 2833500466893180, 4462345688673836, 4491365263380586,
  7089953717133552, 7118973291840302, 11254558325171500, 11283577899878250, 17855231084994590,
  17884250659701340, 28316944747195732, 28345964321902482, 44927290544688333, 45356488798538597,
  71888333986376764, 72566295455034977, 115014857234577904, 116090736136657951, 183999463653044110,
  185711848044740768, 294346315403006537, 297462737376065685, 471467284603421332, 480336948890071199,
  761316052509761589, 774977492405615076, 1228310265669741939, 1255298192302031974, 1989600564133859665,
  2051465203530030181, 3251495422581056105, 3377708527322222991, 5353541359854920063, 5776051872649061016,
  9154825630087387459, 10260235073082879362, 16262087856683568873, 19023157939083007560, 30150992010749665274,
  47788191747311516777]
private def path96 : Array Row := #[
  (1, 0, 0), (2, 103, 109), (3, 98, 113), (4, 100, 118), (5, 100, 121),
  (6, 100, 125), (7, 100, 156), (2, 166, 174), (3, 169, 180), (4, 170, 189),
  (5, 193, 217), (5, 193, 217), (4, 268, 290), (4, 282, 303), (4, 297, 319),
  (4, 305, 326), (5, 370, 394), (4, 445, 469), (4, 472, 495), (4, 492, 513),
  (4, 528, 551), (4, 714, 738), (4, 757, 785), (4, 803, 828), (4, 852, 879),
  (3, 1244, 1268), (3, 1306, 1326), (3, 1371, 1390), (4, 1530, 1925), (3, 2122, 2141),
  (3, 2228, 2246), (3, 2577, 2597), (3, 3300, 3320), (3, 3499, 3519), (3, 4168, 4190),
  (3, 5266, 5289), (3, 5582, 5604), (3, 6650, 6671), (3, 8399, 8425), (3, 8903, 8929),
  (3, 10606, 10632), (3, 13393, 13417), (3, 14197, 14227), (3, 16910, 16935), (3, 21351, 21375),
  (3, 22633, 22660), (3, 26957, 26983), (3, 34035, 34064), (3, 36078, 36106), (3, 56800, 56828),
  (3, 56800, 56828), (3, 56800, 56828), (3, 90000, 90031), (3, 90000, 90031), (3, 90000, 90031),
  (3, 142634, 157048), (2, 144723, 144739), (3, 142634, 157048), (2, 235745, 235761), (2, 235745, 235761),
  (3, 234498, 258098), (2, 384012, 384028), (3, 385473, 424171), (3, 385473, 424171), (2, 647476, 647493),
  (2, 647476, 647493), (3, 633594, 697104), (2, 1039710, 1039730), (3, 1041371, 1275940), (3, 1041371, 1275940),
  (2, 1787745, 1787762), (2, 1787745, 1787762), (2, 2834057, 2834142), (2, 2834057, 2834142), (2, 4491844, 4491929),
  (2, 4491844, 4491929), (2, 7119356, 7119442), (2, 7119356, 7119442), (2, 11283836, 11283928), (2, 11283836, 11283928),
  (2, 17884335, 17884421), (2, 17884335, 17884421), (1, 0, 0), (2, 28370425, 29079687), (1, 0, 0),
  (2, 45380950, 46515475), (1, 0, 0), (2, 72590757, 74405526), (1, 0, 0), (2, 116115198, 119018080),
  (1, 0, 0), (2, 185774861, 191039410), (1, 0, 0), (2, 298576123, 312625532), (1, 0, 0),
  (2, 480399961, 503691338), (1, 0, 0), (2, 775040504, 821113661), (1, 0, 0), (2, 1255361203, 1361056495),
  (1, 0, 0), (2, 2051528212, 2267227934), (1, 0, 0), (2, 3377771532, 4099995021), (1, 0, 0),
  (2, 5776114871, 7665761795), (1, 0, 0), (2, 10260298059, 14980315545), (1, 0, 0), (1, 0, 0)]
private def caps81 : Array ℕ := #[
  81000000000, 128381962695, 132231587720, 133571437730, 136666175247,
  132741362735, 148120312802, 165254150376, 213975963083, 219410550609,
  220165438116, 218580475614, 287191013399, 348782001159, 354801551188,
  356141401197, 360406063719, 512666239348, 570747452093, 577351964624,
  581616627146, 585881289668, 928599874984, 937198641121, 941463303643,
  945727966165, 1498943363847, 1509386705990, 1513651368512, 1517916031034,
  2402549259674, 2449516184871, 2453780847393, 2639968848163, 3893128453317,
  3897393115839, 4232746554722, 5537382860087, 6206749887842, 6826980065396,
  8812512723559, 9886673802977, 10962589769904, 14032642907523, 15751432664590,
  17550947246990, 22351904429222, 25096133453002, 28051533940152, 35604154733691,
  39985108839197, 44779631433904, 56721810845480, 71517437343783, 78018880520503,
  89961059932079, 124179196397691, 130680639574411, 142622818985987, 207476026664984,
  222544830651908, 234487010063484, 353887971091625, 372396354592682, 385461662008874,
  597036334465769, 620517484199760, 633582791615952, 999274609768635, 1012339917184827,
  1041359491891577, 1620540979809019, 1758713972501795, 1787733547208545, 2804485705724026,
  2833505280430776, 4462350502211432, 4491370076918182, 7089958530671148, 7118978105377898,
  11254563138709096, 11283582713415846, 17855235898532186, 17884255473238936, 28316949560733328,
  28345969135440078, 44927298173964926, 45356493612076193, 71888341615653358, 72566300268572573,
  115014864863854498, 116090740950195547, 183999471282320704, 185711852858278364, 294346323032283130,
  297462742189603281, 471467292232697926, 480336953703608795, 761316060139038182, 774977497219152672,
  1228310273299018533, 1255298197115569570, 1989600571763136258, 2051465208343567777, 3251495430210332699,
  3377708532135760587, 5353541367484196657, 5776051877462598612, 9154825637716664053, 10260235077896416958,
  16262087864312845467, 19023157943896545156, 30150992018378941868, 47788191759403634099]
private def path81 : Array Row := #[
  (1, 0, 0), (2, 85, 91), (3, 82, 95), (4, 85, 102), (5, 82, 97),
  (6, 100, 125), (7, 100, 156), (3, 134, 144), (6, 136, 157), (5, 133, 158),
  (6, 136, 157), (5, 193, 217), (2, 220, 226), (3, 223, 238), (4, 219, 242),
  (5, 229, 251), (5, 370, 394), (3, 358, 372), (4, 363, 385), (4, 363, 385),
  (5, 370, 394), (1, 0, 0), (4, 598, 622), (4, 598, 622), (4, 598, 622),
  (1, 0, 0), (4, 960, 985), (4, 960, 985), (4, 960, 985), (3, 1510, 1532),
  (3, 1585, 1605), (3, 1585, 1605), (4, 1530, 1925), (3, 2455, 2473), (3, 2455, 2473),
  (3, 2705, 2728), (4, 2660, 4960), (3, 3932, 3953), (3, 4419, 4440), (3, 5582, 5604),
  (3, 6273, 6296), (3, 7050, 7075), (3, 8903, 8929), (3, 10005, 10031), (3, 11243, 11268),
  (3, 14197, 14227), (3, 15952, 15980), (3, 17925, 17956), (3, 22633, 22660), (3, 25431, 25458),
  (3, 28575, 28602), (3, 36078, 36106), (2, 45695, 45712), (3, 56800, 56828), (3, 56800, 56828),
  (3, 90000, 90031), (3, 90000, 90031), (3, 90000, 90031), (2, 131267, 131286), (3, 142634, 157048),
  (3, 142634, 157048), (2, 224519, 224536), (2, 235745, 235761), (3, 234498, 258098), (2, 384012, 384028),
  (3, 385473, 424171), (3, 385473, 424171), (2, 647476, 647493), (2, 647476, 647493), (3, 633594, 697104),
  (2, 1039710, 1039730), (3, 1041371, 1275940), (3, 1041371, 1275940), (2, 1787745, 1787762), (2, 1787745, 1787762),
  (2, 2834057, 2834142), (2, 2834057, 2834142), (2, 4491844, 4491929), (2, 4491844, 4491929), (2, 7119356, 7119442),
  (2, 7119356, 7119442), (2, 11283836, 11283928), (2, 11283836, 11283928), (2, 17884335, 17884421), (2, 17884335, 17884421),
  (1, 0, 0), (2, 28370425, 29079687), (1, 0, 0), (2, 45380950, 46515475), (1, 0, 0),
  (2, 72590757, 74405526), (1, 0, 0), (2, 116115198, 119018080), (1, 0, 0), (2, 185774861, 191039410),
  (1, 0, 0), (2, 298576123, 312625532), (1, 0, 0), (2, 480399961, 503691338), (1, 0, 0),
  (2, 775040504, 821113661), (1, 0, 0), (2, 1255361203, 1361056495), (1, 0, 0), (2, 2051528212, 2267227934),
  (1, 0, 0), (2, 3377771532, 4099995021), (1, 0, 0), (2, 5776114871, 7665761795), (1, 0, 0),
  (2, 10260298059, 14980315545), (1, 0, 0), (1, 0, 0)]
private def caps76 : Array ℕ := #[
  76000000000, 120457150183, 123136850203, 123891737711, 125231587720,
  127741362735, 130836100251, 131006025256, 204296263063, 209145888087,
  211070700599, 213580475614, 216675213130, 216845138135, 343691412773,
  347046663680, 353066213709, 354406063718, 358670726240, 567672264605,
  569012114614, 575616627145, 579881289667, 584145952189, 925849430151,
  935463303642, 939727966164, 943992628686, 1496192919013, 1507651368511,
  1511916031033, 1516180693555, 2400813922195, 2447780847392, 2452045509914,
  2638233510684, 3891393115838, 3895657778360, 4231011217243, 5535647522608,
  6205014550363, 6825244727917, 8810777386080, 9884938465498, 10960854432425,
  14030907570044, 15749697327111, 17549211909511, 22350169091743, 25094398115523,
  28049798602673, 35602419396212, 39983373501718, 44777896096425, 56720075508001,
  71515702006304, 78017145183024, 89959324594600, 124177461060212, 130678904236932,
  142621083648508, 207474291327505, 222543095314429, 234485274726005, 353886235754146,
  372394619255203, 385459926671395, 597034599128290, 620515748862281, 633581056278473,
  999272874431156, 1012338181847348, 1041357756554098, 1620539244471540, 1758712237164316,
  1787731811871066, 2804483970386547, 2833503545093297, 4462348766873953, 4491368341580703,
  7089956795333669, 7118976370040419, 11254561403371617, 11283580978078367, 17855234163194707,
  17884253737901457, 28316947825395849, 28345967400102599, 44927295423520093, 45356491876738714,
  71888338865208524, 72566298533235094, 115014862113409665, 116090739214858068, 183999468531875870,
  185711851122940885, 294346320281838297, 297462740454265802, 471467289482253092, 480336951968271316,
  761316057388593349, 774977495483815193, 1228310270548573699, 1255298195380232091, 1989600569012691425,
  2051465206608230298, 3251495427459887865, 3377708530400423108, 5353541364733751824, 5776051875727261133,
  9154825634966219220, 10260235076161079479, 16262087861562400634, 19023157942161207677, 30150992015628497035,
  47788191755044282174]
private def path76 : Array Row := #[
  (1, 0, 0), (2, 76, 84), (3, 76, 87), (4, 76, 91), (5, 82, 97),
  (6, 79, 104), (7, 80, 106), (5, 125, 146), (5, 128, 152), (6, 136, 157),
  (6, 136, 157), (6, 136, 157), (6, 136, 157), (1, 0, 0), (2, 220, 226),
  (3, 223, 238), (4, 219, 242), (5, 229, 251), (3, 358, 372), (3, 358, 372),
  (4, 363, 385), (4, 363, 385), (5, 370, 394), (1, 0, 0), (4, 598, 622),
  (4, 598, 622), (4, 598, 622), (1, 0, 0), (4, 960, 985), (4, 960, 985),
  (4, 960, 985), (3, 1510, 1532), (3, 1585, 1605), (3, 1585, 1605), (4, 1530, 1925),
  (3, 2455, 2473), (3, 2455, 2473), (3, 2705, 2728), (4, 2660, 4960), (3, 3932, 3953),
  (3, 4419, 4440), (3, 5582, 5604), (3, 6273, 6296), (3, 7050, 7075), (3, 8903, 8929),
  (3, 10005, 10031), (3, 11243, 11268), (3, 14197, 14227), (3, 15952, 15980), (3, 17925, 17956),
  (3, 22633, 22660), (3, 25431, 25458), (3, 28575, 28602), (3, 36078, 36106), (2, 45695, 45712),
  (3, 56800, 56828), (3, 56800, 56828), (3, 90000, 90031), (3, 90000, 90031), (3, 90000, 90031),
  (2, 131267, 131286), (3, 142634, 157048), (3, 142634, 157048), (2, 224519, 224536), (2, 235745, 235761),
  (3, 234498, 258098), (2, 384012, 384028), (3, 385473, 424171), (3, 385473, 424171), (2, 647476, 647493),
  (2, 647476, 647493), (3, 633594, 697104), (2, 1039710, 1039730), (3, 1041371, 1275940), (3, 1041371, 1275940),
  (2, 1787745, 1787762), (2, 1787745, 1787762), (2, 2834057, 2834142), (2, 2834057, 2834142), (2, 4491844, 4491929),
  (2, 4491844, 4491929), (2, 7119356, 7119442), (2, 7119356, 7119442), (2, 11283836, 11283928), (2, 11283836, 11283928),
  (2, 17884335, 17884421), (2, 17884335, 17884421), (1, 0, 0), (2, 28370425, 29079687), (1, 0, 0),
  (2, 45380950, 46515475), (1, 0, 0), (2, 72590757, 74405526), (1, 0, 0), (2, 116115198, 119018080),
  (1, 0, 0), (2, 185774861, 191039410), (1, 0, 0), (2, 298576123, 312625532), (1, 0, 0),
  (2, 480399961, 503691338), (1, 0, 0), (2, 775040504, 821113661), (1, 0, 0), (2, 1255361203, 1361056495),
  (1, 0, 0), (2, 2051528212, 2267227934), (1, 0, 0), (2, 3377771532, 4099995021), (1, 0, 0),
  (2, 5776114871, 7665761795), (1, 0, 0), (2, 10260298059, 14980315545), (1, 0, 0), (1, 0, 0)]
private def caps345 : Array ℕ := #[
  345000000000, 546812063330, 554756425872, 559606050896, 555681238384,
  570475225949, 891204602272, 900733927316, 896809114804, 930321902446,
  1438239279539, 1447768604582, 1468997179673, 1502509967315, 2336251458246,
  2362159733357, 2395672520999, 2624562784444, 3805772001803, 3839284789445,
  4217340491003, 5521976796368, 6148641561448, 6811574001677, 8797106659840,
  9828565476583, 10947183706185, 14017236843804, 15693324338196, 17535541183271,
  22336498365503, 25038025126608, 28036127876433, 35588748669972, 39927000512803,
  44764225370185, 56706404781761, 71502031280064, 78003474456784, 89945653868360,
  124163790333972, 130665233510692, 142607412922268, 207460620601265, 222529424588189,
  234471603999765, 353872565027906, 372380948528963, 385446255945155, 597020928402050,
  620502078136041, 633567385552233, 999259203704916, 1012324511121108, 1041344085827858,
  1620525573745300, 1758698566438076, 1787718141144826, 2804470299660307, 2833489874367057,
  4462335096147713, 4491354670854463, 7089943124607429, 7118962699314179, 11254547732645377,
  11283567307352127, 17855220492468467, 17884240067175217, 28316934154669609, 28345953729376359,
  44927273755931622, 45356478206012474, 71888317197620053, 72566284862508854, 115014840445821194,
  116090725544131828, 183999446864287399, 185711837452214645, 294346298614249826, 297462726783539562,
  471467267814664621, 480336938297545076, 761316035721004878, 774977481813088953, 1228310248880985228,
  1255298181709505851, 1989600547345102954, 2051465192937504058, 3251495405792299394, 3377708516729696868,
  5353541343066163353, 5776051862056534893, 9154825613298630748, 10260235062490353239, 16262087839894812163,
  19023157928490481437, 30150991993960908564, 47788191720701966930]
private def path345 : Array Row := #[
  (1, 0, 0), (2, 354, 362), (3, 358, 372), (4, 345, 367), (5, 370, 394),
  (2, 570, 577), (4, 564, 590), (4, 564, 590), (4, 598, 622), (2, 918, 929),
  (3, 931, 947), (4, 960, 985), (4, 960, 985), (2, 1478, 1486), (3, 1510, 1532),
  (3, 1510, 1532), (4, 1530, 1925), (3, 2455, 2473), (3, 2455, 2473), (3, 2705, 2728),
  (4, 2660, 4960), (3, 3932, 3953), (3, 4419, 4440), (3, 5582, 5604), (3, 6273, 6296),
  (3, 7050, 7075), (3, 8903, 8929), (3, 10005, 10031), (3, 11243, 11268), (3, 14197, 14227),
  (3, 15952, 15980), (3, 17925, 17956), (3, 22633, 22660), (3, 25431, 25458), (3, 28575, 28602),
  (3, 36078, 36106), (2, 45695, 45712), (3, 56800, 56828), (3, 56800, 56828), (3, 90000, 90031),
  (3, 90000, 90031), (3, 90000, 90031), (2, 131267, 131286), (3, 142634, 157048), (3, 142634, 157048),
  (2, 224519, 224536), (2, 235745, 235761), (3, 234498, 258098), (2, 384012, 384028), (3, 385473, 424171),
  (3, 385473, 424171), (2, 647476, 647493), (2, 647476, 647493), (3, 633594, 697104), (2, 1039710, 1039730),
  (3, 1041371, 1275940), (3, 1041371, 1275940), (2, 1787745, 1787762), (2, 1787745, 1787762), (2, 2834057, 2834142),
  (2, 2834057, 2834142), (2, 4491844, 4491929), (2, 4491844, 4491929), (2, 7119356, 7119442), (2, 7119356, 7119442),
  (2, 11283836, 11283928), (2, 11283836, 11283928), (2, 17884335, 17884421), (2, 17884335, 17884421), (1, 0, 0),
  (2, 28370425, 29079687), (1, 0, 0), (2, 45380950, 46515475), (1, 0, 0), (2, 72590757, 74405526),
  (1, 0, 0), (2, 116115198, 119018080), (1, 0, 0), (2, 185774861, 191039410), (1, 0, 0),
  (2, 298576123, 312625532), (1, 0, 0), (2, 480399961, 503691338), (1, 0, 0), (2, 775040504, 821113661),
  (1, 0, 0), (2, 1255361203, 1361056495), (1, 0, 0), (2, 2051528212, 2267227934), (1, 0, 0),
  (2, 3377771532, 4099995021), (1, 0, 0), (2, 5776114871, 7665761795), (1, 0, 0), (2, 10260298059, 14980315545),
  (1, 0, 0), (1, 0, 0)]
private theorem log_run {a e x y : ℕ} (r : ThreeRiseArithmetic.Run a e x y)
    (floor : 2^71 ≤ x) :
    Real.logb 2 ((y:ℝ)+1) + 1 ≤ Real.logb 2 ((x:ℝ)+1) +
      ((24727:ℝ)/15601-1)*a + 1/7000000000 := by
  have hr := rat_growth r
  have hrR : 2*((y:ℝ)+1) ≤ ((3:ℝ)/2)^a*((x:ℝ)+1)+1 := by
    have hc := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hc
    exact hc
  have hpow : (1:ℝ) ≤ ((3:ℝ)/2)^a := one_le_pow₀ (by norm_num)
  have hx : (2:ℝ)^71 ≤ (x:ℝ)+1 := by
    have hx' : (2:ℝ)^71 ≤ x := by exact_mod_cast floor
    linarith
  have hbig : (2:ℝ)^71 ≤ (3/2:ℝ)^a*((x:ℝ)+1) := by
    calc
      _ ≤ (x:ℝ)+1 := hx
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hpow
  have herr : (1:ℝ) ≤ (3/2:ℝ)^a*((x:ℝ)+1)*(1/2^71) := by
    norm_num at hbig ⊢
    linarith
  have hlog := Real.log_le_log (show (0:ℝ)<2*((y:ℝ)+1) by positivity)
    (hrR.trans (show (3/2:ℝ)^a*((x:ℝ)+1)+1 ≤
      (3/2:ℝ)^a*((x:ℝ)+1)*(1+1/2^71) by linarith))
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hlog
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^71 by positivity)
  have h2 := log_two_coarse.le
  have hd := delta_bound
  unfold delta at hd
  have h2p : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h3 := (div_le_iff₀ h2p).mp hd
  unfold Real.logb
  field_simp [ne_of_gt h2p]
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg a)]

private theorem rows_of_riseRows (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (raw : RiseRows w) (s : Fin (heavy w).card) : Rows w s grid206 := by
  have step (j : ℕ) : height w s (j+1) + 1 ≤ height w s j +
      ((24727:ℝ)/15601-1)*rise w s j + 1/7000000000 := by
    have hf : 2^71 ≤ endpoint w (phase w s j) := by
      by_contra! hx
      exact endpoint_not_reachesOne w ha hd hi hne _ (verified _ (BinaryAlphabet.phaseHeight_pos w hd _) hx)
    have h := log_run (actual_run w ha hd hi (phase w s j)) hf
    simpa [height,actualClock,rise,at_succ] using h
  have window (j r : ℕ) : height w s (j+r) + r ≤ height w s j +
      ((24727:ℝ)/15601-1)*((∑ i ∈ range r, rise w s (j+i) : ℕ):ℝ) + r/7000000000 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_succ,← Nat.add_assoc]
      linarith [step (j+r)]
  intro R hR j hN
  have hsum : ((∑ i ∈ range R.1, rise w s (j+i) : ℕ):ℝ) ≤ (R.2.2:ℝ) := by exact_mod_cast raw R hR s j hN
  have hall : grid206.all (fun R => decide (R.1 ≤ 7)) = true := by decide
  have h7N : R.1 ≤ 7 := by simpa using (List.all_eq_true.mp hall R hR)
  have h7 : (R.1:ℝ) ≤ 7 := by exact_mod_cast h7N
  have h := window j R.1
  norm_num [den,num,scale]
  linarith


private theorem lattice45 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ ((169/2^96 : ℚ) : ℝ)) : 1721039188200292347893905 ≤ k := by
  exact rational_lattice_step 49373105075258054570781 31150961018190238869556 2727782575569043909543559 1721039188200292347893905
    ((13/10^6)/2^71 : ℚ) (169/2^96 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by right; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc

private theorem lattice43 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ ((169/2^81 : ℚ) : ℝ)) : 7736332199829210068325 ≤ k := by
  exact rational_lattice_step 325919355854421968365 205632218873398596256 12261796429850908150604 7736332199829210068325
    ((29/100)/2^71 : ℚ) (169/2^81 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by right; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc

private theorem lattice42 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ ((169/2^76 : ℚ) : ℝ)) : 205632218873398596256 ≤ k := by
  exact rational_lattice_step 202780263237295321099 127940101513462006853 325919355854421968365 205632218873398596256
    (11/2^71 : ℚ) (169/2^76 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by left; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc

private theorem lattice40 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ (((157/10)/2^71 : ℚ) : ℝ)) : 77692117359936589403 ≤ k := by
  exact rational_lattice_step 79641170620168673833 50247984153525417450 123139092617126647266 77692117359936589403
    ((228/10)/2^71 : ℚ) ((157/10)/2^71 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by left; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc

private theorem lattice35 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ ((globalCap (2^71-1) 169 : ℚ) : ℝ)) : 4242721909926539673 ≤ k := by
  exact rational_lattice_step 630118245525664765 397560349370386783 6724555128221608268 4242721909926539673
    (500/2^71 : ℚ) (globalCap (2^71-1) 169 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by right; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc

private theorem lattice37 {k p : ℕ} (hk : 0 < k)
    (hp : 0 ≤ (p:ℝ)*Real.log 2-k*Real.log 3)
    (hc : (p:ℝ)*Real.log 2-k*Real.log 3 ≤ ((windowCap (2^71-1) 169 80 100 150 : ℚ) : ℝ)) : 22803850947114245497 ≤ k := by
  exact rational_lattice_step 7354673373747273033 4640282259296926456 36143248623210700400 22803850947114245497
    (90/2^71 : ℚ) (windowCap (2^71-1) 169 80 100 150 : ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by right; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [globalCap, windowCap, prefixCap]) hk hp hc


private theorem end_lt_of_low (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (s : Fin (heavy w).card) (rows : Rows w s grid206) (hlow : endpoint w s < 2^81)
    (l : ℕ) (hl : l ≤ 144) :
    actualClock w (s + (l : Fin (heavy w).card)) ≤ (1585/1000:ℝ)^31 * Uniform169.H := by
  have h0 : height w s 0 ≤ 81 := by
    simpa [height,phase] using clock_le_nat w s (H:=81) (by omega)
  have hp := prefix81 w ha hd hi s rows h0
  have hone : (1:ℝ) ≤ (1585/1000:ℝ)^31 := by norm_num
  by_cases h : l < 114
  · exact (hp l h).le.trans (by nlinarith [show (0:ℝ) ≤ Uniform169.H by norm_num [Uniform169.H]])
  · obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le (show 113 ≤ l by omega)
    have hd31 : d ≤ 31 := by omega
    have hiter := clock_iter w ha hd hi (s+(113:Fin (heavy w).card)) d
    have hl' : s+(l:Fin (heavy w).card) = s+113+(d:Fin (heavy w).card) := by
      rw [hd']; push_cast; abel
    rw [hl']
    apply hiter.trans
    apply mul_le_mul
    · exact pow_le_pow_right₀ (by norm_num) hd31
    · simpa [height,phase] using (hp 113 (by omega)).le
    · exact (actualClock_pos w hd _).le
    · positivity

private theorem high_mass (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hm : (heavy w).card ≤ 169) (hv : CycleHeightGap.LowConverges (2^71-1))
    (rows : ∀ s, Rows w s grid206) (hk : 22803850947114245497 ≤ w.length) :
    (w.sum:ℝ)*Real.log 2-w.length*Real.log 3 ≤ (((157/10)/2^71 : ℚ):ℝ) := by
  classical
  let m := (heavy w).card
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (actualClock w) Finset.univ_nonempty
  have hz' (i : Fin m) : actualClock w i ≤ actualClock w z := hz i (by simp)
  have hK := actual_period_le_clock w ha hd hi (Finset.card_pos.mp (Nat.pos_of_ne_zero (NeZero.ne m)))
  have hsum : (w.length:ℝ) ≤ (m:ℝ)*actualClock w z := by
    refine hK.trans ((sum_le_sum (fun i _ => hz' i)).trans_eq ?_)
    simp [m]
  have hmR : (m:ℝ) ≤ 169 := by exact_mod_cast hm
  have hmax := hsum.trans (mul_le_mul_of_nonneg_right hmR (actualClock_pos w hd z).le)
  have hlarge : (1585/1000:ℝ)^31 * Uniform169.H < actualClock w z := by
    have hkR : (22803850947114245497:ℝ) ≤ w.length := by exact_mod_cast hk
    norm_num [Uniform169.H] at ⊢
    linarith
  let o : Fin m := z - 144
  have hHigh (j : ℕ) (hj : j < min m 145) : 2^81 ≤ endpoint w (o+(j:Fin m)) := by
    by_contra! hsmall
    have hj' : j ≤ 144 := by omega
    have h := end_lt_of_low w ha hd hi (o+(j:Fin m)) (rows _) hsmall (144-j) (by omega)
    have he : o+(j:Fin m)+((144-j:ℕ):Fin m) = z := by
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hj']
      dsimp [o]; abel
    rw [he] at h
    exact (not_le_of_gt hlarge) h
  have hcost (j : ℕ) (hj : j < min m 145) :
      actualCost w (o+(j:Fin m)) ≤ 1/(2:ℝ)^81 := by
    refine (actual_cost_le_inverse w hd _).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast hHigh j hj
  have hhead : (∑ j ∈ range (min m 145), actualCost w (o+(j:Fin m))) ≤ 145/(2:ℝ)^81 := by
    apply (sum_le_sum (fun j hj => hcost j (mem_range.mp hj))).trans
    simp only [sum_const,card_range,nsmul_eq_mul]
    have hle : ((min m 145:ℕ):ℝ) ≤ 145 := by exact_mod_cast min_le_right m 145
    linarith
  have ht := actual_prefix_cost w ha hd hi hne (B:=2^71-1) (by norm_num) hv
    (o+((min m 145:ℕ):Fin m)) (m-min m 145)
  have hrem : m-min m 145 ≤ 24 := by change m ≤ 169 at hm; omega
  have hremR : (prefixCap (2^71-1) (m-min m 145):ℝ) ≤ (prefixCap (2^71-1) 24:ℝ) := by
    exact_mod_cast prefixCap_mono (B:=2^71-1) (by norm_num) hrem
  rw [defect_eq_sum_cost w ha hd hi]
  change (∑ i, actualCost w i) ≤ _
  rw [cyclic_sum_split (actualCost w) o (min_le_left m 145)]
  apply (add_le_add hhead (ht.trans hremR)).trans
  norm_num [prefixCap]


/-! Individual certified prefix ceilings, exposed for sharper actual growth
clients. All original private certificate arrays and proofs are preserved. -/

def certifiedCaps345 (j : ℕ) : ℕ := caps345[j]?.getD 0

theorem certified_prefix345 (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (s : Fin (heavy w).card) (rows : Rows w s grid206) (start : height w s 0 ≤ 345) :
    ∀ j < 98, height w s j ≤ (certifiedCaps345 j:ℝ)/(scale:ℝ) := by
  let u := fun i : ℕ => caps345[i]?.getD 0
  let pick := fun i : ℕ => path345[i]?.getD (1,0,0)
  have init : (scale:ℝ) * height w s 0 ≤ u 0 := by
    change 1000000000 * height w s 0 ≤ (345000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 97, Valid grid206 u j (pick j) := by decide
  intro j hj
  have h := replay w ha hd hi s grid206 rows u pick 97 init cert j (by omega)
  change height w s j≤(u j:ℝ)/(scale:ℝ)
  exact (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).2
    (by simpa only [mul_comm] using h)

def certifiedCaps96 (j : ℕ) : ℕ := caps96[j]?.getD 0

theorem certified_prefix96 (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (s : Fin (heavy w).card) (rows : Rows w s grid206) (start : height w s 0 ≤ 96) :
    ∀ j < 111, height w s j ≤ (certifiedCaps96 j:ℝ)/(scale:ℝ) := by
  let u := fun i : ℕ => caps96[i]?.getD 0
  let pick := fun i : ℕ => path96[i]?.getD (1,0,0)
  have init : (scale:ℝ) * height w s 0 ≤ u 0 := by
    change 1000000000 * height w s 0 ≤ (96000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 110, Valid grid206 u j (pick j) := by decide
  intro j hj
  have h := replay w ha hd hi s grid206 rows u pick 110 init cert j (by omega)
  change height w s j≤(u j:ℝ)/(scale:ℝ)
  exact (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).2
    (by simpa only [mul_comm] using h)

def certifiedCaps81 (j : ℕ) : ℕ := caps81[j]?.getD 0

theorem certified_prefix81 (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (s : Fin (heavy w).card) (rows : Rows w s grid206) (start : height w s 0 ≤ 81) :
    ∀ j < 114, height w s j ≤ (certifiedCaps81 j:ℝ)/(scale:ℝ) := by
  let u := fun i : ℕ => caps81[i]?.getD 0
  let pick := fun i : ℕ => path81[i]?.getD (1,0,0)
  have init : (scale:ℝ) * height w s 0 ≤ u 0 := by
    change 1000000000 * height w s 0 ≤ (81000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 113, Valid grid206 u j (pick j) := by decide
  intro j hj
  have h := replay w ha hd hi s grid206 rows u pick 113 init cert j (by omega)
  change height w s j≤(u j:ℝ)/(scale:ℝ)
  exact (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).2
    (by simpa only [mul_comm] using h)

def certifiedCaps76 (j : ℕ) : ℕ := caps76[j]?.getD 0

theorem certified_prefix76 (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (s : Fin (heavy w).card) (rows : Rows w s grid206) (start : height w s 0 ≤ 76) :
    ∀ j < 116, height w s j ≤ (certifiedCaps76 j:ℝ)/(scale:ℝ) := by
  let u := fun i : ℕ => caps76[i]?.getD 0
  let pick := fun i : ℕ => path76[i]?.getD (1,0,0)
  have init : (scale:ℝ) * height w s 0 ≤ u 0 := by
    change 1000000000 * height w s 0 ≤ (76000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 115, Valid grid206 u j (pick j) := by decide
  intro j hj
  have h := replay w ha hd hi s grid206 rows u pick 115 init cert j (by omega)
  change height w s j≤(u j:ℝ)/(scale:ℝ)
  exact (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).2
    (by simpa only [mul_comm] using h)


/-- Four period bounds using the full certified prefixes, rather than one
coarse ceiling. The actual growth client supplies these, without a Growth
parameter in the170 theorem. -/
structure ClockPeriodBounds (w : List ℕ) [NeZero (heavy w).card] : Prop where

  bound345 : (heavy w).card≤169 → ∀ (s : Fin (heavy w).card),
    (∀ i,endpoint w s≤endpoint w i) → Rows w s grid206 →
    height w s 0≤345 → w.length<1721039188200292347893905

  bound96 : (heavy w).card≤169 → ∀ (s : Fin (heavy w).card),
    (∀ i,endpoint w s≤endpoint w i) → Rows w s grid206 →
    height w s 0≤96 → w.length<7736332199829210068325

  bound81 : (heavy w).card≤169 → ∀ (s : Fin (heavy w).card),
    (∀ i,endpoint w s≤endpoint w i) → Rows w s grid206 →
    height w s 0≤81 → w.length<205632218873398596256

  bound76 : (heavy w).card≤169 → ∀ (s : Fin (heavy w).card),
    (∀ i,endpoint w s≤endpoint w i) → Rows w s grid206 →
    height w s 0≤76 → w.length<77692117359936589403

/-- The existing170 conclusion from its four finite period budgets.
No original declaration is changed. -/
theorem at_least_170_of_clock_period_bounds
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ b ∈ w, 0 < b)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (table : RiseRows w) (bounds : ClockPeriodBounds w) :
    170 ≤ w.countP (fun b => decide (2 ≤ b)) := by
  classical
  have rows := rows_of_riseRows w ha hd hi hne verified table
  by_contra! hbad
  have hm : (heavy w).card ≤ 169 := by rw [card_heavy]; omega
  have hmR : ((heavy w).card:ℝ) ≤ 169 := by exact_mod_cast hm
  have hk : 0 < w.length := by
    have hh := List.countP_le_length (p:=fun b : ℕ => decide (2≤b)) (l:=w)
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    rw [card_heavy] at hc
    omega
  let L : ℝ := (w.sum:ℝ)*Real.log 2-w.length*Real.log 3
  have hp : 0 ≤ L := by
    dsimp [L]; rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg (fun i _ => actualCost_nonneg w hd i)
  have hsmall : w.length < 2^334 := by
    by_contra! hlarge
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc := HeavyExponentDefect.valleyCount_le_heavy w ha
    omega
  have hbr := hsmall.trans_le (show 2^334 ≤ Logs23.qBr' by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1:ℝ)/10^101 ≤ |L| at hlo
  rw [abs_of_nonneg hp] at hlo
  obtain ⟨s,_,hsmin⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hs : ∀ i, endpoint w s ≤ endpoint w i := fun i => hsmin i (by simp)
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change L ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hmR
  have start (R : ℕ) (gap : (169:ℝ)/2^R < L) : height w s 0 ≤ R := by
    have hLT : (endpoint w s:ℝ) < 2^R := by
      by_contra! hge
      have hlg := (div_lt_iff₀ (show (0:ℝ)<2^R by positivity)).mp gap
      linarith [mul_le_mul_of_nonneg_left hge hp]
    have hN : endpoint w s < 2^R := by exact_mod_cast hLT
    simpa [height,phase] using clock_le_nat w s (H:=R) (by omega)
  have h345 := start 345 (lt_of_lt_of_le (by norm_num) hlo)
  have k98N := bounds.bound345 hm s hs (rows s) h345
  have h96 : height w s 0 ≤ 96 := by
    apply start; by_contra! hh; apply (not_le_of_gt k98N)
    apply lattice45 hk hp
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have k111N := bounds.bound96 hm s hs (rows s) h96
  have h81 : height w s 0 ≤ 81 := by
    apply start; by_contra! hh; apply (not_le_of_gt k111N)
    apply lattice43 hk hp
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have k114N := bounds.bound81 hm s hs (rows s) h81
  have h76 : height w s 0 ≤ 76 := by
    apply start; by_contra! hh; apply (not_le_of_gt k114N)
    apply lattice42 hk hp
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have k116N := bounds.bound76 hm s hs (rows s) h76
  have hv : CycleHeightGap.LowConverges (2^71-1) := fun n hn hb => verified n hn (by omega)
  have hg := HeavyCyclic.defect_le_discrete_verified w ha hd hi hne (B:=2^71-1) (by norm_num) hv
  have hc : (w.countP (fun a => decide (2≤a)):ℝ) ≤ 169 := by exact_mod_cast (show _ ≤ 169 by omega)
  have hg' : L ≤ (globalCap (2^71-1) 169:ℝ) := by
    refine hg.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
    norm_num [globalCap]
  have k36 := lattice35 hk hp hg'
  have hw := actual_window_control w ha hd hi hne (B:=2^71-1) (N:=169) (by norm_num) hv hm
  have hcap := window_at_lower hw k36 80 100 150 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [geom,sum_range_succ])
  have k38 := lattice37 hk hp hcap
  exact (not_le_of_gt k116N) (lattice40 hk hp (high_mass w ha hd hi hne hm hv rows k38))

#print axioms at_least_170_of_clock_period_bounds


end CollatzConjecture.Paper206CertifiedBudget
