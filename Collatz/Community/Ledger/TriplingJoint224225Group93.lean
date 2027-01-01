import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! Original interval group 93 for the ordinary joint seven-profile mask.
Every terminal or fork starts with the wallet 38 times the value of its
own original progression. The postfix decoder constructs a canonical NCover. -/
namespace CollatzConjecture.TriplingJoint224225Group93
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def wordCodes : Array (Array Nat) := #[
  #[
    0x1,0xb2494518d8602,0x24a25125229148d6006db0c0618002251491289502,0x5928a28944a48a31b0c9502,0x164a28a28944a48a31b0c9502,
    0x249291491289502,0x9289291491289502,0x24924a45246b01b61800360360064a25146361801928944a48a31b0c9502,0x9,0x124948944a48a31b0c9502,
    0x49251491289502,0x251251491289502,0x5b24925228a31b0c950361b01b6d808a492,0xb25245145246b0114a861b0c95036db6180030c949228a492,0x5928a492,
    0xb2492512a06db011491289502,0x24a289291491289502,0x928a28a492,0x2c9251ac36180e060228a28a492,0x351ac06db6d80000d864a49228a492,
    0x492923580d8602,0x4a28a28944a48a31b0c9502,0x2c9491451491ac0452a186c32540db6d860001929228a492,0x164a28a492,0x5926b6c045248a31b0c9502,
    0xb251289502,0x4944944a24949224a81b0d86d862b00300048a28a492,0xb24925128a2a061b018602,0x2c9451289502,0x4924945228a8186d86c301b0c9491289502,
    0xb24944949146361b018602,0x124948a492
  ],
  #[
    0x592492894518d860061b0c9502,0x1251451289502,0x5924a3586c301c28a46b00300048a28a492,0x26b01148a28a492,0x944948a492,
    0x5b24d6d808a49145244a81b61b01b6db602292492,0x59ac0602,0x24a,0x124925229148d6006db0c0012,0x2492894894514540c36180db6d86d2292492,
    0x251289502,0x49,0x24a3586d86d8000602,0xb0d8602,0x13580d86c32522514515030d8602,
    0x9289502,0xb252,0x2cd60301b6db602292492,0xd44a292492,0x124925229148d6006db0c001808a451289502,
    0x9451252289491ac0452a186c00c060061928925248a31b0c9502,0x125148a28a492,0xb2494522894914512a06db60301b6db602292492,0x2cd618602,0x12492892912a06d80c301b0c9491289502,
    0x125224a289502,0x5929228a492,0x2c925148a25244950361b01b6db602292492,0xb6db61b01b6db602292492,0x2c9252292492,
    0x944944925148a451ac30c361b6c300001145129125248a31b0d86d80d86c004948a44a48a2540db6d86c06db0d1492252292492,0x928928d61b0006030c9502
  ],
  #[
    0x928d61b61b600018ac045224a48a31b0c9502,0x124a28944a48a31b0c9502,0x928a28a28944a48a31b0c9502,0x24a3586d86d800060064a451289502,0x4924948a45235801b6c30006c0452451289502,
    0x24a3586d86d8000603619292451289502,0x124925229148d6006db0c001b602292451289502,0x1252,0x928a24a4c9492,0xb61b61b01b6d808a492,
    0x128d46b0030c301808a2923606d864a49228a492,0x925148a492,0x2c9252491252492,0x124a4c9452491252492,0x925124a24a3586c00000d829148945145148a3586186186180db602292452492,
    0xa289251451491ac06db6db0186d2291492491ac061b0006da48d60348a45148a45235801b6c361801a24a2894940036c36db492452492,0x1292492,0x128925148a25244950361b01b6db6030c1452292492,0x2c92494992a0,0x4946b0db0db00360360228925248a31b0c9502,
    0x5b649adb018000091a8945248a31b0c9502,0xd44a289502,0x4d602291252289502,0x4946b0db0036192a144945228a8186d86c36186030c9491252289502,0x251252,
    0x6a249492,0xd6c3252489489ad86186c06c30c001228a492,0x1251252292492,0x6a251492492,0x49499289,
    0x164a24a3586c0018602,0xb6d861b018602
  ],
  #[
    0x2c925125244950361b018602,0xb6db0d8602,0x2d92492914495036186d80c32522514540c3602,0x2c925125248a31b0c9502,0xb2512526c00c944a2892a06c325248a31b0c9502,
    0x4944945325248a31b0c9502,0x24a451289502,0x124a451289502,0x4944a451289502,0x25144a451289502,
    0x249292451289502,0x49292289502,0x49449292289502,0xd449292289502,0x249291292289502,
    0x5924a292289502,0x24a249291292252,0x249292,0x16d864a492,0x2c9491449492449489ad861b0030c30c060228a492,
    0x25148a492,0x124a45148a492,0x5928928d61b0006180d808a45148a492,0x5b6c3252492,0x16db619292492,
    0x124a44a292492,0x5928a44a292492,0x124a252292492,0x49252252449adb0180c30da45144a45248a292451ac30db0180c00186d86d22912922895036db61b01b692252292492,0x2db60a48949224925128a2a061b0186036db61b0c1452292492,
    0xa44944924929128d61b61b6006c00032512922895036db61b0c1452292492,0xb6da48949126b6c060300944a45248a292451ac30db0180c00186c144a48a2540db6d86c3452292492
  ],
  #[
    0x5b6db0c9492492,0x24a44a28a45129235808a5430d8018ac0618000,0x2c935b603618018,0x24948a28928d61b0036192a06d8002,0x24925149148a451ac30c3618600602,
    0x4925148d600602,0x2c92512524512540d861b018602,0x2d8602,0x4944946b0d80006d8602,0x1ac3602,
    0x4a4914a861b0c0702,0x49502,0x4924948a45235801b6c300049b6d808a49148a6192910c9502,0xb649adb0180d860301145145125248a31b0c9502,0x928929144a48d6022950c36006030036492892a06c325248a31b0c9502,
    0x1649adb01b0c071928945248a31b0c9502,0xb25128945248a31b0c9502,0x5928a31b0c948945248a31b0c9502,0x1251a8945248a31b0c9502,0x2c925128a2950c30c00db6000db6db011492491451491ac0452a18a186db0030db61929280044a451289502,
    0x924a289502,0x2c944a289502,0x2d864a44a289502,0x5928a44a289502,0x2db61929244a289502,
    0x16d92492914515030d86c06db60229244a289502,0x2c9252289502,0x1251252289502,0x49451252289502,0x24a451252289502,
    0x59291252289502,0x24a291252289502
  ],
  #[
    0x289292289502,0x59289292289502,0x24a289292289502,0x928a289292289502,0x2c948a289292289502,
    0x26b011489292289502,0x2c946b0d861b0c950929148a2a0619292289502,0x49251292289502,0x24a251292289502,0xb252251292289502,
    0x5b619292251292289502,0x59b030db6186c0618b02,0xb249252452,0x5b61b01b6d808a492,0xb6db61b01b6d808a492,
    0x2d92492912924514912a06d86c04530db6d808a492,0x5924a25148a4514a86186db0d801b0c300048a28a492,0x24325148a492,0x1249452492,0x9251452492,
    0x924924a4514540c361b01b6c045244a2895036db0c301a251452492,0x2c9451452492,0x251451452492,0x1251451452492,0x128929224a3586c0618600091451452492,
    0x5b24925228a31b0c950361b01b6db602292492,0x924945228949146361b01b6db602292492,0x16d868a44a4912492894518d860061b0d86d80db4912922895036db61b001252292492,0xb6c3452252449adb0180c369144a45248a292451ac30db0180c00186db4912922895036db61b001252292492,0x24a44a4912492894518d860061b0d86d80d82912922895036db61b01a252292492,
    0x9249492252292492,0x928945129125248a31b0d86d80d86c06c34522522912922895036db61b01b6c001a249492252292492
  ],
  #[
    0x35b0c9492252292492,0x2db60a49124925129149146361b0000db6db6030c1452292492,0x16db05244a4912492894518d860061b0d86d80c02512922895036db61b0c1452292492,0x924a44a292292492,0x51251251ac360001929148948a29144a81b6db6c36006c36d22540db05244a292292492,
    0xb45228a28949126b6c06036180d808a45145125248a31b0d86d801861b6d248a2892922895036db61b6180db69244a292292492,0x164a251492492,0x49252251492492,0x1352,0x26a,
    0x249adb01b618000,0x5928928d61b000618618600,0x92492922950c3600,0x24a24a3586c000048d6022950c36192a0,0x492494992a0,
    0x2494494992a0,0xb64924a4518d864a81b602292288,0x16d864a492288,0x59ac00db618,0x2d926b6c06c00030db618,
    0x164a451291492251ac36c00030db618,0xb3580c30db618,0x4924948a4892522924912522540db0186c30db618,0x12492512a06db0186c30db618,0xb2512892522914515030d86c30db618,
    0xb25224a44925228a2525000db0d86c30db618,0xb25224a2512922922540db0d86c30db618,0x9ac0452a18,0x59ac06186d80d8,0x59,
    0x24a28a493252291,0x124949228a493252291
  ],
  #[
    0x2c9491,0x2d864a491,0x124a24945249235808a5430db6000d8002,0x5926b6c06c30d8002,0x249adb01b600602,
    0x124a44d6c30db600602,0x5929144a451ac30c0602,0x4928928a5430c0602,0x24a28928a45129228a2540db6c0602,0xb2494494914512a06db603018602,
    0x135b603018602,0x24a2512522894914923580c0600ac061861b018602,0x2c925125245144950361861b018602,0x124925149249144a48d6036006c361861b018602,0x9ac0452a186c361861b018602,
    0xb24944949145146361861b018602,0x492923580d861b018602,0x26b01b61b018602,0x924948945145244a81b61b018602,0x4925144a2540db61b018602,
    0x2494512922512524515030db61b018602,0x9249452a1862b01b61800361929248a28944a49228a2a061b0db61b018602,0x26b018602,0x125226b618602,0xb25228d618602,
    0xb249452a18602,0x5b24d6d80c00c00d8602,0x125128a2950c30c00d8602,0x5b0c00d8602,0x1a892522514515030d8602,
    0x4946b0db0db003602,0x2c948a46b0036c06c3602
  ],
  #[
    0xd6022950c36c06c3602,0x5924a29144a4892a06c3602,0x4935b602,0x2d864a48d602,0x1251ac325244a4518d86d861b0c0702,
    0x125226b61861b00315861b0c0702,0xb6c325246b0114a861b00315861b0c0702,0x4944a24a28c6c315861b0c0702,0x5928928a452a186db60000235861b0c0702,0x5924a45246b01b61800235861b0c0702,
    0x2c924949144a81b6db0db61800235861b0c0702,0x16db61b01124948a2540db6db0db61800235861b0c0702,0x5b24d6d808a4914636192a06db6db0db61800235861b0c0702,0x924a29246b0180d808a35861b0c0702,0x164a4512914a861b6006d808a35861b0c0702,
    0x1649adb01b0c36db6180030c949228a4914a861b0c0702,0x948a6192910c9502,0x928944948a5430db0c00d801b0c9502,0x5b6c935b6036006d800061b0c9502,0x924928a49248a35861b6c301860061b0c9502,
    0x164a25129224a48a31b0c9502,0x24924a2540db60229225129224a48a31b0c9502,0x2c925245129224a48a31b0c9502,0x125125245129224a48a31b0c9502,0x924949129224a48a31b0c9502,
    0x124948949129224a48a31b0c9502,0x4928944a48a31b0c9502,0x24928944a48a31b0c9502,0x128928944a48a31b0c9502,0x124944a4494914495036186c061b61b60064a25146361801928944a48a31b0c9502,
    0x125128944a48a31b0c9502,0x24924a48d60361b0db6000186c04494518d86030c948944a48a31b0c9502
  ],
  #[
    0x2c925248a31b0c9502,0x92492892a06c301b0c949129125248a31b0c9502,0x164928944a48a24a8136c325248a31b0c9502,0x164928a2923580db6d86c30d80db011503011451289502,0x24a44a451289502,
    0x2d924a28949149248d6030db0036192a06d808a44a451289502,0x928a44a451289502,0x2c948a44a451289502,0x2d864a48a44a451289502,0x4928a48a44a451289502,
    0x24a28a48a44a451289502,0x928a28a48a44a451289502,0x4a28a28a48a44a451289502,0xb6c325248a44a451289502,0xb25244a451289502,
    0x2c945244a451289502,0x4944948a451ac30c36036000c045145244a451289502,0x5b61929244a451289502,0x4935b6030d860008925228949149248d6030db0036192a06db60229244a451289502,0x124d6d80c36180c045125228949149248d6030db0036192a06db60229244a451289502,
    0x164a29244a451289502,0xb24946b0d861b01b0c300048a29244a451289502,0x16db0c949244a451289502,0x166b01148a28a29146b0c30c30c36180036db01149244a451289502,0x24a24a289502,
    0x351ac0452a186c361b0006c045224a289502,0x125144a289502,0x249491252289502,0xb6db61929248935b6036186c00c06c0452289502,0x1249292289502,
    0x249489292289502,0x9289489292289502
  ],
  #[
    0x2db619292489489292289502,0x16d924929148a2a0619292289502,0x251251292289502,0x928d61b61b6006c0160619291292289502,0x5b24d6d80d802c0db6006c0618b02,
    0x2c92512524514512a06db6006c0618b02,0x5b61b0c94894512524922895036db6006c0618b02,0x16d86c325225144949244a81b6186c0618b02,0x124925244a2540db6186c0618b02,0x924946b0d86db0007030db6186c0618b02,
    0x5929148948a46b0036c0451b030db6186c0618b02,0x16db61929248d6030c36c0451b030db6186c0618b02,0x24a3586d86d800008945129225145228928a49244950361b0c36c0451b030db6186c0618b02,0x5929148948a3586180db602292451b030db6186c0618b02,0x492514894512a06db6186c0618b02,
    0x924a,0x125224a,0x4944a,0x124928a5430c06db6db01149249228d6186db0c949400248a,0x5929144a48a,
    0x1649adb01b000012,0x124925245246b01b60062b01b000012,0x4924949148a5430db60062b01b000012,0x124925225249235808a56361b0db60062b01b000012,0xb24944a2512a06db0db60062b01b000012,
    0x2c925224a2895036db0db60062b01b000012,0xb25124949144a81b6db0db60062b01b000012,0xb6db61b01124948a2540db6db0db60062b01b000012,0x5926b6c06c301862b01b000012,0x166b01b000012,
    0x164a45225128d61b6c001c0c36c325246b01b000012,0x2d861b60228d81924a2922540db0d800064a25246b01b000012
  ],
  #[
    0x2c92512923580d802c0db0d800064a25246b01b000012,0x2d86036d924928944a49244a49248a49246b0186d802c0db0d800064a25246b01b000012,0x12492914a861b61b0db000012,0x5928d61b0db000012,0x2c946b0db000012,
    0x5929144a44d6c30c0012,0x164a451251ac360062861b0036d864a4a0012,0x5924a25129148a2540db6db6d86c30180a861b0036d864a4a0012,0x124944928a45144a4a0012,0x4924945128a45144a4a0012,
    0x24a24945128a45144a4a0012,0x16c925145128a45144a4a0012,0x24928a55128a45144a4a0012,0x128928a55128a45144a4a0012,0x249491252,
    0x49491ac06c06c361b003252,0x164928a291ac00c315801b6c3252500092,0x16c925125228a49148a45235801b6c3252500092,0x2db249449451292252500092,0x1649292,
    0x1251ac36c36c0000449292,0x16db6db6c36d8600019292,0x1251ac36d8600019292,0x164a45246b01b6186c0619292,0x4924a452a186d86c0619292,
    0xb619292,0x1249293252292,0xd44a28946b0db6c0003000492,0x9449249492,0x4924a45248935b6036c001c09b0db0c9492,
    0x49289492,0x351ac045224a4514a86186d86186db0c94940036d808a492
  ],
  #[
    0x24928a46b00301b60301b6d808a492,0x2cd6006db60301b6d808a492,0x161b6c045124a2924914636192a06db60301b6d808a492,0x59ac06186db60301b6d808a492,0x2cd60301b6d808a492,
    0xb24946b0d861b01b0c300061b01b6d808a492,0x2c935b60229244948a29145144a4a001b61b01b6d808a492,0x164a24a3586c000048d81b61b01b6d808a492,0x125128928a31b0c061b61b0c94894514524912a06d861b61b01b6d808a492,0x9ac06036d861b61b01b6d808a492,
    0x692492922a06036d861b61b01b6d808a492,0x4944a24a28c6c301864a48924a4514528036036d861b61b01b6d808a492,0x1a892522514540c36036d861b61b01b6d808a492,0x492514912895036d861b61b01b6d808a492,0xb61b6d861b61b01b6d808a492,
    0x2db6d861b61b01b6d808a492,0x6861b61b01b6d808a492,0xd61b01b6d808a492,0x2c935b6036030000db6d808a492,0x924a2923580db6030000db6d808a492,
    0x924a48d60361b0000db6d808a492,0x24946b0d80c30db01124945244a81b61b0000db6d808a492,0x924a48935b6030000c00db6d808a492,0xb0db6d808a492,0x16d86c04530db6d808a492,
    0x5928928d61b0006d808a48928a48928a4515030db0d86d862b00300048a28a492,0x351ac06db6d800001929228a492,0x124949228a492,0x164928d61b0c06000c044949228a492,0xd46b01b6db6000030c949228a492,
    0x4924a451ac30c001224a81b0c949228a492,0x925128a49228a492
  ],
  #[
    0x5924a25148a4514a86186db0d801b0c000044948a492,0x5924a28a46b0030c06c361b0000c948a492,0xb25148a492,0x149148a492,0x145124a492251251ac36000c30c301808a29129144a2540db61b0db6c300945249148a492,
    0x124a24a45249148a492,0x24a28a24a45249148a492,0x121928a28864a45249148a492,0x16da49124a492251251ac36000c30c301b01148a44a4512895036d86c36db0db05245249148a492,0x24924a29249148a492,
    0x1351ac00c300048924a29249148a492,0x5924a451ac30c001224a81924a29249148a492,0x164928d61b0c360361b00001124a29249148a492,0x125124a29249148a492,0x924a3586c301800301145124a29249148a492,
    0x5929124a29249148a492,0x24a29124a29249148a492,0x4d46b0030c301808a29124a29249148a492,0x124d6d80c361801928948a2540db6db01149249148a492,0x2492494522895036db6d808a49249148a492,
    0x16db60a48935b6030522924514a86186c300044a24a2914512928006d86c36db6db05249249148a492,0xb3580c06db6c0452492,0x5b2492522892a06c30db01864a44a28a8186c06db6c0452492,0xb64928a25125228a48a8180d86c06db6c0452492,0x2db6d86c06db6c0452492,
    0x9449452492,0xb25225145145228d6186186186036c0452452492,0x12894912492894518d860061b0d860068928a2540db6c36d2452492,0x3431430db61b0c06c0452b092894894940036db602292492,0x6b01148a28a29235808a5431430db61b0c06022892894894940036db602292492,
    0x161924928a4514512928006d864a4923606db60301b6db602292492,0x16c924948a24a81b0c36c061929128a2a061b01b6db602292492
  ],
  #[
    0xb24945228949146361b01b6db602292492,0x1252292492,0x24a29145125249224d6d80d80c361b0000c1252292492,0x4a28945228a24a49128d61b6000c00c36db0c068945248946b0db000000451252292492,0x5b61828a48a24944925244a81b61b61b6006c001b6923580d229125248a31b0d86d80db69244a48a2540db6d86c00d1252292492,
    0x24a29145125249224d6d80d80c361b0000da252292492,0x49252252292492,0x164a252252292492,0x928a252252292492,0x1251251ac360000246b0114a861b0c95036c0452252292492,
    0x4a24944925244a81b61b61b6006c00032512922895036db61b0c1452292492,0x24949129224d6d80c060360068a31b0c9489452292492,0x4a28a249251251ac36000036186c148a29246b0180db011489452292492,0x49251452292492,0x944929246b01801b011251452292492,
    0x16db6186186c345228a28a491291251ac36036db0c00180d804a48a2540db6d86d2292492,0x24a24a2950c3018089292292492,0x26a3580c001808a24a2950c3018089292292492,0x124928a5430c06db011491292292492,0x5924a2950c301b6d808a491292292492,
    0x164928a5430c06db6c0452491292292492,0x5924a2950c301b6db602292491292292492,0x5b2492522892a06c30db01864a44a28a8186c06db6db011492492,0x6a352,0x6a
  ]
]

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, n => if n≤1 then [] else n%8 :: unpack fuel (n/8)

private def word (i : Nat) : List Nat :=
  let row := wordCodes[i/32]!
  unpack 146 row[i%32]!

private def subtree (n : Nat) : NCover :=
  (TriplingChargedClassRank.dec word 512 400 n []).headD (.word [])

private abbrev safe (t : NCover) (a s : Nat) :=
  gSafe TriplingJoint224225Seven.marks 38 38 t a s=true

private def part1 : NCover := subtree 0x5535aaa8fc42600d21a97358f9734eea731078036369bd53da56d2b69fd525c57e2be22700600caf95f5105a0748e54ca9a03
private theorem part1_ok : safe part1 255 41472 := by decide +kernel

private def part2 : NCover := subtree 0x1803c01d407d6c03c01c03c01c03c01c7f807
private theorem part2_ok : safe part2 14079 41472 := by decide +kernel

private def part3 : NCover := subtree 0xaaa6f51078036369cd442600d21a3f53ba5cd2e6c7d5677c09b00600c418bb4969534a9882d03a4754ada7f2b69ed35a03
private theorem part3_ok : safe part3 27903 41472 := by decide +kernel

private def join4 : NCover := .three part1 part2 part3
private theorem join4_ok : safe join4 255 13824 :=
  TriplingChargedClassRank.three (a:=255) (s:=13824) part1_ok part2_ok part3_ok

private def part5 : NCover := subtree 0x35062c0180300e01e00f00787f80700e01c03807550c6863a0c618e0c618e9e618c318630c618c31863431a863431a18c31863
private theorem part5_ok : safe part5 7167 13824 := by decide +kernel

private def join6 : NCover := .two join4 part5
private theorem join6_ok : safe join6 255 6912 :=
  TriplingChargedClassRank.two (a:=255) (s:=6912) join4_ok part5_ok

private def part7 : NCover := subtree 0x1a00f0078038071fe01c03c01d3c7bfc03807
private theorem part7_ok : safe part7 3711 20736 := by decide +kernel

private def part8 : NCover := subtree 0x9e3
private theorem part8_ok : safe part8 10623 41472 := by decide +kernel

private def part9 : NCover := subtree 0x161ee3de1ee3dc7bd225de1e5bd4b786f0df0db0f63cd57996f5e68ef47796f
private theorem part9_ok : safe part9 31359 663552 := by decide +kernel

private def part10 : NCover := subtree 0x2c40700600e87d0f30f636c3789763de7bcf7c6ecdd9bb
private theorem part10_ok : safe part10 363135 1327104 := by decide +kernel

private def part11 : NCover := subtree 0x5e4eaaadc7536a6d9165eba9e50de4741f8fc87466fd8f83f1b
private theorem part11_ok : safe part11 1026687 2654208 := by decide +kernel

private def part12 : NCover := subtree 0x53e69f34f98fb
private theorem part12_ok : safe part12 2353791 7962624 := by decide +kernel

private def part13 : NCover := subtree 0x5477a3ec778ef
private theorem part13_ok : safe part13 5007999 7962624 := by decide +kernel

private def part14 : NCover := subtree 0x348db546dac0d5febec7d8db1e687b43da1ec7daa1bc7d86f0de89751f6ac0d5f6bfc4b897
private theorem part14_ok : safe part14 7662207 7962624 := by decide +kernel

private def join15 : NCover := .three part12 part13 part14
private theorem join15_ok : safe join15 2353791 2654208 :=
  TriplingChargedClassRank.three (a:=2353791) (s:=2654208) part12_ok part13_ok part14_ok

private def join16 : NCover := .two part11 join15
private theorem join16_ok : safe join16 1026687 1327104 :=
  TriplingChargedClassRank.two (a:=1026687) (s:=1327104) part11_ok join15_ok

private def join17 : NCover := .two part10 join16
private theorem join17_ok : safe join17 363135 663552 :=
  TriplingChargedClassRank.two (a:=363135) (s:=663552) part10_ok join16_ok

private def join18 : NCover := .two part9 join17
private theorem join18_ok : safe join18 31359 331776 :=
  TriplingChargedClassRank.two (a:=31359) (s:=331776) part9_ok join17_ok

private def part19 : NCover := subtree 0xcd3073ee7dcfbb070df0f346d8db43d87b55553bcdf9da89755625d54625d53ed0b5e67cbc4b897
private theorem part19_ok : safe part19 197247 995328 := by decide +kernel

private def part20 : NCover := subtree 0x1477aa51d51aa51d5594755394754f947
private theorem part20_ok : safe part20 529023 995328 := by decide +kernel

private def part21 : NCover := subtree 0x168fd9ff3f67fcfd9ff
private theorem part21_ok : safe part21 860799 995328 := by decide +kernel

private def join22 : NCover := .three part19 part20 part21
private theorem join22_ok : safe join22 197247 331776 :=
  TriplingChargedClassRank.three (a:=197247) (s:=331776) part19_ok part20_ok part21_ok

private def join23 : NCover := .two join18 join22
private theorem join23_ok : safe join23 31359 165888 :=
  TriplingChargedClassRank.two (a:=31359) (s:=165888) join18_ok join22_ok

private def part24 : NCover := subtree 0x164c7a6cd4c99b732eaa6dcc999736663e0de25d31ea9b732665cd9cf7
private theorem part24_ok : safe part24 114303 331776 := by decide +kernel

private def part25 : NCover := subtree 0xca874ebf51f79aa2d51ba8f5526ac3c2ce58ca1859cb1943589b17a0f6a875551e8dd58bb13549a859cb194361e1672c650d458e8c018031e61bc4bae7
private theorem part25_ok : safe part25 280191 663552 := by decide +kernel

private def part26 : NCover := subtree 0x15deef43e8eab3ffa5a8c9dc1a83e9eaf57191b4735ea323a966be81dcb7a98c9dc3a839f6aa5cb9e27cd7a97
private theorem part26_ok : safe part26 611967 663552 := by decide +kernel

private def join27 : NCover := .two part25 part26
private theorem join27_ok : safe join27 280191 331776 :=
  TriplingChargedClassRank.two (a:=280191) (s:=331776) part25_ok part26_ok

private def join28 : NCover := .two part24 join27
private theorem join28_ok : safe join28 114303 165888 :=
  TriplingChargedClassRank.two (a:=114303) (s:=165888) part24_ok join27_ok

private def join29 : NCover := .two join23 join28
private theorem join29_ok : safe join29 31359 82944 :=
  TriplingChargedClassRank.two (a:=31359) (s:=82944) join23_ok join28_ok

private def part30 : NCover := subtree 0x2b48d329e94f1a75c34a78d346994f5519679d1969eb1966fc69a34d54f58cb1968cb3ce6fd1dcb9c7f6dde41c1bc4bc5bf007bec7987b
private theorem part30_ok : safe part30 72831 82944 := by decide +kernel

private def join31 : NCover := .two join29 part30
private theorem join31_ok : safe join31 31359 41472 :=
  TriplingChargedClassRank.two (a:=31359) (s:=41472) join29_ok part30_ok

private def join32 : NCover := .two part8 join31
private theorem join32_ok : safe join32 10623 20736 :=
  TriplingChargedClassRank.two (a:=10623) (s:=20736) part8_ok join31_ok

private def part33 : NCover := subtree 0xaa3b469a6fd4f38cb465a7ac65c20c13600c018bb
private theorem part33_ok : safe part33 17535 82944 := by decide +kernel

private def part34 : NCover := subtree 0xab461c638c75d631e18f0c730e31d75a09b00600e8638c730fc0c63826c01803
private theorem part34_ok : safe part34 59007 248832 := by decide +kernel

private def part35 : NCover := subtree 0x1a8538a78538a7853f3f14e29c538a745da8bbe56a3df89c29ec98a7
private theorem part35_ok : safe part35 141951 248832 := by decide +kernel

private def part36 : NCover := subtree 0xaa20e106c2eaa6c2c41b5c5d7b883106bde5df083e16bbc41883
private theorem part36_ok : safe part36 224895 248832 := by decide +kernel

private def join37 : NCover := .three part34 part35 part36
private theorem join37_ok : safe join37 59007 82944 :=
  TriplingChargedClassRank.three (a:=59007) (s:=82944) part34_ok part35_ok part36_ok

private def join38 : NCover := .two part33 join37
private theorem join38_ok : safe join38 17535 41472 :=
  TriplingChargedClassRank.two (a:=17535) (s:=41472) part33_ok join37_ok

private def part39 : NCover := subtree 0x9e3
private theorem part39_ok : safe part39 38271 41472 := by decide +kernel

private def join40 : NCover := .two join38 part39
private theorem join40_ok : safe join40 17535 20736 :=
  TriplingChargedClassRank.two (a:=17535) (s:=20736) join38_ok part39_ok

private def join41 : NCover := .three part7 join32 join40
private theorem join41_ok : safe join41 3711 6912 :=
  TriplingChargedClassRank.three (a:=3711) (s:=6912) part7_ok join32_ok join40_ok

private def join42 : NCover := .two join6 join41
private theorem join42_ok : safe join42 255 3456 :=
  TriplingChargedClassRank.two (a:=255) (s:=3456) join6_ok join41_ok

private def part43 : NCover := subtree 0x14efaaab4d67aad751118035b6b7d71a98d33a96d2ae9574bea576dae20c5dacb6dde2ec13600c01a53
private theorem part43_ok : safe part43 1983 10368 := by decide +kernel

private def part44 : NCover := subtree 0x9df
private theorem part44_ok : safe part44 5439 20736 := by decide +kernel

private def part45 : NCover := subtree 0x54a6bbae71cc4fc9fedf69ce4ec9dc39c738e7947393b27f6e30f693f47393b0de93f47393b
private theorem part45_ok : safe part45 15807 41472 := by decide +kernel

private def part46 : NCover := subtree 0x552bab2ddcf3ad52aea5f2ae96d567ad354ce98d5aeae3444600d6dadf
private theorem part46_ok : safe part46 36543 41472 := by decide +kernel

private def join47 : NCover := .two part45 part46
private theorem join47_ok : safe join47 15807 20736 :=
  TriplingChargedClassRank.two (a:=15807) (s:=20736) part45_ok part46_ok

private def join48 : NCover := .two part44 join47
private theorem join48_ok : safe join48 5439 10368 :=
  TriplingChargedClassRank.two (a:=5439) (s:=10368) part44_ok join47_ok

private def part49 : NCover := subtree 0x1a00f00787f80700e01c03807803bb6cef807
private theorem part49_ok : safe part49 8895 10368 := by decide +kernel

private def join50 : NCover := .three part43 join48 part49
private theorem join50_ok : safe join50 1983 3456 :=
  TriplingChargedClassRank.three (a:=1983) (s:=3456) part43_ok join48_ok part49_ok

private def join51 : NCover := .two join42 join50
private theorem join51_ok : safe join51 255 1728 :=
  TriplingChargedClassRank.two (a:=255) (s:=1728) join42_ok join50_ok

private def part52 : NCover := subtree 0xc72ce59cb
private theorem part52_ok : safe part52 1119 3456 := by decide +kernel

private def part53 : NCover := subtree 0x83b
private theorem part53_ok : safe part53 2847 124416 := by decide +kernel

private def part54 : NCover := subtree 0x5550161bc1be00c75a1bd8ee1bc7186f
private theorem part54_ok : safe part54 65055 373248 := by decide +kernel

private def part55 : NCover := subtree 0x195da8e3543d81f0f6837c018eb40587b0f6aaa23d11e35c4588b4258470be8e35405a0ad05e09c1be00c75a81f06e852c618bf520e84cc01803256a03d50918c317e84dc0180321604c0d817
private theorem part55_ok : safe part55 189471 373248 := by decide +kernel

private def part56 : NCover := subtree 0x16508e12d54478d711e22c45ca22d51ae23c4788b425847508e12f33aa22d11e8d711e22d08e12ce785f
private theorem part56_ok : safe part56 313887 746496 := by decide +kernel

private def part57 : NCover := subtree 0x51c6a81f06ec60ce7ca92b09980300641d407a06d026a42c26e00c01848c618bf02ea05d5026848c618bf426e00c0190b03603d426600c0192b20f63c29630c5fac73d05682705e60c05837c018eb
private theorem part57_ok : safe part57 687135 746496 := by decide +kernel

private def join58 : NCover := .two part56 part57
private theorem join58_ok : safe join58 313887 373248 :=
  TriplingChargedClassRank.two (a:=313887) (s:=373248) part56_ok part57_ok

private def join59 : NCover := .three part54 part55 join58
private theorem join59_ok : safe join59 65055 124416 :=
  TriplingChargedClassRank.three (a:=65055) (s:=124416) part54_ok part55_ok join58_ok

private def join60 : NCover := .two part53 join59
private theorem join60_ok : safe join60 2847 62208 :=
  TriplingChargedClassRank.two (a:=2847) (s:=62208) part53_ok join59_ok

private def part61 : NCover := subtree 0x58c1aa09b006b1d0bd8233a6a9ab3ae76d19a33d543865dd159a7346afccfaa21c4987f0e74a1cd0fe887126a85ec119d3519a9ab3ae76c13600d63aaa69c3865dd159a357e67c67d81de9d62de3d83e1fbd7756f2e74f87de7867
private theorem part61_ok : safe part61 33951 186624 := by decide +kernel

private def part62 : NCover := subtree 0xabb
private theorem part62_ok : safe part62 96159 559872 := by decide +kernel

private def part63 : NCover := subtree 0x87b
private theorem part63_ok : safe part63 282783 559872 := by decide +kernel

private def part64 : NCover := subtree 0x15414779e21a9d735676c2f608ce9826c01e8b
private theorem part64_ok : safe part64 469407 4478976 := by decide +kernel

private def part65 : NCover := subtree 0x5566dae1b62dac5fd9e93e6fa93f69aa32f00734d9af33d997b2e63ab2fd467e00ccdab15d5d8fb0f59ebf54566dfd17ebbd5faddd4eeab2f9dbbd1e8acdbda2f986a33b00666d2fd80333768e29cbb
private theorem part65_ok : safe part65 2708895 71663616 := by decide +kernel

private def part66 : NCover := subtree 0x2ac9bd26aab69e53adabd2eba7d95ee9b9672ae31ca3556dbc67b66daf92f2dc146d0c55ba8e4fc93
private theorem part66_ok : safe part66 38540703 71663616 := by decide +kernel

private def join67 : NCover := .two part65 part66
private theorem join67_ok : safe join67 2708895 35831808 :=
  TriplingChargedClassRank.two (a:=2708895) (s:=35831808) part65_ok part66_ok

private def part68 : NCover := subtree 0x2a69c3865df059a3
private theorem part68_ok : safe part68 20624799 35831808 := by decide +kernel

private def join69 : NCover := .two join67 part68
private theorem join69_ok : safe join69 2708895 17915904 :=
  TriplingChargedClassRank.two (a:=2708895) (s:=17915904) join67_ok part68_ok

private def part70 : NCover := subtree 0x99f
private theorem part70_ok : safe part70 11666847 17915904 := by decide +kernel

private def join71 : NCover := .two join69 part70
private theorem join71_ok : safe join71 2708895 8957952 :=
  TriplingChargedClassRank.two (a:=2708895) (s:=8957952) join69_ok part70_ok

private def part72 : NCover := subtree 0x8cf
private theorem part72_ok : safe part72 7187871 8957952 := by decide +kernel

private def join73 : NCover := .two join71 part72
private theorem join73_ok : safe join73 2708895 4478976 :=
  TriplingChargedClassRank.two (a:=2708895) (s:=4478976) join71_ok part72_ok

private def join74 : NCover := .two part64 join73
private theorem join74_ok : safe join74 469407 2239488 :=
  TriplingChargedClassRank.two (a:=469407) (s:=2239488) part64_ok join73_ok

private def part75 : NCover := subtree 0x5512621c3f873
private theorem part75_ok : safe part75 1589151 2239488 := by decide +kernel

private def join76 : NCover := .two join74 part75
private theorem join76_ok : safe join76 469407 1119744 :=
  TriplingChargedClassRank.two (a:=469407) (s:=1119744) join74_ok part75_ok

private def part77 : NCover := subtree 0x867
private theorem part77_ok : safe part77 1029279 1119744 := by decide +kernel

private def join78 : NCover := .two join76 part77
private theorem join78_ok : safe join78 469407 559872 :=
  TriplingChargedClassRank.two (a:=469407) (s:=559872) join76_ok part77_ok

private def join79 : NCover := .three part62 part63 join78
private theorem join79_ok : safe join79 96159 186624 :=
  TriplingChargedClassRank.three (a:=96159) (s:=186624) part62_ok part63_ok join78_ok

private def part80 : NCover := subtree 0x86f
private theorem part80_ok : safe part80 158367 186624 := by decide +kernel

private def join81 : NCover := .three part61 join79 part80
private theorem join81_ok : safe join81 33951 62208 :=
  TriplingChargedClassRank.three (a:=33951) (s:=62208) part61_ok join79_ok part80_ok

private def join82 : NCover := .two join60 join81
private theorem join82_ok : safe join82 2847 31104 :=
  TriplingChargedClassRank.two (a:=2847) (s:=31104) join60_ok join81_ok

private def part83 : NCover := subtree 0x541daaa22d11e8d711e22d08e12c2faa0df0063ad8fe02d40f837540ba03d036a84dc018032161231862fc09a92b09980300641c29630c5f8e3433a0a31662ad0e687f443893
private theorem part83_ok : safe part83 13215 93312 := by decide +kernel

private def part84 : NCover := subtree 0x1550e687f4438935523645c81a4bc89a43c67867542fa84b08e1ad5405a0ad04e0bf35a81fcee83f427a05d40daa42f3f84302603c3b83b
private theorem part84_ok : safe part84 44319 279936 := by decide +kernel

private def part85 : NCover := subtree 0xdef
private theorem part85_ok : safe part85 137631 279936 := by decide +kernel

private def part86 : NCover := subtree 0xd95f01d4377d6f0f27c1f
private theorem part86_ok : safe part86 230943 839808 := by decide +kernel

private def part87 : NCover := subtree 0x2a0ed0da1b
private theorem part87_ok : safe part87 510879 839808 := by decide +kernel

private def part88 : NCover := subtree 0x900c01803
private theorem part88_ok : safe part88 790815 22674816 := by decide +kernel

private def part89 : NCover := subtree 0xc1b
private theorem part89_ok : safe part89 8349087 204073344 := by decide +kernel

private def part90 : NCover := subtree 0xc23
private theorem part90_ok : safe part90 76373535 612220032 := by decide +kernel

private def part91 : NCover := subtree 0x2aa17d42384b0d6a85b405a0ad05e09d540ba81b50298230ae10c0980f09e0fd03e0dc3b83b433a0a31662ad43fa21c49873
private theorem part91_ok : safe part91 280446879 1836660096 := by decide +kernel

private def part92 : NCover := subtree 0x8d5c578b7
private theorem part92_ok : safe part92 892666911 1836660096 := by decide +kernel

private def part93 : NCover := subtree 0x30d8c578b7a27436715e2dc6d62bc5b8d7c578b71ad8af16ea0ed542daa09c1782b016a0fd09e817407a813421814c1185703683703e1dd509611c3585f50518b315687343fa24c43867
private theorem part93_ok : safe part93 1504886943 1836660096 := by decide +kernel

private def join94 : NCover := .three part91 part92 part93
private theorem join94_ok : safe join94 280446879 612220032 :=
  TriplingChargedClassRank.three (a:=280446879) (s:=612220032) part91_ok part92_ok part93_ok

private def part95 : NCover := subtree 0xd5f
private theorem part95_ok : safe part95 484520223 612220032 := by decide +kernel

private def join96 : NCover := .three part90 join94 part95
private theorem join96_ok : safe join96 76373535 204073344 :=
  TriplingChargedClassRank.three (a:=76373535) (s:=204073344) part90_ok join94_ok part95_ok

private def part97 : NCover := subtree 0x8d2c578b7
private theorem part97_ok : safe part97 144397983 204073344 := by decide +kernel

private def join98 : NCover := .three part89 join96 part97
private theorem join98_ok : safe join98 8349087 68024448 :=
  TriplingChargedClassRank.three (a:=8349087) (s:=68024448) part89_ok join96_ok part97_ok

private def part99 : NCover := subtree 0x8e7c4f927
private theorem part99_ok : safe part99 31023903 68024448 := by decide +kernel

private def part100 : NCover := subtree 0xd57
private theorem part100_ok : safe part100 53698719 68024448 := by decide +kernel

private def join101 : NCover := .three join98 part99 part100
private theorem join101_ok : safe join101 8349087 22674816 :=
  TriplingChargedClassRank.three (a:=8349087) (s:=22674816) join98_ok part99_ok part100_ok

private def part102 : NCover := subtree 0x5435a12c2385f
private theorem part102_ok : safe part102 15907359 181398528 := by decide +kernel

private def part103 : NCover := subtree 0x877
private theorem part103_ok : safe part103 106606623 362797056 := by decide +kernel

private def part104 : NCover := subtree 0x2a83703e83f502e80f40da8430298230ae04c27a80b505e09c1585b
private theorem part104_ok : safe part104 288005151 1088391168 := by decide +kernel

private def part105 : NCover := subtree 0x965c4f927
private theorem part105_ok : safe part105 650802207 1088391168 := by decide +kernel

private def part106 : NCover := subtree 0x8e4c8fab7
private theorem part106_ok : safe part106 1013599263 9795520512 := by decide +kernel

private def part107 : NCover := subtree 0xca80b505e09c1585b507ea80f5421814c1185702606c0b84f40f837540f837509e817407a06d40a608c2b8430260fd505682705e02c2dc17
private theorem part107_ok : safe part107 4278772767 29386561536 := by decide +kernel

private def part108 : NCover := subtree 0x2a83703ea13d02eaa05304615c2181303603c1fa16d016a09c1782b
private theorem part108_ok : safe part108 14074293279 29386561536 := by decide +kernel

private def part109 : NCover := subtree 0x2a16d505e09c1580b507eaa06d026814c1185708603c0b84f41b81f
private theorem part109_ok : safe part109 23869813791 29386561536 := by decide +kernel

private def join110 : NCover := .three part107 part108 part109
private theorem join110_ok : safe join110 4278772767 9795520512 :=
  TriplingChargedClassRank.three (a:=4278772767) (s:=9795520512) part107_ok part108_ok part109_ok

private def part111 : NCover := subtree 0xc3b
private theorem part111_ok : safe part111 7543946271 9795520512 := by decide +kernel

private def join112 : NCover := .three part106 join110 part111
private theorem join112_ok : safe join112 1013599263 3265173504 :=
  TriplingChargedClassRank.three (a:=1013599263) (s:=3265173504) part106_ok join110_ok part111_ok

private def part113 : NCover := subtree 0xd2a02d05682f04e16d41faa81b50298230ae10c0980f02e13d03e0dc69e2bc5bd9f541faa03d50298230ae10c0981b02e13d06e07d505682705e02c2dd6f
private theorem part113_ok : safe part113 2101990431 88159684608 := by decide +kernel

private def part114 : NCover := subtree 0xcaa13d5508605304615c0981b01e05c1fa07c1ba80b415a09c1785b50b6a82705e0ac05a83f427a05d40da814c1185708604c07a0dc0f8d4c578b7
private theorem part114_ok : safe part114 31488551967 88159684608 := by decide +kernel

private def part115 : NCover := subtree 0xd6b
private theorem part115_ok : safe part115 60875113503 88159684608 := by decide +kernel

private def join116 : NCover := .three part113 part114 part115
private theorem join116_ok : safe join116 2101990431 29386561536 :=
  TriplingChargedClassRank.three (a:=2101990431) (s:=29386561536) part113_ok part114_ok part115_ok

private def part117 : NCover := subtree 0xd67
private theorem part117_ok : safe part117 11897510943 29386561536 := by decide +kernel

private def part118 : NCover := subtree 0x2a80b415a09c1785b503e0dd07e84f40baa04d0298230ae10c0d80f
private theorem part118_ok : safe part118 21693031455 29386561536 := by decide +kernel

private def join119 : NCover := .three join116 part117 part118
private theorem join119_ok : safe join119 2101990431 9795520512 :=
  TriplingChargedClassRank.three (a:=2101990431) (s:=9795520512) join116_ok part117_ok part118_ok

private def part120 : NCover := subtree 0x2aa13d5409a05304615c2181b01e05c1fa0dc0fa16d01682b41382f
private theorem part120_ok : safe part120 5367163935 9795520512 := by decide +kernel

private def part121 : NCover := subtree 0xd63
private theorem part121_ok : safe part121 8632337439 9795520512 := by decide +kernel

private def join122 : NCover := .three join119 part120 part121
private theorem join122_ok : safe join122 2101990431 3265173504 :=
  TriplingChargedClassRank.three (a:=2101990431) (s:=3265173504) join119_ok part120_ok part121_ok

private def part123 : NCover := subtree 0x8e6c4f927
private theorem part123_ok : safe part123 3190381599 3265173504 := by decide +kernel

private def join124 : NCover := .three join112 join122 part123
private theorem join124_ok : safe join124 1013599263 1088391168 :=
  TriplingChargedClassRank.three (a:=1013599263) (s:=1088391168) join112_ok join122_ok part123_ok

private def join125 : NCover := .three part104 part105 join124
private theorem join125_ok : safe join125 288005151 362797056 :=
  TriplingChargedClassRank.three (a:=288005151) (s:=362797056) part104_ok part105_ok join124_ok

private def join126 : NCover := .two part103 join125
private theorem join126_ok : safe join126 106606623 181398528 :=
  TriplingChargedClassRank.two (a:=106606623) (s:=181398528) part103_ok join125_ok

private def join127 : NCover := .two part102 join126
private theorem join127_ok : safe join127 15907359 90699264 :=
  TriplingChargedClassRank.two (a:=15907359) (s:=90699264) part102_ok join126_ok

private def part128 : NCover := subtree 0x83b
private theorem part128_ok : safe part128 61256991 90699264 := by decide +kernel

private def join129 : NCover := .two join127 part128
private theorem join129_ok : safe join129 15907359 45349632 :=
  TriplingChargedClassRank.two (a:=15907359) (s:=45349632) join127_ok part128_ok

private def part130 : NCover := subtree 0x1433a0a31662ad43fa24c43873
private theorem part130_ok : safe part130 38582175 45349632 := by decide +kernel

private def join131 : NCover := .two join129 part130
private theorem join131_ok : safe join131 15907359 22674816 :=
  TriplingChargedClassRank.two (a:=15907359) (s:=22674816) join129_ok part130_ok

private def join132 : NCover := .three part88 join101 join131
private theorem join132_ok : safe join132 790815 7558272 :=
  TriplingChargedClassRank.three (a:=790815) (s:=7558272) part88_ok join101_ok join131_ok

private def part133 : NCover := subtree 0xd0dcc11e5f1c789f43f56cbc74febf977c4fa1f
private theorem part133_ok : safe part133 3310239 22674816 := by decide +kernel

private def part134 : NCover := subtree 0xd83
private theorem part134_ok : safe part134 10868511 68024448 := by decide +kernel

private def part135 : NCover := subtree 0x32a8775541782705602c2da83703eaaa04d08605304615c0d80f02e13c1fa17d4258470d60ed0cea1cd0fe89310e0a31662ac6de27d578ccd95d77
private theorem part135_ok : safe part135 33543327 612220032 := by decide +kernel

private def part136 : NCover := subtree 0xd37
private theorem part136_ok : safe part136 237616671 612220032 := by decide +kernel

private def part137 : NCover := subtree 0x1433a0a31662ad510e24c3f873
private theorem part137_ok : safe part137 441690015 1224440064 := by decide +kernel

private def part138 : NCover := subtree 0xa0ed50d684b08e17d0eea80b415a09c1785b503e0dd07e84f40baa04d0298230ae10c0d80f
private theorem part138_ok : safe part138 1053910047 3673320192 := by decide +kernel

private def part139 : NCover := subtree 0xd2b
private theorem part139_ok : safe part139 2278350111 3673320192 := by decide +kernel

private def part140 : NCover := subtree 0xd4be95541b81f509ea03d50298230ae10c0981b02e0fd0b680b504e0bc1587750d684709617c1d975c4f92786683b50eeaa13d407aa10c0a608c2b81303605c1fa0dc0fa16d01682b41782754258470d617e17c2b
private theorem part140_ok : safe part140 3502790175 11019960576 := by decide +kernel

private def part141 : NCover := subtree 0xaa1dd42daa0bc1382b016a07c1baaa06d0268430298230ae03c0b84f07ea1ad09611c2f83b
private theorem part141_ok : safe part141 7176110367 11019960576 := by decide +kernel

private def part142 : NCover := subtree 0xa0ed542384b0d617d0eea83703ea817407a813421814c1185703613c1fa16d016a0bc1382b
private theorem part142_ok : safe part142 10849430559 33059881728 := by decide +kernel

private def part143 : NCover := subtree 0xd33
private theorem part143_ok : safe part143 21869391135 33059881728 := by decide +kernel

private def part144 : NCover := subtree 0xc83b50be86b42384b5506e07d427aaa05304615c2181303603c0b83f42da02d41382f0561de938e5ce397f
private theorem part144_ok : safe part144 32889351711 99179645184 := by decide +kernel

private def part145 : NCover := subtree 0xaa1dd507ea05d01e81b508605304615c0984f40f83742da82b41382f016a84b08e1ac2f83b
private theorem part145_ok : safe part145 65949233439 99179645184 := by decide +kernel

private def part146 : NCover := subtree 0xa0ed42fa1ad09611d0eeaa82705e0ac0585b5427aa06d026814c1185708603c0b83f41b81f
private theorem part146_ok : safe part146 99009115167 99179645184 := by decide +kernel

private def join147 : NCover := .three part144 part145 part146
private theorem join147_ok : safe join147 32889351711 33059881728 :=
  TriplingChargedClassRank.three (a:=32889351711) (s:=33059881728) part144_ok part145_ok part146_ok

private def join148 : NCover := .three part142 part143 join147
private theorem join148_ok : safe join148 10849430559 11019960576 :=
  TriplingChargedClassRank.three (a:=10849430559) (s:=11019960576) part142_ok part143_ok join147_ok

private def join149 : NCover := .three part140 part141 join148
private theorem join149_ok : safe join149 3502790175 3673320192 :=
  TriplingChargedClassRank.three (a:=3502790175) (s:=3673320192) part140_ok part141_ok join148_ok

private def join150 : NCover := .three part138 part139 join149
private theorem join150_ok : safe join150 1053910047 1224440064 :=
  TriplingChargedClassRank.three (a:=1053910047) (s:=1224440064) part138_ok part139_ok join149_ok

private def join151 : NCover := .two part137 join150
private theorem join151_ok : safe join151 441690015 612220032 :=
  TriplingChargedClassRank.two (a:=441690015) (s:=612220032) part137_ok join150_ok

private def join152 : NCover := .three part135 part136 join151
private theorem join152_ok : safe join152 33543327 204073344 :=
  TriplingChargedClassRank.three (a:=33543327) (s:=204073344) part135_ok part136_ok join151_ok

private def part153 : NCover := subtree 0x976c4f927
private theorem part153_ok : safe part153 101567775 612220032 := by decide +kernel

private def part154 : NCover := subtree 0xaa85f509611c35a1de5509eaa814c1185708604c0d80f02e0fd03e0dd405a82f04e0ac2d8f7ce397f541b81f540ba03d409a05304615c2181b09e0fd0b680b415a0bc1383b50518b3156a1fd10e24c39867
private theorem part154_ok : safe part154 305641119 612220032 := by decide +kernel

private def part155 : NCover := subtree 0x2aaa21c4987f0e60a31662ac33a0ed50d684709617d50b6a0ad04e0bc05a81f06eaa81b409a05304615c2180f02e13c1f877
private theorem part155_ok : safe part155 509714463 612220032 := by decide +kernel

private def join156 : NCover := .three part153 part154 part155
private theorem join156_ok : safe join156 101567775 204073344 :=
  TriplingChargedClassRank.three (a:=101567775) (s:=204073344) part153_ok part154_ok part155_ok

private def part157 : NCover := subtree 0xd7b
private theorem part157_ok : safe part157 169592223 204073344 := by decide +kernel

private def join158 : NCover := .three join152 join156 part157
private theorem join158_ok : safe join158 33543327 68024448 :=
  TriplingChargedClassRank.three (a:=33543327) (s:=68024448) join152_ok join156_ok part157_ok

private def part159 : NCover := subtree 0xc3e738e5fe13c5f723f98d41da974c4fd870beaa0dc0fa0fd40ba81b409a05304615c2180f09ea02d05682f04e16c3ba19d0518b3156873512621c3f903c4faaf
private theorem part159_ok : safe part159 56218143 68024448 := by decide +kernel

private def join160 : NCover := .three part134 join158 part159
private theorem join160_ok : safe join160 10868511 22674816 :=
  TriplingChargedClassRank.three (a:=10868511) (s:=22674816) part134_ok join158_ok part159_ok

private def part161 : NCover := subtree 0x8ffc01803
private theorem part161_ok : safe part161 18426783 22674816 := by decide +kernel

private def join162 : NCover := .three part133 join160 part161
private theorem join162_ok : safe join162 3310239 7558272 :=
  TriplingChargedClassRank.three (a:=3310239) (s:=7558272) part133_ok join160_ok part161_ok

private def part163 : NCover := subtree 0x8f8c8fab7
private theorem part163_ok : safe part163 5829663 7558272 := by decide +kernel

private def join164 : NCover := .three join132 join162 part163
private theorem join164_ok : safe join164 790815 2519424 :=
  TriplingChargedClassRank.three (a:=790815) (s:=2519424) join132_ok join162_ok part163_ok

private def part165 : NCover := subtree 0xd48e8bd4eecd885c8fd1b
private theorem part165_ok : safe part165 1630623 2519424 := by decide +kernel

private def part166 : NCover := subtree 0x885c8fd1f
private theorem part166_ok : safe part166 2470431 2519424 := by decide +kernel

private def join167 : NCover := .three join164 part165 part166
private theorem join167_ok : safe join167 790815 839808 :=
  TriplingChargedClassRank.three (a:=790815) (s:=839808) join164_ok part165_ok part166_ok

private def join168 : NCover := .three part86 part87 join167
private theorem join168_ok : safe join168 230943 279936 :=
  TriplingChargedClassRank.three (a:=230943) (s:=279936) part86_ok part87_ok join167_ok

private def join169 : NCover := .three part84 part85 join168
private theorem join169_ok : safe join169 44319 93312 :=
  TriplingChargedClassRank.three (a:=44319) (s:=93312) part84_ok part85_ok join168_ok

private def part170 : NCover := subtree 0x6b29befcb6ab23c39aa4bc89a91b22e40d21e33c33a0ed42fa847096b0cb5aaa84b08eb0c2f96b076aa43c67a90348b91b4979135d061fc39867
private theorem part170_ok : safe part170 75423 279936 := by decide +kernel

private def part171 : NCover := subtree 0x34efe09d54eef19d89eb9d85ddbbaf89f8bf15e3bc7f8de23e2354b5aa11c2586b0be0ed743a90f19ea91723640d2264bc33cecf21dff
private theorem part171_ok : safe part171 168735 279936 := by decide +kernel

private def part172 : NCover := subtree 0x1550be86b4258472d60ed0ceaa44c97a91b22e40d19e43d512621c3f873
private theorem part172_ok : safe part172 262047 279936 := by decide +kernel

private def join173 : NCover := .three part170 part171 part172
private theorem join173_ok : safe join173 75423 93312 :=
  TriplingChargedClassRank.three (a:=75423) (s:=93312) part170_ok part171_ok part172_ok

private def join174 : NCover := .three part83 join169 join173
private theorem join174_ok : safe join174 13215 31104 :=
  TriplingChargedClassRank.three (a:=13215) (s:=31104) part83_ok join169_ok join173_ok

private def part175 : NCover := subtree 0x340ce067033819833819833a06720cd07712c198330660cc198330660ce507791c44e00c0183306740cc19c0cc19c0ce5c960ec81750df98330660cc19833
private theorem part175_ok : safe part175 23583 31104 := by decide +kernel

private def join176 : NCover := .three join82 join174 part175
private theorem join176_ok : safe join176 2847 10368 :=
  TriplingChargedClassRank.three (a:=2847) (s:=10368) join82_ok join174_ok part175_ok

private def part177 : NCover := subtree 0x3007803807431600c01a18b00600c1dc01e8038ff00e01c03807
private theorem part177_ok : safe part177 6303 10368 := by decide +kernel

private def part178 : NCover := subtree 0x141daaa14b1862fd501e81b50918c317e84dc01803813600c018bb10604c0ba41d0998030064ad58e638b0071ae37ae73cdee7b8f6837c018eb6106fdf0980b1c7026c0180395116a88f1ae23c45a12c2385f42faa22d11e88f1ae22d08e12ded8bb
private theorem part178_ok : safe part178 9759 20736 := by decide +kernel

private def part179 : NCover := subtree 0x1610609b00600c5d867
private theorem part179_ok : safe part179 20127 20736 := by decide +kernel

private def join180 : NCover := .two part178 part179
private theorem join180_ok : safe join180 9759 10368 :=
  TriplingChargedClassRank.two (a:=9759) (s:=10368) part178_ok part179_ok

private def join181 : NCover := .three join176 part177 join180
private theorem join181_ok : safe join181 2847 3456 :=
  TriplingChargedClassRank.three (a:=2847) (s:=3456) join176_ok part177_ok join180_ok

private def join182 : NCover := .two part52 join181
private theorem join182_ok : safe join182 1119 1728 :=
  TriplingChargedClassRank.two (a:=1119) (s:=1728) part52_ok join181_ok

def cover : NCover := .two join51 join182
theorem checked : gSafe TriplingJoint224225Seven.marks 38 38 cover 255 864=true :=
  TriplingChargedClassRank.two (a:=255) (s:=864) join51_ok join182_ok

/-- The original group descends at the supplied parent B. Every comparison
uses its original strict Below premise and the physical 38n budget. -/
theorem descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(255+864*k)≤TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<255+864*k ∧ (P (255+864*k) ↔ P y) := by
  obtain ⟨y,positive,smaller,label⟩ := gSafe_sound hp (prices TriplingJoint224225Seven.marks)
    below cover 255 864 k checked budget
  exact ⟨y,positive,by omega,label⟩

#print axioms checked
#print axioms descent
end CollatzConjecture.TriplingJoint224225Group93
