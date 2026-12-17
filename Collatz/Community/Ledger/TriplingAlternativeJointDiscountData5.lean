import Collatz.Community.Ledger.TriplingAlternativeJointDiscountCore
namespace CollatzConjecture.TriplingAlternativeJointDiscountRank
open private ProofTree check checked_two checked_three certLeaf certTwo certThree tag314 tag325 tag235
 from Collatz.Community.Ledger.TriplingAlternativeJointDiscountCore
open private word from Collatz.Community.Ledger.TriplingAlternativeThreeRank
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private def finite235_7 : List (ℕ × ℕ × ProofTree) := [
  (336, 1728, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (912, 10368, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (4368, 10368, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (7824, 10368, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (2640, 3456, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (3216, 3456, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (19440, 69984, certLeaf 360 (TriplingProfile214.unpack 1000 0x2b82bd8b4b065675dfe3c3) (TriplingProfile214.unpack 1000 0x4dd8e104df780b98e9f8bb)),
  (42768, 139968, certLeaf 480 (TriplingProfile214.unpack 1000 0x26d5e2cbd97501c35a) (TriplingProfile214.unpack 1000 0x631e81dec56b2f6d5)),
  (112752, 139968, certLeaf 480 (TriplingProfile214.unpack 1000 0x26d5e2cbd97501c35a) (TriplingProfile214.unpack 1000 0x631e81dec56b2f6d5)),
  (66096, 69984, certLeaf 360 (TriplingProfile214.unpack 1000 0x2b82bd8b4b065675dfe3c3) (TriplingProfile214.unpack 1000 0x4dd8e104df780b98e9f8bb)),
  (2160, 23328, certLeaf 1439 (TriplingProfile214.unpack 1000 0x26d5e2be982d3ee093) (TriplingProfile214.unpack 1000 0x631e548837c9d21f0)),
  (12528, 23328, certLeaf 203 (TriplingProfile214.unpack 1000 0xbfaf24a3925c2c52d216da4) (TriplingProfile214.unpack 1000 0x86964949298aa983684d872)),
  (240, 864, certLeaf 576 (TriplingProfile214.unpack 1000 0x120052af2e99029f7f409dac43) (TriplingProfile214.unpack 1000 0x2da26b4c84e1e301af9e05d22)),
  (816, 2592, certLeaf 304 (TriplingProfile214.unpack 1000 0x1f52691eb6160e11989ecb1b86b56) (TriplingProfile214.unpack 1000 0x9886369dcc67e1754d477a8f0b5e)),
  (2544, 2592, certLeaf 304 (TriplingProfile214.unpack 1000 0x1f52691eb6160e11989ecb1b86b56) (TriplingProfile214.unpack 1000 0x9886369dcc67e1754d477a8f0b5e)),
  (160, 1296, certLeaf 3073 (TriplingProfile214.unpack 1000 0x24018f8388d9ab00a13a0956bdafd538a8) (TriplingProfile214.unpack 1000 0x1986ad935244ce9d6f2fb00e3958850279)),
  (1120, 1296, certLeaf 3073 (TriplingProfile214.unpack 1000 0x32e8998efd39c8dd102efcf5138) (TriplingProfile214.unpack 1000 0x17b6eddcafbc490c03f1c2a2c73)),
  (6552, 15552, certLeaf 304 (TriplingProfile214.unpack 1000 0x5cdcd0b114b534284d4a49975) (TriplingProfile214.unpack 1000 0xb410f799da05522ccfd419fd1)),
  (42840, 62208, certLeaf 1536 (TriplingProfile214.unpack 1000 0x24b06177e3ed1c12e5ba7052d) (TriplingProfile214.unpack 1000 0x19c4b8d15aea46d701e20b847)),
  (120, 144, certLeaf 911 (TriplingProfile214.unpack 1000 0x11c609830063390c146a16cfd0a) (TriplingProfile214.unpack 1000 0x222c467979c0a2ef98d69ba763c)),
  (11464, 23328, certLeaf 90 (TriplingProfile214.unpack 1000 0x557429f0c82793c7d8) (TriplingProfile214.unpack 1000 0x22bfec823f72d94a61)),
  (808, 1296, certLeaf 3237 (TriplingProfile214.unpack 1000 0xa44f483bde39ba50bd44230c95c7bd013) (TriplingProfile214.unpack 1000 0xbbd7277deedcf347051c9bd57dcbbdf4)),
  (136, 144, certLeaf 456 (TriplingProfile214.unpack 1000 0x51bfd4dbda7f78bded02225e85773) (TriplingProfile214.unpack 1000 0x30fd5c8d357743b6290930789603b)),
  (100, 144, certLeaf 456 (TriplingProfile214.unpack 1000 0xdb158b1335b6a6bd77af91468beeb) (TriplingProfile214.unpack 1000 0x429b621ac08539a5ea32fe5cec127))]
private theorem checked235_7 : finite235_7.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true := by decide +kernel

private def finite235_8 : List (ℕ × ℕ × ProofTree) := [
  (692, 1296, certLeaf 304 (TriplingProfile214.unpack 1000 0x3a5c3554f39b23c4282bf278) (TriplingProfile214.unpack 1000 0xedea16028a4d0b7b9ed4d53)),
  (900, 1296, certLeaf 1214 (TriplingProfile214.unpack 1000 0x16e87c82da96231e715eb167e947c) (TriplingProfile214.unpack 1000 0x2e3caa588c6941910bbdf3bf3a240)),
  (28, 144, certLeaf 882322440192 (TriplingProfile214.unpack 1000 0x7b1b3866a2b2410f318ea3d381197a5e1ba12faabd) (TriplingProfile214.unpack 1000 0x852f7751af5948c59a461bc1367eb438f0078be4e)),
  (44, 1296, certLeaf 304 (TriplingProfile214.unpack 1000 0x3a5c3554f39b23c4282bf278) (TriplingProfile214.unpack 1000 0xedea16028a4d0b7b9ed4d53)),
  (1110, 2592, certLeaf 456 (TriplingProfile214.unpack 1000 0x2871b1bc88eb5f288c9ca665) (TriplingProfile214.unpack 1000 0x53472521fc6b71a85a025b63)),
  (90, 1152, certLeaf 683 (TriplingProfile214.unpack 1000 0x9665ef24d4a4ac438d173a8287ce) (TriplingProfile214.unpack 1000 0xbad997f5be94ac95ac4e59609a78)),
  (666, 1152, certLeaf 683 (TriplingProfile214.unpack 1000 0x9665ef24d4a4ac438d173a8287ce) (TriplingProfile214.unpack 1000 0xbad997f5be94ac95ac4e59609a78)),
  (178, 324, certLeaf 3137146454016 (TriplingProfile214.unpack 1000 0x4e970bc8fd70f89c622b55b7d28053023d7) (TriplingProfile214.unpack 1000 0x9d4d082ad99a4a15d343e15eefcbf2f1244)),
  (449, 1296, certLeaf 304 (TriplingProfile214.unpack 1000 0x3a5c3554f39b23c4282bf278) (TriplingProfile214.unpack 1000 0xedea16028a4d0b7b9ed4d53)),
  (225, 432, certLeaf 768 (TriplingProfile214.unpack 1000 0x1c7f7b63301e88226621fc49a8cabde0) (TriplingProfile214.unpack 1000 0x2046f7e4669683e7f749655cb91d7fd)),
  (1513, 3456, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (765, 1728, certLeaf 768 (TriplingProfile214.unpack 1000 0x1c7f7b63301e88226621fc49a8cabde0) (TriplingProfile214.unpack 1000 0x2046f7e4669683e7f749655cb91d7fd)),
  (957, 5184, certLeaf 810 (TriplingProfile214.unpack 1000 0x222abd97bdc1b42e846bb716378) (TriplingProfile214.unpack 1000 0x3d25bb3b32a7a6ab1e693944d05)),
  (2685, 5184, certLeaf 1619 (TriplingProfile214.unpack 1000 0xef3773840271bc361eee22eee0c) (TriplingProfile214.unpack 1000 0x77b816d5f057ba67cf2967747a1)),
  (4413, 5184, certLeaf 102 (TriplingProfile214.unpack 1000 0x2dc95b91e7a5ae59508879aa67be1) (TriplingProfile214.unpack 1000 0x957b88a776911b43991d1c2dabff)),
  (163, 2592, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (1459, 5184, certLeaf 513 (TriplingProfile214.unpack 1000 0x59f5856d05526a7f973fbbda9) (TriplingProfile214.unpack 1000 0xff01ba531ded74593862a7454)),
  (4051, 10368, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (9235, 10368, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (595, 1296, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (1027, 1296, certLeaf 1214 (TriplingProfile214.unpack 1000 0x288aaf0993a3358d00e0328a19) (TriplingProfile214.unpack 1000 0x6f90b1954839538c8fcd6e1a53)),
  (307, 34992, certLeaf 513 (TriplingProfile214.unpack 1000 0x5579dbbf9979a0b19b69190) (TriplingProfile214.unpack 1000 0x8565c92e2866c6eb8de78df)),
  (11971, 104976, certLeaf 120 (TriplingProfile214.unpack 1000 0x25fef9b55d2fa833b7c381ae2) (TriplingProfile214.unpack 1000 0xd8769831ea973e0bc33761dc)),
  (46963, 104976, certLeaf 120 (TriplingProfile214.unpack 1000 0x25fef9b55d2fa833b7c381ae2) (TriplingProfile214.unpack 1000 0xd8769831ea973e0bc33761dc))]
private theorem checked235_8 : finite235_8.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true := by decide +kernel

private def finite235_9 : List (ℕ × ℕ × ProofTree) := [
  (81955, 209952, certLeaf 120 (TriplingProfile214.unpack 1000 0x25fef9b55d2fa833b7c381ae2) (TriplingProfile214.unpack 1000 0xd8769831ea973e0bc33761dc)),
  (1026739, 1679616, certLeaf 992612745217 (TriplingProfile214.unpack 1000 0x4ec27b75ddf55c0aee2) (TriplingProfile214.unpack 1000 0x27569ccf74d8f6a6c82)),
  (606835, 839808, certLeaf 864 (TriplingProfile214.unpack 1000 0x3df05e6785c64e43cbc43279) (TriplingProfile214.unpack 1000 0x74529360943eea5b23ed1601)),
  (396883, 419904, certLeaf 120 (TriplingProfile214.unpack 1000 0x25fef9b55d2fa833b7c381ae2) (TriplingProfile214.unpack 1000 0xd8769831ea973e0bc33761dc)),
  (58627, 209952, certLeaf 513 (TriplingProfile214.unpack 1000 0x56eb59ad04ab9966b4e774fb) (TriplingProfile214.unpack 1000 0x3a4c37c585d13b44c4cfb2ed)),
  (163603, 209952, certLeaf 513 (TriplingProfile214.unpack 1000 0x56eb59ad04ab9966b4e774fb) (TriplingProfile214.unpack 1000 0x3a4c37c585d13b44c4cfb2ed)),
  (4195, 104976, certLeaf 320 (TriplingProfile214.unpack 1000 0x10fd933452fbc2c3a2c) (TriplingProfile214.unpack 1000 0x2b5d4776a0177ad729)),
  (144163, 419904, certLeaf 864 (TriplingProfile214.unpack 1000 0xbfa8334e27b7f6dbfd2f86b) (TriplingProfile214.unpack 1000 0x5e965cc884447a36fddd3b9)),
  (15859, 34992, certLeaf 480 (TriplingProfile214.unpack 1000 0x28661bd5bfdeda9dfb) (TriplingProfile214.unpack 1000 0x645e81a7d4967a1f9)),
  (355, 432, certLeaf 513 (TriplingProfile214.unpack 1000 0x8678f43d9a19a65e13e) (TriplingProfile214.unpack 1000 0x4ec27a7bd4e2c434b11)),
  (55, 72, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0x1545c34e3e296df303318b06bcee64da9) (TriplingProfile214.unpack 1000 0x13925a2adfb07e3755ba1b77cc76dd910)),
  (39, 648, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0x64df5ebe201322d501fb09c8d2fb0409358dc) (TriplingProfile214.unpack 1000 0x1664d8d06a6f2fe4c2c62278961f717d1cd6c)),
  (255, 648, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0xef3773840271bc361eee22eee0c) (TriplingProfile214.unpack 1000 0x77b816d5f057ba67cf2967747a1)),
  (471, 648, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0x222abd97bdc1b42e846bb716378) (TriplingProfile214.unpack 1000 0x3d25bb3b32a7a6ab1e693944d05)),
  (63, 216, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0x1c7f7b63301e88226621fc49a8cabde0) (TriplingProfile214.unpack 1000 0x2046f7e4669683e7f749655cb91d7fd)),
  (186931, 1679616, certLeaf 513 (TriplingProfile214.unpack 1000 445455724571617711615582649769) (TriplingProfile214.unpack 1000 1262732261178634987984378295380)),
  (288, 864, certLeaf 1176429920256 (TriplingProfile214.unpack 1000 0x2bdf18dbf59fde8ee438548e49a763a74afa970f690afc369633cb9c5893b9d04d4772007) (TriplingProfile214.unpack 1000 0x14390a05cdfd048d296e2a3ad7dde0e2019d750a9aec5e75985336c81bdcd3c5cfa1a7e6748ba6316bc8a4165f279516730cbfa394691b35098850683d4234d)),
  (720, 864, certLeaf 784286613504 (TriplingProfile214.unpack 1000 0x2bdf18dbf59fde8ee438548e49a763a74afa970f690afc369633cb9c5893b9d04d4772007) (TriplingProfile214.unpack 1000 0x797bd2d283b4ae66b7c2c07dbc86bed1b5905c8647931f5ebbc2d5afe2298e32e4245fd886e1e1077fd05b6d4dfec33b097a625e61)),
  (64, 144, certLeaf 8760 (TriplingProfile214.unpack 1000 0x74c031284a) (TriplingProfile214.unpack 1000 0x35924079ed9c65709ef79837242a4d0776f88218a3e3540c71d5e985fc8a2822b15eb979)),
  (3280, 3888, certLeaf 784286613504 (TriplingProfile214.unpack 1000 0x54cfd6b2081b2b5cb6989892ee10936a78aa7f3862fe2cd1940) (TriplingProfile214.unpack 1000 0x315b3b00d4d11bb27d3515a4be74390e004b28648f56be17d6c7e9adc0b0)),
  (1096, 7776, certLeaf 8760 (TriplingProfile214.unpack 1000 0xa49c2fcc0df3cca43ab) (TriplingProfile214.unpack 1000 0x1ea62e1ccf9e13eb3b47ca512e3c47559014d80796162f9ccfe303cc7bafd7f28005f7ffb42761918ecd769c4e16faae97bf4b07ee3743c626c585b3d84bf97d4dcae12b8b0105e2ccda)),
  (376, 1296, certLeaf 294912 (TriplingProfile214.unpack 1000 0x58c44f88324f2d5cf) (TriplingProfile214.unpack 1000 0x2bf24907b1a0b8c653e3d7a0b8e99d7ab2003fe92317bcc995b95047d3)),
  (404, 432, certLeaf 167130867695616 (TriplingProfile214.unpack 1000 0x2c5e6b2fae68f385badc0f12cbe443d918bdc4) (TriplingProfile214.unpack 1000 0xa0bac6062a04dd84327a93243bf80624a9b2e2be42e4657490fefb3d2981c5a93f81a6c9713d6d0cf6dd504bfdbd162d346c9ac78377920d789582)),
  (124, 288, certLeaf 4705719681024 (TriplingProfile214.unpack 1000 0x367f30d34ef0bd66f7f79174c9636a429d00428e4949665057aab99740a04af9d1a1cb66c426ccb79380) (TriplingProfile214.unpack 1000 0x59621239a20202ba97daeb4e38f56da172f307d1e0b69da416cb61692b1eda2dfae7f1e6f777cd9ba43e446e92c387d1))]
private theorem checked235_9 : finite235_9.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true := by decide +kernel

private def finite235_10 : List (ℕ × ℕ × ProofTree) := [
  (268, 288, certLeaf 3718125561002 (TriplingProfile214.unpack 1000 0x593a0640b96c630ccb36408b5b66d8ae7ca8beed9c0b8baa) (TriplingProfile214.unpack 1000 0xb6a4c6a43eb7ce62202870cc06a1b9788a1afddf41d224f96bf838921c32c)),
  (140, 144, certLeaf 89234388025344 (TriplingProfile214.unpack 1000 0x697c9e7018b3aad06fefba) (TriplingProfile214.unpack 1000 0x8ba8d0124ada4ee56bb5f5e5f35cf6f284bd7aa895f18c4bf22699db444cca5b4060c91fa30e2dffda925321b4f8a6a97c34a76a06125132a7eb9d4)),
  (6, 576, certLeaf 14925840 (TriplingProfile214.unpack 1000 0x51b217f395f94a2e72f9087c46464a8b67f2ae6a4365) (TriplingProfile214.unpack 1000 0x3281e8b406bdfe5675bb1ba399ee61d552397415f8c45071183f0629ec7043ce319df95e112226df516f550869e44cebdaf1)),
  (342, 864, certLeaf 14925840 (TriplingProfile214.unpack 1000 0x707d4ed734b142ed16cee470d40cc4773c2eb601a7809f4c2320f265e81a506205bee) (TriplingProfile214.unpack 1000 0x1d94137f1203d0a60932cee1df0f39c0304feb690ea980fd02044832d088049fb1817be463932429d989f897a21c9e06e021810ed9c08b89f0aeb1876f4ea32cb7935cf)),
  (438, 1728, certLeaf 3304977334272 (TriplingProfile214.unpack 1000 0x1956bb3151926722fdf13517940aea9d2a06d6a0ac1b2c21e07e36ec9f2804bdb7) (TriplingProfile214.unpack 1000 0x16ff1ec97452b3f0c8f9890772ebb703ea74ccabdeacacc108955073c3c2a1f365b8b1daeae87830cfab434afa55c74549ff564e3aa6764ce004d322)),
  (30, 192, certLeaf 73526870016 (TriplingProfile214.unpack 1000 0x18bc15c16219947230442697c6916798aa) (TriplingProfile214.unpack 1000 0x34721baf7c554b08259dfcc965003b144c7c1b884af6ff9dad3f5ca6cc682cddebf)),
  (462, 576, certLeaf 44617194012672 (TriplingProfile214.unpack 1000 0x1658c9636fa2) (TriplingProfile214.unpack 1000 0x52880555de57cf1b405fc330374757825bcf66a2815ad88a64c6d8e)),
  (174, 192, certLeaf 1540 (TriplingProfile214.unpack 1000 0x160b1809d4d48dbcd6cdbddbbd8d43cf8467abc045914c9dd1983dcbc97c30) (TriplingProfile214.unpack 1000 0xcc4b4f1b2fad34e25a46c8bdfd29151bc1385304180050bc6e8833601e59f8b122fa5d)),
  (577, 864, certLeaf 392143306752 (TriplingProfile214.unpack 1000 0x7e2d2ebacaed73e538b0c559e07921b72918ac34e89dd26b4df4f5fc24d303da039a7d3e547ce0680868accf6629cffb6) (TriplingProfile214.unpack 1000 0x691514daa018ccb37079cbb290c67f72ef42b8d09f38ef44dd)),
  (97, 288, certLeaf 619710870493 (TriplingProfile214.unpack 1000 0x23be1c223eed20d9fb6e168b8638c2fb0a0b7b17d0157) (TriplingProfile214.unpack 1000 0x2682b575d8c963)),
  (9, 48, certLeaf 65357217792 (TriplingProfile214.unpack 1000 0x5a7a64a1feafbd9405e04b79da46ff4d50de631c2969507af24c2e9589) (TriplingProfile214.unpack 1000 0x1040e4b0e738c5fe1bd01abc66a3b2a61d894e0578b6cce72d17a89d06bfbb7109)),
  (37, 96, certLeaf 3718284035959 (TriplingProfile214.unpack 1000 0x379a9e54586b74c114e54a6a562a81f5e1abcb8fd78cdb122db574a5ab515394ba6) (TriplingProfile214.unpack 1000 0x656a0a20dc98016eb9fc3115340674c29f8cf)),
  (13, 96, certLeaf 3718600695654 (TriplingProfile214.unpack 1000 0x55a9b1b8d9c09d660cd1c6083bcc718009091c7c426439cb5e) (TriplingProfile214.unpack 1000 0x169e816fb8d76040b7c7ed5be0610d8f703a91fc05fefb6392b341fdd3f3)),
  (61, 576, certLeaf 619726911690 (TriplingProfile214.unpack 1000 0x1aad1799552adcd87a9e99ee4a01a161221a5f2581b) (TriplingProfile214.unpack 1000 0x233e8729fb7eb5efc72e4feae2c96823d79fd049)),
  (1533, 3456, certLeaf 393216 (TriplingProfile214.unpack 1000 0x53a380fcc9c993be7762f38b8c33526b66d7edeaddda595fb9d9b12b6) (TriplingProfile214.unpack 1000 0x758fc14f50eb911bc22d267ea8454ecdbb70dccfa7b49288261f7c665e9c99777037571c61af0fda59250e210149d)),
  (3, 48, certLeaf 7450912599536 (TriplingProfile214.unpack 1000 0x1656f5fed741533a4e6647cfe01ba979dfbca61e7fab6eca6bdb7a0744ae74e2a8d54e5dd6b114a7bf09bdebc9ca75246a9784) (TriplingProfile214.unpack 1000 0xf76bdaafe0766b41681059b45eaefcce39157aff856765c471cac40c0a)),
  (19, 432, certLeaf 663552 (TriplingProfile214.unpack 1000 0xe68a5cd086a78d354879a374ebf8e01371a7) (TriplingProfile214.unpack 1000 0x522abdd36ca58201443033f83a110d9c502f8c8a53838f312e9c7a36bca1f1a24eeaca9be7e200ad76e77bcfc0dee0e591a8a289e68349c7fcd2f4a2afa1d90b2f)),
  (83, 96, certLeaf 44617194012672 (TriplingProfile214.unpack 1000 0x5d68de0880ecfbd0452526b3) (TriplingProfile214.unpack 1000 0x5be0774f5cf6482ac78308111f81116cacff2564ccf37a88fb47a89f0f3bcbb6a688daac2ce7d1f7846)),
  (43, 48, certLeaf 3718258864163 (TriplingProfile214.unpack 1000 0x1d229ec6c46215e4d4a4002d6917bb67bb7199910722d53) (TriplingProfile214.unpack 1000 0x16643f6ca17117274ef1178c5d91cbb4db66cd3a)),
  (207, 432, certLeaf 282033339236352 (TriplingProfile214.unpack 1000 0x28f369c4f168c656e179433f3) (TriplingProfile214.unpack 1000 0x66c66b8974a7c1aa8fdaf136d7e40ed52711d909a7852b6e79bb40a872988985e678801068624)),
  (664, 1296, certLeaf 1540 (TriplingProfile214.unpack 1000 0xdca77bcca57f881ed8f5b90ad611262d0ab072a3d6dea3c) (TriplingProfile214.unpack 1000 0xb880d95aa81af2bde7fd1f9d974c1dcb5f4778cffe461a03b87c52c5f7e3ca897aeba6b5e7308e704)),
  (1753, 3456, certLeaf 14872438334406 (TriplingProfile214.unpack 1000 0x123d77e8f781e2e070dd06185dfe98054780ed252924100d78c12c0a2f2402a5e4d) (TriplingProfile214.unpack 1000 0x86747908de27e96a)),
  (3049, 3456, certLeaf 14872438334406 (TriplingProfile214.unpack 1000 0x479509dcba27cff03898bb17a26dca21136700fc8ae14e0db6d0c16354645b1da5ac3c) (TriplingProfile214.unpack 1000 0x19ef85fa3de32748))]
private theorem checked235_10 : finite235_10.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true := by decide +kernel

/-- All fixed certificate chunks in this file pass the exact joint-rank checker. -/
theorem joint_data5_checked :
    (finite235_7.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true) ∧
    (finite235_8.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true) ∧
    (finite235_9.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true) ∧
    (finite235_10.all (fun d => decide (0<d.2.1) && check tag235 d.2.2 d.1 d.2.1) = true) := by
  exact ⟨checked235_7, checked235_8, checked235_9, checked235_10⟩
#print axioms joint_data5_checked
end CollatzConjecture.TriplingAlternativeJointDiscountRank
