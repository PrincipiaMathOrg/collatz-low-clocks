import Collatz.Community.Ledger.TriplingAlternative235Ladder

/-! Reuse109 complete leaves of the accepted Profile235From4 cover.
Only their224/303 and smaller-own235 requests are used. Every request is
paid at the original caller under the displayed common rank. -/
namespace CollatzConjecture.TriplingAlternative235CoveredRank
open Function TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private rank weight Bottom bottom_data rank_eq_W Free tier bottom_left
  step5 step4 step3 step314 step325 charged_step
  from Collatz.Community.Ledger.TriplingAlternativeThreeRank

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 12000

def W (b : ℕ) : ℕ :=
  if b % 288 = 244 ∨ b % 144 = 91 then TriplingAlternativeThreeRank.W b
  else 3641 * TriplingAlternativeThreeRank.W b

def Covered235 (k : ℕ) : Prop :=
  (∃ a s : ℕ, (a, s) ∈ [(96, 288),
      (7392, 7776),
      (4224, 23328),
      (168240, 279936),
      (261552, 279936),
      (624, 10368),
      (7536, 93312),
      (12144, 93312),
      (1488, 3456),
      (144, 2592),
      (1872, 2592),
      (1296, 7776),
      (11664, 23328),
      (6480, 23328),
      (22032, 23328),
      (10896, 15552),
      (5712, 23328),
      (13488, 23328),
      (1680, 2592),
      (1744, 2592),
      (304, 432),
      (112, 432),
      (56, 144),
      (72, 864),
      (2376, 6912),
      (7128, 23328),
      (14904, 23328),
      (504, 3456),
      (2232, 3456),
      (1368, 15552),
      (11736, 62208),
      (23832, 46656),
      (4824, 5184),
      (88, 432),
      (19240, 23328),
      (14056, 23328),
      (21832, 23328),
      (52, 144),
      (20, 144),
      (68, 144),
      (116, 432),
      (1124, 1296),
      (468, 1296),
      (84, 144),
      (12, 144),
      (636, 1728),
      (1404, 2592),
      (2268, 2592),
      (908, 1296),
      (332, 432),
      (92, 144),
      (102, 288),
      (54, 864),
      (822, 864),
      (270, 1152),
      (378, 576),
      (138, 144),
      (118, 324),
      (154, 324),
      (82, 108),
      (34, 108),
      (1258, 5832),
      (3202, 5832),
      (5146, 5832),
      (39634, 52488),
      (16306, 17496),
      (3346, 5832),
      (5290, 5832),
      (9502, 34992),
      (214, 324),
      (322, 324),
      (1, 864),
      (289, 864),
      (193, 864),
      (49, 96),
      (881, 1296),
      (305, 432),
      (65, 144),
      (257, 432),
      (33, 144),
      (81, 432),
      (369, 432),
      (129, 144),
      (217, 1152),
      (121, 192),
      (73, 192),
      (169, 384),
      (361, 10368),
      (745, 3456),
      (1897, 3456),
      (5, 192),
      (101, 192),
      (3709, 4608),
      (829, 1152),
      (45, 96),
      (93, 192),
      (1341, 3456),
      (3069, 3456),
      (573, 576),
      (93619, 104976),
      (27523, 34992),
      (1171, 1296),
      (35, 96),
      (11, 144),
      (59, 144),
      (27, 144),
      (31, 216),
      (423, 432),
      (23, 24)] ∧ k % s = a) ∨
    ∃ t : ℕ, 0 < t ∧ 568 + 576 * k = 1024 * 3^7161 * t - 8

private def slots : List (ℕ × ℕ) := [
  (96, 288),
  (7392, 7776),
  (4224, 23328),
  (168240, 279936),
  (261552, 279936),
  (624, 10368),
  (7536, 93312),
  (12144, 93312),
  (1488, 3456),
  (144, 2592),
  (1872, 2592),
  (1296, 7776),
  (11664, 23328),
  (6480, 23328),
  (22032, 23328),
  (10896, 15552),
  (5712, 23328),
  (13488, 23328),
  (1680, 2592),
  (1744, 2592),
  (304, 432),
  (112, 432),
  (56, 144),
  (72, 864),
  (2376, 6912),
  (7128, 23328),
  (14904, 23328),
  (504, 3456),
  (2232, 3456),
  (1368, 15552),
  (11736, 62208),
  (23832, 46656),
  (4824, 5184),
  (88, 432),
  (19240, 23328),
  (14056, 23328),
  (21832, 23328),
  (52, 144),
  (20, 144),
  (68, 144),
  (116, 432),
  (1124, 1296),
  (468, 1296),
  (84, 144),
  (12, 144),
  (636, 1728),
  (1404, 2592),
  (2268, 2592),
  (908, 1296),
  (332, 432),
  (92, 144),
  (102, 288),
  (54, 864),
  (822, 864),
  (270, 1152),
  (378, 576),
  (138, 144),
  (118, 324),
  (154, 324),
  (82, 108),
  (34, 108),
  (1258, 5832),
  (3202, 5832),
  (5146, 5832),
  (39634, 52488),
  (16306, 17496),
  (3346, 5832),
  (5290, 5832),
  (9502, 34992),
  (214, 324),
  (322, 324),
  (1, 864),
  (289, 864),
  (193, 864),
  (49, 96),
  (881, 1296),
  (305, 432),
  (65, 144),
  (257, 432),
  (33, 144),
  (81, 432),
  (369, 432),
  (129, 144),
  (217, 1152),
  (121, 192),
  (73, 192),
  (169, 384),
  (361, 10368),
  (745, 3456),
  (1897, 3456),
  (5, 192),
  (101, 192),
  (3709, 4608),
  (829, 1152),
  (45, 96),
  (93, 192),
  (1341, 3456),
  (3069, 3456),
  (573, 576),
  (93619, 104976),
  (27523, 34992),
  (1171, 1296),
  (35, 96),
  (11, 144),
  (59, 144),
  (27, 144),
  (31, 216),
  (423, 432),
  (23, 24)]

private def cells : List (ℕ × ℕ × ℕ × ℕ) := [
  (96, 288, 0x10adc33fdd, 0x5a2eff5bdf917bee57c2f0dba4ff1),
  (7392, 7776, 0x1783ff68cb8a71f5ee2, 0x8aee304c3efd),
  (4224, 23328, 0x91bf74eb, 0x4ae11ca040429e49930),
  (168240, 279936, 0x91bf74eb, 0x144fa3f2b71435caeb9a5),
  (261552, 279936, 0x12eb9c77563b05faced76e3aa5e8cf6e8c, 0x6f312a7366072b07f4f1e8cf12b5),
  (624, 10368, 0x3305abfc951d0292e1e, 0xc27a630da28f153ed359a1643a27c4a10e6e5e1942b4d50b26228b8d2e4f86c6343ca8b5c3dcdb00d828bd5d73493875fe04d95405),
  (7536, 93312, 0x3d65f8e, 0x4a4f0d5d966dff9e117),
  (12144, 93312, 0x4ad098fa0e0a7, 0x87e1b5d37213ab9953dee30e078c76c74aa73d6),
  (1488, 3456, 0xd207d57b05179fb1fd7386c2d3e2bae23cad527, 0x3262d412cede94b4e59fde37f0878ef53335fe33351a13b4c1d86c76327de),
  (144, 2592, 0x331425f5578, 0x5288d39d033c6e5d11ff959e5796f18004193f076f04977789ee4b3),
  (1872, 2592, 0x429f0b4e064694aa669b105, 0x2c8579a32055c4cd20f87aba7064d709918e8c0f7a0b32b5e7b33a4),
  (1296, 7776, 0x2059b4c30f478241e63f62797821fd3661dee9251982e7d1f1a50e5d3596ef32cd8c80b8ba3c7, 0x7723b1f94e517d7fe05b9dec21ce08df4cff8db8e46b7f3d5effc4e5b960bda301ff4e143b7d0b7dd492814baa698bf0cb0fff7235e4c8ae2c6f57f7f147009353828),
  (11664, 23328, 0x77e7b9901dfa42dae95fd13c3e8f8b4f54633e6e6948cd4dabac58a13aa86e607a94ee4604431f367dbcb3689e, 0x41b0563a23e73f5e9f232e2f1499facbc2c0a622079b53e594943b9cb3157475fc5f8170a24b1624467732a9c3474c75160d),
  (6480, 23328, 0x178407eeacc2ee49be5, 0x277483170ab626f91d9b2369361627),
  (22032, 23328, 0x31b93567f167e67fc9d19, 0xe854273100638a4efeed6e6242436889a48d173f4d0b741bf78f4),
  (10896, 15552, 0x2d1e6a8300b8be020ebca07e86072e1ec4b36070c1f311972cdbc527228a552c76c1d31adb63022402d6c4823de1392, 0x3dcd29445f6812b1b1217d2a7f653719a613ba5625e73acdaf5555067fd41bd3c934e6f0975004b9f7),
  (5712, 23328, 0x446febeb0c5ca, 0x19f3fb47e57ab2b462e358330caf05a52ab07e5fea2763ca3fa09da667db43bb74d09a2db27fdc5932ae878),
  (13488, 23328, 0x186de8cf0d44, 0x111bd98e658f187db2fd1b70de3cf469e9a41c7b4eb019b87922569f166f34751812a9df5fc6fcc7d326a9f1888aa69d0b),
  (1680, 2592, 0x2822b73f967930754e913d6b78ba7733d6732afb35, 0x24ac6e999b8485ed5c7f1571f70f58b9bcdb4a4c45f9a4609f),
  (1744, 2592, 0x4f3305c8758c0a305, 0x3ea1ef8c94535b3847fbf99f659caa63c6e4b92),
  (304, 432, 0x446fe8c2e10ef, 0x78d3c9e48684d1550577d129b32ea32),
  (112, 432, 0x1c126bf6bb9ba20d7aa670ad852d2f86d03f9202aee748e872, 0x3ae15f8f2b862bdca4ef2e01),
  (56, 144, 0x90b565f42b52373, 0x208415c32ceb330476c6),
  (72, 864, 0x4b5664d6ed3b248244ff31c6da58d7554a7, 0x19baf8d06c5d87d51a30d24d27722d3c05a9fd35813c1a02b251900d8bd72446e963e563e8fc9b29b7ecf0b82),
  (2376, 6912, 0x452a8e16d6c3b4b4821616d, 0x35dcc08c06de4087fcd237372bdb5e1cbb2a64debca032a14b78248b18ec039a680855703e875c1997759624e41eebd9e29c2d5825b50931eb154cac65d1a3bbb946f3099ec16ae7a34),
  (7128, 23328, 0x447835c1881917bca70f98cd0dad96411376a6b, 0x41d5e791411b36eabe039e9c9e7c77ef16428700f368455939e62e),
  (14904, 23328, 0x22e3a6d4fea0b5af8b083d92d4899aabba3, 0x152a574544e56e0bc7240b23f78e040d4b15259564080f9fd8a30086dcc),
  (504, 3456, 0x3e38e3a900083fc9e5f0690d4190bdb0f8b078276adb6ba, 0x6d5e5b17d16780f70a4b3a8326004937e0e77024),
  (2232, 3456, 0x33c38f1dddfbe238e409515e916ca7d84cdc89852bf220f6d56, 0x460d53fcd61935a05e7212c4f832b251d51db7e023308697fa353a44dda2cd298d54b7b3e084424b1da7fa240dfcdaddbad1e2ee8e18c7cc107120b5053476a031aa31d005f2eaacd75),
  (1368, 15552, 0xe1ed90ebc194c4dd78d2bcf8d1b1085bfef312, 0x11ad7d8dd713361e35a6a4e19f7ec72af73dd415db0dde4716b896bda01c2e4bf11830b10cc7b226d06ce258f),
  (11736, 62208, 0x8fe7db1, 0xd7cf350f3d7e99fb36180bcd2effa056596b9efdd6726f9e3e20aa000e8b7756f4b17287bd4eb6bce83fe6304a5509fee4b668c72e9bb5a34cb48d9f390b9c23817f297435ff64872d8fd26bb995002aad),
  (23832, 46656, 0x10adbdfd55, 0x18a9cb0bf66ed4f43b43288c4f3a169513711455350121d52dacf0ebc9cf2769d9e4f65175e39e07),
  (4824, 5184, 0x29b5addab391d93, 0x8569ad445970ee30967e1bd22842eb3cb3313688f),
  (88, 432, 0x446fe8c2e10ef, 0x78d3c9e48684d1550577d129b32ea32),
  (19240, 23328, 0x1275fcd32cf237ab852d5ba51a3f54d5, 0x4f899ec9da5f04676275f8bfd2afa6e8b7b6c4b262d03d7cde),
  (14056, 23328, 0x1bb322b030, 0x827c559fb224ad331d09b8679675821364edc5bf91249f02d),
  (21832, 23328, 0xd1970786493362, 0xd0e6196fd27c9efde82cfe1181cfcc96c8a276bf5634e8ca62ed776b4e82f37103a7),
  (52, 144, 0x74c0310c27, 0x25fef749e17e9edd384545056924bbb5e0967640eadb9aae7147366e6edc1c4),
  (20, 144, 0x14afbde3742834c, 0xe353ecdc118f42096208),
  (68, 144, 0x90d90552165cfcf, 0xd9fdbab7d9c78e105fbdd02e11565e0d2e5b1dadd5df8478e9c491011758b0d00bdaa87bea644b7271b94c319ea4f3c8ef49b21a0acf6eb7c3150),
  (116, 432, 0x1fec0bf2a6ff0136948e4344ac264fc81fbbd, 0xbe9e3d02f9651ef291af866c773a5d358cad7c591a0c0f6473a8a284abcac8c63a4af29e9f071b6d91e),
  (1124, 1296, 0xac3328794f11fbde360b595171224ed117, 0x41200ac79c07137ff13a7f4ffff1dbbfb4f75c13c0b3cf78379f856ce0d2eabd6d962f311b37149d4acb18a1827b36ee9f580d),
  (468, 1296, 0x14ac9a7f, 0x23374c0de41bac64dc6aa5060f36a1c248a294ff77c5bfb9c6af329b9e),
  (84, 144, 0xe1f0c6fd3a3d68f5f788da53d90a416, 0x41312c8035bfa8bcabfa97),
  (12, 144, 0x2ebc041e733ba, 0x13eedfc2bc25a29f2ca5feec47f39136fc8bc3a3c),
  (636, 1728, 0x2124013c2f862f980491c351d50faa11a04c, 0x1d3c91802150470617e3feebdbb1580f3447f9d92ee15a69b7d4b6576fd46a592c81ea22fec8abac85a9e516258b6495496f093b7a237497a),
  (1404, 2592, 0xdd2de1155939f51d3da8f018d91bdd3b045601abe330d654abd0108ae852ffdd6eeb2a86979b88e243137b966, 0x30e824334362b97a2c3ea5d3fdf08c8b5ca076a493a2aafff2d44b8a8fe6ab1ae3d6ff686a13ff00a880d29932a51bd956a42ace63980f329268eeb8cee5bb),
  (2268, 2592, 0x5b981194496b790b6dd6db2, 0x290e4d1476ec49c981e408cb5f309f30f66f1a4996bbc373f5fd270a952255d95c18ccb7b2e7616864a8fcdbcaeb9d3c0d08c8fd2306ff31dda99a6c6d81ec962),
  (908, 1296, 0x6072e1c86ae9059eee52a65f2d0ec6, 0x146ae1e6fb39f6b314af3),
  (332, 432, 0x1fec0bf2a6ff0136948e4344ac264fc81fbbd, 0xbe9e3d02f9651ef291af866c773a5d358cad7c591a0c0f6473a8a284abcac8c63a4af29e9f071b6d91e),
  (92, 144, 0x14afbde3742834c, 0xe353ecdc118f42096208),
  (102, 288, 0x1658c9636fa2, 0x602b90ba75fd6f897fa045d9f0fdaf3e52ded5c1f647bc76c0cbbccdf4a1250ee5b016101da8),
  (54, 864, 0x1f4ff6fbff82a1c4b4837515f66360cdde3cf6ea7e8bb796ee828fc817563ebb3655a19, 0x61079d26c84f52ff35da08d2a6f89f1cd3ed12670a25f),
  (822, 864, 0x1658c9636fa2, 0xe4406b711456595b1412798d4c26193487a4ed335c),
  (270, 1152, 0x12780f4a92ebbcfabdb13371, 0x55b289563120f686776161),
  (378, 576, 0xd196c277bc7716, 0x2fbcca54267ae2f2de),
  (138, 144, 0x1658c9636fa2, 0x3a89414dccef15f29b13cab5c31761e4fe20842e44dc63),
  (118, 324, 0x331428a4eed, 0x5a2ede9286255e5b72e0cc74ee0d4),
  (154, 324, 0x51346afd83b, 0x22bfec823ddec3c3c9),
  (82, 108, 0x446febe85c84d, 0x185627ea679fc2ef24dcb0e9d4eaf7f870fe1534),
  (34, 108, 0x446fe8c2e10ef, 0x78d3c9e48684d1550577d129b32ea32),
  (1258, 5832, 0x1df100e7e84a35, 0x1d72931842116730e0eaa83d5feb),
  (3202, 5832, 0xf429e152cbc, 0x165d9d211274ff4fbd2aa3858c6cc7d6685010c2b4f4c37c2257954e3df5388ca4fb0831a620f9a0a5a4282b5a94a50),
  (5146, 5832, 0xf429e152cbc, 0x17394c2ddbdbfd659bbab1d1bffba2efa703eac6a294c09b6fcf54954154f6),
  (39634, 52488, 0x39, 0xb2c388d07218e80e3fa108a2f),
  (16306, 17496, 0xfc1a91f729, 0x1c5ba6febe8849f534d6ca7),
  (3346, 5832, 0x71a962783d78d, 0x14a8d648cd8206a8fb14965ac69891ca79a019cc591),
  (5290, 5832, 0xaf1, 0x145d5f2018dcdbff6772f50),
  (9502, 34992, 0x2f974c0, 0x4246c11d2a370eb0016ac53bbd66d30d922acbbd83d846ab39476b261a9875725c056),
  (214, 324, 0x251e5ddb274f, 0x291199863a6f90e0a7a4455803ed9303a16245aed373868f4d3ec194f7fd0),
  (322, 324, 0x9c6db4650ee5, 0x6d1e798b538b63e0e),
  (1, 864, 0x901d6a65005b23c58acd63062934a149222ef7dcd22a7340b80c098c685682e75120ea6edb47a0d194e3a8, 0x2070922b5487f5ef6ae202e2e6634c3a7f3e25dc65b74e980530c44a1830396383ce332f2599593311eb6f5cc8cad5dd5832f1ee8cbbed41b1242),
  (289, 864, 0x461958a4f0349997e18e29aa2e8d9a, 0x12b43be54dfa83af198125739388583fc3572742cbc429d),
  (193, 864, 0x18bedc7c1014fc75880ecfccb7, 0x3cc81f18aa73d),
  (49, 96, 0xa291ccad3569b314652cd29b2b6697cc4003293a6731d2331d430fade27c96, 0x86747908de27e96a),
  (881, 1296, 0x643d7d7b9de008e, 0x8efcffcd65071ecddf668d43a6b62e58517f1e3ad16285),
  (305, 432, 0x9c8081752b9353fc5642a502c75a44136c0fd9, 0x2cf84ca59de627f60248f0c7d70c9494f2e8188df111c10aac57e7ea7592dbc42fd7856a1ce758),
  (65, 144, 0x2f81397ec46c6b, 0x63702ce8a520bab2bd0d6),
  (257, 432, 0x1658d09ff407, 0xe442a483a28e5163124d51274f2dc82edd678f5908),
  (33, 144, 0xedc1fbf344d62ce0e6ceb9fedba40d4d14640e, 0x61c2e3a582ddc208b4e4c68751b2785abd8e4f),
  (81, 432, 0x53e593fe86f31a405, 0x1d8a209fdc34c621136ef3314ce002baff014c0172aede24dc23e0e97),
  (369, 432, 0x38fbaad9c7536372460e49c3a60238e4f1a67808310941e3bcc862112c74715dbf41284e7, 0x3278b4536bb474e99331bed30749c06cd45cacacab05b4d001c96427813563c847c),
  (129, 144, 0x2668555f6c5c75fcc6f4729cae4d02c3dfae35fef15797744ce6fd589, 0x14fbd91f9d4f52f6df8e6b0613c3393ab036d15a3edbe18e730513bcac6a6),
  (217, 1152, 0x74c031284a, 0xd0e45c93d56084557d398f23ec3c26250d971a56f2f31f10fa084a36549e3244a781),
  (121, 192, 0x607db3243cd09f7c418b88, 0x3cc81f18aa73d),
  (73, 192, 0x48c90649647470c32141df962476e9, 0x2dc9575bbae582b8951f7d07446dc),
  (169, 384, 0x12780f49efa3ee8f335f485f, 0x3cc81f18aa73d),
  (361, 10368, 0x331428a4eed, 0x5a2ede9286255e5b72e0cc74ee0d4),
  (745, 3456, 0x10afbf851cb76a64db0c6c1ab0807ce34d84, 0x181f24f079788f8c0f6a3266c961650a24e9650233957fd6875abe868ce6739ebb61ac156664c61250e96a52e458824dfd3b525aa4e),
  (1897, 3456, 0x1ccc6699320ecabc09cb88e8b75602, 0x10eaaf7074f609cfb98efbb9fc3e2cc53ace3789a7fa192731af1b9a836fedf5958837deb67eb6accd9a5cd54c40ad6775601b1853978c31473cc02b6435cc540ddeb),
  (5, 192, 0x5944e7c8972208ab62, 0x2d01ef9024b6eedc735cacd0cc85ef8e40e40e81fadca9),
  (101, 192, 0x1eac4698097f47d16c04395b, 0x82fc1f02c2ee3db877af69425b7ce93b6d8dfb4e),
  (3709, 4608, 0x33c3a02e29578f3157cfa29bdca01174bf5f4b564511807510f, 0x2bb0b1e06aa39ed1d814c6e3b552690feff68934a2b1),
  (829, 1152, 0xbfcfe352a5501dfbac4e291a45b084b16283c7cf, 0xd8e82ae87b5d74f81a9a9fdfb402c3dc0bb),
  (45, 96, 0x3ff6ad991863cd7c0fbb, 0x39520b96200210d3a52bb192bda2f68f3770a6634bea1831ea269bc275dbd1bf8),
  (93, 192, 0x1ec00e4f0fd6dc34953345002cecdae915da2fcedc019fa7f41c0bc57ee582efa8308d3d27a5aa0621b54077eb13e8, 0x2a12fe27bba74b8fba50f1ba03de06a6520ee26ea703fe49d70a70fe7782bf222eb8c840216ea),
  (1341, 3456, 0x3264051527f50b332e6b7bd3271beedd3120b455da08db73be37b7fa37b6e, 0x104b885b3d8723ab37312016472e9b03df6139123d4d1c44eec404ea6d5284666ffaad2918a06d25f71360390284cece047c04f2526a),
  (3069, 3456, 0xa903ae8507b7b412498a8729b4dbcbdfe29a1d95eb4b1317593d7200a9fabaa967daa8f7f89, 0x11554a7e46d9e26f7d816828a9002e8580cbb61e17067158f960af2c59b5),
  (573, 576, 0x259cae860e7b0d3231aa5fc5e2784e09d25fa3b808af9b3e6e3d, 0x2682b575d8c963),
  (93619, 104976, 0x66d1389774e885f0dd3eeedb414fcbc34ccc12384b6cfa01207e, 0xe213e797ff1d5f05f5a3b8ec599be0a5463c02),
  (27523, 34992, 0xc8db5d904436730, 0x5f54751e181e53),
  (1171, 1296, 0x331428a4eed, 0x5a2ede9286255e5b72e0cc74ee0d4),
  (35, 96, 0x3130eba4916c2e581a207675ee4c7e4aa9875da0d43a, 0x63dc06411c53bf84a419072464ee609b4d7611c4092),
  (11, 144, 0x2f81397ec46c6b, 0x63702ce8a520bab2bd0d6),
  (59, 144, 0x21f7530b5ca94563b25e846a9d927898481203, 0x2682b575d8c963),
  (27, 144, 0x100ef153b7d4ec89ee6, 0x3264a7d37fb223d7192801eba669a7e8990de20344c992ff608b61),
  (31, 216, 0x18bedc7c1014fc75880ecfccb7, 0x3cc81f18aa73d),
  (423, 432, 0xfa72c6e89b281f07f8b133ec5730fc28ce828aff27e83, 0x48f6f5f29b090c6ca1b73d0e914df5f7978a),
  (23, 24, 0x2534f58214d94b26540b166da772bb96a03272b5e637c8120f0ec64571fc31c91e046370cda8923b7f, 0x8798f430e7c9c3c7a4566bc79f7d8c65344de1a19fb7706babb3b522ff16f6268a417c45dba59dbeee66b)]


private theorem rank_cap (c : ℕ) : W c ≤ 3641*TriplingAlternativeThreeRank.W c := by
  unfold W
  split_ifs <;> omega

private theorem scaled (b : ℕ) (h : ¬(b%288=244 ∨ b%144=91)) :
    W b = 3641*TriplingAlternativeThreeRank.W b := by
  simp only [W,ite_eq_right h]

private theorem old_below {P : ℕ → Prop} {b : ℕ}
    (h : ¬(b%288=244 ∨ b%144=91)) (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith TriplingAlternativeThreeRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ 3641*TriplingAlternativeThreeRank.W c := rank_cap c
       _ < 3641*TriplingAlternativeThreeRank.W b :=
         Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := (scaled b h).symm

private theorem bottom_old (c : ℕ) (hc : Bottom c) :
    TriplingAlternativeThreeRank.W c = c := by
  obtain ⟨fc,_,tc⟩ := bottom_data c hc
  rw [←rank_eq_W]
  simp only [rank,ite_eq_left fc,tc,weight,one_mul]

private theorem cheap_rank (c : ℕ) (h : c%288=244 ∨ c%144=91) : W c = c := by
  rw [W,ite_eq_left h]
  apply bottom_old
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

private theorem own_rank (c : ℕ) (h : c%576=568) : W c = 3641*c := by
  rw [scaled c (by omega),bottom_old c (Or.inr (Or.inl h))]

private theorem mod_form {a s m r : ℕ} (ha : a%m=r) (hs : s%m=0) (t : ℕ) :
    (a+s*t)%m=r := by
  rw [Nat.add_mod,Nat.mul_mod,hs,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,ha]

private def gate (pa ps : ℕ) (x : Form) : Bool :=
  decide (((x.1%288=244 ∧ x.2%288=0) ∨ (x.1%144=91 ∧ x.2%144=0)) ∧
    x.1<3641*pa ∧ x.2≤3641*ps) ||
  decide (x.1%576=568 ∧ x.2%576=0 ∧ x.1<pa ∧ x.2≤ps)

private theorem gate_sound {P : ℕ → Prop} {pa ps t : ℕ}
    (hb : (pa+ps*t)%576=568) (below : TriplingAgreementBelowWith W P (pa+ps*t))
    (x : Form) (pos : 0<value x t) (admissible : value x t%9=1)
    (ok : gate pa ps x=true) : P (value x t) ↔ P (9*value x t-1) := by
  apply below _ pos admissible
  obtain ⟨a,s⟩ := x
  simp only [gate,Bool.or_eq_true,decide_eq_true_eq] at ok
  change W (a+s*t)<W (pa+ps*t)
  rw [own_rank _ hb]
  rcases ok with ⟨res,ha,hs⟩|⟨ha,hs,lt,le⟩
  · have hc : (a+s*t)%288=244 ∨ (a+s*t)%144=91 := by
      rcases res with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl (mod_form h1 h2 t)
      · exact Or.inr (mod_form h1 h2 t)
    rw [cheap_rank _ hc]
    nlinarith only [ha,Nat.mul_le_mul_right t hs]
  · rw [own_rank _ (mod_form ha hs t)]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith only [lt,Nat.mul_le_mul_right t le]) (by decide)

private theorem target {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) :
    (P (568+576*k)↔P (9*(568+576*k)-1)) ↔ (P (71+72*k)↔P (4313+4374*k)) := by
  have lo := shortcutIterate_add_pow 3 568 (72*k)
  have hi := shortcutIterate_add_pow 5 5111 (162*k)
  rw [show shortcutStep^[3] 568=71 by decide +kernel,
      show shortcutSlope 3 568=1 by decide +kernel] at lo
  rw [show shortcutStep^[5] 5111=4313 by decide +kernel,
      show shortcutSlope 5 5111=27 by decide +kernel] at hi
  have le : shortcutStep^[3] (568+576*k)=71+72*k := by
    rw [show 568+576*k=568+2^3*(72*k) by ring,lo]
    ring
  have re : shortcutStep^[5] (9*(568+576*k)-1)=4313+4374*k := by
    rw [show 9*(568+576*k)-1=5111+2^5*(162*k) by omega,hi]
    ring
  have l := MinusSeventeenLadder.label_iterate hp 3 (568+576*k)
  have r := MinusSeventeenLadder.label_iterate hp 5 (9*(568+576*k)-1)
  rw [le] at l
  rw [re] at r
  exact iff_congr l r

private def check (a s l r : ℕ) : Bool :=
  match follow (gate (568+576*a) (576*s)) (71+72*a,72*s) (TriplingProfile214.unpack 1000 l),
    follow (gate (568+576*a) (576*s)) (4313+4374*a,4374*s) (TriplingProfile214.unpack 1000 r) with
  | some x,some y => decide (x=y)
  | _,_ => false

private theorem checked : cells.all (fun d => decide (0<d.2.1) &&
    check d.1 d.2.1 d.2.2.1 d.2.2.2)=true := by decide +kernel

private theorem cells_slots : cells.map (fun d => (d.1,d.2.1))=slots := by rfl

private theorem leaf_sound {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (a s l r t : ℕ) (ok : check a s l r=true)
    (below : TriplingAgreementBelowWith W P (568+576*(a+s*t))) :
    P (568+576*(a+s*t))↔P (9*(568+576*(a+s*t))-1) := by
  apply (target hp _).mpr
  have H : TriplingAgreementBelowWith W P (568+576*a+576*s*t) := by
    convert below using 1; ring
  have hB : (568+576*a+576*s*t)%576=568 := by
    rw [show 568+576*a+576*s*t=568+576*(a+s*t) by ring]
    omega
  have g : ∀ c : Form,0<value c t → value c t%9=1 →
      gate (568+576*a) (576*s) c=true → (P (value c t)↔P (9*value c t-1)) :=
    fun c pc ac paid => gate_sound hB H c pc ac paid
  unfold check at ok
  split at ok
  · rename_i x y hx hy
    have eq : x=y := of_decide_eq_true ok
    have lu := walk_label hp g _ _ _ hx
    have lv := walk_label hp g _ _ _ hy
    have vu : value (71+72*a,72*s) t=71+72*(a+s*t) := by simp only [value];ring
    have vv : value (4313+4374*a,4374*s) t=4313+4374*(a+s*t) := by simp only [value];ring
    rw [vu] at lu
    rw [vv,←eq] at lv
    exact lu.trans lv.symm
  · exact absurd ok (by simp)

private theorem covered {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (k : ℕ) (hc : Covered235 k) (below : TriplingAgreementBelowWith W P (568+576*k)) :
    P (568+576*k)↔P (9*(568+576*k)-1) := by
  change (∃ a s : ℕ,(a,s)∈slots ∧ k%s=a) ∨
    (∃ t : ℕ,0<t ∧ 568+576*k=1024*3^7161*t-8) at hc
  rcases hc with ⟨a,s,mem,eq⟩|⟨t,pt,e⟩
  · rw [←cells_slots] at mem
    obtain ⟨d,hd,he⟩ := List.mem_map.mp mem
    rcases d with ⟨aa,ss,l,r⟩
    have ha : aa=a := congrArg Prod.fst he
    have hs : ss=s := congrArg Prod.snd he
    have rem : k%ss=aa := by simpa only [ha,hs] using eq
    have pass := List.all_eq_true.mp checked _ hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    have div := Nat.div_add_mod k ss
    have key : k=aa+ss*(k/ss) := by omega
    rw [key] at below ⊢
    exact leaf_sound hp aa ss l r (k/ss) pass.2 below
  · have old := old_below (by omega : ¬((568+576*k)%288=244 ∨ (568+576*k)%144=91)) below
    rw [e] at old ⊢
    exact TriplingAlternative235Ladder.row235_deep_ladder hp t pt old

theorem agreement_iff_remaining {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ b : ℕ, 0 < b → b % 9 = 1 → (P b ↔ P (9 * b - 1))) ↔
      (∀ k : ℕ, TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
      (∀ k : ℕ, ¬ Covered235 k →
        TriplingAgreementBelowWith W P (568 + 576 * k) →
        (P (568 + 576 * k) ↔ P (9 * (568 + 576 * k) - 1))) ∧
      (∀ i : ℕ, TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) := by
  constructor
  · intro all
    refine ⟨?_,?_,?_⟩
    · intro k _;exact all _ (by omega) (by omega)
    · intro k _ _;exact all _ (by omega) (by omega)
    · intro i _;exact all _ (by omega) (by omega)
  · rintro ⟨cb224,cb235,cb303⟩
    intro n pn an
    refine TriplingLowClockRank.agreement_of_rank_step (V:=W) ?_ pn an
    intro b pb ab below
    by_cases h224 : b%288=244
    · have e : b=244+288*(b/288) := by omega
      rw [e] at below ⊢
      exact cb224 _ below
    by_cases h303 : b%144=91
    · have e : b=91+144*(b/144) := by omega
      rw [e] at below ⊢
      exact cb303 _ below
    by_cases h235 : b%576=568
    · have e : b=568+576*(b/576) := by omega
      rw [e] at below ⊢
      by_cases hc : Covered235 (b/576)
      · exact covered hp _ hc below
      · exact cb235 _ hc below
    have old := old_below (by tauto : ¬(b%288=244 ∨ b%144=91)) below
    rw [←rank_eq_W] at old
    by_cases fb : Free b
    · by_cases h5 : b%144=10
      · exact step5 hp h5 old
      by_cases h4 : b%144=46
      · exact step4 hp h4 old
      by_cases h3 : b%288=118
      · exact step3 hp h3 old
      by_cases h2 : b%288=82
      · exact step314 hp h2 old
      by_cases h1 : b%576=460
      · exact step325 hp h1 old
      have bot := bottom_left b fb ab (by simp [tier,h5,h4,h3,h2,h1])
      rcases bot with h|h|h
      · exact False.elim (h224 h)
      · exact False.elim (h235 h)
      · exact False.elim (h303 h)
    · exact charged_step hp pb fb old

#print axioms W
#print axioms Covered235
#print axioms agreement_iff_remaining
end CollatzConjecture.TriplingAlternative235CoveredRank
