import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t121_0_0 : NCover := tree 0x5025ea078d0d19063
theorem c121_0_0 : gSafe mask 38 38 t121_0_0 2095 10368 = true := by decide +kernel
noncomputable def t121_0_1_0 : NCover := tree 0x8e13
theorem c121_0_1_0 : gSafe mask 38 38 t121_0_1_0 7279 20736 = true := by decide +kernel
noncomputable def t121_0_1_1_0_0 : NCover := tree 0xab0fd33eef0fd31fa70fd307f63f4d05b655bc82fa92c759c1db83b1fa6916d46c60edd587e99d1b42b1a5c3a87e98fd307f63f4c7e98fd33a365f5da1fa703fb1fa63f4c7e9bc0b1fa69a2367ceef54c7e99ca7
theorem c121_0_1_1_0_0 : gSafe mask 38 38 t121_0_1_1_0_0 17647 186624 = true := by decide +kernel
noncomputable def t121_0_1_1_0_1 : NCover := tree 0xd14638a31946328c6518e8a31d4518c9af946328c6518ca31946328c6518ca319463
theorem c121_0_1_1_0_1 : gSafe mask 38 38 t121_0_1_1_0_1 79855 186624 = true := by decide +kernel
noncomputable def t121_0_1_1_0_2 : NCover := tree 0x1520bea55bc16daa155cd1fa983d5175afd74f818cff41d597db54bebaad3443933fb4436886d10da21b4435116ce68dcd1ce68e7346e68d4f7eac3dcd1aac3d1a9aa0d430006159dc1f86d34e6e85634b8733a979d4bba9763ff3a97752ef92e7d4eea4e63f6ea4dd49a9a37813baf8b77c7409dde3582775d7609de9ee5c607c1fbc037a15db32b679f38e39d99b8e37666ecce354742df0bd617ac2f5aa8d8c1dba916dc1d92c7
theorem c121_0_1_1_0_2 : gSafe mask 38 38 t121_0_1_1_0_2 142063 186624 = true := by decide +kernel
noncomputable def t121_0_1_1_0 : NCover := .three t121_0_1_1_0_0 t121_0_1_1_0_1 t121_0_1_1_0_2
theorem c121_0_1_1_0 : gSafe mask 38 38 t121_0_1_1_0 17647 62208 = true := triple c121_0_1_1_0_0 c121_0_1_1_0_1 c121_0_1_1_0_2
noncomputable def t121_0_1_1_1 : NCover := tree 0xaa4b1d41dba363869dc34ee1a7634ed5a98d3b869dc34ec69dafd31a76ad51a2b1a7634ec69d8d3b1a7634ed869d8d3b95a98d3b1a77434ec69dab531a7634ec69d9a37556d0694fe9df38d3b1a773be71a7634ec69d9ca734470d3b869dc34ee1a7668ac69d8d3b1a77434ed5a98d3b1a7634ed52ade0b6e869dcbf4c69d8d3b1a774ad4c69d8d3b1a7634ec69d905f
theorem c121_0_1_1_1 : gSafe mask 38 38 t121_0_1_1_1 38383 62208 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0 : NCover := tree 0x5258eca813bc00186cb4b7eaa8a6d33da10b34416094d33dab32756e66a386d7b3ef84dd21ab43f5d93a7c1c0ec6000c7abb3cb79e5ba9bf796ef2ddd479dcb554567b49f5106238d48fb1f748b72916d853d21b343666f5d0d9a1b390d9c86cd0d9d486cd0d9a5ab436686cd0d9a1b343674481c903828b522db12077e8e481e240e481dfa1920741dbc8d8d1b1c8d8e43668d8d1b1a363
theorem c121_0_1_1_2_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0 59119 248832 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_1 : NCover := tree 0x15952e1856342bceabbc171a9cdd0da6b83f06a180030acf5237337ae8dcd1b9a37391b9c8dcd2d5a37346e7237308868dce50ac6970d7f571207240efd2c903c481c14592072faea688d394ea94fdb41aa72eddb7c03b349eaa5f9d60db9a47650ea692d4e5bc22311e6aecad797ec47d469ea7776caea1b6d0cdaaa17d3009e23be0771800300271e3b442e6e8dee3a7c34e51a4fb11d6aa44f0be9804f11de17d3009e23bd1519a37
theorem c121_0_1_1_2_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_1 183535 248832 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0 : NCover := .two t121_0_1_1_2_0_0 t121_0_1_1_2_0_1
theorem c121_0_1_1_2_0 : gSafe mask 38 38 t121_0_1_1_2_0 59119 124416 = true := pair c121_0_1_1_2_0_0 c121_0_1_1_2_0_1
noncomputable def t121_0_1_1_2_1 : NCover := tree 0x560209800b03d70104c00581eb0209800b03d60413001607ac0826002c0f5a0b6cab7905f
theorem c121_0_1_1_2_1 : gSafe mask 38 38 t121_0_1_1_2_1 121327 124416 = true := by decide +kernel
noncomputable def t121_0_1_1_2 : NCover := .two t121_0_1_1_2_0 t121_0_1_1_2_1
theorem c121_0_1_1_2 : gSafe mask 38 38 t121_0_1_1_2 59119 62208 = true := pair c121_0_1_1_2_0 c121_0_1_1_2_1
noncomputable def t121_0_1_1 : NCover := .three t121_0_1_1_0 t121_0_1_1_1 t121_0_1_1_2
theorem c121_0_1_1 : gSafe mask 38 38 t121_0_1_1 17647 20736 = true := triple c121_0_1_1_0 c121_0_1_1_1 c121_0_1_1_2
noncomputable def t121_0_1 : NCover := .two t121_0_1_0 t121_0_1_1
theorem c121_0_1 : gSafe mask 38 38 t121_0_1 7279 10368 = true := pair c121_0_1_0 c121_0_1_1
noncomputable def t121_0 : NCover := .two t121_0_0 t121_0_1
theorem c121_0 : gSafe mask 38 38 t121_0 2095 5184 = true := pair c121_0_0 c121_0_1
noncomputable def t121_1 : NCover := tree 0x80ef
theorem c121_1 : gSafe mask 38 38 t121_1 4687 5184 = true := by decide +kernel
noncomputable def t121 : NCover := .two t121_0 t121_1
theorem c121 : gSafe mask 38 38 t121 2095 2592 = true := pair c121_0 c121_1
noncomputable def t113_0 : NCover := tree 0x82e7
theorem c113_0 : gSafe mask 38 38 t113_0 3679 10368 = true := by decide +kernel
noncomputable def t113_1_0_0_0 : NCover := tree 0x5554ad9a9b9c4646314ce6598a33146a88f31475332f401ee432c4b3a74f53a7803dc8658967401ee432c4b3a74f53a7803dc865896762d8f16c72d8e0d0e2d8e5b1e2d8e5b1c147a74fa43b6876c117a00f72196259d3a7a1db507b6643d539ae11e700061becc5196cb
theorem c113_1_0_0_0 : gSafe mask 38 38 t113_1_0_0_0 8863 82944 = true := by decide +kernel
noncomputable def t113_1_0_0_1_0 : NCover := tree 0x15552fee97f75b5ea76d807ee6bd93c3c9e1cb63c5b1cb6383434f0e336cf59aa99350dfe379d7ffa993
theorem c113_1_0_0_1_0 : gSafe mask 38 38 t113_1_0_0_1_0 50335 165888 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_0 : NCover := tree 0xd16c78b63c5b1cb63828f2d8f03432d8e5b1ea18c608bc117822f8117822f18c6aa7cb1e269f2d4f9693fe8dcfb0af8dcf9b9f615f4781e70c6781cf03b863a24668b8c1b0ef52c059860f953e5a4ff53e5a3c4d3e5aa3c4d3e5a7cb53e5a4ff06c3bd4b01674796cf2db68f3cb6da3e994596332c66ca2cb19ca9f2d4f963c4d49fe9f2e7496058cd57d328f665eca3d997cccbd947b32f
theorem c113_1_0_0_1_1_0 : gSafe mask 38 38 t113_1_0_0_1_1_0 133279 331776 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_1 : NCover := tree 0x3329873059f80030e1602374c0e299e8117822f18c608be18c608bc117d328b8b199633651658ce8f2dcda3cf2d9e5b6d1f2f68c046e981c533860f8919a02374c0e299ded1a2e34046e981c533c19b301f6b57cf03c781c336603ed4c39e078dcfcc2bcdcf9b9f615e8e1e80b19aaf7497332f9947b32f665f328f651eccbd470ea61cc167e000c385d008dd3038a67011ba60714ce29fc046e981c533808dd3038a6768b6383432d8f16c7814796c72d8e5b1cb63a387
theorem c113_1_0_0_1_1_1 : gSafe mask 38 38 t113_1_0_0_1_1_1 299167 331776 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1 : NCover := .two t113_1_0_0_1_1_0 t113_1_0_0_1_1_1
theorem c113_1_0_0_1_1 : gSafe mask 38 38 t113_1_0_0_1_1 133279 165888 = true := pair c113_1_0_0_1_1_0 c113_1_0_0_1_1_1
noncomputable def t113_1_0_0_1 : NCover := .two t113_1_0_0_1_0 t113_1_0_0_1_1
theorem c113_1_0_0_1 : gSafe mask 38 38 t113_1_0_0_1 50335 82944 = true := pair c113_1_0_0_1_0 c113_1_0_0_1_1
noncomputable def t113_1_0_0 : NCover := .two t113_1_0_0_0 t113_1_0_0_1
theorem c113_1_0_0 : gSafe mask 38 38 t113_1_0_0 8863 41472 = true := pair c113_1_0_0_0 c113_1_0_0_1
noncomputable def t113_1_0_1 : NCover := tree 0xaab45b1d349a6934d2726934d26fc1e9349beab4d2726932d8e9a4d349a15fd0e9a809c1e9aae4bd5dd586f30b06abe9dee7acfb995d96ca8cb63c5b1cb638343a2d8e0d0cb63c5b1dba196c72d8f49a6d34dc838d071a69b4d36c9a6c117a69b5765b2a39f57cf30df57cf30ddd7bf63a7d5efabd817beaf7d5ed20239bd981634046808d011c5b1d011a0234177aa15cd6d3abafd13583cb
theorem c113_1_0_1 : gSafe mask 38 38 t113_1_0_1 29599 41472 = true := by decide +kernel
noncomputable def t113_1_0 : NCover := .two t113_1_0_0 t113_1_0_1
theorem c113_1_0 : gSafe mask 38 38 t113_1_0 8863 20736 = true := pair c113_1_0_0 c113_1_0_1
noncomputable def t113_1_1 : NCover := tree 0x168eefd1ddf3bbe838ceef9ddf8eef9ddf045f45b1cb6383438b63c5b1cb63828f2d8e5b1d54e6983bf5345a9a2e58de8a43436f8a439452186df1486ccbd07782eb5030f8b3b5396ab3dd2af83c3566307332f630731839997b32f8f89b32f665eccbe6306c60e6306c60c53fd318398c18a7f6306c60d8c1d4ccbe665eccbcf89b32f665ec60d997b1836a6306a9a3d899a1b9d0e5b32f665ec60d5347b1334373a1cb6306be5d9449a893452381634bffa50cc2b781ef
theorem c113_1_1 : gSafe mask 38 38 t113_1_1 19231 20736 = true := by decide +kernel
noncomputable def t113_1 : NCover := .two t113_1_0 t113_1_1
theorem c113_1 : gSafe mask 38 38 t113_1 8863 10368 = true := pair c113_1_0 c113_1_1
noncomputable def t113 : NCover := .two t113_0 t113_1
theorem c113 : gSafe mask 38 38 t113 3679 5184 = true := pair c113_0 c113_1
noncomputable def t103_0 : NCover := tree 0x82e7
theorem c103_0 : gSafe mask 38 38 t103_0 1375 10368 = true := by decide +kernel
noncomputable def t103_1_0_0_0 : NCover := tree 0xaa83cb5493fabb0c93fa1bad3abab69c2b982ef550aeea4bc32e6000c17983cf06a1800b03e754ad6c30dab5b8149ab5b56b6ad6d9d77b02379373ca375fec09c1a3d29cf71cea73e539ed68d4e7a9cf662dc716e3a2dc65b8e2dc65b8ddf796e32dc65b8cb71aacfb57d3c11b556716e32dc706172dc65b8cb71c5b8e8b71baf32dc65b8cb71d16e32dc6185cb7196e3
theorem c103_1_0_0_0 : gSafe mask 38 38 t103_1_0_0_0 6559 124416 = true := by decide +kernel
noncomputable def t103_1_0_0_1 : NCover := tree 0xd01a76ede069c0d3c069c0d3c4e7c0d381a7
theorem c103_1_0_0_1 : gSafe mask 38 38 t103_1_0_0_1 48031 124416 = true := by decide +kernel
noncomputable def t103_1_0_0_2 : NCover := tree 0x2aa0f3c32e6000c179c0d43001607ce06a1800b03e60d43001607ce06a1800b03e60d43001607ce06a1800b03e60d43001607ce5437ea50715ae857b472e0d43001607cc1a86002c0f98350c00581f34177a0f2d42b9ada75493faec324fea7570dd6aaee7d473686ef50eba23ec33ae000c3f3a874c2bfa0f4d013aaaa74d5df5ae4dd3efb50f5803eb1ddcfda86f7631ebb035d29aa2b7c3c4e000c525b02b6a16aaabe1f8306be277c46b0337ac6b1ed5e37bb0b55c16f57da689ed13dd51b44f689eeedd556416f8adec5b8ef574af34539d55b45368a6d14d78eee59d57acef74e099af1cdd53abb075cffbd5b5b4fab061da57b8eb60ddd3a0374073bb37406e80dd01ba03542c1bafb5f46abe9e08dacfb
theorem c103_1_0_0_2 : gSafe mask 38 38 t103_1_0_0_2 89503 124416 = true := by decide +kernel
noncomputable def t103_1_0_0 : NCover := .three t103_1_0_0_0 t103_1_0_0_1 t103_1_0_0_2
theorem c103_1_0_0 : gSafe mask 38 38 t103_1_0_0 6559 41472 = true := triple c103_1_0_0_0 c103_1_0_0_1 c103_1_0_0_2
noncomputable def t103_1_0_1 : NCover := tree 0x155527fa7cba5546aa8e55474aa8e858faaa35546aa8d551aaa35546aa8d551a9f2d4f963c4d551acaa8e034eaa8e5546069c0d3d2aa39551caa8d551caa8d551caa8c58faaa35546aa8d551aaa3a5546aa8e5546aa8e5546aa8e9551c2c7d551aaa35546aa8d551aaa3a034e069d55181a755468e1cf5baaa968d34fe4cad3066313d58d6d3dd44ceb4fb1bd6a5b2d423ce000c37d9cd753b9982f41ed990f
theorem c103_1_0_1 : gSafe mask 38 38 t103_1_0_1 27295 41472 = true := by decide +kernel
noncomputable def t103_1_0 : NCover := .two t103_1_0_0 t103_1_0_1
theorem c103_1_0 : gSafe mask 38 38 t103_1_0 6559 20736 = true := pair c103_1_0_0 c103_1_0_1
noncomputable def t103_1_1 : NCover := tree 0x503df2a514d078664de0641a8fb02770320d47d813b22160c8351f604ee06418cd70276325b16563dec1a3a0bad79bd3a47a05a393075ad6e91dd23ba47a748ee91e9d23ba479d23c5c7dd23ba47748ee91dd23ba47748f3a479d2393c7748f4e91e748f4795dd23ba47748ee91dd23ba47748ee91d54c9b83c328a6325b16563ded5e6e0bad4175d52f37858faf375e6ebcdd79baf375e6ebcdd79baf379079c83ce9079ad11d28a69937078683cd079a0f341e7483ce41e683ce41e683cd6c46a0f0cc9b945341e683cd079c069e89cf81a7034e069c0d3c069e034e069ce0381a7
theorem c103_1_1 : gSafe mask 38 38 t103_1_1 16927 20736 = true := by decide +kernel
noncomputable def t103_1 : NCover := .two t103_1_0 t103_1_1
theorem c103_1 : gSafe mask 38 38 t103_1 6559 10368 = true := pair c103_1_0 c103_1_1
noncomputable def t103 : NCover := .two t103_0 t103_1
theorem c103 : gSafe mask 38 38 t103 1375 5184 = true := pair c103_0 c103_1
noncomputable def t106_0 : NCover := tree 0x14077a8e1355657eeafde1411800305beafdd5fb83b7522dcafdd5fbcafdd5fbcafdd5fbbc43258eaaada0d29fc4c2c985c4c2c985bc37394e688d54bf3a9a47836eca1d55b2ba777469f16e72dcf16e7786e5b9d69b9bbc37786e125f00061f7de1b88f33496bc37436da19b346ea85634b874424d834ea7374369bffb2126424c84997d7482faa0eacbedb14578a2b945794c1eabf5d175a7c0c67f945728ae515d0aae68fd2ade0b6d503c6868c831812f
theorem c106_0 : gSafe mask 38 38 t106_0 943 2592 = true := by decide +kernel
noncomputable def t106_1_0_0_0_0 : NCover := tree 0x5541efc349e1a4e349e1a4e349de7d8d2761a4e349e1a4f4349e05f8d271a4e349c693d4349c693c349c693c0bf1a4e349c6938d278693c349c693d40bf1a4e349c6938d271a4ec349c693b7bfa52f782f71a4e349c6938d27
theorem c106_1_0_0_0_0 : gSafe mask 38 38 t106_1_0_0_0_0 2239 41472 = true := by decide +kernel
noncomputable def t106_1_0_0_0_1 : NCover := tree 0xb2a199f00060bfc1f1ab74d430e168d5da6b4dda2ed7176b2ed7176b42765dad09daa8e8dbc1a7d3c531ad3765a6f2d3780beb4dd69baed3941f1b037447a67d5c137a168d0c3c84ecbb58cc2cf0da9e3517fd800305fe0f8d50c385a35ba74a5fcd61a97f52ff45d9d4bfa97f52fea5fd87bbc3dde87bb8f7780be3ddc7bb8f771eef28b4d2116b583053ba52b19beab583053ba52b19be422d169d4a60cbb5a9835306a60e94c1a9839287a9835306a60d4c1ca60e80bea60d4c1a983
theorem c106_1_0_0_0_1 : gSafe mask 38 38 t106_1_0_0_0_1 22975 41472 = true := by decide +kernel
noncomputable def t106_1_0_0_0 : NCover := .two t106_1_0_0_0_0 t106_1_0_0_0_1
theorem c106_1_0_0_0 : gSafe mask 38 38 t106_1_0_0_0 2239 20736 = true := pair c106_1_0_0_0_0 c106_1_0_0_0_1
noncomputable def t106_1_0_0_1 : NCover := tree 0x84bb
theorem c106_1_0_0_1 : gSafe mask 38 38 t106_1_0_0_1 12607 20736 = true := by decide +kernel
noncomputable def t106_1_0_0 : NCover := .two t106_1_0_0_0 t106_1_0_0_1
theorem c106_1_0_0 : gSafe mask 38 38 t106_1_0_0 2239 10368 = true := pair c106_1_0_0_0 c106_1_0_0_1
noncomputable def t106_1_0_1 : NCover := tree 0x2aa2cc39baaac9b1a2eab73c7b9aaac2c9c593c2c9c593c2c9c5939f7b264e4c9c99393274993b067579991b755b78b1755018947
theorem c106_1_0_1 : gSafe mask 38 38 t106_1_0_1 7423 10368 = true := by decide +kernel
noncomputable def t106_1_0 : NCover := .two t106_1_0_0 t106_1_0_1
theorem c106_1_0 : gSafe mask 38 38 t106_1_0 2239 5184 = true := pair c106_1_0_0 c106_1_0_1
noncomputable def t106_1_1_0 : NCover := tree 0x82e7
theorem c106_1_1_0 : gSafe mask 38 38 t106_1_1_0 4831 10368 = true := by decide +kernel
noncomputable def t106_1_1_1_0 : NCover := tree 0x2cabcdc175a94534c9b83c3a245e9e2c917922f245f5176752fea5fd4bfa97f52ff1ac352fea5fe9d9bbb374aff3b372ed7176b766eecde9d9bbb379d9bbb374706ecddd9b81ef
theorem c106_1_1_1_0 : gSafe mask 38 38 t106_1_1_1_0 10015 20736 = true := by decide +kernel
noncomputable def t106_1_1_1_1 : NCover := tree 0x2ab50d971b2eecdc6cb8d971b2e04d718ae423e2b2f0d979d9b8d971b2e365c6cba83db321ed0d9786cbbb371b2e365cacb8d972d96b1eb78f5b8d971b2e365e1b2e7ade1b2e7adc6cbb4365e1b2e365dd9b8d971b2ec365c6cba92b541f4a4ac6cb8d9786cb8d979d9b8d971b2e365d86cbd0d971b2f0d971b2eea7c6cb8d97686cb8d97766e365c6cbc365e766e365c6cb8d97505df4365cc858d9741e5aaab1b2ea197300060bcc1e7d0d9786cbbb371b2e365c6cb8350c00581f3
theorem c106_1_1_1_1 : gSafe mask 38 38 t106_1_1_1_1 20383 20736 = true := by decide +kernel
noncomputable def t106_1_1_1 : NCover := .two t106_1_1_1_0 t106_1_1_1_1
theorem c106_1_1_1 : gSafe mask 38 38 t106_1_1_1 10015 10368 = true := pair c106_1_1_1_0 c106_1_1_1_1
noncomputable def t106_1_1 : NCover := .two t106_1_1_0 t106_1_1_1
theorem c106_1_1 : gSafe mask 38 38 t106_1_1 4831 5184 = true := pair c106_1_1_0 c106_1_1_1
noncomputable def t106_1 : NCover := .two t106_1_0 t106_1_1
theorem c106_1 : gSafe mask 38 38 t106_1 2239 2592 = true := pair c106_1_0 c106_1_1
noncomputable def t106 : NCover := .two t106_0 t106_1
theorem c106 : gSafe mask 38 38 t106 943 1296 = true := pair c106_0 c106_1
noncomputable def t125_0 : NCover := tree 0x82e7
theorem c125_0 : gSafe mask 38 38 t125_0 2527 10368 = true := by decide +kernel
noncomputable def t125_1_0 : NCover := tree 0x155518fa6fbd03af91db271eae6be01faa76d2fee97f75b5e5c8d428f521173006600cc0198033007180347de600da47dedebdbd7b7af7efed37af6f5f37af6f5f29276f5edebdbd7a0bbd079723ef6f5edebe9bd7b7af47df4debd4c3ba15ed1cba865cc00182f342bba92f079edebdbd7b7af6f5e81ef6a701ee03e524ee03dc07b80f701f23ef701ee03dc078ff3
theorem c125_1_0 : gSafe mask 38 38 t125_1_0 7711 31104 = true := by decide +kernel
noncomputable def t125_1_1_0 : NCover := tree 0x2a8ff3a9343a5634ac6958d2b1c958d2b1a7d7a4ac6958ea4ac69f3d2b1a5634ac6958d2b1a5634ac607bd692b1a56392b1a5634d0ec958d2b1ae039703a5634ac725634ac725638176958d4177a0f2d42b9ada750dd69d5d24feaec324fea0f3c32e6000c179b187730ef4958d343a5634ac6958d0af68e5d5463e9bef9999fa5634ac725636676958dc9dc958e4ac7065d2b1a5638b91972392b1a5639343a5634ac6a96cb52e7e735cb9fa0f6cc87a147
theorem c125_1_1_0 : gSafe mask 38 38 t125_1_1_0 18079 93312 = true := by decide +kernel
noncomputable def t125_1_1_1 : NCover := tree 0xc5bee2df716fb8c3d96fb2df65becb7dd16fb8b7d96fb939f96fb2df65becb7d96fb
theorem c125_1_1_1 : gSafe mask 38 38 t125_1_1_1 49183 93312 = true := by decide +kernel
noncomputable def t125_1_1_2 : NCover := tree 0x3281ef47f9aa9d0d2ffe856f2866aa1b9d0e5a9a3ca71b4835cbea22b41e1a22b5550cb9800305e6a92f0aee0f3d30ee857b472e82ef555383cb5512f04bd5ad3b38ab715738ab7157067e139adcfdf3faaab00fdcd7b0afd90bab2135dfbaf4cdd9f8cdb37de8c7cb91a851d41ed990f4b65a5cfd2e7e735e437721bb437721bb4377282b437686ee8e61a1bb437686ed0ddd4790e8f21c790e3c86af3cf219e433c86790cf219e433c86790e3c871e433c8722a73c86790cf219e43
theorem c125_1_1_2 : gSafe mask 38 38 t125_1_1_2 80287 93312 = true := by decide +kernel
noncomputable def t125_1_1 : NCover := .three t125_1_1_0 t125_1_1_1 t125_1_1_2
theorem c125_1_1 : gSafe mask 38 38 t125_1_1 18079 31104 = true := triple c125_1_1_0 c125_1_1_1 c125_1_1_2
noncomputable def t125_1_2 : NCover := tree 0xaaab37478a6f97ef6e8f17ef654e5fbe995397ef2fdedd2e6e96537cbf7b5a7559f6da5db9faa02707a6a25d64c3ba15ed1cb8350c00581f34c3ba8e5c2bda0f3c32e6000c179ad17ef6d165fbe2fde5fbdb45b68b07960bbd68bf79f472fde7d1e2fde7d1cbf7a147559d05bccf990797ef2fdf45fbcbf7b1936326f34cdf7a31f5470ea62b8b9197238b9197ef2fded17ef2e465fbcb91972349574a7db03de5fbcbf7a07be2fde5fbe2fdf2d3b2fde5fbcbf7d17ef8bf7c5fbe2fde537cbf797ef2fde5fbcbf797ef
theorem c125_1_2 : gSafe mask 38 38 t125_1_2 28447 31104 = true := by decide +kernel
noncomputable def t125_1 : NCover := .three t125_1_0 t125_1_1 t125_1_2
theorem c125_1 : gSafe mask 38 38 t125_1 7711 10368 = true := triple c125_1_0 c125_1_1 c125_1_2
noncomputable def t125 : NCover := .two t125_0 t125_1
theorem c125 : gSafe mask 38 38 t125 2527 5184 = true := pair c125_0 c125_1
noncomputable def t63_0_0_0 : NCover := tree 0x5a2c8f16472c8f16472c8e75fcb2396472c8eb16474c378f732c8eac591cc379647aa4f469e8e93d1c9e8d3d18a974f469e8d3d1a84b4f46a12d3d1a84ba5096a12ccdba84b5097186f2c8e591e2c8e591cc37d1647a2c8e591cebf96472c8e591cb239647
theorem c63_0_0_0 : gSafe mask 38 38 t63_0_0_0 1023 13824 = true := by decide +kernel
noncomputable def t63_0_0_1 : NCover := tree 0xd49e8d3d19af74f469647427fd49e8d3d1c9e8cdc7a7a34f469e8d3d1c9e8cd0ba7a3a196632ce196632ccbdfa591c7b7c32cc659c32cd1938cb344a3aaaa84cb1296132c4e7c6becd7db1afb35f666dd257a205300061d3c43d8647510fea32dc4e98cb7651fea3fd599e4eed931dc98ed31dc98ed31d9d7f4c76c98ee931da63b3afe98ed31da63b6053da8173cf7029ed40b9e7b053da8173cf7029ed40b9e7b3afe604c14f6a05cf3db308ba3afec22d845b08b6116c22c89784ff
theorem c63_0_0_1 : gSafe mask 38 38 t63_0_0_1 7935 13824 = true := by decide +kernel
noncomputable def t63_0_0 : NCover := .two t63_0_0_0 t63_0_0_1
theorem c63_0_0 : gSafe mask 38 38 t63_0_0 1023 6912 = true := pair c63_0_0_0 c63_0_0_1
noncomputable def t63_0_1_0 : NCover := tree 0xc1cdc39b8737
theorem c63_0_1_0 : gSafe mask 38 38 t63_0_1_0 4479 13824 = true := by decide +kernel
noncomputable def t63_0_1_1_0 : NCover := tree 0x1a4f4727a335ee9e8ea8c8da7a34f469e8d3d1a7a34f471a174f469e8d3d1ac449e224e449e3afe449c89391275837816fc4b58d73507ce186300060c0e54b6a96e336ea96d52dd432cc659a327196632cc689c32cc659c5efc6598cb3
theorem c63_0_1_1_0 : gSafe mask 38 38 t63_0_1_1_0 11391 27648 = true := by decide +kernel
noncomputable def t63_0_1_1_1 : NCover := tree 0x558d699ad335a74b5cd6b9c32cd6b98cb34443cb5ce5ae6b5cccdbcb5cd3fdad73a5ae69e8e4f46685d3d1ad734f46c192c325864b98925c492c925c492cebf924b24968883931ba637931bc98dcebfa6374c6f27a393d186a4c001850393d1a7a3a4f46646d3d1a7a34f4727a335ee9e8e8659c32ccbdf8cb31966344e86598cb3464e32cc659c548e8a9199b72a46548ca91ac9e8e93d1a7a3342e548d3d1952362a46a7a33f5e9e8d50b3b1ab8a91a7a364f46548e342e9e8d3d1b4548cd0b95232a46548db8bd27a32a4727a34f46685d3d19523
theorem c63_0_1_1_1 : gSafe mask 38 38 t63_0_1_1_1 25215 27648 = true := by decide +kernel
noncomputable def t63_0_1_1 : NCover := .two t63_0_1_1_0 t63_0_1_1_1
theorem c63_0_1_1 : gSafe mask 38 38 t63_0_1_1 11391 13824 = true := pair c63_0_1_1_0 c63_0_1_1_1
noncomputable def t63_0_1 : NCover := .two t63_0_1_0 t63_0_1_1
theorem c63_0_1 : gSafe mask 38 38 t63_0_1 4479 6912 = true := pair c63_0_1_0 c63_0_1_1
noncomputable def t63_0 : NCover := .two t63_0_0 t63_0_1
theorem c63_0 : gSafe mask 38 38 t63_0 1023 3456 = true := pair c63_0_0 c63_0_1
noncomputable def t63_1 : NCover := tree 0x5825d84bb0976b035706ae0d5d65ceeb9dd73bc13dc27b84f7a15df432cd1938cb3196632ce196717bf196632cc659b4100b00060a6ccdb8402c001829b9739a6af5996100b00060a6d0c7e8c0e4f47527a393d1a7a32dae9e8d3d1a7a34f4727a3342e9e8e35ee9e8d3d1d22f670006099d3d1c9e8d3d19af74f474a327098b800304ce32cc659a2f670006099cbdf8aef45ece000c1338d6f
theorem c63_1 : gSafe mask 38 38 t63_1 2751 3456 = true := by decide +kernel
noncomputable def t63 : NCover := .two t63_0 t63_1
theorem c63 : gSafe mask 38 38 t63 1023 1728 = true := pair c63_0 c63_1
noncomputable def t14_0_0_0 : NCover := tree 0x2aaa933e5483836b389e713c153a8ced0ce752c37586f2f73586eb0dd61bac3702238003412604470006824d03763eec08d80db
theorem c14_0_0_0 : gSafe mask 38 38 t14_0_0_0 315 46656 = true := by decide +kernel
noncomputable def t14_0_0_1 : NCover := tree 0xaa852b557b7ab3bdf7bc7050d750ee47da093c15b81d6e02d7b7ad3cef9e77d3cef79de7f5de77bcef79def3bde77bcef55d3facc7c467afb4d991b5054e0a9d0ade0a9c15382a7054e16b865dc001847b381ed2b3f959fae9ec3e3ab3f567eacfd59faaa77197f4674e33a719d333a719d33fae674cce999d333a6674d038ea0acd926fa4df49ffb097193eb08f50277800308e64fed066980030a1e197d023e86a1c103865b543d3a4efd677e7b2c157d27074e0f49c1d4cba7074e0e9c1d383d27074e0f431cd383a7074e0e9c1d383a707
theorem c14_0_0_1 : gSafe mask 38 38 t14_0_0_1 23643 46656 = true := by decide +kernel
noncomputable def t14_0_0 : NCover := .two t14_0_0_0 t14_0_0_1
theorem c14_0_0 : gSafe mask 38 38 t14_0_0 315 23328 = true := pair c14_0_0_0 c14_0_0_1
noncomputable def t14_0_1 : NCover := tree 0xd43c7c78fc7b1c78f8f1f1e3e3c7c78fc3c7e1e3e3c7c6718f1f
theorem c14_0_1 : gSafe mask 38 38 t14_0_1 8091 23328 = true := by decide +kernel
noncomputable def t14_0_2_0 : NCover := tree 0x189efc4f7c9efc4f7e2d064f7c9ef93df89ef93df905b780030006009b0b9eb60c9ef93df
theorem c14_0_2_0 : gSafe mask 38 38 t14_0_2_0 15867 69984 = true := by decide +kernel
noncomputable def t14_0_2_1 : NCover := tree 0x19406dc382b0006028c7056000c051c382b0006028d215c90ac7216000c051a42b540e3aa865f066980030a1ea79f27f6c23d0566a4df193eaab3f33a6acfd0a569c0f50cbb800308f6abb975f69b917820ef3bd5ede8105cadf8cef0205a6eb3156a1a87040e196d1089933308beacac08fd18bb317718bb317718bb8c5dc6c5cc5d98bb317662ecc5dc62ecc5da263587056000c051c10f30006028e913bc89dc21e6000c051a27708798003014610f30006028c21e6000c051843cc00180a319b180030146036d408fad4acad595a86b5656acad595ab2b842264ccc22fc21132666117e50d6a1ac42264ccc22fa86b1089933308be1a87040e196d54159a327d26fac23d419a6000c287865f49fd813bc0018473038ea9c0f5069b8a6f0f568102d37598ab020b95bf19deaf3bdf81865dc001847b0a56a674d59fab3f
theorem c14_0_2_1 : gSafe mask 38 38 t14_0_2_1 39195 69984 = true := by decide +kernel
noncomputable def t14_0_2_2 : NCover := tree 0xc766ea3b36766e2476766cecd9d9b3b36766cecdc766cecdc766e3b367f1cecd9d9b
theorem c14_0_2_2 : gSafe mask 38 38 t14_0_2_2 62523 69984 = true := by decide +kernel
noncomputable def t14_0_2 : NCover := .three t14_0_2_0 t14_0_2_1 t14_0_2_2
theorem c14_0_2 : gSafe mask 38 38 t14_0_2 15867 23328 = true := triple c14_0_2_0 c14_0_2_1 c14_0_2_2
noncomputable def t14_0 : NCover := .three t14_0_0 t14_0_1 t14_0_2
theorem c14_0 : gSafe mask 38 38 t14_0 315 7776 = true := triple c14_0_0 c14_0_1 c14_0_2
noncomputable def t14_1 : NCover := tree 0xd4934ea49a6934e338e934d269a4d349a6934d269a4d39269a4d39269a4d36126934e1e2f0f17878bc3c5e4f563c5c78b8f171e2e3c5e8c35986b426e3c5c78bd261b27c74986e2cfe986d30da61b4c364f8e867393e327c64f8c9f193e3
theorem c14_1 : gSafe mask 38 38 t14_1 2907 7776 = true := by decide +kernel
noncomputable def t14_2 : NCover := tree 0x1a06c60d8e06c7036306c72cdbd747836306c60d8e06c703639055836306c60d8c1b18363
theorem c14_2 : gSafe mask 38 38 t14_2 5499 7776 = true := by decide +kernel
noncomputable def t14 : NCover := .three t14_0 t14_1 t14_2
theorem c14 : gSafe mask 38 38 t14 315 2592 = true := triple c14_0 c14_1 c14_2
noncomputable def t36_0 : NCover := tree 0x8077
theorem c36_0 : gSafe mask 38 38 t36_0 331 864 = true := by decide +kernel
noncomputable def t36_1_0 : NCover := tree 0xb00db01b6036e408dc186b0006028c426e000c051861ac00180a360c35800301474672c5b18b630c35800301462d8e0c3580030146186b0006028c30d6000c051811b830d6000c051c186b0006028e0c3580030146186b0006028d0236023b325e4f6c30d6000c051861ac00180a3
theorem c36_1_0 : gSafe mask 38 38 t36_1_0 763 1728 = true := by decide +kernel
noncomputable def t36_1_1_0 : NCover := tree 0xd42d8c5b1989f85b1989f16c62d8e06d18003005f4170d03585c306d18003005e170e81b46000c017a57b06d18003005e0da3000600be191e0da3000600bc1b46000c017aa071e24471223891192234e4e488c911c539e29cf066ec001802f29ce539ca7394e7408f86bbc00180df
theorem c36_1_1_0 : gSafe mask 38 38 t36_1_1_0 1627 5184 = true := by decide +kernel
noncomputable def t36_1_1_1 : NCover := tree 0x341a13000600be0d098003005e1a13000600bc0b1c1a13000600bc3426000c017ac3f824de000c017d330704598003005f0613660f022cc001802f660ecc1c24de000c0178343824de000c017c126f000600be2a56126f000600bc24de000c017849bc001802f09378003005f2b2a8facecfa3eb4de982af8cf1c678ccf1c678ccf1aa767d1f5a3eb41579bd333c7001ac8e98fcf33c6678d38f811f43386000c017a071ea33c69c8ccf199e333c6a40e42ae678ccf1c0d9f000600be833ae000c0178675c001802f8412e000c017b76b40bc6000cf01ac1f0c458003005e19d7000600be0c458003005f0622c001802f69de1bdb000600bc3116000c017c08be18c608bc117c318c117822f
theorem c36_1_1_1 : gSafe mask 38 38 t36_1_1_1 3355 5184 = true := by decide +kernel
noncomputable def t36_1_1_2_0 : NCover := tree 0x2aa82ab07f3800304865e9c0e1ad0d5f86af9bd31abe6f4cde99bd3055ea767d1176b5eea1abe357d1f5a3eb1abe8fad1f5811f
theorem c36_1_1_2_0 : gSafe mask 38 38 t36_1_1_2_0 5083 10368 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0 : NCover := tree 0x14295aaad8ba059c0b3a059b8df9c6fb1db63beaae46d6fbaee6d60ababaae7eef076e1abf076dfbbb59769367b6d444b6002c1c1a213f000611dc299ab1d750a09804b3a3e8a2d145caab8db6e56b09b52096b07ee0fdae01c6fd904b5751beff56710ee00dc43cf3cde79b6e75a4b8ac71196e43e5c87a88cb5158ed25e1abe357c6afaeb7d5c6db72b68f338d5f1abe357c6afb09b86af8d5fa1abf4357c6afb5f71abe357c6af8d5f1abe357d51196a2b1da4bae21de79aaac1fb46fdb8072096412d84db7a375bee43d55bde98cb0b2d80030d16852f65b1eba7d74fa7f7c343866bc001837f
theorem c36_1_1_2_1_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0 10267 41472 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_1 : NCover := tree 0x15556718dff55559b97bb4267e94bcc538175c2199b074aabac43495baf7b56fd904f45f3abb74513aa7768e419c8391199c833906720e86af9c831abe720c6af87c7
theorem c36_1_1_2_1_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_1 31003 41472 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0 : NCover := .two t36_1_1_2_1_0_0 t36_1_1_2_1_0_1
theorem c36_1_1_2_1_0 : gSafe mask 38 38 t36_1_1_2_1_0 10267 20736 = true := pair c36_1_1_2_1_0_0 c36_1_1_2_1_0_1
noncomputable def t36_1_1_2_1_1 : NCover := tree 0xa071d5255726230af5800306f60c6b00060ded5d0eae87589eaab82f5d2e0b4f28feba6c9ffa5dec1b982b3
theorem c36_1_1_2_1_1 : gSafe mask 38 38 t36_1_1_2_1_1 20635 20736 = true := by decide +kernel
noncomputable def t36_1_1_2_1 : NCover := .two t36_1_1_2_1_0 t36_1_1_2_1_1
theorem c36_1_1_2_1 : gSafe mask 38 38 t36_1_1_2_1 10267 10368 = true := pair c36_1_1_2_1_0 c36_1_1_2_1_1
noncomputable def t36_1_1_2 : NCover := .two t36_1_1_2_0 t36_1_1_2_1
theorem c36_1_1_2 : gSafe mask 38 38 t36_1_1_2 5083 5184 = true := pair c36_1_1_2_0 c36_1_1_2_1
noncomputable def t36_1_1 : NCover := .three t36_1_1_0 t36_1_1_1 t36_1_1_2
theorem c36_1_1 : gSafe mask 38 38 t36_1_1 1627 1728 = true := triple c36_1_1_0 c36_1_1_1 c36_1_1_2
noncomputable def t36_1 : NCover := .two t36_1_0 t36_1_1
theorem c36_1 : gSafe mask 38 38 t36_1 763 864 = true := pair c36_1_0 c36_1_1
noncomputable def t36 : NCover := .two t36_0 t36_1
theorem c36 : gSafe mask 38 38 t36 331 432 = true := pair c36_0 c36_1
noncomputable def t29_0_0_0_0 : NCover := tree 0x2b48a1e450e8a1e450e8a1e450f22879143a2879143a2878d85a287450e8a1d143c8a1d143c8a1d143d2287450ec3fd143a287a8c5bc62de2a6662dcc5b98b7316e62dcc5bc62de316e62de316f18b78c5b903f316e62dcc5b98b7316f1c6b8e359c6b8e35d1c6b38d71c6b8d73c71acd739ae738d671ace359c6b38d71c6b8e359c6b8e35c71ae63a671ace359c6b38d671ace07852b
theorem c29_0_0_0_0 : gSafe mask 38 38 t29_0_0_0_0 1563 41472 = true := by decide +kernel
noncomputable def t29_0_0_0_1 : NCover := tree 0x56a316e62dc2c4e04fcf51d18b7316f462de207e62dcc5b98b7316e62dcc5b98b7316f1c6b8e35c71ae38d671ae38d746b9e38d66b9ce359c6b38d671ace359c6b38d7471ace35d1c6b8e359c6b63a671ace359c6b38d671ae921fc90fd21fd243f921fc90fd21fc90fd21f9b0b487e90fd21fa43f487f243f921fa43f921fa43f921fb0ff487e90fd21f87c75197ea9dd197ea019f459e36ac65f8cbf
theorem c29_0_0_0_1 : gSafe mask 38 38 t29_0_0_0_1 22299 41472 = true := by decide +kernel
noncomputable def t29_0_0_0 : NCover := .two t29_0_0_0_0 t29_0_0_0_1
theorem c29_0_0_0 : gSafe mask 38 38 t29_0_0_0 1563 20736 = true := pair c29_0_0_0_0 c29_0_0_0_1
noncomputable def t29_0_0_1 : NCover := tree 0x5038eaa72b193e0ace95905bc82dd05bc82dd05bd520b7361682dd05ba0b7416e82dd05ba0b7416e4feea416f482dd05bc82de361682dd05ba0b7416e82dd05ba0b7416e82dd05ba41b416f20b7416f482dd05bc82dd05bc82dcf67a0b7416e82de9053d20a79053c829d8e9b1d363a6829d053a0a7414f20a7414f20a79053c829d053d20a79053a0a735ce829d053a0a7414e829d053cb518b7a207e62dcc5b98b7316e62dcc5b98b7316e62dd27f7462dcc5bc62dcc5bd18b7316e40fcc5b98b7316e62de316f18b76bd662dcc5bcb5eb6c2662dcc5b98b7
theorem c29_0_0_1 : gSafe mask 38 38 t29_0_0_1 11931 20736 = true := by decide +kernel
noncomputable def t29_0_0 : NCover := .two t29_0_0_0 t29_0_0_1
theorem c29_0_0 : gSafe mask 38 38 t29_0_0 1563 10368 = true := pair c29_0_0_0 c29_0_0_1
noncomputable def t29_0_1 : NCover := tree 0x1408fa81c34bd38b76cdd9865b54ecfa22ed50c698003000604cf00e6033d0c6b8003000697a3445f9d6754aea376d7b1867b4157c5a3e38d65a3e2d1e71ace35968f
theorem c29_0_1 : gSafe mask 38 38 t29_0_1 6747 10368 = true := by decide +kernel
noncomputable def t29_0 : NCover := .two t29_0_0 t29_0_1
theorem c29_0 : gSafe mask 38 38 t29_0 1563 5184 = true := pair c29_0_0 c29_0_1
noncomputable def t29_1 : NCover := tree 0x2ab0986c001816f44c36000c0b7abddc1518986c001816f80dd81bb037740cab0006028c1956000c051c0cab0006028c1956000c051c0cab0006028e854b832ac00180a30655800301460cab0006028c1956000c051832ac00180a30655800301460cab0006028e0236046c08d80db
theorem c29_1 : gSafe mask 38 38 t29_1 4155 5184 = true := by decide +kernel
noncomputable def t29 : NCover := .two t29_0 t29_1
theorem c29 : gSafe mask 38 38 t29 1563 2592 = true := pair c29_0 c29_1
end CollatzConjecture.TriplingDepthFourInterval
