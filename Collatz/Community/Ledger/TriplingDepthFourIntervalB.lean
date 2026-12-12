import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t155_0 : NCover := tree 0x156025e04be025e04bc097d02cf503c6868c83182cf059e0b3d6816782cf059f02cf059e0b3d4963c0b3c167aae352faf02cf81678fa3059e0b3c5bdcb2ae3059e0b3d05b655bc82fcab8d571a0b3d059e956f059f2ae355c6ab8e816782cf059f02cf059e0b3c70980ef
theorem c155_0 : gSafe mask 38 38 t155_0 271 864 = true := by decide +kernel
noncomputable def t155_1_0_0_0_0 : NCover := tree 0x19859b8b37859b8b37957d8b3316662dde166e2cde166f1d6f166e065c59b8b37
theorem c155_1_0_0_0_0 : gSafe mask 38 38 t155_1_0_0_0_0 703 13824 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_0 : NCover := tree 0xcaaf7fd86998d3380a78d331a66c27f8506ac0135b6e462d9a398d331a66fccd586998d333d36ac937706b66b39c6b3b7f1a6634ce1a66dfac699b0d331a66d72e6b9634cc699aaba275156e2fd50f3ccb4c6998d335ed7c34cc699b2d355bc5c34ccd6d8d334399ba1f5ca1b6671a66ab0d331a66edfe6f1e34cc699c34cc699ab66b39c6af40dce1aee0d649b32fbf1a6634cdeff8d331a670d336c7e34cd58699aac31a670d331a66e6ed6591634cc69987338699abcb35e06ed3c699c34cc699b4c7
theorem c155_1_0_0_0_1_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_0_0 7615 55296 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_1 : NCover := tree 0xb1f7f54dc1b2eef3efe7dfc395ac7dfcfbfaef33beeae86d1dbc3b3c85190a353be6d98c2d59f7f618f6ac31ec63daefb5711bb4b5cc1a9fb36fe31ee5c96b92d795eb93f4397a10b
theorem c155_1_0_0_0_1_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_0_1 35263 55296 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0 : NCover := .two t155_1_0_0_0_1_0_0 t155_1_0_0_0_1_0_1
theorem c155_1_0_0_0_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_0 7615 27648 = true := pair c155_1_0_0_0_1_0_0 c155_1_0_0_0_1_0_1
noncomputable def t155_1_0_0_0_1_1_0 : NCover := tree 0xd33f367e733f3a67e6e5dd9f9b3f367e6cfcd667e7386f67e6cfcd9f9ae4f57426dc1df2fb3f3
theorem c155_1_0_0_0_1_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_0 21439 82944 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1 : NCover := tree 0xac8e6f55a26ab0b1d9f7bc7b5917c2075dbeae85d627eb03f7fc6aed70e3ecb319f04171493633ec67d5dae1c7d5a2731a3041731a36346524e5c36b86e8a1fc50fdfff943f287e50fd70dae1b50b4ee6cd5641af14c48ba1c6cf9dd4e07e703ec0edc0fbebf67f1f051dfc78e6f7d7ed202b55a27202b4056ce1d81decb2d015ac80ad9c3a02b5a26a1c7d76bc80ad9c1a02b405639bd1cdeaafe2d89fba1781dead1395dbec2e3837f50b2e001c0038597000e9adbc2cb79570b2de55ae4f945ace000c17f83e35d09b70756e0eeeedd2fcb29e56e0eeeedd2faca7594ebfbf5b83bbbb
theorem c155_1_0_0_0_1_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_1 49087 82944 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_0 : NCover := tree 0x1550e367ced8737ac831cdeb65b122eb3470b4f2caedf58406c8bd7fceb3ef8586afa5d645ebfc75a5fad6ee065aedf7d16b44d438faed797beeaf3fd81fb13f5627eb03f79fef7de110780031ce6353c05bd008f8047808f505ea0bd55a167bf577d1ec8bdf87aedf5a26aaf3fd81fb13f7beeaed70e3ea0bd54685a342e029eb44d689acfad123f2d13029eb44d6109c23b6029f0b9e0426d2ee015be97555f35a8a760c5b227581fc1e35f33891b438fbf1f
theorem c155_1_0_0_0_1_1_2_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0 76735 331776 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_1 : NCover := tree 0x2ab2eeb5c9eb93d9c5a5e359727aee75c9ee1ad87bab024e5dc6b93d727b2e4f7e56b93e5c9eb93dfcba87279727bf235c9ecb93d727bf274491bbcb
theorem c155_1_0_0_0_1_1_2_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_1 242623 331776 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0 : NCover := .two t155_1_0_0_0_1_1_2_0_0 t155_1_0_0_0_1_1_2_0_1
theorem c155_1_0_0_0_1_1_2_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0 76735 165888 = true := pair c155_1_0_0_0_1_1_2_0_0 c155_1_0_0_0_1_1_2_0_1
noncomputable def t155_1_0_0_0_1_1_2_1 : NCover := tree 0x1507c6aba0f9f2fbe5f16b3800305feff0dfb5aaf75d19bad17d5edb707
theorem c155_1_0_0_0_1_1_2_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_1 159679 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2 : NCover := .two t155_1_0_0_0_1_1_2_0 t155_1_0_0_0_1_1_2_1
theorem c155_1_0_0_0_1_1_2 : gSafe mask 38 38 t155_1_0_0_0_1_1_2 76735 82944 = true := pair c155_1_0_0_0_1_1_2_0 c155_1_0_0_0_1_1_2_1
noncomputable def t155_1_0_0_0_1_1 : NCover := .three t155_1_0_0_0_1_1_0 t155_1_0_0_0_1_1_1 t155_1_0_0_0_1_1_2
theorem c155_1_0_0_0_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1 21439 27648 = true := triple c155_1_0_0_0_1_1_0 c155_1_0_0_0_1_1_1 c155_1_0_0_0_1_1_2
noncomputable def t155_1_0_0_0_1 : NCover := .two t155_1_0_0_0_1_0 t155_1_0_0_0_1_1
theorem c155_1_0_0_0_1 : gSafe mask 38 38 t155_1_0_0_0_1 7615 13824 = true := pair c155_1_0_0_0_1_0 c155_1_0_0_0_1_1
noncomputable def t155_1_0_0_0 : NCover := .two t155_1_0_0_0_0 t155_1_0_0_0_1
theorem c155_1_0_0_0 : gSafe mask 38 38 t155_1_0_0_0 703 6912 = true := pair c155_1_0_0_0_0 c155_1_0_0_0_1
noncomputable def t155_1_0_0_1 : NCover := tree 0xc12ec25d84bb
theorem c155_1_0_0_1 : gSafe mask 38 38 t155_1_0_0_1 4159 6912 = true := by decide +kernel
noncomputable def t155_1_0_0 : NCover := .two t155_1_0_0_0 t155_1_0_0_1
theorem c155_1_0_0 : gSafe mask 38 38 t155_1_0_0 703 3456 = true := pair c155_1_0_0_0 c155_1_0_0_1
noncomputable def t155_1_0_1 : NCover := tree 0x2cb2ac9b1a2ec2cbc597c065c5978b2f47b9960b165e2cbd56de2c5d5406251d44a3aa036165e2cbe165e571c597a2c5d5b78b2f65166a2cd459c1cdc39b8737
theorem c155_1_0_1 : gSafe mask 38 38 t155_1_0_1 2431 3456 = true := by decide +kernel
noncomputable def t155_1_0 : NCover := .two t155_1_0_0 t155_1_0_1
theorem c155_1_0 : gSafe mask 38 38 t155_1_0 703 1728 = true := pair c155_1_0_0 c155_1_0_1
noncomputable def t155_1_1_0_0 : NCover := tree 0x5a03de07bc0f781ef03df526fb47169bed1c5a6fb8c23aebad05d68e4d557f82eb75d6baeb4175cabfd1c9aaff
theorem c155_1_1_0_0 : gSafe mask 38 38 t155_1_1_0_0 1567 6912 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0 : NCover := tree 0x655136a77d506a1800b03e68350c00581f30cb9800305e6aa927f5761927f4375a75756d3857307960bbd4034e000c1eba8ec751fbe1bbd1cd83b4c003825f5231a31dc010e038c2e3b4a2fd45fa8bf517ea2fe55d72aeb55d6abad575a503
theorem c155_1_1_0_1_0 : gSafe mask 38 38 t155_1_1_0_1_0 5023 20736 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0_0 : NCover := tree 0x820f
theorem c155_1_1_0_1_1_0_0_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_0 11935 559872 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0_1_0 : NCover := tree 0xc0d57000e052d5518ee008701c6171d231a01a700060f5d0769800704bea8fdf0dde8e6c763a8350c00581f3432e6000c1798350c00581f350796a86eb4eaeabb0c93f927f42b9ada705deaa04eb000e098d21d68479c00186fb39ae990f07b6aac6b526ee19d41bc6000c01ba9adf3d3e9ddb4e639ddb03b180030966ad44d4fc6a4edb13aaa9f8d49db5136c4eaaa7a7cd6fa9cc73bb6776c1bc6000c01b81d8c00184b35c33ab1ad49baa8479c00186fb39ae43ac09d6001c131a0f6cc87aa83b4c003825f4763a8e6d1fbe1bbc034e000c1eba8021c07185c718ee918d4177aa15cd6d3a927f493faec34375a75707968350c00581f341a86002c0f9865cc00182f3
theorem c155_1_1_0_1_1_0_0_1_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_1_0 198559 1679616 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0_1_1 : NCover := tree 0xcaaaa3f7c377a39b1d8e0ed3000e097c034e000c1eba8c77004380e30b8e918d4177a0f2d42b9ada75493faec324fea7570dd68350c00581f3432e6000c1798350c00581f35503b180030966a9adf3d3e9ddb4eed9cc706f18003006eaa4dd635b86750275800704c6a11e700061bece6b90eb4c8783db5b13ad44d4fc6a4ec1f5e001c0a5aa8350c00581f341a86002c0f9865cc00182f3555b4e15cd53ab86eb493fa49fd76183cb05dea01a700060f5d4763a86ef1fbe8e6c1da6001c12fa918d18ee008701c6171d56a26a93b4fc6d89d570ceac6b526e81d8c00184b341bc6000c01ba9e9f35bea731ceed9ddb507b6643d0275800704c690eb423ce000c37d9cd7
theorem c155_1_1_0_1_1_0_0_1_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_1_1 758431 1679616 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0_1_2 : NCover := tree 0x8833
theorem c155_1_1_0_1_1_0_0_1_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_1_2 1318303 1679616 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0_1 : NCover := .three t155_1_1_0_1_1_0_0_1_0 t155_1_1_0_1_1_0_0_1_1 t155_1_1_0_1_1_0_0_1_2
theorem c155_1_1_0_1_1_0_0_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_1 198559 559872 = true := triple c155_1_1_0_1_1_0_0_1_0 c155_1_1_0_1_1_0_0_1_1 c155_1_1_0_1_1_0_0_1_2
noncomputable def t155_1_1_0_1_1_0_0_2 : NCover := tree 0xd082b0846261b000600dc0c9810bc023835f
theorem c155_1_1_0_1_1_0_0_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_0_2 385183 559872 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_0 : NCover := .three t155_1_1_0_1_1_0_0_0 t155_1_1_0_1_1_0_0_1 t155_1_1_0_1_1_0_0_2
theorem c155_1_1_0_1_1_0_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_0 11935 186624 = true := triple c155_1_1_0_1_1_0_0_0 c155_1_1_0_1_1_0_0_1 c155_1_1_0_1_1_0_0_2
noncomputable def t155_1_1_0_1_1_0_1 : NCover := tree 0x80b7
theorem c155_1_1_0_1_1_0_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_1 74143 186624 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_0 : NCover := tree 0x8ea7
theorem c155_1_1_0_1_1_0_2_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_0 136351 559872 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_0 : NCover := tree 0xaab51353f1a93b6c4ea990f07b6813ac00382634875a11e700061bece6bab867549bac6b506f18003006ea7a7cd6fa776d398e776c0ec6000c259aa0bbd55b4e15cd524febb0c93fa1bad3ab83cb50cb9800305e60d43001607cc1a86002c0f9a8069c00183d741da6001c12fa3b1d47368fdf0ddea31dc010e038c2e3a463
theorem c155_1_1_0_1_1_0_2_1_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_0 322975 1679616 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_1 : NCover := tree 0x8430c003814b
theorem c155_1_1_0_1_1_0_2_1_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_1 882847 1679616 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_2_0 : NCover := tree 0xaad89d549da7e36a26a83db321e813ac0038263539ae11e700061bec875a81d8c00184b355398e776ceeda6b7cf4f8378c00180375526eb1adc33aa918d18ee008701c6171d551cda3f7c3778ec70769800704be01a700060f5d506a1800b03e6197300060bcc1a86002c0f9a0bbd0796ab69c2b9a86eb4eaea49fd761927f
theorem c155_1_1_0_1_1_0_2_1_2_0 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_2_0 1442719 5038848 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_2_1 : NCover := tree 0x8400c003814b
theorem c155_1_1_0_1_1_0_2_1_2_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_2_1 3122335 5038848 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_2_2 : NCover := tree 0xcaa813ac0038263508f380030df6735c875a0f6cc87aa0de3000600dd53bb6731ceeda7a7cd6f81d8c00184b35526eb1adc33ad89d6a26a7e35276a8069c00183d7550dde3f7d1cd8ec70769800704bea008701c6171c63ba4635432e6000c1798350c00581f306a1800b03e6aaa7570dd6abb0c93f927f56d3857307960bbc32e6000c01baab513549da7e36c4ea990f07b6813ac00382634875a11e700061bece6bab8675635a937553d3e6b7d3bb69ddb398e0de3000600dc0ec6000c259aa83cb50ae6b69d4375a757493fabb0c93f82ef41a86002c0f9a197300060bcc1a86002c0f9aa0ed3000e097d1d8ea3f7c377a39b00d3800307aea4634010e038c2e38c77
theorem c155_1_1_0_1_1_0_2_1_2_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_2_2 4801951 5038848 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2_1_2 : NCover := .three t155_1_1_0_1_1_0_2_1_2_0 t155_1_1_0_1_1_0_2_1_2_1 t155_1_1_0_1_1_0_2_1_2_2
theorem c155_1_1_0_1_1_0_2_1_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1_2 1442719 1679616 = true := triple c155_1_1_0_1_1_0_2_1_2_0 c155_1_1_0_1_1_0_2_1_2_1 c155_1_1_0_1_1_0_2_1_2_2
noncomputable def t155_1_1_0_1_1_0_2_1 : NCover := .three t155_1_1_0_1_1_0_2_1_0 t155_1_1_0_1_1_0_2_1_1 t155_1_1_0_1_1_0_2_1_2
theorem c155_1_1_0_1_1_0_2_1 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_1 322975 559872 = true := triple c155_1_1_0_1_1_0_2_1_0 c155_1_1_0_1_1_0_2_1_1 c155_1_1_0_1_1_0_2_1_2
noncomputable def t155_1_1_0_1_1_0_2_2 : NCover := tree 0x53776ad89d53f1a93b6a26a83db321e813ac0038263539ae11e700061bec875a81d8c00184b33edeab1ad49bb867
theorem c155_1_1_0_1_1_0_2_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_2_2 509599 559872 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_0_2 : NCover := .three t155_1_1_0_1_1_0_2_0 t155_1_1_0_1_1_0_2_1 t155_1_1_0_1_1_0_2_2
theorem c155_1_1_0_1_1_0_2 : gSafe mask 38 38 t155_1_1_0_1_1_0_2 136351 186624 = true := triple c155_1_1_0_1_1_0_2_0 c155_1_1_0_1_1_0_2_1 c155_1_1_0_1_1_0_2_2
noncomputable def t155_1_1_0_1_1_0 : NCover := .three t155_1_1_0_1_1_0_0 t155_1_1_0_1_1_0_1 t155_1_1_0_1_1_0_2
theorem c155_1_1_0_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_1_0 11935 62208 = true := triple c155_1_1_0_1_1_0_0 c155_1_1_0_1_1_0_1 c155_1_1_0_1_1_0_2
noncomputable def t155_1_1_0_1_1_1 : NCover := tree 0x156f77008f9507b6643d0275800704c6a11e700061bece6b90eb503b180030966742d5635a93770ce1fee95539ae11e700061bec875813ac003826341ed990f570ceac6b526e81d8c00184b33a16a81d8c00184b33a16aa4dd635b86750275800704c6a11e700061bece6b90eb4c8783db32a60fc70006004c3cde000c05dd0212c00180038cabaaa9e9f35bea776ce639ddb06f18003006e0763000612cd70ceac6b526eaa11e700061bece6b90eb0275800704c683db321e16570006004c0646000c001c4dae054580070116a83db321e813ac00382634875a11e700061bece6ba81d8c00184b341bc6000c01ba9adf3d3e9ddb4e639ddb558d6a4ddc33aaa93758d6e19d54f4f9adf5398e776ceed8378c001803703b180030966a643c1edaa11e700061bece6b90eb0275800704c60227000600dc293e001c045b3d3
theorem c155_1_1_0_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_1_1 32671 62208 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1_2 : NCover := tree 0xc431c0a78092c087841f
theorem c155_1_1_0_1_1_2 : gSafe mask 38 38 t155_1_1_0_1_1_2 53407 62208 = true := by decide +kernel
noncomputable def t155_1_1_0_1_1 : NCover := .three t155_1_1_0_1_1_0 t155_1_1_0_1_1_1 t155_1_1_0_1_1_2
theorem c155_1_1_0_1_1 : gSafe mask 38 38 t155_1_1_0_1_1 11935 20736 = true := triple c155_1_1_0_1_1_0 c155_1_1_0_1_1_1 c155_1_1_0_1_1_2
noncomputable def t155_1_1_0_1_2 : NCover := tree 0x142e1e2f4c059aa865cc00182f306a1800b03e60d43001607cd542b9ada750dd69d5d24feaec324fe0f2c177aa31dc010e038c2e3a46356d58069c00183d7
theorem c155_1_1_0_1_2 : gSafe mask 38 38 t155_1_1_0_1_2 18847 20736 = true := by decide +kernel
noncomputable def t155_1_1_0_1 : NCover := .three t155_1_1_0_1_0 t155_1_1_0_1_1 t155_1_1_0_1_2
theorem c155_1_1_0_1 : gSafe mask 38 38 t155_1_1_0_1 5023 6912 = true := triple c155_1_1_0_1_0 c155_1_1_0_1_1 c155_1_1_0_1_2
noncomputable def t155_1_1_0 : NCover := .two t155_1_1_0_0 t155_1_1_0_1
theorem c155_1_1_0 : gSafe mask 38 38 t155_1_1_0 1567 3456 = true := pair c155_1_1_0_0 c155_1_1_0_1
noncomputable def t155_1_1_1 : NCover := tree 0xc0b9c17382e7
theorem c155_1_1_1 : gSafe mask 38 38 t155_1_1_1 3295 3456 = true := by decide +kernel
noncomputable def t155_1_1 : NCover := .two t155_1_1_0 t155_1_1_1
theorem c155_1_1 : gSafe mask 38 38 t155_1_1 1567 1728 = true := pair c155_1_1_0 c155_1_1_1
noncomputable def t155_1 : NCover := .two t155_1_0 t155_1_1
theorem c155_1 : gSafe mask 38 38 t155_1 703 864 = true := pair c155_1_0 c155_1_1
noncomputable def t155 : NCover := .two t155_0 t155_1
theorem c155 : gSafe mask 38 38 t155 271 432 = true := pair c155_0 c155_1
noncomputable def t156_0 : NCover := tree 0x8093
theorem c156_0 : gSafe mask 38 38 t156_0 415 1296 = true := by decide +kernel
noncomputable def t156_1_0 : NCover := tree 0xaa0b3c097a82cf5059e956f059e0b3c16780ef
theorem c156_1_0 : gSafe mask 38 38 t156_1_0 847 2592 = true := by decide +kernel
noncomputable def t156_1_1_0_0 : NCover := tree 0x82e7
theorem c156_1_1_0_0 : gSafe mask 38 38 t156_1_1_0_0 2143 10368 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0 : NCover := tree 0x84e1cb8980b3
theorem c156_1_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_0_1_0_0 7327 62208 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_1_0 : NCover := tree 0x302170207047dc00180033c5eaa976d552a5a8d0745718d071206925c2c59e1f4f0fa787d1c3aa643c1eda04eb000e098d21d68479c00186fb39ae919d4f0fa787c1a86002c0f9a2bf
theorem c156_1_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_0_1_0_1_0 28063 186624 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_1_1 : NCover := tree 0x8153
theorem c156_1_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_0_1_0_1_1 90271 186624 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_1_2 : NCover := tree 0xd2aa0f6cc87a90eb423ce000c37d9cd70275800704c6919d4a4ba8e1cae9aa3b2d437f8de75ffe575d2eda8afd506a1800b03e6197300060bcc1a86002c0f9a83cb5493fabb0c93fa9d5c375a15cd6d382ef5506a1800b03e6865cc00182f306a1800b03e682ef542b9ada750dd69d5d24fe927f5d860f2d15faa4675321e0f6d0275800704c690eb4e6b8479c00186fb54bb695d74765abffd0dfe379d292e95d3470e5bdd515fa82ef41e5aa927f5d8649fd4eae1bad5b4e15cd06a1800b03e6865cc00182f306a1800b03e6a919d4c8783db54e6b8479c00186fb21d604eb000e098d52ba68e1ca4baaafff46f386ff1d96575d2ed810fc0018003
theorem c156_1_1_0_1_0_1_2 : gSafe mask 38 38 t156_1_1_0_1_0_1_2 152479 186624 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_1 : NCover := .three t156_1_1_0_1_0_1_0 t156_1_1_0_1_0_1_1 t156_1_1_0_1_0_1_2
theorem c156_1_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_0_1_0_1 28063 62208 = true := triple c156_1_1_0_1_0_1_0 c156_1_1_0_1_0_1_1 c156_1_1_0_1_0_1_2
noncomputable def t156_1_1_0_1_0_2 : NCover := tree 0x805f
theorem c156_1_1_0_1_0_2 : gSafe mask 38 38 t156_1_1_0_1_0_2 48799 62208 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0 : NCover := .three t156_1_1_0_1_0_0 t156_1_1_0_1_0_1 t156_1_1_0_1_0_2
theorem c156_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_0_1_0 7327 20736 = true := triple c156_1_1_0_1_0_0 c156_1_1_0_1_0_1 c156_1_1_0_1_0_2
noncomputable def t156_1_1_0_1_1 : NCover := tree 0x1545b9a20dc24ce000c1e3a0bad57f81ef
theorem c156_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_0_1_1 17695 20736 = true := by decide +kernel
noncomputable def t156_1_1_0_1 : NCover := .two t156_1_1_0_1_0 t156_1_1_0_1_1
theorem c156_1_1_0_1 : gSafe mask 38 38 t156_1_1_0_1 7327 10368 = true := pair c156_1_1_0_1_0 c156_1_1_0_1_1
noncomputable def t156_1_1_0 : NCover := .two t156_1_1_0_0 t156_1_1_0_1
theorem c156_1_1_0 : gSafe mask 38 38 t156_1_1_0 2143 5184 = true := pair c156_1_1_0_0 c156_1_1_0_1
noncomputable def t156_1_1_1_0_0 : NCover := tree 0x1439bca2cd459ca2cd459c085d459a8b3
theorem c156_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_0_0 4735 20736 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_0 : NCover := tree 0x2894765406a80e5406a80e5406085d501d2a03810baa035406a80d501aa03
theorem c156_1_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_0_1_0 15103 41472 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1 : NCover := tree 0xacadbd5b7cadbe56de085d5b7ab6f162f54a86d50dc9bbd50daa1b54372a1b54360fc30006000e266f1337266f44cde16464cdc99b9337266e4cde899b9337899bac4cdc3c1933747b9adcf564d8d17266e4cdc99bb4c70d8e1cc70d8e1d31c36386661d8e1b1c398e1b1c3a98e1cc70c75db1c36386c70d8e1b1c36386c70d5936345e00be29ce00be017c55baaa582ea4b3ec3cc081821791efc8f7e5e8e8f7d1efa3df8f17c78bd1ef9e2f47be054e9101a2fb917d8ccf45f747dacfb58b4352d6a5ad4b5960b2c16960b1ee72345e5936b26c10b8153468bac9b
theorem c156_1_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_0_1_1 35839 41472 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1 : NCover := .two t156_1_1_1_0_1_0 t156_1_1_1_0_1_1
theorem c156_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_0_1 15103 20736 = true := pair c156_1_1_1_0_1_0 c156_1_1_1_0_1_1
noncomputable def t156_1_1_1_0 : NCover := .two t156_1_1_1_0_0 t156_1_1_1_0_1
theorem c156_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_0 4735 10368 = true := pair c156_1_1_1_0_0 c156_1_1_1_0_1
noncomputable def t156_1_1_1_1_0_0 : NCover := tree 0xaa0ca751b620ec30ae002c0fba97bc17b8b77
theorem c156_1_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_0 9919 41472 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_0 : NCover := tree 0x2aa1870b46e84d07c6aafa1d911a2d6700060bfc489be6342cfbb47
theorem c156_1_1_1_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_0 30655 165888 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_0 : NCover := tree 0x2a9f3b0e36ad96c48bac8359a385a7
theorem c156_1_1_1_1_0_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_0 113599 663552 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_0 : NCover := tree 0x5aa107b3e799f3be3367cf083e9a5ba6ef841ed2de107b0a7300bf005f00be2ade802f8ab700be29cc02fcc085d848f891f123f0450c00187ef08a180030fde114300061fbe92cf81030206040d835d010360d701034b3e040c10bb07dd15eea305d68baf8dd5f6e391e9f85943b7e16aabb6c579bef3123eaaf8dd5f6e391d5a2e305c57bc1f7777e054d56d6efe4c6858d0b
theorem c156_1_1_1_1_0_1_0_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_0 445375 2654208 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_1 : NCover := tree 0x2d2c0f366970217568c6afdf5fbeac00b5ae1c02f6abee5fe32b7259f0206040c081cef1e2876ef1dde3aae5fd56b8700be005b55f5a31a8bed17dc1eb02a74f36e79b6d30df49be93613bcfd6dfadb5bf7d26c277802fc017c55b805f14e72c8ad47b3c1ab1ecf01535915cc3d9c7b38f67842363e7c9bb8846c7cf9377108d8f9f26ef0103351f01030206967c10bca211b1f3e4ddc7b3b0bf77873bc32876ef0d83ce8f6747b3c1ab
theorem c156_1_1_1_1_0_1_0_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_1 1772479 2654208 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0_0 t156_1_1_1_1_0_1_0_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0 445375 1327104 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0_0 c156_1_1_1_1_0_1_0_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_1 : NCover := tree 0xa871f03ab80030e46ac0436013b2276115b03f448dbec3
theorem c156_1_1_1_1_0_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_1 1108927 1327104 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0 t156_1_1_1_1_0_1_0_1_0_1_1
theorem c156_1_1_1_1_0_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1 445375 663552 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0 c156_1_1_1_1_0_1_0_1_0_1_1
noncomputable def t156_1_1_1_1_0_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_1_0_0 t156_1_1_1_1_0_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0 113599 331776 = true := pair c156_1_1_1_1_0_1_0_1_0_0 c156_1_1_1_1_0_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_0_1_1 : NCover := tree 0xae4f
theorem c156_1_1_1_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_1 279487 331776 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0_1_0 t156_1_1_1_1_0_1_0_1_1
theorem c156_1_1_1_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1 113599 165888 = true := pair c156_1_1_1_1_0_1_0_1_0 c156_1_1_1_1_0_1_0_1_1
noncomputable def t156_1_1_1_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_0 t156_1_1_1_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0 30655 82944 = true := pair c156_1_1_1_1_0_1_0_0 c156_1_1_1_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_0 : NCover := tree 0x29f7f57d8eab38f736eb21e0038c7b
theorem c156_1_1_1_1_0_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_0 72127 165888 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_0 : NCover := tree 0x2aabf9b7b1eb23d561aabc0d68ceb6036476892b6121a2bed77fab22c399b2d3
theorem c156_1_1_1_1_0_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_0 155071 331776 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_0 : NCover := tree 0x2af7fd612daf0b96145c2ab5ed9ae1dd827aae1dd827bdb36145c2aba58467086d5827b8777b66526e2936526ca1d8153585170aae042e07ff47b67ccc0ffe8f6cf99b473
theorem c156_1_1_1_1_0_1_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_0 320959 663552 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_0 : NCover := tree 0x2b87395e13adbf56096f41deedc054d81306000ce73821704c1800339cf0260c0019ce704c1800339ce085e04c1800339ce526e2936526ca1daadbf784ebddb5825bd07
theorem c156_1_1_1_1_0_1_1_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_0 652735 2654208 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1 : NCover := tree 0x655927005f855b805f00be29cd57cdeed6e039b9c395ce1cd4ad7ee6be6f745f148b2916b54e99fbbe3f67ef33f767ef082d9fbcd1ae9a35a6ef4dde9bbda35b35cf6b9ecd3d7386bf735f37ba2f55fb9ae8bdf37b9c39a65cd32da65bd377a6ed2aa295d96bc00f78aeb149b9d5b949b2936526e2936526e2936eaeca4db0475926526e2876526ca4d8153655184eaff2c727afdbdcc3ab01bdb87b46f7bf6c11d78aec00f452bb2d7a4b3e040c0818103081782834256085e042eb24d649cb9c397ee6be6f745e085d7ee6ba2f7cdf4526ca4d943b5be1abe6f745efdcca4d8153
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1 1979839 2654208 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0 : NCover := .two t156_1_1_1_1_0_1_1_1_1_1_0_0 t156_1_1_1_1_0_1_1_1_1_1_0_1
theorem c156_1_1_1_1_0_1_1_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0 652735 1327104 = true := pair c156_1_1_1_1_0_1_1_1_1_1_0_0 c156_1_1_1_1_0_1_1_1_1_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_1 : NCover := tree 0x15ae5adfad5e0ebc7f9847ec90e80d701addabc06b
theorem c156_1_1_1_1_0_1_1_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_1 1316287 1327104 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1 : NCover := .two t156_1_1_1_1_0_1_1_1_1_1_0 t156_1_1_1_1_0_1_1_1_1_1_1
theorem c156_1_1_1_1_0_1_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1 652735 663552 = true := pair c156_1_1_1_1_0_1_1_1_1_1_0 c156_1_1_1_1_0_1_1_1_1_1_1
noncomputable def t156_1_1_1_1_0_1_1_1_1 : NCover := .two t156_1_1_1_1_0_1_1_1_1_0 t156_1_1_1_1_0_1_1_1_1_1
theorem c156_1_1_1_1_0_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1 320959 331776 = true := pair c156_1_1_1_1_0_1_1_1_1_0 c156_1_1_1_1_0_1_1_1_1_1
noncomputable def t156_1_1_1_1_0_1_1_1 : NCover := .two t156_1_1_1_1_0_1_1_1_0 t156_1_1_1_1_0_1_1_1_1
theorem c156_1_1_1_1_0_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1 155071 165888 = true := pair c156_1_1_1_1_0_1_1_1_0 c156_1_1_1_1_0_1_1_1_1
noncomputable def t156_1_1_1_1_0_1_1 : NCover := .two t156_1_1_1_1_0_1_1_0 t156_1_1_1_1_0_1_1_1
theorem c156_1_1_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1 72127 82944 = true := pair c156_1_1_1_1_0_1_1_0 c156_1_1_1_1_0_1_1_1
noncomputable def t156_1_1_1_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0 t156_1_1_1_1_0_1_1
theorem c156_1_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1 30655 41472 = true := pair c156_1_1_1_1_0_1_0 c156_1_1_1_1_0_1_1
noncomputable def t156_1_1_1_1_0 : NCover := .two t156_1_1_1_1_0_0 t156_1_1_1_1_0_1
theorem c156_1_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0 9919 20736 = true := pair c156_1_1_1_1_0_0 c156_1_1_1_1_0_1
noncomputable def t156_1_1_1_1_1 : NCover := tree 0x84bb
theorem c156_1_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_1 20287 20736 = true := by decide +kernel
noncomputable def t156_1_1_1_1 : NCover := .two t156_1_1_1_1_0 t156_1_1_1_1_1
theorem c156_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1 9919 10368 = true := pair c156_1_1_1_1_0 c156_1_1_1_1_1
noncomputable def t156_1_1_1 : NCover := .two t156_1_1_1_0 t156_1_1_1_1
theorem c156_1_1_1 : gSafe mask 38 38 t156_1_1_1 4735 5184 = true := pair c156_1_1_1_0 c156_1_1_1_1
noncomputable def t156_1_1 : NCover := .two t156_1_1_0 t156_1_1_1
theorem c156_1_1 : gSafe mask 38 38 t156_1_1 2143 2592 = true := pair c156_1_1_0 c156_1_1_1
noncomputable def t156_1 : NCover := .two t156_1_0 t156_1_1
theorem c156_1 : gSafe mask 38 38 t156_1 847 1296 = true := pair c156_1_0 c156_1_1
noncomputable def t156_2_0_0 : NCover := tree 0xaac5f0e2f865f0e0a265f0cbe1c5f0cbe1c5f0cbe1803b16ef5051353eea7dd4fba9f753ef4a7dc01da9f753eea7dc25daa8b30e6eb25f0d2f86960b4b05a582d52c16960b4b05aa582d2c16a960b52c16a582d2c16a582d52c16960b4b05a960b554b05aac0d5606aac0d5606ab0355606aac0d5581aac0d56071e178b059e173c2f1e173c2e582d581ab035606ac0cb05960b2c16582cb05960b2c16582cb05960b2c16582cb05960b2c16582e8b839707a2e0e120b0006000cb8397072e0f45c1cb83c5c1c28997072e0e5c1cb83d1827007600ecc13803b55b78b1755018947
theorem c156_2_0_0 : gSafe mask 38 38 t156_2_0_0 1279 5184 = true := by decide +kernel
noncomputable def t156_2_0_1 : NCover := tree 0x505ceb8b35557f82eb45b9a126700060f1c41b81ef
theorem c156_2_0_1 : gSafe mask 38 38 t156_2_0_1 3871 5184 = true := by decide +kernel
noncomputable def t156_2_0 : NCover := .two t156_2_0_0 t156_2_0_1
theorem c156_2_0 : gSafe mask 38 38 t156_2_0 1279 2592 = true := pair c156_2_0_0 c156_2_0_1
noncomputable def t156_2_1 : NCover := tree 0xaaaa55bc16782cf059e0b3c167a04bc16780ef
theorem c156_2_1 : gSafe mask 38 38 t156_2_1 2575 2592 = true := by decide +kernel
noncomputable def t156_2 : NCover := .two t156_2_0 t156_2_1
theorem c156_2 : gSafe mask 38 38 t156_2 1279 1296 = true := pair c156_2_0 c156_2_1
noncomputable def t156 : NCover := .three t156_0 t156_1 t156_2
theorem c156 : gSafe mask 38 38 t156 415 432 = true := triple c156_0 c156_1 c156_2
noncomputable def t153_0 : NCover := tree 0x5555018947556de2c5d55a8e81a2d73a06740ce81d1d033a071d038e81841b3a06740ce819d033a06582cb05960b47b9960b564d8d1754598737545bbd06e4c0018267661ecc3d4a8e1d13001607dd987aaceacdca3ce51dca3bab365a6c9fde4feee51d3fba7f79da9b9479ca3bb53728ed47e7c5ead8bd6e0edd5d9f17be2f9f17b45b82c6b93e7c5f3e2f7c5f3e2f7c5f36b37c5ef8bdf1784bb
theorem c153_0 : gSafe mask 38 38 t153_0 1855 5184 = true := by decide +kernel
noncomputable def t153_1_0 : NCover := tree 0x82e7
theorem c153_1_0 : gSafe mask 38 38 t153_1_0 4447 10368 = true := by decide +kernel
noncomputable def t153_1_1_0_0_0 : NCover := tree 0xcab6a36d4eaaa4dd635b8675b7f81d8c00184b353afb5af5734ee6ad4177a0f2d56d3857350dd69d5d493faec324fe8350c00581f3432e6000c1798350c00581f35541e5aa9d5c375a49fd5d8649fd0ae6b69c177a865cc00182f306a1800b03e60d43001607cd7356e69d5b53b6a356b5e9d7d5c33aa4dd635a0763000612cdb7f8208c0018013
theorem c153_1_1_0_0_0 : gSafe mask 38 38 t153_1_1_0_0_0 9631 186624 = true := by decide +kernel
noncomputable def t153_1_1_0_0_1 : NCover := tree 0x90bb
theorem c153_1_1_0_0_1 : gSafe mask 38 38 t153_1_1_0_0_1 71839 186624 = true := by decide +kernel
noncomputable def t153_1_1_0_0_2_0 : NCover := tree 0xaada9db51aa75f6b5eadbfc0ec6000c259ae19d526eb1ad5551faeda7c761a946f1fb6946f4a37994318ee918d00d3800307aeaa1bbc7efa39b1d8e0ed3000e097d41a86002c0f9a197300060bcc1a86002c0f9a83cb5493fabb0c93fa1bad3abab69c2b982ef
theorem c153_1_1_0_0_2_0 : gSafe mask 38 38 t153_1_1_0_0_2_0 134047 559872 = true := by decide +kernel
noncomputable def t153_1_1_0_0_2_1 : NCover := tree 0x882f
theorem c153_1_1_0_0_2_1 : gSafe mask 38 38 t153_1_1_0_0_2_1 320671 559872 = true := by decide +kernel
noncomputable def t153_1_1_0_0_2_2 : NCover := tree 0xcaad6bd3afa81d8c00184b36dfeb8675635a9375b53b6a3554763a86ef1fbe8e6c1da6001c12f8069c00183d75231a31dd51faeda7c761a946f4a3799434a378fdb506a1800b03e6865cc00182f306a1800b03e682ef554eae1bad493faec324feada70ae60f2d550cb9800305e60d43001607cc1a86002c0f9aaada70ae6a49fd5d8649fd4eae1bac1e582ef5463baa946f328651bd1fb651bd1d868fd76d3e918d41da6001c12fa3b1d473686ef1fbe01a700060f5d55c33aa4dd635adbfc0ec6000c259ad6bd3afada8db5380a5c01f8813
theorem c153_1_1_0_0_2_2 : gSafe mask 38 38 t153_1_1_0_0_2_2 507295 559872 = true := by decide +kernel
noncomputable def t153_1_1_0_0_2 : NCover := .three t153_1_1_0_0_2_0 t153_1_1_0_0_2_1 t153_1_1_0_0_2_2
theorem c153_1_1_0_0_2 : gSafe mask 38 38 t153_1_1_0_0_2 134047 186624 = true := triple c153_1_1_0_0_2_0 c153_1_1_0_0_2_1 c153_1_1_0_0_2_2
noncomputable def t153_1_1_0_0 : NCover := .three t153_1_1_0_0_0 t153_1_1_0_0_1 t153_1_1_0_0_2
theorem c153_1_1_0_0 : gSafe mask 38 38 t153_1_1_0_0 9631 62208 = true := triple c153_1_1_0_0_0 c153_1_1_0_0_1 c153_1_1_0_0_2
noncomputable def t153_1_1_0_1 : NCover := tree 0x182cbe000c0098b578274e000c01bc1d730006004d7896ada9db51aaac6b526ee19d03b180030966dbfd6b5e9d7c018609dc037aa82ef41e5a85735b4eaaec324fe49fd4eae1bad06a1800b03e6865cc00182f306a1800b03e6aaa51bd28de650d1fb651bd5b4f8fd71d8631dd231a01a700060f5d4763a8fdf0dde8e6c1da6001c12fab6a76d46a9d7dad7ab6ff03b180030966b8675635a937
theorem c153_1_1_0_1 : gSafe mask 38 38 t153_1_1_0_1 30367 62208 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0_0_0 : NCover := tree 0x8ee7
theorem c153_1_1_0_2_0_0_0 : gSafe mask 38 38 t153_1_1_0_2_0_0_0 51103 1679616 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0_0_1 : NCover := tree 0xca71d56d4eda8d53afb5af56dfe0763000612cd70cea93758d6aa463551fb651bd4a37994328de8ec347ebb69f18eea0ed3000e097d50dde3f7d1cd8ec700d3800307aea865cc00182f306a1800b03e60d43001607cd05deaa9d5c375a49fd24febb0d0ae6b69c1e5aa8350c00581f341a86002c0f9865cc00182f3550ae6b69d524febb0c93fa9d5c37583cb05dea01a700060f5d4763a8e6d0dde3f7c1da6001c12fa918d18eea946f4ca1946f47ed946f56d3e3f5c761ab6a36d4eab8675635a93740ec6000c259b6ff53afb5af
theorem c153_1_1_0_2_0_0_1 : gSafe mask 38 38 t153_1_1_0_2_0_0_1 610975 1679616 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0_0_2 : NCover := tree 0xaada8db53aa75f6b5eaa93758d6e19d03b180030966dbfd505de83cb555d8649fc93fa1bad3aba15cd6d3a8350c00581f30cb9800305e60d43001607cd4034e000c1eba8ec751cda3f7c37783b4c003825f554a37a650ca37a51bc7eda3b0d6d3e3f5c63ba463
theorem c153_1_1_0_2_0_0_2 : gSafe mask 38 38 t153_1_1_0_2_0_0_2 1170847 1679616 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0_0 : NCover := .three t153_1_1_0_2_0_0_0 t153_1_1_0_2_0_0_1 t153_1_1_0_2_0_0_2
theorem c153_1_1_0_2_0_0 : gSafe mask 38 38 t153_1_1_0_2_0_0 51103 559872 = true := triple c153_1_1_0_2_0_0_0 c153_1_1_0_2_0_0_1 c153_1_1_0_2_0_0_2
noncomputable def t153_1_1_0_2_0_1 : NCover := tree 0xa37b
theorem c153_1_1_0_2_0_1 : gSafe mask 38 38 t153_1_1_0_2_0_1 237727 559872 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0_2 : NCover := tree 0xaaa0763000612cdb7faac6b526ee19d6b5e9d7d6d4eda8d5542b9ada7524fe927f5d8686eb4eae0f2c177a8350c00581f30cb9800305e60d43001607cd5231aa8fd76d3e3b0d4a378fdb4a37a650ca378c7750769800704bea86ef1fbe8e6c7638069c00183d7
theorem c153_1_1_0_2_0_2 : gSafe mask 38 38 t153_1_1_0_2_0_2 424351 559872 = true := by decide +kernel
noncomputable def t153_1_1_0_2_0 : NCover := .three t153_1_1_0_2_0_0 t153_1_1_0_2_0_1 t153_1_1_0_2_0_2
theorem c153_1_1_0_2_0 : gSafe mask 38 38 t153_1_1_0_2_0 51103 186624 = true := triple c153_1_1_0_2_0_0 c153_1_1_0_2_0_1 c153_1_1_0_2_0_2
noncomputable def t153_1_1_0_2_1 : NCover := tree 0xcaa83b4c003825f5473686ef1fbe3b1c034e000c1ebaa8ec347ebb69f54a37994328de946f1fb631dd231a82ef41e5aa9d5c375a49fd24febb0d0ae6b69d06a1800b03e6865cc00182f306a1800b03e6aaac6b526ee19d6dfe0763000612cd4ebed6bd6d4eda8c12de000c0079007
theorem c153_1_1_0_2_1 : gSafe mask 38 38 t153_1_1_0_2_1 113311 186624 = true := by decide +kernel
noncomputable def t153_1_1_0_2_2 : NCover := tree 0xc08af0006004e954177aa15cd6d3aabb0c93f927f53ab86eb07968350c00581f341a86002c0f9865cc00182f3554761ada7c7eba946f4a37994347ed946f18ee918d00d3800307aea3b1d473686ef1fbe0ed3000e097d5b53b6a356b5e9d7d5c33ab1ad49ba0763000612cdb7f93cb5500d3800307ae83b4c003825f543778fdf47363b1d48c6aa3f6ca37a994328de51bd1d868fd76d3e31dd50796aa7570dd6927f5761927f42b9ada705dea197300060bcc1a86002c0f98350c00581f3555635a93770ceb6ff03b180030966a75f6b5eb6a76d461467000600dc8d58569c0018037
theorem c153_1_1_0_2_2 : gSafe mask 38 38 t153_1_1_0_2_2 175519 186624 = true := by decide +kernel
noncomputable def t153_1_1_0_2 : NCover := .three t153_1_1_0_2_0 t153_1_1_0_2_1 t153_1_1_0_2_2
theorem c153_1_1_0_2 : gSafe mask 38 38 t153_1_1_0_2 51103 62208 = true := triple c153_1_1_0_2_0 c153_1_1_0_2_1 c153_1_1_0_2_2
noncomputable def t153_1_1_0 : NCover := .three t153_1_1_0_0 t153_1_1_0_1 t153_1_1_0_2
theorem c153_1_1_0 : gSafe mask 38 38 t153_1_1_0 9631 20736 = true := triple c153_1_1_0_0 c153_1_1_0_1 c153_1_1_0_2
noncomputable def t153_1_1_1 : NCover := tree 0x140f7a30f
theorem c153_1_1_1 : gSafe mask 38 38 t153_1_1_1 19999 20736 = true := by decide +kernel
noncomputable def t153_1_1 : NCover := .two t153_1_1_0 t153_1_1_1
theorem c153_1_1 : gSafe mask 38 38 t153_1_1 9631 10368 = true := pair c153_1_1_0 c153_1_1_1
noncomputable def t153_1 : NCover := .two t153_1_0 t153_1_1
theorem c153_1 : gSafe mask 38 38 t153_1 4447 5184 = true := pair c153_1_0 c153_1_1
noncomputable def t153 : NCover := .two t153_0 t153_1
theorem c153 : gSafe mask 38 38 t153 1855 2592 = true := pair c153_0 c153_1
noncomputable def t93_0_0_0 : NCover := tree 0x5a852fe000c001879b0f37079b83cdc542c3cd879b0f361e6c3cdaa96474b23d1c1f383f1c1f383f2b23383e707ce0f9c1f2c8e591cb23a591d4b23a591d383e591cb23caa191d440a6000c3a7887b5102b80032a1e92bd139e84cb4265894b5513ae0bd70006000c9dda98ed4c76097752c67e8d5196e274c65b887f09fe591e0f37079b4b23b4770f37079b0f37079b0f37079b2a161e6d427faaa92bc40ae000ca87a84cb44a584cb139e887b102980030e9e191d443fa32dd196e274d49ddcd63e6b1e010b0006000dac7b58f504bba9633f4698ed31d9647
theorem c93_0_0_0 : gSafe mask 38 38 t93_0_0_0 255 6912 = true := by decide +kernel
noncomputable def t93_0_0_1_0 : NCover := tree 0x1a0f37079b83cd879b2a161e6c3cdc1e6d0e6ece5c3cd879b
theorem c93_0_0_1_0 : gSafe mask 38 38 t93_0_0_1_0 3711 20736 = true := by decide +kernel
noncomputable def t93_0_0_1_1_0 : NCover := tree 0x8737
theorem c93_0_0_1_1_0 : gSafe mask 38 38 t93_0_0_1_1_0 10623 41472 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0 : NCover := tree 0xaa6b4e80af4f83df0795877c1ef83e02bb405b80b73e0f7c1e924b531b88830c96cd37977b7e4bcdedfc1ef680eb40755d1d89e355e45913377a68bb77716888b71a734cd4d9abb35766aecd4da03c561d70b6d01d680ee16d55176eee2d5e45913377a689e37476888b71a6d01d5a96ae6adafe07bb7ef2b0eb5735bf7adafe07baadafe07bb7ef6ae6b573581eedafdbf7ab7ef607bb6bf6ae6b5735bf7adafe07bac6ad0b3b340368067ebe43a389eb44f5874743a389eb60b7616ee0b7616ec2ddd2f4fd75861d0d43a1c0d77a7f406380c6561d606b87437a7ebd3f606b8743
theorem c93_0_0_1_1_1_0 : gSafe mask 38 38 t93_0_0_1_1_1_0 31359 82944 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_1 : NCover := tree 0x15a59dda8eb5475b3bb89798a0759dda8eb5507d61ced07d6893307d6223d9ddaceed5449983eb07d683eb0e76223db25cd9cdb39cd9cdb39cd9ccac3b673
theorem c93_0_0_1_1_1_1 : gSafe mask 38 38 t93_0_0_1_1_1_1 72831 82944 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1 : NCover := .two t93_0_0_1_1_1_0 t93_0_0_1_1_1_1
theorem c93_0_0_1_1_1 : gSafe mask 38 38 t93_0_0_1_1_1 31359 41472 = true := pair c93_0_0_1_1_1_0 c93_0_0_1_1_1_1
noncomputable def t93_0_0_1_1 : NCover := .two t93_0_0_1_1_0 t93_0_0_1_1_1
theorem c93_0_0_1_1 : gSafe mask 38 38 t93_0_0_1_1 10623 20736 = true := pair c93_0_0_1_1_0 c93_0_0_1_1_1
noncomputable def t93_0_0_1_2 : NCover := tree 0x50e6ecab4079a6bba379a6bba3769aed2f17719ed34da69b8cf9d19cd33d789ba33699ef16ea4ed69dae4ed69dae4ed6ed7d3b5a76b4ed69dad78b6ad01dbe5a85bb821f276b14169dad5a06664bdc97ba5ff25ef12f7897b833325ee97fd680f44bdc97b83334c064bdde2dab64b59dda223d439d83eb41f5a24cc1f5b673
theorem c93_0_0_1_2 : gSafe mask 38 38 t93_0_0_1_2 17535 20736 = true := by decide +kernel
noncomputable def t93_0_0_1 : NCover := .three t93_0_0_1_0 t93_0_0_1_1 t93_0_0_1_2
theorem c93_0_0_1 : gSafe mask 38 38 t93_0_0_1 3711 6912 = true := triple c93_0_0_1_0 c93_0_0_1_1 c93_0_0_1_2
noncomputable def t93_0_0 : NCover := .two t93_0_0_0 t93_0_0_1
theorem c93_0_0 : gSafe mask 38 38 t93_0_0 255 3456 = true := pair c93_0_0_0 c93_0_0_1
noncomputable def t93_0_1 : NCover := tree 0x6a0f37079b8a85879b0f361e6c3cd879b83cdacaec25d879b5509f682f74bdea835b7106272d5986aa94c6e3a165d4a2e843fc001859b0e26835755cee13de7d372863f709f059e25d6534d82ce863f709e533d82ce863f709e12ed0976aab30d42cba843fc001859b0e26945d1b8ea94d1396835b710684fb52f782f766a46749c034e000c0018357
theorem c93_0_1 : gSafe mask 38 38 t93_0_1 1983 3456 = true := by decide +kernel
noncomputable def t93_0 : NCover := .two t93_0_0 t93_0_1
theorem c93_0 : gSafe mask 38 38 t93_0 255 1728 = true := pair c93_0_0 c93_0_1
noncomputable def t93_1_0 : NCover := tree 0xc0b9c17382e7
theorem c93_1_0 : gSafe mask 38 38 t93_1_0 1119 3456 = true := by decide +kernel
noncomputable def t93_1_1_0 : NCover := tree 0xd49a0e4d0726839341a6839341a683a4d07200cd03de7e4d341a6834d069a0d341a6834d069a0e503de300c019a6834d0749a0d341c9a0d341c9a0e5399e07bc019a6834d069a0d341a683a53870a075386281e140ea70c503d29c3503de70cc019a9c35386a70d40f7b12b0066c00ce006600cc8338033654966ab6df4baea93d4523ac2f011380030946624e20cea92cd54baedb7d527a02270006128d585e291cc49a624d4966aac2f148e02270006128d5b6fa5d7549eaaac2f148e02270006128d549eb8d74bae92ccc4981ef
theorem c93_1_1_0 : gSafe mask 38 38 t93_1_1_0 2847 10368 = true := by decide +kernel
noncomputable def t93_1_1_1 : NCover := tree 0x3079b83cd879b4019a297f0006000c0f7c1e6e83cd950b0f361e6c3cd879b
theorem c93_1_1_1 : gSafe mask 38 38 t93_1_1_1 6303 10368 = true := by decide +kernel
noncomputable def t93_1_1_2 : NCover := tree 0x5006681ef55549ea93b31816491d2eba02270006128d148eb0bd2599893
theorem c93_1_1_2 : gSafe mask 38 38 t93_1_1_2 9759 10368 = true := by decide +kernel
noncomputable def t93_1_1 : NCover := .three t93_1_1_0 t93_1_1_1 t93_1_1_2
theorem c93_1_1 : gSafe mask 38 38 t93_1_1 2847 3456 = true := triple c93_1_1_0 c93_1_1_1 c93_1_1_2
noncomputable def t93_1 : NCover := .two t93_1_0 t93_1_1
theorem c93_1 : gSafe mask 38 38 t93_1 1119 1728 = true := pair c93_1_0 c93_1_1
noncomputable def t93 : NCover := .two t93_0 t93_1
theorem c93 : gSafe mask 38 38 t93 255 864 = true := pair c93_0 c93_1
noncomputable def t135_0_0_0_0 : NCover := tree 0x2ab4487cd2bc3e4c7c9921f1f263e4da47decafce6dd1b9b3736cafd95f9b9b657ea1074fe6b6dc8c5aad3a6337371b9b74c66e6dd31b1cdb779e8fbdf9ba915b48adbcd76c9e7cfd5f67a9dfb4bbb9dfb4efd940f6a76cfbbe39b68fbdf77beef67ddf3eef47de736df77cfbbdf77c736df77a3ef
theorem c135_0_0_0_0 : gSafe mask 38 38 t135_0_0_0_0 124351 3981312 = true := by decide +kernel
noncomputable def t135_0_0_0_1_0 : NCover := tree 0x2aaab1c583aab49d9c9acc5d5c66b8bd6396af8df65a577
theorem c135_0_0_0_1_0 : gSafe mask 38 38 t135_0_0_0_1_0 2115007 7962624 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1_0 : NCover := tree 0xaaacfaddf5bcfadd1f79cdb691f7beb739b6faddf5bb3eb77d6f23ef39b6fade8e6dbeb747defaddf5bcfaddf5bc736d1f7beb7a39b6fadd1f7beb77d6ecfade7d6e8fbce6dbeb79f5bbeb78e6dbeb747ded3eb739b68fbdf5bbeb759f5bcfadce6da3ef7d6f3eb77d6f23ef7d6e736e91f79cdb7d6efaddf5bcfaddf5bc8fbdf5b9cdb
theorem c135_0_0_0_1_1_0 : gSafe mask 38 38 t135_0_0_0_1_1_0 6096319 15925248 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1_1 : NCover := tree 0x15567d6efade47defadce6dad3eb739b68fbdf5bbeb740de81bd9f5bc736d1f7beb77d6f3eb77d6f3eb739b68fbda39b6fadd1f7beb77d6eb3eb78e6dbeb747defadd037d23ef7d6e736df5bbeb79f5bbeb791f79cdb7d6ed23ef39b6faddf5bbeb767d6efade47defadce6dd3eb739b68fbdf5bbeb7
theorem c135_0_0_0_1_1_1 : gSafe mask 38 38 t135_0_0_0_1_1_1 14058943 15925248 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1 : NCover := .two t135_0_0_0_1_1_0 t135_0_0_0_1_1_1
theorem c135_0_0_0_1_1 : gSafe mask 38 38 t135_0_0_0_1_1 6096319 7962624 = true := pair c135_0_0_0_1_1_0 c135_0_0_0_1_1_1
noncomputable def t135_0_0_0_1 : NCover := .two t135_0_0_0_1_0 t135_0_0_0_1_1
theorem c135_0_0_0_1 : gSafe mask 38 38 t135_0_0_0_1 2115007 3981312 = true := pair c135_0_0_0_1_0 c135_0_0_0_1_1
noncomputable def t135_0_0_0 : NCover := .two t135_0_0_0_0 t135_0_0_0_1
theorem c135_0_0_0 : gSafe mask 38 38 t135_0_0_0 124351 1990656 = true := pair c135_0_0_0_0 c135_0_0_0_1
noncomputable def t135_0_0_1 : NCover := tree 0x1567cb6f96e7cb68fbce6dd23ef39b6f96df2dbe5b67cb71cdb7cb68fbdf2d9ce355731aab53f4bd6af39c977abd475a46d7bda8dcdb84737366e6dc23ce11d1f79cdb708e14870006308d54578b03523ba91dc60faa2bfd2fbafeb4497a483541f7e002ce97ac98d0a9ac57cfc7a9f2f56ff683fc560e000cef5aa54d5039ab04d4f7a103
theorem c135_0_0_1 : gSafe mask 38 38 t135_0_0_1 1119679 1990656 = true := by decide +kernel
noncomputable def t135_0_0 : NCover := .two t135_0_0_0 t135_0_0_1
theorem c135_0_0 : gSafe mask 38 38 t135_0_0 124351 995328 = true := pair c135_0_0_0 c135_0_0_1
noncomputable def t135_0_1 : NCover := tree 0xaab46e6e37366e6d5b3ab6756cf2b6739b68fbd5976ade7d0a7b15b5bc6b21fa45871b9b37368b0cdcdc8b0d1f79cdb4586a832bd2019ab72b061cccf25aab4f7cd1f79cdb7be6f7ce7be71cdb7be68fbdef9cf7ce47def7cce6dbdf39ef9c736def9a3ef7be6a080f018e88be7be6f7ce47def7cce6dc2827000677bdef9bdf36092d80036aa6125b0006d54e092d80036aa6736d1f7d1cdb47def7cdef9bdf3
theorem c135_0_1 : gSafe mask 38 38 t135_0_1 622015 995328 = true := by decide +kernel
noncomputable def t135_0 : NCover := .two t135_0_0 t135_0_1
theorem c135_0 : gSafe mask 38 38 t135_0 124351 497664 = true := pair c135_0_0 c135_0_1
noncomputable def t135_1_0 : NCover := tree 0x2aa918b51f260067000680cd6dbaad4ed7d9ea503cefda97773bf677ed3e7eaaf35c8ad915b6c9eaaacb58296d58d5b86bc836cdeadf1d6aceb8c3829efecdf9bbeef5f5ba95dd551856af9d9fdbd3b6d76aab1c583a94ed5693b39355c66b8bd371aaaa83fdbfd88c5c1959e533e5e2e57044e6fdc2296000cf27a0b3f00061fcd54290e000c611a8e4b5c56898cc09fa40759a1a510d288646cd56bdebd475a4692ef79cea5eb6a7e0fa70006294d731be5b67be6f7cdef9ccafd7d6f1b3a2381a7034d90fb00cd7ebeb78e55bc6fd7e019b70b97ddb70b97ddafbb6e16aa249d23f95830e66792c329e25fcd5dc194f12fe6aee3c86790c329e25fcd5d9e43
theorem c135_1_0 : gSafe mask 38 38 t135_1_0 290239 1492992 = true := by decide +kernel
noncomputable def t135_1_1 : NCover := tree 0xd25634ac725634ac725634ac725634ac6255d6efc958d2b1c958e4ac74958d2b1a9434ac6958d2b1a563
theorem c135_1_1 : gSafe mask 38 38 t135_1_1 787903 1492992 = true := by decide +kernel
noncomputable def t135_1_2 : NCover := tree 0xd45becb7dc5becc3d96fb2df65beea2df6fd9cb7d96fb2df65becb7d96fb
theorem c135_1_2 : gSafe mask 38 38 t135_1_2 1285567 1492992 = true := by decide +kernel
noncomputable def t135_1 : NCover := .three t135_1_0 t135_1_1 t135_1_2
theorem c135_1 : gSafe mask 38 38 t135_1 290239 497664 = true := triple c135_1_0 c135_1_1 c135_1_2
noncomputable def t135_2 : NCover := tree 0xd1a6734ce649cc93c699cd339927
theorem c135_2 : gSafe mask 38 38 t135_2 456127 497664 = true := by decide +kernel
noncomputable def t135 : NCover := .three t135_0 t135_1 t135_2
theorem c135 : gSafe mask 38 38 t135 124351 165888 = true := triple c135_0 c135_1 c135_2
end CollatzConjecture.TriplingDepthFourInterval
