import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t136_0_0 : NCover := tree 0x5514c67d3d6f068e8d68d33d31b734ce699cd339a6734ced6cdad9d4699cc039a6734ce699d68dd1a675a66699cd339a6754bc69a6734cea09730006312dc35b0f7
theorem c136_0_0 : gSafe mask 38 38 t136_0_0 82879 497664 = true := by decide +kernel
noncomputable def t136_0_1 : NCover := tree 0x15555919ab5f4d4e89234c9e87276b0f35b38e6db5b347ded6cda34aeb0f77d76487d61eefaee5f5db0f747de736d5581e8e000c001aa7eb118d80031a1e93d75460d976f2cd6a5dcd4cefa6bfd3558c1b319e0ab30006000d3b1c0cf6286d8cd2f1aa3a36f06c298e14c7121f14c6298c5318a6363e9f1f4f8fa79f4f243e7d3cfa7c7d3cfa7c7d3cfa7c487cfa79f4f
theorem c136_0_1 : gSafe mask 38 38 t136_0_1 248767 497664 = true := by decide +kernel
noncomputable def t136_0_2 : NCover := tree 0x655bc1a3a345319f4f5a473f239f91cf9f27473e8e7ea473e8e7d415a39f473e8e7d1cfaa993c491ab23356be9a9d6b0e1c9e8f21d1e4348de790cf219e433c8751e43a3c871e433c86b40cf219e433c86790cf219e433c86790cf21b5b354bc6b63385a72c3dc2c2e000daffafaed87bcb0f77d76790d61eefaee8b7dc5becb7dc5bee2df716fb129e5becb7d96fb2df65bee8b7dc5becb7d987b2df65becb7dcb77e92b1c958d2b1c958d2b1c958d2b1a9434ac6958d2b1c958d2b1c958e92b1a56312ae958d2b1a563
theorem c136_0_2 : gSafe mask 38 38 t136_0_2 414655 497664 = true := by decide +kernel
noncomputable def t136_0 : NCover := .three t136_0_0 t136_0_1 t136_0_2
theorem c136_0 : gSafe mask 38 38 t136_0 82879 165888 = true := triple c136_0_0 c136_0_1 c136_0_2
noncomputable def t136_1 : NCover := tree 0xca25433eae09bd0b46861d07c6198f00060bfe0f059e1b53e74699cc039a6734ce699e34ce699e34ce699d699d4958d2b1c958d2b188b6cf0da9f392b1d25634ac709574ac6958d2b1a5634ac6b77d4331e000c17f83e350b46861c32967d5c137d16fb2df716fb2df7187b2df65bee2df65beea84a796fb2df65becb7d96fb2df65becb7d96fb
theorem c136_1 : gSafe mask 38 38 t136_1 165823 165888 = true := by decide +kernel
noncomputable def t136 : NCover := .two t136_0 t136_1
theorem c136 : gSafe mask 38 38 t136 82879 82944 = true := pair c136_0 c136_1
noncomputable def t21_0_0_0 : NCover := tree 0xd0aa361f62a8ea564e2a8c5518aa315462a8c5518aa3
theorem c21_0_0_0 : gSafe mask 38 38 t21_0_0_0 219 5184 = true := by decide +kernel
noncomputable def t21_0_0_1_0 : NCover := tree 0x155250eaa77197ea7aed554cf5aa4bb49598035c0019677442be000d12ba966d4aa9c0db534f07d8c0019677485f07d8c001967733361f63000659dcbc5b0039539aa739539ca9cca97952f2a5ea97875ea7b16f4e1e59cc3e3a14ad55d6db066d5b75bed35d4e8896c005838350d1ea31130006000c461c665ca97ca8686c001800318f1800300061a1b0006000d00e781b302e6a2f8c79d8f3b22c7166f8421a8686c0018003463c6000c0018686c0018003545f18f3b1e7601cf036605ccec7a70b0a66ac40d4e26c40c1a6e29bc3d59c0f68a97c54bd0b9952f8a979f8b2a5f511635346a68d4d1a9a3a2cdea68d4d1a9a35346a68e2e6f17373f7e5cde85e96002d04f97372e6e5cdcb9b81c7
theorem c21_0_0_1_0 : gSafe mask 38 38 t21_0_0_1_0 1947 10368 = true := by decide +kernel
noncomputable def t21_0_0_1_1 : NCover := tree 0xaa26131a36196c0e1aa93bf59df9ecb0f4e0abe8a979f733ee71f738fb997333ee67dce8fb9a86f3ee67dccfb9811f
theorem c21_0_0_1_1 : gSafe mask 38 38 t21_0_0_1_1 7131 10368 = true := by decide +kernel
noncomputable def t21_0_0_1 : NCover := .two t21_0_0_1_0 t21_0_0_1_1
theorem c21_0_0_1 : gSafe mask 38 38 t21_0_0_1 1947 5184 = true := pair c21_0_0_1_0 c21_0_0_1_1
noncomputable def t21_0_0_2 : NCover := tree 0xd4b03e581eb03ce2dae5b9607c8f9d607ac0f5cb6b03e1d470ea387518ea3a1d463a8e315e3a8c7518ea31d463a8e1d463a8c19bd256b92b5c95ac268e000c017a56b4ad7256b4ad72af34ad695ac115c436c19dc436c86dc486c86d90db
theorem c21_0_0_2 : gSafe mask 38 38 t21_0_0_2 3675 5184 = true := by decide +kernel
noncomputable def t21_0_0 : NCover := .three t21_0_0_0 t21_0_0_1 t21_0_0_2
theorem c21_0_0 : gSafe mask 38 38 t21_0_0 219 1728 = true := triple c21_0_0_0 c21_0_0_1 c21_0_0_2
noncomputable def t21_0_1 : NCover := tree 0x2c811b55d16a54ed544fd99f71146979b4ca6851b2cf60a9d50546bddd4e39836704c9800302de06ed581326000c0b7c0993000605bc90b8264c001816f87518986c001816f87518ea3066e06ed4153cccdcc751d0ea3363e3a8c7518ea32a76953b66e740cec86dc436c86dc486c86d90db045685cbc21b81bf2a774ba2d745822b5d16ba2c08dc2a8d503760993000605be57afae8b15462a8c08da046e15462a8d87dc036c06d80db
theorem c21_0_1 : gSafe mask 38 38 t21_0_1 1083 1728 = true := by decide +kernel
noncomputable def t21_0 : NCover := .two t21_0_0 t21_0_1
theorem c21_0 : gSafe mask 38 38 t21_0 219 864 = true := pair c21_0_0 c21_0_1
noncomputable def t21_1 : NCover := tree 0x8077
theorem c21_1 : gSafe mask 38 38 t21_1 651 864 = true := by decide +kernel
noncomputable def t21 : NCover := .two t21_0 t21_1
theorem c21 : gSafe mask 38 38 t21 219 432 = true := pair c21_0 c21_1
noncomputable def t81_0 : NCover := tree 0xc0b9c17382e7
theorem c81_0 : gSafe mask 38 38 t81_0 1503 3456 = true := by decide +kernel
noncomputable def t81_1_0_0 : NCover := tree 0xc0d4c1a98353
theorem c81_1_0_0 : gSafe mask 38 38 t81_1_0_0 3231 13824 = true := by decide +kernel
noncomputable def t81_1_0_1_0 : NCover := tree 0xcc5b3d12b3800304ae0bbcb6784f34279a0bbc4ace000c12b96cf
theorem c81_1_0_1_0 : gSafe mask 38 38 t81_1_0_1_0 10143 27648 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0 : NCover := tree 0x6879fc3cfc79fc3cfc8899113879f8f3f879f8f3f4fa6aa160c4c3e000c25588675525a9c2b13769c2b470fe9dec6f79c2b431baa26cd45d3bb3b5798e370d523aa44ad57ad7085d1dfed6ad83aed2cd5ec59fa7a7dd6fbac717beeb7dd6a0fd44d7aae67562e8ba358397047c21ee31cc88f885f55553f4ee2bdf75ab019da59ab5ab1dfebd6b854e44ad41fab7b75d9d8ba71366885f68f539ea748167a9e3d4e7a9e3d4e751e3a8e7a9cea389af0c6ea219d0b0686f3136ea9c2b4e15a8abce15a26ece15aa4b
theorem c81_1_0_1_1_0 : gSafe mask 38 38 t81_1_0_1_1_0 23967 55296 = true := by decide +kernel
noncomputable def t81_1_0_1_1_1 : NCover := tree 0xcaa89bf0dde8e6d54d2ea2b6dc09cbe7e5f3ee7cd7cfaf9f275ea50b11fd80030fd6a1d30afea02707a6a0f4d013aaa50b598e93af534bb18750dde26fd1cda15fd0e9d0f3f879fa7d31e7e3cfc79fd111322263cfc79f8f3f
theorem c81_1_0_1_1_1 : gSafe mask 38 38 t81_1_0_1_1_1 51615 55296 = true := by decide +kernel
noncomputable def t81_1_0_1_1 : NCover := .two t81_1_0_1_1_0 t81_1_0_1_1_1
theorem c81_1_0_1_1 : gSafe mask 38 38 t81_1_0_1_1 23967 27648 = true := pair c81_1_0_1_1_0 c81_1_0_1_1_1
noncomputable def t81_1_0_1 : NCover := .two t81_1_0_1_0 t81_1_0_1_1
theorem c81_1_0_1 : gSafe mask 38 38 t81_1_0_1 10143 13824 = true := pair c81_1_0_1_0 c81_1_0_1_1
noncomputable def t81_1_0 : NCover := .two t81_1_0_0 t81_1_0_1
theorem c81_1_0 : gSafe mask 38 38 t81_1_0 3231 6912 = true := pair c81_1_0_0 c81_1_0_1
noncomputable def t81_1_1 : NCover := tree 0x1603de07bc0f7acaa93da403e807e403f1d471956751cea3a01f403e9247124d80032246aae1cbffa8a4700fd80030dc6291e1e7f0f3f888991131e7e3cfe1e7f0f3f4fa63cfc79faa9247124d80032247201f403f201f50dce872d276e9a3d00faa4f5148e807ec00186e3148eab872ffeb063b831d863b0c7618ee07860f0e07860f0c1e1d086b10d621ac435886b6a1e7f0f3f1e7e9f4c79f8f3fa1e7e444c8898f3f1e7ea734c1dfaa290d14861b7d345a68b54d16a68b4521a1b7c521a734c1dfc0bac17582eb
theorem c81_1_1 : gSafe mask 38 38 t81_1_1 6687 6912 = true := by decide +kernel
noncomputable def t81_1 : NCover := .two t81_1_0 t81_1_1
theorem c81_1 : gSafe mask 38 38 t81_1 3231 3456 = true := pair c81_1_0 c81_1_1
noncomputable def t81 : NCover := .two t81_0 t81_1
theorem c81 : gSafe mask 38 38 t81 1503 1728 = true := pair c81_0 c81_1
noncomputable def t75_0 : NCover := tree 0x280ef5025ea868c0f1a82d3429fa0e6c29faa85430fae1f5c355b1e7503cf34a6bd4d7d29af247ea6bd4d7a9af5480796ab4b5583a3962fac5f962fb11b58bea6bc77bc460d62307118323065abc8c1a900f2d5696ab07463bdea2307118359ce460c8c191832306460c8c1aa83a32d5696ab201ec086c5c3cb16c10d821b2d563bdd55444da89f30da69cdc2ec6001c1dd9ff36e5ece26c8c1821b5504118003093e157cedbaa19f4367a835ec0018003011f8023026e0d7b0006000d41af6000c001a13730006000c1af6000c001a0d7b0006000c21de000c001a6d5d113e9e874fdb89f7409de000c12798f3
theorem c75_0 : gSafe mask 38 38 t75_0 495 2592 = true := by decide +kernel
noncomputable def t75_1_0 : NCover := tree 0x5528984bb54d6e1cdd4b23a591d4b23b33ab99d5b3ab2306ceacb2396474b23a803
theorem c75_1_0 : gSafe mask 38 38 t75_1_0 1791 5184 = true := by decide +kernel
noncomputable def t75_1_1_0_0 : NCover := tree 0xab298f531f298f531e460d52ffeae1d148e8a4700fd80030dc6ad79d4373a1cb49dba68f549eaa68b5452186df14869a2d39a60efc17581ef
theorem c75_1_1_0_0 : gSafe mask 38 38 t75_1_1_0_0 4383 20736 = true := by decide +kernel
noncomputable def t75_1_1_0_1 : NCover := tree 0xa0d4d4279a25670006095c177aaa89af4576217d0e18637544c3e000c255858310ceaa4b53856a8abce159c2b44dd9c2b5a66fcedf9e54872a4351cda1bbc4dfaa43548703b4d3d3825f0769a7a704bf2acc74a16a9a5dc5193af0769a7a704bea90e41da69e9c12fa89bf0dde8e6d6fce0ed34f4e097e41da69e9c12fb7e75bf383b4d3d3825f90769a7a704bedf9c91fa0ed34f4e097dbf3c592d0769a7a704bedf9e95e5abcb2c96af2cb25aa942d663ac460e88c19183320e460c8c1b118323068c4d70262b6d34b93af51cda1bbc4dfd20e70f1e1e3c5c3878f643a6874d0e9c15fc2bf857f6404e809d013c0f4c1e983d3
theorem c75_1_1_0_1 : gSafe mask 38 38 t75_1_1_0_1 14751 20736 = true := by decide +kernel
noncomputable def t75_1_1_0 : NCover := .two t75_1_1_0_0 t75_1_1_0_1
theorem c75_1_1_0 : gSafe mask 38 38 t75_1_1_0 4383 10368 = true := pair c75_1_1_0_0 c75_1_1_0_1
noncomputable def t75_1_1_1 : NCover := tree 0x82e7
theorem c75_1_1_1 : gSafe mask 38 38 t75_1_1_1 9567 10368 = true := by decide +kernel
noncomputable def t75_1_1 : NCover := .two t75_1_1_0 t75_1_1_1
theorem c75_1_1 : gSafe mask 38 38 t75_1_1 4383 5184 = true := pair c75_1_1_0 c75_1_1_1
noncomputable def t75_1 : NCover := .two t75_1_0 t75_1_1
theorem c75_1 : gSafe mask 38 38 t75_1 1791 2592 = true := pair c75_1_0 c75_1_1
noncomputable def t75 : NCover := .two t75_0 t75_1
theorem c75 : gSafe mask 38 38 t75 495 1296 = true := pair c75_0 c75_1
noncomputable def t101_0 : NCover := tree 0x80ef
theorem c101_0 : gSafe mask 38 38 t101_0 79 5184 = true := by decide +kernel
noncomputable def t101_1_0_0 : NCover := tree 0x8e13
theorem c101_1_0_0 : gSafe mask 38 38 t101_1_0_0 2671 20736 = true := by decide +kernel
noncomputable def t101_1_0_1_0_0 : NCover := tree 0xd01a780d3c069c0d39563034e069c0d38d9b
theorem c101_1_0_1_0_0 : gSafe mask 38 38 t101_1_0_1_0_0 13039 124416 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0_0 : NCover := tree 0x5550db6866d553e1aa73cc971a10570006340d2b76389d0dbaaaa7d39ee388d555f1e91a3496d96bf1eb6387d8cd5aa5f8d4abb99033206a690d3506802d491a469d496f96c32d860a5b544601fd6758bff394623ade23aa692d092f80030fbe23cd8b73d16e7a2dcf16e72dce2c7cb7396e72dce5b9cb7396e72dcea34f5b2ba777560ef9a47650e5f9cd1baaa53f6d0744c2e2617130b2617130b2617130b26162c7c985930b26164c2ce539a23
theorem c101_1_0_1_0_1_0_0 : gSafe mask 38 38 t101_1_0_1_0_1_0_0 54511 497664 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0_1 : NCover := tree 0x14bebc909342b1a5c354b86158c849c909342b1a5c354b86158c849d0586c001909750ac6970c849a424d0ac6970ea5d6ebade5d6ebadd52e185632126badd75baeb70b0d8003212ed109388499093163e424c849909352e18563
theorem c101_1_0_1_0_1_0_1 : gSafe mask 38 38 t101_1_0_1_0_1_0_1 303343 497664 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0 : NCover := .two t101_1_0_1_0_1_0_0 t101_1_0_1_0_1_0_1
theorem c101_1_0_1_0_1_0 : gSafe mask 38 38 t101_1_0_1_0_1_0 54511 248832 = true := pair c101_1_0_1_0_1_0_0 c101_1_0_1_0_1_0_1
noncomputable def t101_1_0_1_0_1_1 : NCover := tree 0x5a43de87be90f7c87bd0f7c87bd0f78b1f43de87bd0f7a1ef90f7a1ef557ee916d5fb92c7
theorem c101_1_0_1_0_1_1 : gSafe mask 38 38 t101_1_0_1_0_1_1 178927 248832 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1 : NCover := .two t101_1_0_1_0_1_0 t101_1_0_1_0_1_1
theorem c101_1_0_1_0_1 : gSafe mask 38 38 t101_1_0_1_0_1 54511 124416 = true := pair c101_1_0_1_0_1_0 c101_1_0_1_0_1_1
noncomputable def t101_1_0_1_0_2 : NCover := tree 0x2acdf3e6f9e0d1dbe7cdf3e29eedf3dbe7b7cf2faed37cf6f9e0d1e6f9edf3e6f9edf3ca7bb7cf4d1bab7cf436db35f52fcec07e9be7b7cf068edf3e6f9f37cf29eedf3dbe7a1ef
theorem c101_1_0_1_0_2 : gSafe mask 38 38 t101_1_0_1_0_2 95983 124416 = true := by decide +kernel
noncomputable def t101_1_0_1_0 : NCover := .three t101_1_0_1_0_0 t101_1_0_1_0_1 t101_1_0_1_0_2
theorem c101_1_0_1_0 : gSafe mask 38 38 t101_1_0_1_0 13039 41472 = true := triple c101_1_0_1_0_0 c101_1_0_1_0_1 c101_1_0_1_0_2
noncomputable def t101_1_0_1_1 : NCover := tree 0xc905f5a50aae68fca2ba5334a6694ce4a6694ce9299a5339299c94cc58fa5334a6694cd299a5f6c1d5a55bc16dc069c6cdc069c0d3c069c0d3c558c0d381a7482fa82db2adea53341d597db
theorem c101_1_0_1_1 : gSafe mask 38 38 t101_1_0_1_1 33775 41472 = true := by decide +kernel
noncomputable def t101_1_0_1 : NCover := .two t101_1_0_1_0 t101_1_0_1_1
theorem c101_1_0_1 : gSafe mask 38 38 t101_1_0_1 13039 20736 = true := pair c101_1_0_1_0 c101_1_0_1_1
noncomputable def t101_1_0 : NCover := .two t101_1_0_0 t101_1_0_1
theorem c101_1_0 : gSafe mask 38 38 t101_1_0 2671 10368 = true := pair c101_1_0_0 c101_1_0_1
noncomputable def t101_1_1 : NCover := tree 0x54831a868c0f1812f
theorem c101_1_1 : gSafe mask 38 38 t101_1_1 7855 10368 = true := by decide +kernel
noncomputable def t101_1 : NCover := .two t101_1_0 t101_1_1
theorem c101_1 : gSafe mask 38 38 t101_1 2671 5184 = true := pair c101_1_0 c101_1_1
noncomputable def t101 : NCover := .two t101_0 t101_1
theorem c101 : gSafe mask 38 38 t101 79 2592 = true := pair c101_0 c101_1
noncomputable def t74_0_0 : NCover := tree 0x5552c8e964752c8f33ab86c5b3ab99d58d8b1b1740cbd9d5b3ab6756ceacb2396475a893da80324f649ed401a803500613fcb23a1cdd64d6e9ade4d6f127b4d6e49ec93dad127b24f69add35ba6b70c96c9add35bd127b24f69adc93da6b735a726b74d6f127b893da6b724f69add506af25139289927b893da51324f6944e4a27449ec93da51324f6944d28984bb
theorem c74_0_0 : gSafe mask 38 38 t74_0_0 63 5184 = true := by decide +kernel
noncomputable def t74_0_1 : NCover := tree 0x2aaa9cd3077ea9a2d14868a430dbe9a2c175aaaa1cb0dcea68f276ed82d527b421f700061e7c82b8f4b24f621f700061e7d2ffeae1e531ea0f0c31d886b531e07bd655716d28da51d127b24f714b324f649ee8111927b56946ae2da51927b24f649ee456e415e20af028720ae415c82ba82ef12b3800304ae13cc1a982e7
theorem c74_0_1 : gSafe mask 38 38 t74_0_1 2655 5184 = true := by decide +kernel
noncomputable def t74_0 : NCover := .two t74_0_0 t74_0_1
theorem c74_0 : gSafe mask 38 38 t74_0 63 2592 = true := pair c74_0_0 c74_0_1
noncomputable def t74_1 : NCover := tree 0x55503c6868d50d56c1f5c3eb87d760a86150c2a1c1f5c3eb87d763cea839b0a7e14fc169812f5651ada8d6d36aea89f73f6e7a1c44fc415e882b828720ae415c82b9ff7a044e362c6c5c362c6c5c362c6c5c362d0b78d8b1b174362c6c5815f46b63d2d31e7013bc001824f02778003049f013bc001824f1b16057d477bb2900f2d563d2e51ada5aac807a900f2d568d6d6cba96ab201e96ab074750d8b7fee362e1b16057c6c58d8b8ffbc7fde3fee7fdc7a59ff71e972d9b96cdbf7b065f3f7b5b36b66c0f380ef
theorem c74_1 : gSafe mask 38 38 t74_1 1359 2592 = true := by decide +kernel
noncomputable def t74 : NCover := .two t74_0 t74_1
theorem c74 : gSafe mask 38 38 t74 63 1296 = true := pair c74_0 c74_1
noncomputable def t16_0 : NCover := tree 0x280db408daa0a9d41b5a6c8c6d3a4cf50ce6a968b433ba0d430006148d59da979f4136a14d550113800314461dab0006000d09bd800300069c7ba572e494d38b915fa3b26019b0006000d42d960f43161b330006000d50519800300069c7f4561b00f0d9b800300060a2f0006000c28fa33b40dd8fbb
theorem c16_0 : gSafe mask 38 38 t16_0 2043 5184 = true := by decide +kernel
noncomputable def t16_1_0_0 : NCover := tree 0x550f8f445be22be45bc8b7915f9397c9cbd397c764d397a72f9397960f4e5f1fbb95cba86750cea19d465fa32fd00cfa76f1b5632fd54ee32fd4e07cacac103a0459fbb3f76c7eee0439fbb1196a97b7118f1fbb81067eec349d4455e22ae455db0b915722ae7eecfdd9fbb3f76abfd79e179fbb8fdd9fbb785f089d81cebed366467eed069b8a6f0f568102d37598ab020b95bf19df116f88b7915f22de457e4b4f4969cec9a5a74b4e969e4b4e969cb07852b
theorem c16_1_0_0 : gSafe mask 38 38 t16_1_0_0 4635 20736 = true := by decide +kernel
noncomputable def t16_1_0_1 : NCover := tree 0x140e3d50eeb24a6494c229e000cf458453c0019e8b08a780033d170453c0019e8b572f2b9724df449bc937c49bc81d926f24de49be22be45be22be45bc8b7d490ecec9a43b487690ee2c1e90ed21da43b
theorem c16_1_0_1 : gSafe mask 38 38 t16_1_0_1 15003 20736 = true := by decide +kernel
noncomputable def t16_1_0 : NCover := .two t16_1_0_0 t16_1_0_1
theorem c16_1_0 : gSafe mask 38 38 t16_1_0 4635 10368 = true := pair c16_1_0_0 c16_1_0_1
noncomputable def t16_1_1 : NCover := tree 0x2811faa4866368e1b47271b1b46368c6d1c90cd219c90ce486690cc6ada4334866b0283c001a2530507800344a712531dd6494e8775925324a712538929c494d0c7925324a6494e89298fb324a6494c929a070d2f4e83f9c001824305574ae5e572e53fd5cbab97a24de455c937926f572eae5e44ff160f44fe89fe44fe89fe44fe89fcec9c45bc8afc457c8b7916f
theorem c16_1_1 : gSafe mask 38 38 t16_1_1 9819 10368 = true := by decide +kernel
noncomputable def t16_1 : NCover := .two t16_1_0 t16_1_1
theorem c16_1 : gSafe mask 38 38 t16_1 4635 5184 = true := pair c16_1_0 c16_1_1
noncomputable def t16 : NCover := .two t16_0 t16_1
theorem c16 : gSafe mask 38 38 t16 2043 2592 = true := pair c16_0 c16_1
noncomputable def t65_0_0 : NCover := tree 0x1425db23ab475723ab4756215d06aec8ead1d5c8eac42ba3ab573b84f7
theorem c65_0_0 : gSafe mask 38 38 t65_0_0 447 10368 = true := by decide +kernel
noncomputable def t65_0_1_0_0_0 : NCover := tree 0x9647
theorem c65_0_1_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_0 5631 82944 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_0 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_0 47103 331776 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_0 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_0 212991 2654208 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_0 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_0 1540095 5308416 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_0 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_0 4194303 679477248 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_1 : NCover := tree 0x1552c8e964752c8eaa591d52c8ea591d52c8e96475555929ac94d64a6b25355929ab2535929ac94d5929ac94d5929ab2535929aac94d64a6b2535929ac94d64a6aabbdb5dedabbdb557ae6abd7357ae6abd735eb9aaaaf5cd7ae6bd735eb9aaf5cd5eb9af5cd7ae6af5cd7ae6af5cda446f2237446f436bd11ba237446e88dd11ba237911ba23710aef5cdeb9bd737ae6f5cdeb9bd737ae6f5cdeb9bd737ae6f5cdeb9bd737ae6f5cdeb9bbdb77b6ef6ddedb25364a6c94d929b25364a6c94d929b25364a6c94d929b25364a6c94d125a24b2c8e591cb2396472c8e591cb2396472c8e591cb239647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_1 343932927 679477248 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0 4194303 339738624 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_1 174063615 339738624 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0 4194303 169869312 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_1 89128959 169869312 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0 4194303 84934656 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_1 46661631 84934656 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0 4194303 42467328 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_1 25427967 42467328 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_0 4194303 21233664 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0_1 14811135 21233664 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0_0 t65_0_1_0_0_1_0_1_0_0_1_1_0_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_0 4194303 10616832 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0_0 c65_0_1_0_0_1_0_1_0_0_1_1_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_0_1_1_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1_1 9502719 10616832 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0_0_1_1 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_1_0 t65_0_1_0_0_1_0_1_0_0_1_1_1
theorem c65_0_1_0_0_1_0_1_0_0_1_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1_1 4194303 5308416 = true := pair c65_0_1_0_0_1_0_1_0_0_1_1_0 c65_0_1_0_0_1_0_1_0_0_1_1_1
noncomputable def t65_0_1_0_0_1_0_1_0_0_1 : NCover := .two t65_0_1_0_0_1_0_1_0_0_1_0 t65_0_1_0_0_1_0_1_0_0_1_1
theorem c65_0_1_0_0_1_0_1_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0_1 1540095 2654208 = true := pair c65_0_1_0_0_1_0_1_0_0_1_0 c65_0_1_0_0_1_0_1_0_0_1_1
noncomputable def t65_0_1_0_0_1_0_1_0_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0_0 t65_0_1_0_0_1_0_1_0_0_1
theorem c65_0_1_0_0_1_0_1_0_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_0 212991 1327104 = true := pair c65_0_1_0_0_1_0_1_0_0_0 c65_0_1_0_0_1_0_1_0_0_1
noncomputable def t65_0_1_0_0_1_0_1_0_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0_1 876543 1327104 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1_0 : NCover := .two t65_0_1_0_0_1_0_1_0_0 t65_0_1_0_0_1_0_1_0_1
theorem c65_0_1_0_0_1_0_1_0 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_0 212991 663552 = true := pair c65_0_1_0_0_1_0_1_0_0 c65_0_1_0_0_1_0_1_0_1
noncomputable def t65_0_1_0_0_1_0_1_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_0_1_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1_1 544767 663552 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1_0_1 : NCover := .two t65_0_1_0_0_1_0_1_0 t65_0_1_0_0_1_0_1_1
theorem c65_0_1_0_0_1_0_1 : gSafe mask 38 38 t65_0_1_0_0_1_0_1 212991 331776 = true := pair c65_0_1_0_0_1_0_1_0 c65_0_1_0_0_1_0_1_1
noncomputable def t65_0_1_0_0_1_0 : NCover := .two t65_0_1_0_0_1_0_0 t65_0_1_0_0_1_0_1
theorem c65_0_1_0_0_1_0 : gSafe mask 38 38 t65_0_1_0_0_1_0 47103 165888 = true := pair c65_0_1_0_0_1_0_0 c65_0_1_0_0_1_0_1
noncomputable def t65_0_1_0_0_1_1 : NCover := tree 0x9647
theorem c65_0_1_0_0_1_1 : gSafe mask 38 38 t65_0_1_0_0_1_1 130047 165888 = true := by decide +kernel
noncomputable def t65_0_1_0_0_1 : NCover := .two t65_0_1_0_0_1_0 t65_0_1_0_0_1_1
theorem c65_0_1_0_0_1 : gSafe mask 38 38 t65_0_1_0_0_1 47103 82944 = true := pair c65_0_1_0_0_1_0 c65_0_1_0_0_1_1
noncomputable def t65_0_1_0_0 : NCover := .two t65_0_1_0_0_0 t65_0_1_0_0_1
theorem c65_0_1_0_0 : gSafe mask 38 38 t65_0_1_0_0 5631 41472 = true := pair c65_0_1_0_0_0 c65_0_1_0_0_1
noncomputable def t65_0_1_0_1 : NCover := tree 0x2964769365a6cb10ae9b2d36584ff
theorem c65_0_1_0_1 : gSafe mask 38 38 t65_0_1_0_1 26367 41472 = true := by decide +kernel
noncomputable def t65_0_1_0 : NCover := .two t65_0_1_0_0 t65_0_1_0_1
theorem c65_0_1_0 : gSafe mask 38 38 t65_0_1_0 5631 20736 = true := pair c65_0_1_0_0 c65_0_1_0_1
noncomputable def t65_0_1_1 : NCover := tree 0x50e6ed08574a46948d291a52359291c215d291a5234a4725234a47252310ae948d4d69c948e10ae948d291a52364a46948e4a46948c42b864b
theorem c65_0_1_1 : gSafe mask 38 38 t65_0_1_1 15999 20736 = true := by decide +kernel
noncomputable def t65_0_1 : NCover := .two t65_0_1_0 t65_0_1_1
theorem c65_0_1 : gSafe mask 38 38 t65_0_1 5631 10368 = true := pair c65_0_1_0 c65_0_1_1
noncomputable def t65_0 : NCover := .two t65_0_0 t65_0_1
theorem c65_0 : gSafe mask 38 38 t65_0 447 5184 = true := pair c65_0_0 c65_0_1
noncomputable def t65_1 : NCover := tree 0x2aa84f35079618cc177caa804d44d7a0eb10be18dc6b5aa02707a6856e842ba2ab10ae215e4556215c42ba8d6b5442fa83ac4d7a0130c6ea857f43a7215b42b74856e1b5e856d0ada15b42b6856d404e0f4c1a9a07bca5d82e7
theorem c65_1 : gSafe mask 38 38 t65_1 3039 5184 = true := by decide +kernel
noncomputable def t65 : NCover := .two t65_0 t65_1
theorem c65 : gSafe mask 38 38 t65 447 2592 = true := pair c65_0 c65_1
noncomputable def t87_0 : NCover := tree 0x82e7
theorem c87_0 : gSafe mask 38 38 t87_0 3807 10368 = true := by decide +kernel
noncomputable def t87_1_0 : NCover := tree 0x5505d7433ee867d8cfb402e33ec67d8cfb19f70cfb8e2b8cfb19f633ed6867d8cfb10d633ec435c83c30c77218ec1e18cfb19f633ee19f70cfb19f70cfb19f6715e19f70cfb19f70cfb19f6805c67d81ef
theorem c87_1_0 : gSafe mask 38 38 t87_1_0 8991 20736 = true := by decide +kernel
noncomputable def t87_1_1_0 : NCover := tree 0xaaa02707a6a874c2bfd0cfb867d9c5719f633ee19f633ee19f633ee439e33ec67d8cfb619f70cfba19f6873c67d8cfb19f633ee19f71c5719f633ec67dd433ec67d9c5719f633ec67dc33ec67dc33ee19f633ed0e78cfb5609e633ee09e633ec67d83cf50af68e5d52838ad7867d84f3867d8cfb09e6a25670006095c1e582ef
theorem c87_1_1_0 : gSafe mask 38 38 t87_1_1_0 19359 41472 = true := by decide +kernel
noncomputable def t87_1_1_1 : NCover := tree 0x2aa0f6cc87b0cfb81a98cfb19f60d4e06a633ee19f60d4c67dab40d4c67d8cfb19f60d4e06a70cfb06a633ec67db0cfb06a7035319f633ee867d8cfb06a633ec1a9a8deb42c3c0d4c67dc0d4c67d8cfba19f633ec1a9835319f6ac33ee19f60d4c67d835381a98cfb867d8cfb06a6b433ec1a98cfb19f60d4e06a70cfb19f60d4c67dc33ee06a633ec67d8353581a98cfb867d835319f740d4c67d8cfb06a633ed5867dc33ec1a98cfb06a7035319f70cfb19f60d4e867d835319f633ec1a9c0d4c67dc0d4c67d8cfb
theorem c87_1_1_1 : gSafe mask 38 38 t87_1_1_1 40095 41472 = true := by decide +kernel
noncomputable def t87_1_1 : NCover := .two t87_1_1_0 t87_1_1_1
theorem c87_1_1 : gSafe mask 38 38 t87_1_1 19359 20736 = true := pair c87_1_1_0 c87_1_1_1
noncomputable def t87_1 : NCover := .two t87_1_0 t87_1_1
theorem c87_1 : gSafe mask 38 38 t87_1 8991 10368 = true := pair c87_1_0 c87_1_1
noncomputable def t87 : NCover := .two t87_0 t87_1
theorem c87 : gSafe mask 38 38 t87 3807 5184 = true := pair c87_0 c87_1
noncomputable def t56_0_0_0 : NCover := tree 0x151deeaafc4d6ef6490d99ccfb99f0c5efb8dc4bcbace5d66e25cda9b8975befa4ead11bee7bd5435d9a275356df4d6811f02de0c5f02de047a97532c865d4d55e386b30a9eaa58f0a963add0746a4f342a3a96dc35781e7
theorem c56_0_0_0 : gSafe mask 38 38 t56_0_0_0 879 20736 = true := by decide +kernel
noncomputable def t56_0_0_1_0 : NCover := tree 0xaa141c23de000c22da04df00060ecc88da82db2adea5f6c1d5b17b
theorem c56_0_0_1_0 : gSafe mask 38 38 t56_0_0_1_0 11247 41472 = true := by decide +kernel
noncomputable def t56_0_0_1_1_0 : NCover := tree 0x165a0c5e6d6c317862f83179b5b0c5e195e0c5f1b5b0c5e18be0c5e6d6c317d46d4c5479b5385479b5336a66d4d3e1f1f0b2a2f15178f8595172a2e545d54b86158d1136a73744f986d38f879f0f8f879f0f8a5b9f0f3e1f468ec705c68eda1d9a3b514fa195d64dea27be55a7a73b539dab4f3b66225e5ed7463dc5e58bcb5ed6bdae97b5cbdad7b5c559d7b5af6b5ed6bdad7b58d77
theorem c56_0_0_1_1_0 : gSafe mask 38 38 t56_0_0_1_1_0 31983 82944 = true := by decide +kernel
noncomputable def t56_0_0_1_1_1 : NCover := tree 0x159467a8cf519f418bc317c6d6c317862f563b66bdad51fa11e700062abd04396bb53d0e0c8b0006757c44f9cb35076ea156d0d7e915d5726c7cd9690ed2f873476382d7c3cbdae5ed66dcd7b5af87690f062f83179b5b0c5f1b5b0c5e18bd9a43b487a36a6d21da43b487690ed34879a43b48736a6d21da43b48753b96aa6d533da8a5d33da99ed14da45b
theorem c56_0_0_1_1_1 : gSafe mask 38 38 t56_0_0_1_1_1 73455 82944 = true := by decide +kernel
noncomputable def t56_0_0_1_1 : NCover := .two t56_0_0_1_1_0 t56_0_0_1_1_1
theorem c56_0_0_1_1 : gSafe mask 38 38 t56_0_0_1_1 31983 41472 = true := pair c56_0_0_1_1_0 c56_0_0_1_1_1
noncomputable def t56_0_0_1 : NCover := .two t56_0_0_1_0 t56_0_0_1_1
theorem c56_0_0_1 : gSafe mask 38 38 t56_0_0_1 11247 20736 = true := pair c56_0_0_1_0 c56_0_0_1_1
noncomputable def t56_0_0 : NCover := .two t56_0_0_0 t56_0_0_1
theorem c56_0_0 : gSafe mask 38 38 t56_0_0 879 10368 = true := pair c56_0_0_0 c56_0_0_1
noncomputable def t56_0_1 : NCover := tree 0x5503c6868d448e82d350a7e0e6c29f812f
theorem c56_0_1 : gSafe mask 38 38 t56_0_1 6063 10368 = true := by decide +kernel
noncomputable def t56_0 : NCover := .two t56_0_0 t56_0_1
theorem c56_0 : gSafe mask 38 38 t56_0 879 5184 = true := pair c56_0_0 c56_0_1
noncomputable def t56_1 : NCover := tree 0x80ef
theorem c56_1 : gSafe mask 38 38 t56_1 3471 5184 = true := by decide +kernel
noncomputable def t56 : NCover := .two t56_0 t56_1
theorem c56 : gSafe mask 38 38 t56 879 2592 = true := pair c56_0 c56_1
noncomputable def t57_0 : NCover := tree 0x80ef
theorem c57_0 : gSafe mask 38 38 t57_0 1743 5184 = true := by decide +kernel
noncomputable def t57_1_0_0 : NCover := tree 0x2aa55bc16dd4834c42b885710ae834e41a6834da9ba0d35223683af0ca685075a482611ef0006116c23de000c22d847bc001845b08f7800308b688934f2e193d568f779eef8f779eef10af35373dde7bbcf77a45b68f77b5373dde7bbe3dde7bbe3dde215cf7783b75467b508573dde7bbcf779eef8f77b5373dde7bbd8f77a0c8b0006757cf43a7a1c1916000ceaf889f46bba86578f77c7bbcf77c7bbcf7788579a9b9eef3dded35373dde7bbcf77a970c2b1d47bbcf7788573dde7bbe3dded4dcf779eef
theorem c57_1_0_0 : gSafe mask 38 38 t57_1_0_0 4335 20736 = true := by decide +kernel
noncomputable def t57_1_0_1 : NCover := tree 0x55a57f6ee24d7ce708577876215c42bac215c42bb8937256aeb9df89c215c42bbc3f5a7fb6d4de6a6f41176a6ed4dda9bcd4dda9bcd4dda9bcd4dda9bbd776a6ea490dbbdbf13554d5a689c35db7d350a9e86b3578ea96432ea65d4d98f7b53779761add550d66af1c2a7b4dbcdb79b0a36de6c28d2ea696432ea6b7d354d5a1aecd13aafb8e9b7bb6f7854736f778cedbddb7badf7d5cf788df2756bf134921b77b50746a151d0d5e96dd279a403d4b1e152c77b81e7
theorem c57_1_0_1 : gSafe mask 38 38 t57_1_0_1 14703 20736 = true := by decide +kernel
noncomputable def t57_1_0 : NCover := .two t57_1_0_0 t57_1_0_1
theorem c57_1_0 : gSafe mask 38 38 t57_1_0 4335 10368 = true := pair c57_1_0_0 c57_1_0_1
noncomputable def t57_1_1 : NCover := tree 0x5025ea82d3429fa0e6c29fac891d123d4891d0fae85430fae891d123a247448e891c355b1e740f1a1a3
theorem c57_1_1 : gSafe mask 38 38 t57_1_1 9519 10368 = true := by decide +kernel
noncomputable def t57_1 : NCover := .two t57_1_0 t57_1_1
theorem c57_1 : gSafe mask 38 38 t57_1 4335 5184 = true := pair c57_1_0 c57_1_1
noncomputable def t57 : NCover := .two t57_0 t57_1
theorem c57 : gSafe mask 38 38 t57 1743 2592 = true := pair c57_0 c57_1
noncomputable def t55_0 : NCover := tree 0x80ef
theorem c55_0 : gSafe mask 38 38 t55_0 15 5184 = true := by decide +kernel
noncomputable def t55_1_0 : NCover := tree 0x16025e04bc097d1dbb8edd8caf86578caf3b765acea076b800301e60ed7000603cea076b800301e6939e076b800301e6939d27383b5c00180f3076b800301e636ec1dae000c07983b5c00180f3154f1acf076b800301e60ed7000603cc1dae000c079d0ca7311e623cc47c623e311e623e311e36ccc47988f
theorem c55_1_0 : gSafe mask 38 38 t55_1_0 2607 10368 = true := by decide +kernel
noncomputable def t55_1_1_0 : NCover := tree 0x32079d1deeab77707468eb742a5a58f8c47adf6d7337188f10a6623e311e623e86d9988f311e623cc47cb476ec3159dbb3b7676ec77b81e740f3a35f3b7681e7a76cf3b678c7dbb671b6eed9ddb3a3bde9e4b9acf359e6b3de4bced9ddb38aa7
theorem c55_1_1_0 : gSafe mask 38 38 t55_1_1_0 7791 20736 = true := by decide +kernel
noncomputable def t55_1_1_1 : NCover := tree 0x1a64db5c76ec09de000c1279dbb3b7676ee3b7613430006000cedd9dbb6195e76ed86578caf3b7618ae0c5632bceddb245392299acf8d679acf48a70aa748a728d77527bb0176b16914d229d3279b8b1fa79b2c7e58fd43fa869d4283847bc001845b488d8137c00183b3154ea96ce50fea1fd05b655bd4283847bc001845b409be000c1d9911b98d679acf8d679acf5236a1fd50ff1acf8d679acfa359e708cd679acf359e6b3cd67ac6d9e311e329cc47988f8c47c623cc47a4e349c6ad188f311e329cc47a007432b8267c001850b1aeeaa33e311f188f4cd6623d335d0ca7311e623cee3988f
theorem c55_1_1_1 : gSafe mask 38 38 t55_1_1_1 18159 20736 = true := by decide +kernel
noncomputable def t55_1_1 : NCover := .two t55_1_1_0 t55_1_1_1
theorem c55_1_1 : gSafe mask 38 38 t55_1_1 7791 10368 = true := pair c55_1_1_0 c55_1_1_1
noncomputable def t55_1 : NCover := .two t55_1_0 t55_1_1
theorem c55_1 : gSafe mask 38 38 t55_1 2607 5184 = true := pair c55_1_0 c55_1_1
noncomputable def t55 : NCover := .two t55_0 t55_1
theorem c55 : gSafe mask 38 38 t55 15 2592 = true := pair c55_0 c55_1
noncomputable def t123_0 : NCover := tree 0x80ef
theorem c123_0 : gSafe mask 38 38 t123_0 1231 5184 = true := by decide +kernel
noncomputable def t123_1_0_0_0 : NCover := tree 0x556536ea6dd42ab9a3f6da697db0756956f05b6417d52faeaa8c1c369a737442685634b874b18c90fbee796d1a3ef7dcefb9d258ea0edd43f0e000c24d855b5a47deed8ddb1ced8e243e487ddb1921f76c61b0d83ba916da50f6a1ed1f7a87b50f6a1b1c965a5bf
theorem c123_1_0_0_0 : gSafe mask 38 38 t123_1_0_0_0 3823 62208 = true := by decide +kernel
noncomputable def t123_1_0_0_1 : NCover := tree 0xd156b8ab5c55acc9d956b2ad655ae2ad655ae2ad6db3cab5c55ae2ad655ac961956b
theorem c123_1_0_0_1 : gSafe mask 38 38 t123_1_0_0_1 24559 62208 = true := by decide +kernel
noncomputable def t123_1_0_0_2 : NCover := tree 0x19482faca6dd4dbc958d2b1c958d2dda5634bed83ab416d956f5a4ac6958e4ac6958dd97c958d2b1d095d2b1a56392b1c958df6ba5634ac6aa5c30ac6c884e9443a5634ac6958d2b1a213539baa45c36997d74963aaa4b2c363a5bf50f6916d50ab61f870006126ddb183b78b7dc5becb7dd354b2df65becb7d96fb8b7d96fba2df65becc3d96fb2df752197432f1a2f432e865e432f4865d0cba82b432e865d0cba1975b3faa83ab2fb6a6dd05b655bc82fd4790e8f21c790cf21c790cf21aa873c86790cf219e433c86790cf21d4790cf21a0cf3c86790cf219e43
theorem c123_1_0_0_2 : gSafe mask 38 38 t123_1_0_0_2 45295 62208 = true := by decide +kernel
noncomputable def t123_1_0_0 : NCover := .three t123_1_0_0_0 t123_1_0_0_1 t123_1_0_0_2
theorem c123_1_0_0 : gSafe mask 38 38 t123_1_0_0 3823 20736 = true := triple c123_1_0_0_0 c123_1_0_0_1 c123_1_0_0_2
noncomputable def t123_1_0_1 : NCover := tree 0xc384c709d0e131c26384c7098e13
theorem c123_1_0_1 : gSafe mask 38 38 t123_1_0_1 14191 20736 = true := by decide +kernel
noncomputable def t123_1_0 : NCover := .two t123_1_0_0 t123_1_0_1
theorem c123_1_0 : gSafe mask 38 38 t123_1_0 3823 10368 = true := pair c123_1_0_0 c123_1_0_1
noncomputable def t123_1_1 : NCover := tree 0x5025e906350d181e3
theorem c123_1_1 : gSafe mask 38 38 t123_1_1 9007 10368 = true := by decide +kernel
noncomputable def t123_1 : NCover := .two t123_1_0 t123_1_1
theorem c123_1 : gSafe mask 38 38 t123_1 3823 5184 = true := pair c123_1_0 c123_1_1
noncomputable def t123 : NCover := .two t123_0 t123_1
theorem c123 : gSafe mask 38 38 t123 1231 2592 = true := pair c123_0 c123_1
noncomputable def t17_0_0 : NCover := tree 0x5808f811f023f2c45dc8bbc45dc8bbc45dc95191770386a0abc1036002ca9faa376d7b1867b51176044b0006037cecfaa867b57b18ddb4ecfa044b0006037c45db13f727ef0088c001802f27ee4fdc157b117722ef0088c001802f22ee45dc0e1d10332066044b0006037c8198112c00180df
theorem c17_0_0 : gSafe mask 38 38 t17_0_0 603 3456 = true := by decide +kernel
noncomputable def t17_0_1 : NCover := tree 0x1580e381c7038f282b3527ff300780446000c017b0076065ec01c0446000c017c0223000600bc197b00798038edb600e327d9847b08f876db08f611f17932f27179380446000c0179793065e0223000600bd4bc9b08f4159a327d27fec01e88199033a206645cc81990332066114f0006459c819ca14ae251710338819c40cc8199173206640cc819b10332517440cc819b1033206645cc3e390332067440cc819d1173206640cc819903320664a2c945ac4a2c945c4a2c0446000c017c0223000600bc197928b0a56c4a2e10a18003005e4a2c0446000c017928b625170088c001802f25170088c001802f25160cbc94587c7
theorem c17_0_1 : gSafe mask 38 38 t17_0_1 2331 3456 = true := by decide +kernel
noncomputable def t17_0 : NCover := .two t17_0_0 t17_0_1
theorem c17_0 : gSafe mask 38 38 t17_0 603 1728 = true := pair c17_0_0 c17_0_1
noncomputable def t17_1 : NCover := tree 0x1655054f42f7ce3b9c7738ee71de2a86550e2a86550e2a86550c197a06ee1f7743eec7dd832f1f763eec7dd811b408da95434153a0ef300064fad267a3eec0ddd103320671033408d83a5c00193ef206640ce8819903309318003014640cc819c036c06d80db
theorem c17_1 : gSafe mask 38 38 t17_1 1467 1728 = true := by decide +kernel
noncomputable def t17 : NCover := .two t17_0 t17_1
theorem c17 : gSafe mask 38 38 t17 603 864 = true := pair c17_0 c17_1
noncomputable def t94_0 : NCover := tree 0xb02e705ce0b9d906a6a88ccc001825705de13cd542bfa1d3337e83d3404ea793a0067003380198ca3006600cc0198033006600cc019b01ef03de07be6663750ca31946a89d5138ca3544ea89e397ea89d51398934c49aaa249b0006448c923a86e74396b1334d1ea93d4523ac2f01138003094692ce54966c268c4d1b123989189a31346624c4d1d4268e1346268d04589a31346268c4d189a3
theorem c94_0 : gSafe mask 38 38 t94_0 543 1728 = true := by decide +kernel
noncomputable def t94_1_0 : NCover := tree 0x5558b2396472c8eb16472c8e591e383e707ce0fc591cb2396478b2396472c8f16472c8e591ea2816502c115940b2817140b2816268e8a05c659ca05940b2816502ca05caaacc502e2816659ca05940b6ae6502ca05a859d8d5c502dca7940b8a05b4659ca05940b2816502c2dd940b8a05adb0e2816502e32ce502ca05940b58a05b140b8a0599672816502d4ad940b35a6864b8a05a492df9f940b8a05c502ca05c502ca05996728161cde1346502ca05c502e2816502c115940b
theorem c94_1_0 : gSafe mask 38 38 t94_1_0 1407 3456 = true := by decide +kernel
noncomputable def t94_1_1 : NCover := tree 0x658a05940b8a05c502ccb3940b2816c502ca05940b06ae12ee2816502e0456502ca05c502ca0589a3
theorem c94_1_1 : gSafe mask 38 38 t94_1_1 3135 3456 = true := by decide +kernel
noncomputable def t94_1 : NCover := .two t94_1_0 t94_1_1
theorem c94_1 : gSafe mask 38 38 t94_1 1407 1728 = true := pair c94_1_0 c94_1_1
noncomputable def t94 : NCover := .two t94_0 t94_1
theorem c94 : gSafe mask 38 38 t94 543 864 = true := pair c94_0 c94_1
end CollatzConjecture.TriplingDepthFourInterval
