import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t121_0_0 : NCover := tree 0x526b6a581cb01b40b
theorem c121_0_0 : gSafe mask 38 38 t121_0_0 2095 10368 = true := by decide +kernel
noncomputable def t121_0_1_0 : NCover := tree 0xb347
theorem c121_0_1_0 : gSafe mask 38 38 t121_0_1_0 7279 20736 = true := by decide +kernel
noncomputable def t121_0_1_1_0_0 : NCover := tree 0xab402786b74027804f40278057009d27764edda01ab3eb5a1abc357804e552d86a6569d5a013c34f4a9d953faa013c0278057009e013c027869ecf9da804f402b804f009e013c34b804eb3536804f0d1e013b357
theorem c121_0_1_1_0_0 : gSafe mask 38 38 t121_0_1_1_0_0 17647 186624 = true := by decide +kernel
noncomputable def t121_0_1_1_0_1 : NCover := tree 0xd435fa1afc35f86bf0d7ea1afd50d7e1b1c35f86bf0d7e1afc35f86bf0d7e1afc35f
theorem c121_0_1_1_0_1 : gSafe mask 38 38 t121_0_1_1_0_1 79855 186624 = true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0_0 : NCover := tree 0xab0d4cad3a552e1abb3eb
theorem c121_0_1_1_0_2_0_0 : gSafe mask 38 38 t121_0_1_1_0_2_0_0 142063 746496 = true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0_1 : NCover := tree 0xab3e755a875f43b3875f0ebe1d7c3af875eed2d9da1bb439da1ced0dda1b0eac7e56fc9df91bb4347e56fc9df91bb3f5405e6005dd9bbb3b287e510d2a7654fe6874743a387470e9e87470e8e1cfd0e6e1c9d0e5e1c9c393566ef40ef871f0e2ea077c0ef81df0e1e077d4383a0c1c0fb86ff437b86ef0dce86df436b86df0dae1b5d03de86cf03de07bc0f7
theorem c121_0_1_1_0_2_0_1 : gSafe mask 38 38 t121_0_1_1_0_2_0_1 515311 746496 = true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0 : NCover := .two t121_0_1_1_0_2_0_0 t121_0_1_1_0_2_0_1
theorem c121_0_1_1_0_2_0 : gSafe mask 38 38 t121_0_1_1_0_2_0 142063 373248 = true := pair c121_0_1_1_0_2_0_0 c121_0_1_1_0_2_0_1
noncomputable def t121_0_1_1_0_2_1 : NCover := tree 0x56806a4edc9ddaa5cccb9bae27d40286005ca018050c00b94035c4db8974a6f94e3
theorem c121_0_1_1_0_2_1 : gSafe mask 38 38 t121_0_1_1_0_2_1 328687 373248 = true := by decide +kernel
noncomputable def t121_0_1_1_0_2 : NCover := .two t121_0_1_1_0_2_0 t121_0_1_1_0_2_1
theorem c121_0_1_1_0_2 : gSafe mask 38 38 t121_0_1_1_0_2 142063 186624 = true := pair c121_0_1_1_0_2_0 c121_0_1_1_0_2_1
noncomputable def t121_0_1_1_0 : NCover := .three t121_0_1_1_0_0 t121_0_1_1_0_1 t121_0_1_1_0_2
theorem c121_0_1_1_0 : gSafe mask 38 38 t121_0_1_1_0 17647 62208 = true := triple c121_0_1_1_0_0 c121_0_1_1_0_1 c121_0_1_1_0_2
noncomputable def t121_0_1_1_1_0 : NCover := tree 0x55276e4eeea1dbd0efe1dbc3b7876f50eee1dbc3b7876f0ede1dbb403
theorem c121_0_1_1_1_0 : gSafe mask 38 38 t121_0_1_1_1_0 38383 124416 = true := by decide +kernel
noncomputable def t121_0_1_1_1_1 : NCover := tree 0xab3eb52b4f0d4e876f43b7a1dbc3b787770ede876f43b7876f0efe1dbab550f0e1dbc3b7876f0ede1dbc3b76876f0ede87770ede1dbd43b7876f0eee1dbc3b7876ecddd561dbb373a878f0ede1dbd0f1e1dbc3b7876ecd5d9a9d0ede876f43b7a1dbc3c3876f0ede1dbd43b787770ede1dbc3b7
theorem c121_0_1_1_1_1 : gSafe mask 38 38 t121_0_1_1_1_1 100591 124416 = true := by decide +kernel
noncomputable def t121_0_1_1_1 : NCover := .two t121_0_1_1_1_0 t121_0_1_1_1_1
theorem c121_0_1_1_1 : gSafe mask 38 38 t121_0_1_1_1 38383 62208 = true := pair c121_0_1_1_1_0 c121_0_1_1_1_1
noncomputable def t121_0_1_1_2_0_0_0_0 : NCover := tree 0x14ad3d0d4e1a9d0d4e87970d4e1a9c353
theorem c121_0_1_1_2_0_0_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_0 59119 995328 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0_1 : NCover := tree 0x19500a180172b0655fd54aa7b4433885f10ac46be10bd1ada44278847107caabac41b5882eb104d881f102e203ac40361ffb0fec21ce005e1fbb43efa1f7c3f387df0fbe1f59563554ab9956f87ce55dcab3c3e32a972552e1efd43cb87970f6e1e5c3cba1e5d0f2e1e5d50f2e1e5c3d787970f2e1e5c3cb87975085e10b8b8b4aa5b421787a7085e842f085e1e7c217
theorem c121_0_1_1_2_0_0_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_1 556783 995328 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0 : NCover := .two t121_0_1_1_2_0_0_0_0 t121_0_1_1_2_0_0_0_1
theorem c121_0_1_1_2_0_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0_0 59119 497664 = true := pair c121_0_1_1_2_0_0_0_0 c121_0_1_1_2_0_0_0_1
noncomputable def t121_0_1_1_2_0_0_1 : NCover := tree 0xb3eb
theorem c121_0_1_1_2_0_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_0_1 307951 497664 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0 : NCover := .two t121_0_1_1_2_0_0_0 t121_0_1_1_2_0_0_1
theorem c121_0_1_1_2_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0 59119 248832 = true := pair c121_0_1_1_2_0_0_0 c121_0_1_1_2_0_0_1
noncomputable def t121_0_1_1_2_0_1_0 : NCover := tree 0x1566a6b357566e735121d6241b36b88ff11ee217c42b59af8110c001b36388ef085d588e711be235c4675566f6b1014c00b90bfa215c42f88c710dd9c1b37f56756b117e22db3a35222b801788a6c44f8896b39b6223c443567a6cf3d56a21dc42f88564053002e42fe21bc43f59e1d442f885710ec80a6005c85fc437677eab3bb19db8007676633b7000ececd9d7b377
theorem c121_0_1_1_2_0_1_0 : gSafe mask 38 38 t121_0_1_1_2_0_1_0 183535 497664 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_1_1 : NCover := tree 0x2ca54fca9da3f2b7e4efc8d2886943f5d9d80bcc00bbb37aa249c3db8927124e249d124e89270f5e249c493a2498b7f89272953b2a7ec48fa10bc2178917085e842e2e2e10bb3e7
theorem c121_0_1_1_2_0_1_1 : gSafe mask 38 38 t121_0_1_1_2_0_1_1 432367 497664 = true := by decide +kernel
noncomputable def t121_0_1_1_2_0_1 : NCover := .two t121_0_1_1_2_0_1_0 t121_0_1_1_2_0_1_1
theorem c121_0_1_1_2_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_1 183535 248832 = true := pair c121_0_1_1_2_0_1_0 c121_0_1_1_2_0_1_1
noncomputable def t121_0_1_1_2_0 : NCover := .two t121_0_1_1_2_0_0 t121_0_1_1_2_0_1
theorem c121_0_1_1_2_0 : gSafe mask 38 38 t121_0_1_1_2_0 59119 124416 = true := pair c121_0_1_1_2_0_0 c121_0_1_1_2_0_1
noncomputable def t121_0_1_1_2_1 : NCover := tree 0x560bb9800b2edf05dcc005976f0bb9800b2ede177300165dbc2ee6002cbb7a4eec9dbb403
theorem c121_0_1_1_2_1 : gSafe mask 38 38 t121_0_1_1_2_1 121327 124416 = true := by decide +kernel
noncomputable def t121_0_1_1_2 : NCover := .two t121_0_1_1_2_0 t121_0_1_1_2_1
theorem c121_0_1_1_2 : gSafe mask 38 38 t121_0_1_1_2 59119 62208 = true := pair c121_0_1_1_2_0 c121_0_1_1_2_1
noncomputable def t121_0_1_1 : NCover := .three t121_0_1_1_0 t121_0_1_1_1 t121_0_1_1_2
theorem c121_0_1_1 : gSafe mask 38 38 t121_0_1_1 17647 20736 = true := triple c121_0_1_1_0 c121_0_1_1_1 c121_0_1_1_2
noncomputable def t121_0_1 : NCover := .two t121_0_1_0 t121_0_1_1
theorem c121_0_1 : gSafe mask 38 38 t121_0_1 7279 10368 = true := pair c121_0_1_0 c121_0_1_1
noncomputable def t121_0 : NCover := .two t121_0_0 t121_0_1
theorem c121_0 : gSafe mask 38 38 t121_0 2095 5184 = true := pair c121_0_0 c121_0_1
noncomputable def t121_1 : NCover := tree 0x934f
theorem c121_1 : gSafe mask 38 38 t121_1 4687 5184 = true := by decide +kernel
noncomputable def t121 : NCover := .two t121_0 t121_1
theorem c121 : gSafe mask 38 38 t121 2095 2592 = true := pair c121_0 c121_1
noncomputable def t106_0_0_0 : NCover := tree 0x552c0e580da05935b
theorem c106_0_0_0 : gSafe mask 38 38 t106_0_0_0 943 10368 = true := by decide +kernel
noncomputable def t106_0_0_1_0_0 : NCover := tree 0x56806a94df29c6cd01e680ed01e5c4fa8050c00b940300a180172806b89b712ed01da03b4074b99973749db93bb
theorem c106_0_0_1_0_0 : gSafe mask 38 38 t106_0_0_1_0_0 6127 41472 = true := by decide +kernel
noncomputable def t106_0_0_1_0_1 : NCover := tree 0x55667decfbe1c5d8017716ecfbd9f795a74aa5ccfbd9f7ccfbd9f7ccfbd9f7b8b367d6aaae2ad9b9ccd6d9adccd6d9adb8ab66aecd4d559bdab3837156cdfd55c55b8ab6737339f673f339f7156ce7d69c57b8ab71561ccf002ece9dc55b3a36756b8ab59e9b3cf66eea953b2a7f4cf5d714e94434a1fb8a367aecf5d9ebb3e7
theorem c106_0_0_1_0_1 : gSafe mask 38 38 t106_0_0_1_0_1 26863 41472 = true := by decide +kernel
noncomputable def t106_0_0_1_0 : NCover := .two t106_0_0_1_0_0 t106_0_0_1_0_1
theorem c106_0_0_1_0 : gSafe mask 38 38 t106_0_0_1_0 6127 20736 = true := pair c106_0_0_1_0_0 c106_0_0_1_0_1
noncomputable def t106_0_0_1_1 : NCover := tree 0xb347
theorem c106_0_0_1_1 : gSafe mask 38 38 t106_0_0_1_1 16495 20736 = true := by decide +kernel
noncomputable def t106_0_0_1 : NCover := .two t106_0_0_1_0 t106_0_0_1_1
theorem c106_0_0_1 : gSafe mask 38 38 t106_0_0_1 6127 10368 = true := pair c106_0_0_1_0 c106_0_0_1_1
noncomputable def t106_0_0 : NCover := .two t106_0_0_0 t106_0_0_1
theorem c106_0_0 : gSafe mask 38 38 t106_0_0 943 5184 = true := pair c106_0_0_0 c106_0_0_1
noncomputable def t106_0_1 : NCover := tree 0x934f
theorem c106_0_1 : gSafe mask 38 38 t106_0_1 3535 5184 = true := by decide +kernel
noncomputable def t106_0 : NCover := .two t106_0_0 t106_0_1
theorem c106_0 : gSafe mask 38 38 t106_0 943 2592 = true := pair c106_0_0 c106_0_1
noncomputable def t106_1_0_0_0_0 : NCover := tree 0x554f99ce16e70b6e16e70b6e16dc61b85b670b6e16e70b74e16dc5fb85b70b6e16dc2dd4e16dc2dce16dc2db8bf70b6e16dc2db85b9c2dce16dc2dd38bf70b6e16dc2db85b70b6ce16dc2db857a4e019c0770b6e16dc2db85b
theorem c106_1_0_0_0_0 : gSafe mask 38 38 t106_1_0_0_0_0 2239 41472 = true := by decide +kernel
noncomputable def t106_1_0_0_0_1_0 : NCover := tree 0x2cdfae6fd74dfadbf5b8cb6fd6dfadbf5b7eb957056b83b4705e005c00bb84f5c1fab843708ee12d6fdeb81b55bffb803700e8e04c00bb80f7016ab81b71a6dfbdc69d4e31dc67b8c7718ee31e9c63b8c79c63b8c7718ee31dc63ce31e7196e31dc63b8c7
theorem c106_1_0_0_0_1_0 : gSafe mask 38 38 t106_1_0_0_0_1_0 22975 82944 = true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1 : NCover := tree 0x1951c6f80176f96990d6fa6b7d74c8eab7df6fb6a992dbf1b7e76f86d38cf9c67b8cf9c67b8cf719ee33d56fcea64b6fc6b7db6fbedf0d9be1cdf0dc65b7c36f86e32e54c8637cf002edf2d7196a647719738cf719ee33d471b6005dbe5a64356fae991dbe9d29a371aea68d4d1d38d35346a68d4d1a9a3
theorem c106_1_0_0_0_1_1 : gSafe mask 38 38 t106_1_0_0_0_1_1 64447 82944 = true := by decide +kernel
noncomputable def t106_1_0_0_0_1 : NCover := .two t106_1_0_0_0_1_0 t106_1_0_0_0_1_1
theorem c106_1_0_0_0_1 : gSafe mask 38 38 t106_1_0_0_0_1 22975 41472 = true := pair c106_1_0_0_0_1_0 c106_1_0_0_0_1_1
noncomputable def t106_1_0_0_0 : NCover := .two t106_1_0_0_0_0 t106_1_0_0_0_1
theorem c106_1_0_0_0 : gSafe mask 38 38 t106_1_0_0_0 2239 20736 = true := pair c106_1_0_0_0_0 c106_1_0_0_0_1
noncomputable def t106_1_0_0_1 : NCover := tree 0x9967
theorem c106_1_0_0_1 : gSafe mask 38 38 t106_1_0_0_1 12607 20736 = true := by decide +kernel
noncomputable def t106_1_0_0 : NCover := .two t106_1_0_0_0 t106_1_0_0_1
theorem c106_1_0_0 : gSafe mask 38 38 t106_1_0_0 2239 10368 = true := pair c106_1_0_0_0 c106_1_0_0_1
noncomputable def t106_1_0_1 : NCover := tree 0x556f3ede8ccb1aab7b74caeadeacd0baaacdebdbd7cdebdbd7cdebdbd7b8eb71cee39dc73b8e7532fb8e35bd9a6675bdda6535bdf994b
theorem c106_1_0_1 : gSafe mask 38 38 t106_1_0_1 7423 10368 = true := by decide +kernel
noncomputable def t106_1_0 : NCover := .two t106_1_0_0 t106_1_0_1
theorem c106_1_0 : gSafe mask 38 38 t106_1_0 2239 5184 = true := pair c106_1_0_0 c106_1_0_1
noncomputable def t106_1_1_0 : NCover := tree 0x991f
theorem c106_1_1_0 : gSafe mask 38 38 t106_1_1_0 4831 10368 = true := by decide +kernel
noncomputable def t106_1_1_1_0 : NCover := tree 0x2cadd5cc7fab7475ba59933a71eee3ddc7bb8f771ef538d35346a68d4d1a9a3534738d75346a68e9c77b8ef71e738ef719f38cf71dee3be9c77b8ef9c77b8ef71dee3bdc7798fb
theorem c106_1_1_1_0 : gSafe mask 38 38 t106_1_1_1_0 10015 20736 = true := by decide +kernel
noncomputable def t106_1_1_1_1_0 : NCover := tree 0x59c7dd38fb71f738fb71f6e41dc7db8fb69c7db8fb71dee3edc7dce3ee71dee3edc7db8fb531e74e3edc81b8fb4c75b8ff71f6a3463002ed17d33fd38fb9c7db8ef71f6e3edc7d80bcc005b45b
theorem c106_1_1_1_1_0 : gSafe mask 38 38 t106_1_1_1_1_0 20383 41472 = true := by decide +kernel
noncomputable def t106_1_1_1_1_1 : NCover := tree 0x2ad4e3edc7db8ef71f6e3edc7db8fb9c7dce3ee71dee3edc7db8fb71f6a9a4d347b4e3ee71f6e3bdc7db8fb710ee3edad1ace3ee71f6e3edc7db8fb9c7db8fb9c7db8fb71f6d38fb9c7db8fb71dee3edc7db38fb71f6e42db9bd390b71f6e3ee71f6e3ee71dee3edc7db8fb
theorem c106_1_1_1_1_1 : gSafe mask 38 38 t106_1_1_1_1_1 41119 41472 = true := by decide +kernel
noncomputable def t106_1_1_1_1 : NCover := .two t106_1_1_1_1_0 t106_1_1_1_1_1
theorem c106_1_1_1_1 : gSafe mask 38 38 t106_1_1_1_1 20383 20736 = true := pair c106_1_1_1_1_0 c106_1_1_1_1_1
noncomputable def t106_1_1_1 : NCover := .two t106_1_1_1_0 t106_1_1_1_1
theorem c106_1_1_1 : gSafe mask 38 38 t106_1_1_1 10015 10368 = true := pair c106_1_1_1_0 c106_1_1_1_1
noncomputable def t106_1_1 : NCover := .two t106_1_1_0 t106_1_1_1
theorem c106_1_1 : gSafe mask 38 38 t106_1_1 4831 5184 = true := pair c106_1_1_0 c106_1_1_1
noncomputable def t106_1 : NCover := .two t106_1_0 t106_1_1
theorem c106_1 : gSafe mask 38 38 t106_1 2239 2592 = true := pair c106_1_0 c106_1_1
noncomputable def t106 : NCover := .two t106_0 t106_1
theorem c106 : gSafe mask 38 38 t106 943 1296 = true := pair c106_0 c106_1
noncomputable def t88_0_0_0 : NCover := tree 0x531f6aa642cc87a58731feaa1d2f3a5662fd512c78017002e964d2c589a5c00b8017549f624f7002e93cd4e9b9d3b4ea19d3f53a3e092b002e746d3ee687dac00b9f673ede99374c979933
theorem c88_0_0_0 : gSafe mask 38 38 t88_0_0_0 2079 20736 = true := by decide +kernel
noncomputable def t88_0_0_1_0 : NCover := tree 0x983f
theorem c88_0_0_1_0 : gSafe mask 38 38 t88_0_0_1_0 12447 41472 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0_0 : NCover := tree 0x595308e612cc27a87edc00b9fb33f169a6e54d36a6b33f16984f4c2598474d6726b34d6726b74d669ace94c27a611cc25a9a6d0fdb80173f667e2e950fdb80173f667e2d34da613d3096611d35789aac00b80175309e98473096a7e2c3f6e005cfd9a69b54d36a6a73f16984f4c25984754c259847309ea7e2c4d46005c00ba69b54d369f8b134f8017002e984f4c23984b54c23984b309ea69b43f6e005cfd99f8b4c299857
theorem c88_0_0_1_1_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_0_0 33183 331776 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0_1 : NCover := tree 0x14c939923
theorem c88_0_0_1_1_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_0_1 199071 331776 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0 : NCover := .two t88_0_0_1_1_0_0_0 t88_0_0_1_1_0_0_1
theorem c88_0_0_1_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_0 33183 165888 = true := pair c88_0_0_1_1_0_0_0 c88_0_0_1_1_0_0_1
noncomputable def t88_0_0_1_1_0_1_0 : NCover := tree 0x5a69359a6b34d669acd359c9ace4d669acd359a6b34d6726b3935ba6b34d669acea4da69b4ea4d4e9a9d353a6a74d4e9bbe4d4e9a9e4d4e9bad35389a8c00b80174da6a62bd3166811d9373a6e34dbf26df4db69b5d369c9afd9365a6cf4d9726c74d8e9b0e4d769afe4d769afd35d98e3
theorem c88_0_0_1_1_0_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_0 116127 331776 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_0 : NCover := tree 0x89bcc00ba56b
theorem c88_0_0_1_1_0_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_0 282015 663552 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_0 : NCover := tree 0x309a7c00b80174e07509aac00b8017953fbe87fac00198bf0ff3842f3fc67f6d3ff6a1ff309fe7fbcffb9ffb4dfea7f6d3fbe87f9c2179fe30ff58003317ea7fed3fee1ff309fe7fbcffda6af937daa87fcc27f9fef3fee7fecffda7f6d43fd6000cc5f87f9c2179fe33fbeaa1fe7085e7f8c3fd6000cc5f9fdf3fb6a7fed0ff984ff3fde7fdcffda6a713518017002f29ffb53fee1ff309fe7fbcffda7f6d43fd6000cc5f87f9c2179fe33fbe9bdd53ff687fcc27f9fef3fee7fed4fefa1fe7085e7f8c3fd6000cc5f9fdb
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_0 613791 31850496 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_1 : NCover := tree 0xa6b3
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_1 11230623 31850496 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_2 : NCover := tree 0x309c5c00b80179389caa7fdc3fe613fcff79ffb3ff6a87fac00198bf0ff3842f3fc67f7cfeda70f4e162707002e005d4ffda7fed3fee1ff309fe7fbd3fb69fdf43fce10bcff187fac00198bf
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_2 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_2 21847455 31850496 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0 : NCover := .three t88_0_0_1_1_0_1_1_1_0_0_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_0_0_1 t88_0_0_1_1_0_1_1_1_0_0_0_0_2
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0 613791 10616832 = true := triple c88_0_0_1_1_0_1_1_1_0_0_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_0_0_1 c88_0_0_1_1_0_1_1_1_0_0_0_0_2
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_1 : NCover := tree 0x87ffc00b8017
theorem c88_0_0_1_1_0_1_1_1_0_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_1 5922207 10616832 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_0_1
theorem c88_0_0_1_1_0_1_1_1_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0 613791 5308416 = true := pair c88_0_0_1_1_0_1_1_1_0_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_1 : NCover := tree 0x9fd7
theorem c88_0_0_1_1_0_1_1_1_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_1 3267999 5308416 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_1
theorem c88_0_0_1_1_0_1_1_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0 613791 2654208 = true := pair c88_0_0_1_1_0_1_1_1_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_0_1 : NCover := tree 0x14400e005c00b8800c00b8017
theorem c88_0_0_1_1_0_1_1_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_1 1940895 2654208 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0 t88_0_0_1_1_0_1_1_1_0_1
theorem c88_0_0_1_1_0_1_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0 613791 1327104 = true := pair c88_0_0_1_1_0_1_1_1_0_0 c88_0_0_1_1_0_1_1_1_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_1 : NCover := tree 0xca7f3d3f9e252b4a4e948d53f7e1fc700067f0cfdd9fcb94fe589a7c00b801751295a5274a467f3cfe7d29fcf4fe7894ad293a5234fe5a71f9357a7f3d4e3e7f2c4d56005c00baa252b4a4e948cfe79fcf53539fcb53f969c7d3f9e9fcf1295a5274a46a9fcf1295a5274a467f3d3f9626a3002e005d53819fcb4fe7a252b4a4e948cfe7ca894ad293a5233f9e7f3d138d8017002e7f2d359a9fcf44a56949d2919fcf4fe5a6b3
theorem c88_0_0_1_1_0_1_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_1 1277343 1327104 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1 : NCover := .two t88_0_0_1_1_0_1_1_1_0 t88_0_0_1_1_0_1_1_1_1
theorem c88_0_0_1_1_0_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1 613791 663552 = true := pair c88_0_0_1_1_0_1_1_1_0 c88_0_0_1_1_0_1_1_1_1
noncomputable def t88_0_0_1_1_0_1_1 : NCover := .two t88_0_0_1_1_0_1_1_0 t88_0_0_1_1_0_1_1_1
theorem c88_0_0_1_1_0_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1 282015 331776 = true := pair c88_0_0_1_1_0_1_1_0 c88_0_0_1_1_0_1_1_1
noncomputable def t88_0_0_1_1_0_1 : NCover := .two t88_0_0_1_1_0_1_0 t88_0_0_1_1_0_1_1
theorem c88_0_0_1_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1 116127 165888 = true := pair c88_0_0_1_1_0_1_0 c88_0_0_1_1_0_1_1
noncomputable def t88_0_0_1_1_0 : NCover := .two t88_0_0_1_1_0_0 t88_0_0_1_1_0_1
theorem c88_0_0_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0 33183 82944 = true := pair c88_0_0_1_1_0_0 c88_0_0_1_1_0_1
noncomputable def t88_0_0_1_1_1 : NCover := tree 0x298f74c798742c00b9b9b
theorem c88_0_0_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_1 74655 82944 = true := by decide +kernel
noncomputable def t88_0_0_1_1 : NCover := .two t88_0_0_1_1_0 t88_0_0_1_1_1
theorem c88_0_0_1_1 : gSafe mask 38 38 t88_0_0_1_1 33183 41472 = true := pair c88_0_0_1_1_0 c88_0_0_1_1_1
noncomputable def t88_0_0_1 : NCover := .two t88_0_0_1_0 t88_0_0_1_1
theorem c88_0_0_1 : gSafe mask 38 38 t88_0_0_1 12447 20736 = true := pair c88_0_0_1_0 c88_0_0_1_1
noncomputable def t88_0_0 : NCover := .two t88_0_0_0 t88_0_0_1
theorem c88_0_0 : gSafe mask 38 38 t88_0_0 2079 10368 = true := pair c88_0_0_0 c88_0_0_1
noncomputable def t88_0_1 : NCover := tree 0x991f
theorem c88_0_1 : gSafe mask 38 38 t88_0_1 7263 10368 = true := by decide +kernel
noncomputable def t88_0 : NCover := .two t88_0_0 t88_0_1
theorem c88_0 : gSafe mask 38 38 t88_0 2079 5184 = true := pair c88_0_0 c88_0_1
noncomputable def t88_1_0 : NCover := tree 0x2aaa669d513a395332a5e9d0c4e7e005c00ba89ced39b9a33439e875ccbfaa937d9359a72384e2e005c00ba7334e5e6cbd362ea9cae4d669c9d391a96fd2e1a99934cc3a663ccc599973306a9c0738066ffd4c669f3f4f9ba7cdcf9d9967
theorem c88_1_0 : gSafe mask 38 38 t88_1_0 4671 10368 = true := by decide +kernel
noncomputable def t88_1_1 : NCover := tree 0xad4274f002e005c4b36005c00b89a7c00b801712cd8017002e259b002e005c4b36005c00b8966c00b80174ca5b4969e44d3e005c00ba274f002e005ccf3a5a74b4e969d2d3a5a7335e9963692cbc9d2d2cba5974b2e965d2cbb25974b2f25974b2f274b4b2e965d4cabc965e4b2e965e4b2e965d3a5a59744b36005c00bd4965d2cba74b4b2e965d2cba597
theorem c88_1_1 : gSafe mask 38 38 t88_1_1 9855 10368 = true := by decide +kernel
noncomputable def t88_1 : NCover := .two t88_1_0 t88_1_1
theorem c88_1 : gSafe mask 38 38 t88_1 4671 5184 = true := pair c88_1_0 c88_1_1
noncomputable def t88 : NCover := .two t88_0 t88_1
theorem c88 : gSafe mask 38 38 t88 2079 2592 = true := pair c88_0 c88_1
noncomputable def t119_0_0_0 : NCover := tree 0x98fb
theorem c119_0_0_0 : gSafe mask 38 38 t119_0_0_0 799 41472 = true := by decide +kernel
noncomputable def t119_0_0_1_0_0 : NCover := tree 0xaa9f6f0fb580173ece7dcd3a3ebec77d96c8ee3e02dc057880a6005c85fd013e025c04780874027801700ce01bb402f805f00be53a7700fd3a8674fe94e9f9d434e9dc03f806f00de01bd403b806f00de01bc037aa013c027a015c027804f5009e013c027804f009e013c023a005d400b8017002e005c00ba005c00ba80172401f0017006c802f004e007c00b8017002e005c00b
theorem c119_0_0_1_0_0 : gSafe mask 38 38 t119_0_0_1_0_0 21535 165888 = true := by decide +kernel
noncomputable def t119_0_0_1_0_1 : NCover := tree 0xaaae5d5cdab974c998646c00b9917
theorem c119_0_0_1_0_1 : gSafe mask 38 38 t119_0_0_1_0_1 104479 165888 = true := by decide +kernel
noncomputable def t119_0_0_1_0 : NCover := .two t119_0_0_1_0_0 t119_0_0_1_0_1
theorem c119_0_0_1_0 : gSafe mask 38 38 t119_0_0_1_0 21535 82944 = true := pair c119_0_0_1_0_0 c119_0_0_1_0_1
noncomputable def t119_0_0_1_1 : NCover := tree 0xbffb
theorem c119_0_0_1_1 : gSafe mask 38 38 t119_0_0_1_1 63007 82944 = true := by decide +kernel
noncomputable def t119_0_0_1 : NCover := .two t119_0_0_1_0 t119_0_0_1_1
theorem c119_0_0_1 : gSafe mask 38 38 t119_0_0_1 21535 41472 = true := pair c119_0_0_1_0 c119_0_0_1_1
noncomputable def t119_0_0 : NCover := .two t119_0_0_0 t119_0_0_1
theorem c119_0_0 : gSafe mask 38 38 t119_0_0 799 20736 = true := pair c119_0_0_0 c119_0_0_1
noncomputable def t119_0_1_0_0 : NCover := tree 0x551a31801768be99fd533ba67b5ac7a99bd339aab47368deab48368fed1fd68f6d1dcc7598f3
theorem c119_0_1_0_0 : gSafe mask 38 38 t119_0_1_0_0 11167 82944 = true := by decide +kernel
noncomputable def t119_0_1_0_1_0_0_0 : NCover := tree 0xaa00f55414f6005d009803bc00ba013007780174026803bc00ba0136a033c00b804e409b002e804e035803bc00ba013588136005d009d002e033c02780d6902ae053c0a3401de005d009d01ac8136005d009d009e005c0675007780174026c09fa8017019e013c06b204d8017402640978127023d2a1aad1014c00b90bfa039c06f80ef01ee035d002e013c0676045868fc001c07f4810e005c00bb5407780df01cc80a6005c85fc07ba013c00b80cf01ad2041800380ff501ec80a6005c85fd01de039c06f80d7402780cf002c80c6005c00bc05f
theorem c119_0_1_0_1_0_0_0 : gSafe mask 38 38 t119_0_1_0_1_0_0_0 52639 663552 = true := by decide +kernel
noncomputable def t119_0_1_0_1_0_0_1 : NCover := tree 0x16057b423
theorem c119_0_1_0_1_0_0_1 : gSafe mask 38 38 t119_0_1_0_1_0_0_1 384415 663552 = true := by decide +kernel
noncomputable def t119_0_1_0_1_0_0 : NCover := .two t119_0_1_0_1_0_0_0 t119_0_1_0_1_0_0_1
theorem c119_0_1_0_1_0_0 : gSafe mask 38 38 t119_0_1_0_1_0_0 52639 331776 = true := pair c119_0_1_0_1_0_0_0 c119_0_1_0_1_0_0_1
noncomputable def t119_0_1_0_1_0_1 : NCover := tree 0x58186ab4b3817eb02ee05bb4a75a80d701ae035d002e013c0b3880a6005c85fd01be03bc07380f74d01de037c0736a3f01ec80a6005c85fd01ae035c06b68167009e005b51f6a059c00b804f407b20298017217f407780e701be80d701ae035d01ae804f02ce005d407380df01de03d9014c00b90bf
theorem c119_0_1_0_1_0_1 : gSafe mask 38 38 t119_0_1_0_1_0_1 218527 331776 = true := by decide +kernel
noncomputable def t119_0_1_0_1_0 : NCover := .two t119_0_1_0_1_0_0 t119_0_1_0_1_0_1
theorem c119_0_1_0_1_0 : gSafe mask 38 38 t119_0_1_0_1_0 52639 165888 = true := pair c119_0_1_0_1_0_0 c119_0_1_0_1_0_1
noncomputable def t119_0_1_0_1_1 : NCover := tree 0x2a648cc93c0c7
theorem c119_0_1_0_1_1 : gSafe mask 38 38 t119_0_1_0_1_1 135583 165888 = true := by decide +kernel
noncomputable def t119_0_1_0_1 : NCover := .two t119_0_1_0_1_0 t119_0_1_0_1_1
theorem c119_0_1_0_1 : gSafe mask 38 38 t119_0_1_0_1 52639 82944 = true := pair c119_0_1_0_1_0 c119_0_1_0_1_1
noncomputable def t119_0_1_0 : NCover := .two t119_0_1_0_0 t119_0_1_0_1
theorem c119_0_1_0 : gSafe mask 38 38 t119_0_1_0 11167 41472 = true := pair c119_0_1_0_0 c119_0_1_0_1
noncomputable def t119_0_1_1_0_0 : NCover := tree 0x156a013d03be075d40ff81f7040e07bc0f380171014c00b90bfa03bc07380df039e035c1075fdfad55040e07fc0fb81ef03ce077c0eb8017009e81ce4053002e42fe80df01de039c06b6071b037d81bf036dfd9afead5b87aadb8db73b035e069b70b56067adc5e065b71b5b91b71f
theorem c119_0_1_1_0_0 : gSafe mask 38 38 t119_0_1_1_0_0 31903 165888 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0 : NCover := tree 0x15b95b406ba0abc00b804f501de039c06f81ce4053002e42fd5a81cf407380ef01bc80a6005c85fd002e0a9c02780d6bf974241613fe08ba120b09ff045d5829f052c828e13fe08b87fcc27fc11760a1a8764c001c117827ed503be5609db04de099b04be095b049d8246c11f48236000e08bc11381ef40fb81ff040e075c027801701ae087c10b47c6e005df19bf87
theorem c119_0_1_1_0_1_0 : gSafe mask 38 38 t119_0_1_1_0_1_0 114847 331776 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_1 : NCover := tree 0x2ab7336e5edccd520b3801782c6c15f582b6c15ba82af002e013d406f80ef01ce0739014c00b90bf80d7406ba005c02782af501de039c06f81ce4053002e42fea80e701de0379014c00b90bf81cf400b82af009e035b73b
theorem c119_0_1_1_0_1_1 : gSafe mask 38 38 t119_0_1_1_0_1_1 280735 331776 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1 : NCover := .two t119_0_1_1_0_1_0 t119_0_1_1_0_1_1
theorem c119_0_1_1_0_1 : gSafe mask 38 38 t119_0_1_1_0_1 114847 165888 = true := pair c119_0_1_1_0_1_0 c119_0_1_1_0_1_1
noncomputable def t119_0_1_1_0 : NCover := .two t119_0_1_1_0_0 t119_0_1_1_0_1
theorem c119_0_1_1_0 : gSafe mask 38 38 t119_0_1_1_0 31903 82944 = true := pair c119_0_1_1_0_0 c119_0_1_1_0_1
noncomputable def t119_0_1_1_1 : NCover := tree 0x2aa6934d1eac1776b3705ddad1c4173002e005e801740efa0b7c0f7a081c0fb81ff05ae013c06b
theorem c119_0_1_1_1 : gSafe mask 38 38 t119_0_1_1_1 73375 82944 = true := by decide +kernel
noncomputable def t119_0_1_1 : NCover := .two t119_0_1_1_0 t119_0_1_1_1
theorem c119_0_1_1 : gSafe mask 38 38 t119_0_1_1 31903 41472 = true := pair c119_0_1_1_0 c119_0_1_1_1
noncomputable def t119_0_1 : NCover := .two t119_0_1_0 t119_0_1_1
theorem c119_0_1 : gSafe mask 38 38 t119_0_1 11167 20736 = true := pair c119_0_1_0 c119_0_1_1
noncomputable def t119_0 : NCover := .two t119_0_0 t119_0_1
theorem c119_0 : gSafe mask 38 38 t119_0 799 10368 = true := pair c119_0_0 c119_0_1
noncomputable def t119_1 : NCover := tree 0x991f
theorem c119_1 : gSafe mask 38 38 t119_1 5983 10368 = true := by decide +kernel
noncomputable def t119 : NCover := .two t119_0 t119_1
theorem c119 : gSafe mask 38 38 t119 799 5184 = true := pair c119_0 c119_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
