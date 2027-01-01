import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t156_0 : NCover := tree 0x91eb
theorem c156_0 : gSafe mask 38 38 t156_0 415 1296 = true := by decide +kernel
noncomputable def t156_1_0 : NCover := tree 0x2aa96032c0ed02c9adacc4f5989e93b7989f313e627934f
theorem c156_1_0 : gSafe mask 38 38 t156_1_0 847 2592 = true := by decide +kernel
noncomputable def t156_1_1_0_0 : NCover := tree 0x991f
theorem c156_1_1_0_0 : gSafe mask 38 38 t156_1_1_0_0 2143 10368 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_0 : NCover := tree 0xd013
theorem c156_1_1_0_1_0_0_0 : gSafe mask 38 38 t156_1_1_0_1_0_0_0 7327 186624 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_1 : NCover := tree 0x9405c00b8017
theorem c156_1_1_0_1_0_0_1 : gSafe mask 38 38 t156_1_1_0_1_0_0_1 69535 186624 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_2_0 : NCover := tree 0x9407c00bd01b
theorem c156_1_1_0_1_0_0_2_0 : gSafe mask 38 38 t156_1_1_0_1_0_0_2_0 131743 559872 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_2_1 : NCover := tree 0xc505f002f406e89ba610be82dd057a6825ad04354d1e9a4d1d5380037546d0475acd8574c00bb59f5a07ed03b55d57baab756740dda056940cc00bd02f6e57414da096ad02b5b95940cc00bd02f557566baab755f40de81dd03f6821ab411d0ae980176b3ed66c754e000dd51a9a3d349d04f6825aab411d0ae980176b3ed66c754e000dd51a9a4d347d0435a07ed03b681baeacd7556eabd5b95940cc00bd02fa057409c9136005e80dd023
theorem c156_1_1_0_1_0_0_2_1 : gSafe mask 38 38 t156_1_1_0_1_0_0_2_1 318367 559872 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_2_2 : NCover := tree 0xd508ba10f420e83fd41eea0ef5073a0df41ae833d063
theorem c156_1_1_0_1_0_0_2_2 : gSafe mask 38 38 t156_1_1_0_1_0_0_2_2 504991 559872 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_0_2 : NCover := .three t156_1_1_0_1_0_0_2_0 t156_1_1_0_1_0_0_2_1 t156_1_1_0_1_0_0_2_2
theorem c156_1_1_0_1_0_0_2 : gSafe mask 38 38 t156_1_1_0_1_0_0_2 131743 186624 = true := triple c156_1_1_0_1_0_0_2_0 c156_1_1_0_1_0_0_2_1 c156_1_1_0_1_0_0_2_2
noncomputable def t156_1_1_0_1_0_0 : NCover := .three t156_1_1_0_1_0_0_0 t156_1_1_0_1_0_0_1 t156_1_1_0_1_0_0_2
theorem c156_1_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_0_1_0_0 7327 62208 = true := triple c156_1_1_0_1_0_0_0 c156_1_1_0_1_0_0_1 c156_1_1_0_1_0_0_2
noncomputable def t156_1_1_0_1_0_1 : NCover := tree 0xd50af89ba610be855d0a7a147427e84dd425e849d08f
theorem c156_1_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_0_1_0_1 28063 62208 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0_2 : NCover := tree 0xd0b3
theorem c156_1_1_0_1_0_2 : gSafe mask 38 38 t156_1_1_0_1_0_2 48799 62208 = true := by decide +kernel
noncomputable def t156_1_1_0_1_0 : NCover := .three t156_1_1_0_1_0_0 t156_1_1_0_1_0_1 t156_1_1_0_1_0_2
theorem c156_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_0_1_0 7327 20736 = true := triple c156_1_1_0_1_0_0 c156_1_1_0_1_0_1 c156_1_1_0_1_0_2
noncomputable def t156_1_1_0_1_1 : NCover := tree 0x15685db42dc3236005cc8ba63fe5c798fb
theorem c156_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_0_1_1 17695 20736 = true := by decide +kernel
noncomputable def t156_1_1_0_1 : NCover := .two t156_1_1_0_1_0 t156_1_1_0_1_1
theorem c156_1_1_0_1 : gSafe mask 38 38 t156_1_1_0_1 7327 10368 = true := pair c156_1_1_0_1_0 c156_1_1_0_1_1
noncomputable def t156_1_1_0 : NCover := .two t156_1_1_0_0 t156_1_1_0_1
theorem c156_1_1_0 : gSafe mask 38 38 t156_1_1_0 2143 5184 = true := pair c156_1_1_0_0 c156_1_1_0_1
noncomputable def t156_1_1_1_0_0 : NCover := tree 0x14cb1d435e2727d0d3a19f432ca02e005c00bd426e863d425e861d0bf
theorem c156_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_0_0 4735 20736 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_0 : NCover := tree 0x2994b66f7edefe6f7edefe6f7f425dbdfd37bfa84bb7bf6f7edefdbdfb7bf
theorem c156_1_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_0_1_0 15103 41472 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1_0_0 : NCover := tree 0xaab249eaa12742fe85fd097a861d430ea1ef430e861d0c3a879d43ce861d0f3a187426ea877d0e7a873d0eba1cf5438e871d0dfa1b7436e86dc927924eb7ab342f2995e6f6edede84bd09b532bb7b7
theorem c156_1_1_1_0_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_0_1_1_0_0 35839 248832 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1_0_1 : NCover := tree 0xd435e87dd435e86bd0b3
theorem c156_1_1_1_0_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_0_1_1_0_1 118783 248832 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1_0_2 : NCover := tree 0x355113a2275117a227444e889d444e8899443c00b8017a865d432e865d50cba885d0cba197432e865d0cbaa197432ea196b50cba20f432d342edead6f6e995e865d0cba196d50ffa1ff50ffa1ff543fe87fd087a1ff43fea1ff43feaa1ff50ffa20743fe87fd0ffa1ff43fe87fd0ff5bdba657
theorem c156_1_1_1_0_1_1_0_2 : gSafe mask 38 38 t156_1_1_1_0_1_1_0_2 201727 248832 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1_0 : NCover := .three t156_1_1_1_0_1_1_0_0 t156_1_1_1_0_1_1_0_1 t156_1_1_1_0_1_1_0_2
theorem c156_1_1_1_0_1_1_0 : gSafe mask 38 38 t156_1_1_1_0_1_1_0 35839 82944 = true := triple c156_1_1_1_0_1_1_0_0 c156_1_1_1_0_1_1_0_1 c156_1_1_1_0_1_1_0_2
noncomputable def t156_1_1_1_0_1_1_1 : NCover := tree 0x166f76deee6f7737bba12edeedbdda653
theorem c156_1_1_1_0_1_1_1 : gSafe mask 38 38 t156_1_1_1_0_1_1_1 77311 82944 = true := by decide +kernel
noncomputable def t156_1_1_1_0_1_1 : NCover := .two t156_1_1_1_0_1_1_0 t156_1_1_1_0_1_1_1
theorem c156_1_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_0_1_1 35839 41472 = true := pair c156_1_1_1_0_1_1_0 c156_1_1_1_0_1_1_1
noncomputable def t156_1_1_1_0_1 : NCover := .two t156_1_1_1_0_1_0 t156_1_1_1_0_1_1
theorem c156_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_0_1 15103 20736 = true := pair c156_1_1_1_0_1_0 c156_1_1_1_0_1_1
noncomputable def t156_1_1_1_0 : NCover := .two t156_1_1_1_0_0 t156_1_1_1_0_1
theorem c156_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_0 4735 10368 = true := pair c156_1_1_1_0_0 c156_1_1_1_0_1
noncomputable def t156_1_1_1_1_0_0 : NCover := tree 0x2ab2b1e893a51230007447e88da700ce03caff
theorem c156_1_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_0 9919 41472 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_0 : NCover := tree 0x2acb5b4c8f31bd4c86ab44ee89ba37cf002edf2e899d12f531fd12b
theorem c156_1_1_1_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_0 30655 165888 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_0 : NCover := tree 0x2ace0b9c1eb37fe6fdce075bf1a64b
theorem c156_1_1_1_1_0_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_0 113599 663552 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_0_0 : NCover := tree 0x55a28744fe6cbcd97
theorem c156_1_1_1_1_0_1_0_1_0_1_0_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_0_0 445375 5308416 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_0_1 : NCover := tree 0x6aa32f463ea31f464e8c7d18baa30f445ca02e005c00bd187280b8017002ed43ee86bd435e86bd0b3aa1af42ce86bd0fba1af3509769b1f363e6c7c5183002f45fca306005e8bf9460c00bd17faa12742fe85fd0bfa2f7542fe8bdd42fe849d0bfa12ed14b68a7ad153a2ae945dc00bd01b68afd15baa2df45ce8b7aad16ba2cf458e6c7aad0e768afd15b68abd153a29f452e8a3d09b
theorem c156_1_1_1_1_0_1_0_1_0_1_0_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_0_1 3099583 5308416 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_0 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0_0_0 t156_1_1_1_1_0_1_0_1_0_1_0_0_1
theorem c156_1_1_1_1_0_1_0_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_0 445375 2654208 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0_0_0 c156_1_1_1_1_0_1_0_1_0_1_0_0_1
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_1_0 : NCover := tree 0x3346ed686bd19ba34f509b68ddcd469e8d3d1a78a3473ece8cf9468e7d9d19f28d1cfb3a33f50bfa36f50bfa17f424e84bca51a39f67467e8d3d1b3a35f51afa2e746bda356d1a74a3473ece8cfd19b
theorem c156_1_1_1_1_0_1_0_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_1_0 1772479 5308416 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_1_1 : NCover := tree 0x6968fdd1f7a84bad1db68f9d1f354a2ee005e80db478ca2ee005e80dd1dfa3cf51efa849d0bfa17f42fea3d75173a3d747ad5a3cead1e3a1cf439e8efb476da1cf439e8ebd09baa3a751d3a39f470e8e1b46fea397472e8e3d1c368dfd435ea1af42ce86bd0fb
theorem c156_1_1_1_1_0_1_0_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_1_1 4426687 5308416 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0_1_0 t156_1_1_1_1_0_1_0_1_0_1_0_1_1
theorem c156_1_1_1_1_0_1_0_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0_1 1772479 2654208 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0_1_0 c156_1_1_1_1_0_1_0_1_0_1_0_1_1
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0_0 t156_1_1_1_1_0_1_0_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_0 445375 1327104 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0_0 c156_1_1_1_1_0_1_0_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_0_1_0_1_1 : NCover := tree 0xacd4701f980179e16ad20b6903cd5f6901cd5b66a5d1ff
theorem c156_1_1_1_1_0_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1_1 1108927 1327104 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0_1_0_1_0 t156_1_1_1_1_0_1_0_1_0_1_1
theorem c156_1_1_1_1_0_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0_1 445375 663552 = true := pair c156_1_1_1_1_0_1_0_1_0_1_0 c156_1_1_1_1_0_1_0_1_0_1_1
noncomputable def t156_1_1_1_1_0_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_1_0_0 t156_1_1_1_1_0_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_0 113599 331776 = true := pair c156_1_1_1_1_0_1_0_1_0_0 c156_1_1_1_1_0_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_0_1_1 : NCover := tree 0xcb73
theorem c156_1_1_1_1_0_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1_1 279487 331776 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_0_1 : NCover := .two t156_1_1_1_1_0_1_0_1_0 t156_1_1_1_1_0_1_0_1_1
theorem c156_1_1_1_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_0_1 113599 165888 = true := pair c156_1_1_1_1_0_1_0_1_0 c156_1_1_1_1_0_1_0_1_1
noncomputable def t156_1_1_1_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_0_0 t156_1_1_1_1_0_1_0_1
theorem c156_1_1_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_0 30655 82944 = true := pair c156_1_1_1_1_0_1_0_0 c156_1_1_1_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_0 : NCover := tree 0xb45017002e005e8cbd5257957096d253708733cd7056b83b5c278e0bc00b8017a0c741eea10f420d54705e005c00bb84f7076e0ad5c25b494dc21ccf38a0be005e80dd493e925d247a046501f002f406e86bd490e84dd425e85fc523f002e005e91dd48dea919948bc00bcb9729158017002e094b002f489e911aae0ed1c178017002ee13dc15d21f5a436ad21798ff484e907cc7b
theorem c156_1_1_1_1_0_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_0 72127 165888 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_0 : NCover := tree 0x2aacb33a4df49ae597ab2c4da4ced263a4becb2b5963f2c6d96472c9d961f1efd533172cee59bd25b
theorem c156_1_1_1_1_0_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_0 155071 331776 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_0_0 : NCover := tree 0xd509ba84bd0bf8a47e005c00bd23ba90fd23781296005e913d223a919948bc00bcb9729158017002f490e280b8017002f465e280f8017a0375257a4ef49cea927d24ba48f408ca0be005e80dd0d7
theorem c156_1_1_1_1_0_1_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_0_0 320959 1327104 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_0_1 : NCover := tree 0xad5197aa046505f002f406ea496489b002f406e9279407c00bd01ba93bd422e843d083a4ae5017002e005e86bd145dc00bd01ba12f42fe921d09ba55eb4aae953cb49fe93dab4a8e94f94a6c217d2976943d28b56943d28ba1aed27fa4f74b4a4e947ad28ba50f439e941d4a0e941d173a136b49fe93dd425ca2ee005e80dd0bf
theorem c156_1_1_1_1_0_1_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_0_1 984511 1327104 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_0 : NCover := .two t156_1_1_1_1_0_1_1_1_1_0_0 t156_1_1_1_1_0_1_1_1_1_0_1
theorem c156_1_1_1_1_0_1_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_0 320959 663552 = true := pair c156_1_1_1_1_0_1_1_1_1_0_0 c156_1_1_1_1_0_1_1_1_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_0 : NCover := tree 0x2c19f96961d2c75a56f4ace86bd426d8a57e005e95dd097295f8017a57714afc00bd2bb295f8017a577425e295f8017a5774a0ea5074a0e8b9ad2c7a58694afc00bd2bb695bd2b3
theorem c156_1_1_1_1_0_1_1_1_1_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_0 652735 2654208 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1_0_0 : NCover := tree 0xcd425e291f8017002f5488c1296005e913c522f002f2e5e919948ac00b8017a46f487e91dd0bf9a17ed2cfa597425d28bb8017a036d2cba59f54a0e941d1736873ad2cfa597439e941d09b
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1_0_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1_0_0 1979839 15925248 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1_0_1 : NCover := tree 0xd2ab4b8e96fd2e7a1ceb5283a991d283a5074a0ea5074a0ea5074c7e941d2eb9a574a0ea2e74a0e941d09b655a636b4c5e989b523b291f8017002f4094b002f489e29178017972f48cca456005c00bd223a46f487e987ab4c2e983d30354a5ff4bce977d2fba5f652f7a5e74bbe975b148fc00b8017a90fc094b002f489e29158017002e522f002f2e5e919d223a46f48eda5ced2e3a5bf5424e85fd0bfa17e52dba5af4b4e84bd425e695cd2b
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1_0_1 9942463 15925248 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1_0 : NCover := .two t156_1_1_1_1_0_1_1_1_1_1_0_1_0_0 t156_1_1_1_1_0_1_1_1_1_1_0_1_0_1
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1_0 1979839 7962624 = true := pair c156_1_1_1_1_0_1_1_1_1_1_0_1_0_0 c156_1_1_1_1_0_1_1_1_1_1_0_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1_1 : NCover := tree 0xcb465ea69ed1976967d2cba8cbd197a69754cfe9a3d33fa99fd33fa6874cfea67754cee88bd117a22f4ceda99bd337a6669405c00b80174a02e005c00bb4b3e965ab4cbda5974b3eaa107421e845d277a4ae501f002f406ea047524ba49e489b002f406ca0be005e80dd4caea6574cae993d327
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1_1 4634047 7962624 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1_2 : NCover := tree 0x159a5750d7a859d0d7a1af43ed5a59f4d4e86bd0d7
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1_2 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1_2 7288255 7962624 = true := by decide +kernel
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0_1 : NCover := .three t156_1_1_1_1_0_1_1_1_1_1_0_1_0 t156_1_1_1_1_0_1_1_1_1_1_0_1_1 t156_1_1_1_1_0_1_1_1_1_1_0_1_2
theorem c156_1_1_1_1_0_1_1_1_1_1_0_1 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0_1 1979839 2654208 = true := triple c156_1_1_1_1_0_1_1_1_1_1_0_1_0 c156_1_1_1_1_0_1_1_1_1_1_0_1_1 c156_1_1_1_1_0_1_1_1_1_1_0_1_2
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_0 : NCover := .two t156_1_1_1_1_0_1_1_1_1_1_0_0 t156_1_1_1_1_0_1_1_1_1_1_0_1
theorem c156_1_1_1_1_0_1_1_1_1_1_0 : gSafe mask 38 38 t156_1_1_1_1_0_1_1_1_1_1_0 652735 1327104 = true := pair c156_1_1_1_1_0_1_1_1_1_1_0_0 c156_1_1_1_1_0_1_1_1_1_1_0_1
noncomputable def t156_1_1_1_1_0_1_1_1_1_1_1 : NCover := tree 0x2a3e37002f20eea1af542fe291f8017002f48eea43f48de8a45e005e5cb948ac00b8017a466094b002f489e911d097a487426eaa6d7495e93bd524b244d8017a037493e8119417c00bd01b280f8017a0365017002e005e8cbb346da6ced3639a6bf4d6ea6af4d5e9abd357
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
noncomputable def t156_1_1_1_1_1 : NCover := tree 0x9967
theorem c156_1_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1_1 20287 20736 = true := by decide +kernel
noncomputable def t156_1_1_1_1 : NCover := .two t156_1_1_1_1_0 t156_1_1_1_1_1
theorem c156_1_1_1_1 : gSafe mask 38 38 t156_1_1_1_1 9919 10368 = true := pair c156_1_1_1_1_0 c156_1_1_1_1_1
noncomputable def t156_1_1_1 : NCover := .two t156_1_1_1_0 t156_1_1_1_1
theorem c156_1_1_1 : gSafe mask 38 38 t156_1_1_1 4735 5184 = true := pair c156_1_1_1_0 c156_1_1_1_1
noncomputable def t156_1_1 : NCover := .two t156_1_1_0 t156_1_1_1
theorem c156_1_1 : gSafe mask 38 38 t156_1_1 2143 2592 = true := pair c156_1_1_0 c156_1_1_1
noncomputable def t156_1 : NCover := .two t156_1_0 t156_1_1
theorem c156_1 : gSafe mask 38 38 t156_1 847 1296 = true := pair c156_1_0 c156_1_1
noncomputable def t156_2_0_0_0_0_0 : NCover := tree 0x15bdf994b
theorem c156_2_0_0_0_0_0 : gSafe mask 38 38 t156_2_0_0_0_0_0 1279 41472 = true := by decide +kernel
noncomputable def t156_2_0_0_0_0_1_0 : NCover := tree 0x15bdda653
theorem c156_2_0_0_0_0_1_0 : gSafe mask 38 38 t156_2_0_0_0_0_1_0 22015 82944 = true := by decide +kernel
noncomputable def t156_2_0_0_0_0_1_1_0 : NCover := tree 0xd536f05260a4e9b78293
theorem c156_2_0_0_0_0_1_1_0 : gSafe mask 38 38 t156_2_0_0_0_0_1_1_0 63487 248832 = true := by decide +kernel
noncomputable def t156_2_0_0_0_0_1_1_1 : NCover := tree 0xd5373a6e754dcca6f6005c00bd373a6e74dcea9b9d373a9b9d377a6e74dce9b9d373
theorem c156_2_0_0_0_0_1_1_1 : gSafe mask 38 38 t156_2_0_0_0_0_1_1_1 146431 248832 = true := by decide +kernel
noncomputable def t156_2_0_0_0_0_1_1_2 : NCover := tree 0x2d38369c1b249d924ec92756493b249d924eac9276493ab249d6493ac9276493ac92756493b249d924eb249d55924ec92b6495ac92b6495b24ad6495ac92b59256c92b6495d4dfe924f4dfe9bfd4dfe9bfc927925724ae495c92b924f249e493c927924f249e493c927924f249e493c927924f249e493c927
theorem c156_2_0_0_0_0_1_1_2 : gSafe mask 38 38 t156_2_0_0_0_0_1_1_2 229375 248832 = true := by decide +kernel
noncomputable def t156_2_0_0_0_0_1_1 : NCover := .three t156_2_0_0_0_0_1_1_0 t156_2_0_0_0_0_1_1_1 t156_2_0_0_0_0_1_1_2
theorem c156_2_0_0_0_0_1_1 : gSafe mask 38 38 t156_2_0_0_0_0_1_1 63487 82944 = true := triple c156_2_0_0_0_0_1_1_0 c156_2_0_0_0_0_1_1_1 c156_2_0_0_0_0_1_1_2
noncomputable def t156_2_0_0_0_0_1 : NCover := .two t156_2_0_0_0_0_1_0 t156_2_0_0_0_0_1_1
theorem c156_2_0_0_0_0_1 : gSafe mask 38 38 t156_2_0_0_0_0_1 22015 41472 = true := pair c156_2_0_0_0_0_1_0 c156_2_0_0_0_0_1_1
noncomputable def t156_2_0_0_0_0 : NCover := .two t156_2_0_0_0_0_0 t156_2_0_0_0_0_1
theorem c156_2_0_0_0_0 : gSafe mask 38 38 t156_2_0_0_0_0 1279 20736 = true := pair c156_2_0_0_0_0_0 c156_2_0_0_0_0_1
noncomputable def t156_2_0_0_0_1 : NCover := tree 0x169c19963
theorem c156_2_0_0_0_1 : gSafe mask 38 38 t156_2_0_0_0_1 11647 20736 = true := by decide +kernel
noncomputable def t156_2_0_0_0 : NCover := .two t156_2_0_0_0_0 t156_2_0_0_0_1
theorem c156_2_0_0_0 : gSafe mask 38 38 t156_2_0_0_0 1279 10368 = true := pair c156_2_0_0_0_0 c156_2_0_0_0_1
noncomputable def t156_2_0_0_1 : NCover := tree 0x55a9c1d4e0e9c1d4dde9c1d383a9c1d383a9c1d38305272bfeaa6ef4e1e9c3d387a70f4e1ea9c38293a70f4e1e9c39967
theorem c156_2_0_0_1 : gSafe mask 38 38 t156_2_0_0_1 6463 10368 = true := by decide +kernel
noncomputable def t156_2_0_0 : NCover := .two t156_2_0_0_0 t156_2_0_0_1
theorem c156_2_0_0 : gSafe mask 38 38 t156_2_0_0 1279 5184 = true := pair c156_2_0_0_0 c156_2_0_0_1
noncomputable def t156_2_0_1 : NCover := tree 0x2991f605274b4e8da756d3a731e74f3ea796207ea78f4f0e9df94eec00b80178a76e005c00bd3b3969d7b410d5347a6934754e000dd51ab59b0ae980176b3f411d69d5a63ce9d3d3a3a9cfd39ba72f4e4e9c7d38b565c798ff685da191b002e645e85b98fb
theorem c156_2_0_1 : gSafe mask 38 38 t156_2_0_1 3871 5184 = true := by decide +kernel
noncomputable def t156_2_0 : NCover := .two t156_2_0_0 t156_2_0_1
theorem c156_2_0 : gSafe mask 38 38 t156_2_0 1279 2592 = true := pair c156_2_0_0 c156_2_0_1
noncomputable def t156_2_1 : NCover := tree 0x2aaa93b7989f313e627cc4f989e935b52c0e580da05934f
theorem c156_2_1 : gSafe mask 38 38 t156_2_1 2575 2592 = true := by decide +kernel
noncomputable def t156_2 : NCover := .two t156_2_0 t156_2_1
theorem c156_2 : gSafe mask 38 38 t156_2 1279 1296 = true := pair c156_2_0 c156_2_1
noncomputable def t156 : NCover := .three t156_0 t156_1 t156_2
theorem c156 : gSafe mask 38 38 t156 415 432 = true := triple c156_0 c156_1 c156_2
end CollatzConjecture.TriplingClockTwoNineKernelInterval
