import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t8 : NCover := tree 0x800b
theorem c8 : gSafe mask 38 38 t8 11 48 = true := by decide +kernel
noncomputable def t37 : NCover := tree 0x5a00ee01dc03b8077803b807700ef4a036e6022e045c40b6000c051811b022e045e022e045ea23c6045c08b8117022e045c08b8117022f34045e022e045e022f01175e86045c08b8117022e045d808b81176022e351c08b811b01b6045c08b8117
theorem c37 : gSafe mask 38 38 t37 91 144 = true := by decide +kernel
noncomputable def t44_0 : NCover := tree 0x807b
theorem c44_0 : gSafe mask 38 38 t44_0 151 864 = true := by decide +kernel
noncomputable def t44_1_0 : NCover := tree 0x280e76024e049c093c506ca0d941b
theorem c44_1_0 : gSafe mask 38 38 t44_1_0 583 1728 = true := by decide +kernel
noncomputable def t44_1_1 : NCover := tree 0xab18ef5058e726d4f73a0e4ce49c63bcc77ca172d065a85cb4526172cc7798ef5582e585cb8c7585cb0b96832e31de63bd683e7fad4e4983933dce82c7393701df03be077d8c6f98df31bec14ec29d853b90ee6a463c405cb4fcda7ad3f369eaa43d36760e5d969fad3f969f9b4b5a7e918f6ee6c04ae025604ac095812b8b53aa44703aea0b0d331c5a9e2d4e5a9cb5196a795674e6cfd0586998d03ae911cb5396a7
theorem c44_1_1 : gSafe mask 38 38 t44_1_1 1447 1728 = true := by decide +kernel
noncomputable def t44_1 : NCover := .two t44_1_0 t44_1_1
theorem c44_1 : gSafe mask 38 38 t44_1 583 864 = true := pair c44_1_0 c44_1_1
noncomputable def t44 : NCover := .two t44_0 t44_1
theorem c44 : gSafe mask 38 38 t44 151 432 = true := pair c44_0 c44_1
noncomputable def t45_0_0_0_0 : NCover := tree 0xc04ac095812b
theorem c45_0_0_0_0 : gSafe mask 38 38 t45_0_0_0_0 295 6912 = true := by decide +kernel
noncomputable def t45_0_0_0_1_0_0 : NCover := tree 0x5581c7838f071ec297c52f8a5f98dfb1bf637f2e0de724e639e0466e49dc93c725e034e725ce4bd1c97392f1c975c1bbad7392e725ce4bae0dd68b15962b5697162b8b15a1932c5658acb15b17438ba1c5d0d0c997432e87174356965d0d3d9a11ff0006556d489c0b0c16182c3
theorem c45_0_0_0_1_0_0 : gSafe mask 38 38 t45_0_0_0_1_0_0 3751 27648 = true := by decide +kernel
noncomputable def t45_0_0_0_1_0_1 : NCover := tree 0x16367f46cfcd9f955f367e6cfcd9fcce9d9d3b3a7
theorem c45_0_0_0_1_0_1 : gSafe mask 38 38 t45_0_0_0_1_0_1 17575 27648 = true := by decide +kernel
noncomputable def t45_0_0_0_1_0 : NCover := .two t45_0_0_0_1_0_0 t45_0_0_0_1_0_1
theorem c45_0_0_0_1_0 : gSafe mask 38 38 t45_0_0_0_1_0 3751 13824 = true := pair c45_0_0_0_1_0_0 c45_0_0_0_1_0_1
noncomputable def t45_0_0_0_1_1 : NCover := tree 0x59415f9ee381afe000c0bd9a1f06bf800302f61257000605ec24ae000c0bdc075c0eb81d7
theorem c45_0_0_0_1_1 : gSafe mask 38 38 t45_0_0_0_1_1 10663 13824 = true := by decide +kernel
noncomputable def t45_0_0_0_1 : NCover := .two t45_0_0_0_1_0 t45_0_0_0_1_1
theorem c45_0_0_0_1 : gSafe mask 38 38 t45_0_0_0_1 3751 6912 = true := pair c45_0_0_0_1_0 c45_0_0_0_1_1
noncomputable def t45_0_0_0 : NCover := .two t45_0_0_0_0 t45_0_0_0_1
theorem c45_0_0_0 : gSafe mask 38 38 t45_0_0_0 295 3456 = true := pair c45_0_0_0_0 c45_0_0_0_1
noncomputable def t45_0_0_1 : NCover := tree 0xab053b0a7614ed65a7eb4fd69fb080b1016202e231e463c8c7c1dcc3b987739631bf4637cc6fc637cc6faa0b31be637cc6fa28fe31be637e3dd6637cc6fb4637ce4f98df31be637c3e598df31beac726ce4d9c9b816382c7058eb1ee73dce7b9d81c9839307274724ce49c724ce4997cf3926724d582e585cb0b97229345268a4e0b96172c2e5b05cb0b96172e4196832d065c077c0ef81df
theorem c45_0_0_1 : gSafe mask 38 38 t45_0_0_1 2023 3456 = true := by decide +kernel
noncomputable def t45_0_0 : NCover := .two t45_0_0_0 t45_0_0_1
theorem c45_0_0 : gSafe mask 38 38 t45_0_0 295 1728 = true := pair c45_0_0_0 c45_0_0_1
noncomputable def t45_0_1 : NCover := tree 0x2b0127024e049e2836506ca0dc039c07380e7
theorem c45_0_1 : gSafe mask 38 38 t45_0_1 1159 1728 = true := by decide +kernel
noncomputable def t45_0 : NCover := .two t45_0_0 t45_0_1
theorem c45_0 : gSafe mask 38 38 t45_0 295 864 = true := pair c45_0_0 c45_0_1
noncomputable def t45_1 : NCover := tree 0x807b
theorem c45_1 : gSafe mask 38 38 t45_1 727 864 = true := by decide +kernel
noncomputable def t45 : NCover := .two t45_0 t45_1
theorem c45 : gSafe mask 38 38 t45 295 432 = true := pair c45_0 c45_1
noncomputable def t71_0 : NCover := tree 0x505cea07bcf3ba0d4d4279a125f0006095c177aa18dd442fb1e778f3bc79dc21ee31cc88f9e773cef1e778f3b9e7787019e773cee79dc4d7aaaa4757358dc345d3ad631366a83fa8f3bc414cf3b9e773cee79dcf3bd1e773cef1e773cee380cf3b9e773cee35ad50afe874d50dde26fd1cd90e741e9a027
theorem c71_0 : gSafe mask 38 38 t71_0 2463 5184 = true := by decide +kernel
noncomputable def t71_1_0 : NCover := tree 0xa12ed4f3baa5ef05ee13ed509eeb9de8f3b9e77a3cee414cf3b9e773cee79dea3cee79dc7019e773cee79dcf3b8357
theorem c71_1_0 : gSafe mask 38 38 t71_1_0 5055 10368 = true := by decide +kernel
noncomputable def t71_1_1_0 : NCover := tree 0xaa13fe6fef1e773ceedfdcf3b96474b23a591d52c8ea591d2c8e964730de591cb239647
theorem c71_1_1_0 : gSafe mask 38 38 t71_1_1_0 10239 20736 = true := by decide +kernel
noncomputable def t71_1_1_1_0_0 : NCover := tree 0xd1e77a3cee79dc7019e773cee79dcf3bd1e7788299e773cee79dcf3b9e77
theorem c71_1_1_1_0_0 : gSafe mask 38 38 t71_1_1_1_0_0 20607 82944 = true := by decide +kernel
noncomputable def t71_1_1_1_0_1 : NCover := tree 0x554925a98dc441864b5110ea276d2986ab1b1756b51e778f3b8e033cee79dcf3b9e778f3bd10533cee79dcf3b9e773cee79dd297e989746e78818c0018c3723f66b4da3cee79de8f3b90533cee79dcf3bc79de87019e773cee79dcf3b9e773cee8eafa8f3bb1e773ceec52e635e79dcf3b9e773cee79dcf3bc79dcf3bd1e773cee380cf3b9e77
theorem c71_1_1_1_0_1 : gSafe mask 38 38 t71_1_1_1_0_1 62079 82944 = true := by decide +kernel
noncomputable def t71_1_1_1_0 : NCover := .two t71_1_1_1_0_0 t71_1_1_1_0_1
theorem c71_1_1_1_0 : gSafe mask 38 38 t71_1_1_1_0 20607 41472 = true := pair c71_1_1_1_0_0 c71_1_1_1_0_1
noncomputable def t71_1_1_1_1 : NCover := tree 0x8737
theorem c71_1_1_1_1 : gSafe mask 38 38 t71_1_1_1_1 41343 41472 = true := by decide +kernel
noncomputable def t71_1_1_1 : NCover := .two t71_1_1_1_0 t71_1_1_1_1
theorem c71_1_1_1 : gSafe mask 38 38 t71_1_1_1 20607 20736 = true := pair c71_1_1_1_0 c71_1_1_1_1
noncomputable def t71_1_1 : NCover := .two t71_1_1_0 t71_1_1_1
theorem c71_1_1 : gSafe mask 38 38 t71_1_1 10239 10368 = true := pair c71_1_1_0 c71_1_1_1
noncomputable def t71_1 : NCover := .two t71_1_0 t71_1_1
theorem c71_1 : gSafe mask 38 38 t71_1 5055 5184 = true := pair c71_1_0 c71_1_1
noncomputable def t71 : NCover := .two t71_0 t71_1
theorem c71 : gSafe mask 38 38 t71 2463 2592 = true := pair c71_0 c71_1
noncomputable def t84_0_0 : NCover := tree 0x82e7
theorem c84_0_0 : gSafe mask 38 38 t84_0_0 351 10368 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0_0 : NCover := tree 0x1582bee000c257c15f7000612bc2bee000c257d120f3136483c2bee000c257920f0afb8003095ea9c2b13769c2b4e15a70ad157aa4b431baa26bd5e538ba35733ab1710beaafbad715e7e9d2256a8eff7b56c2177ad6bccb80cea0fd5bdba2e9dd9d89b3
theorem c84_0_1_0_0_0_0 : gSafe mask 38 38 t84_0_1_0_0_0_0 5535 165888 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0_1 : NCover := tree 0x155566d26da4e7c2eda4db49a2b6dc09a697275ea50b598ea39b437789bf42bfa1d3501383d3
theorem c84_0_1_0_0_0_1 : gSafe mask 38 38 t84_0_1_0_0_0_1 88479 165888 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0 : NCover := .two t84_0_1_0_0_0_0 t84_0_1_0_0_0_1
theorem c84_0_1_0_0_0 : gSafe mask 38 38 t84_0_1_0_0_0 5535 82944 = true := pair c84_0_1_0_0_0_0 c84_0_1_0_0_0_1
noncomputable def t84_0_1_0_0_1 : NCover := tree 0x2a102b0006095c17784f3
theorem c84_0_1_0_0_1 : gSafe mask 38 38 t84_0_1_0_0_1 47007 82944 = true := by decide +kernel
noncomputable def t84_0_1_0_0 : NCover := .two t84_0_1_0_0_0 t84_0_1_0_0_1
theorem c84_0_1_0_0 : gSafe mask 38 38 t84_0_1_0_0 5535 41472 = true := pair c84_0_1_0_0_0 c84_0_1_0_0_1
noncomputable def t84_0_1_0_1 : NCover := tree 0x8353
theorem c84_0_1_0_1 : gSafe mask 38 38 t84_0_1_0_1 26271 41472 = true := by decide +kernel
noncomputable def t84_0_1_0 : NCover := .two t84_0_1_0_0 t84_0_1_0_1
theorem c84_0_1_0 : gSafe mask 38 38 t84_0_1_0 5535 20736 = true := pair c84_0_1_0_0 c84_0_1_0_1
noncomputable def t84_0_1_1 : NCover := tree 0x503deaaab872ffea01fb00061b8c5238a47554d1e4edd0dce872d124d80032246491d527a863b078621ad05d6a734c1dfc9d4d3a9d27538907920f4ea6483d3a9a753
theorem c84_0_1_1 : gSafe mask 38 38 t84_0_1_1 15903 20736 = true := by decide +kernel
noncomputable def t84_0_1 : NCover := .two t84_0_1_0 t84_0_1_1
theorem c84_0_1 : gSafe mask 38 38 t84_0_1 5535 10368 = true := pair c84_0_1_0 c84_0_1_1
noncomputable def t84_0 : NCover := .two t84_0_0 t84_0_1
theorem c84_0 : gSafe mask 38 38 t84_0 351 5184 = true := pair c84_0_0 c84_0_1
noncomputable def t84_1_0 : NCover := tree 0x2aa3bf2c8e964754b23a591d2c8f4a32dcabb9570597800300060b2f0006000cb23964750878737
theorem c84_1_0 : gSafe mask 38 38 t84_1_0 2943 10368 = true := by decide +kernel
noncomputable def t84_1_1 : NCover := tree 0x284bb55b57a835b443b835b139684fb417ba5ef55510dea8ab1386e8ac31faacfcbdf97bf2f9bafb75f6ebecd49da93b52784e389c7138f087310e621cd9561990135619918b836706ce61cec39d873ab9dc27b8357
theorem c84_1_1 : gSafe mask 38 38 t84_1_1 8127 10368 = true := by decide +kernel
noncomputable def t84_1 : NCover := .two t84_1_0 t84_1_1
theorem c84_1 : gSafe mask 38 38 t84_1 2943 5184 = true := pair c84_1_0 c84_1_1
noncomputable def t84 : NCover := .two t84_0 t84_1
theorem c84 : gSafe mask 38 38 t84 351 2592 = true := pair c84_0 c84_1
noncomputable def t89_0 : NCover := tree 0xc03bc07780ef
theorem c89_0 : gSafe mask 38 38 t89_0 783 1728 = true := by decide +kernel
noncomputable def t89_1_0_0 : NCover := tree 0x1603ce079c0f3ad41d6f0006000dd45c00bf0006000dd45cea2c939cea2d5d45a0db2d56ea2dbebcc45d88b803fc00180035619f70cfb19f633ec67da23f70006125c2a7ac7ad535686bb344e5aad2d56a854f11fb8003092ea25570006154c35ba97532c865d4d50d76689d4d5b1eb941d196ab480796ab552c7854b201e83a32d572b5756ae33ee5a1dee33ec67d8cfb1deec3bdc67dc3bdc67d8cfb073e0b5c77b8ef7
theorem c89_1_0_0 : gSafe mask 38 38 t89_1_0_0 1647 6912 = true := by decide +kernel
noncomputable def t89_1_0_1 : NCover := tree 0x5a39571cab39561d6f0006000ce55ac33ece559cab619f672ac67da0ede19f633ece55ac72ac67d8cfb8ff99cab19f70cfb3956dcbce55b18f331e6a8653075e446d4327c11ef0006116c23de000c22dc00ff0006000c23de000c22d847bc001845b0a0f013bc001824f02778003049ea55bc16dc04ef0006093c67dc04ef0006093c67d8cfb
theorem c89_1_0_1 : gSafe mask 38 38 t89_1_0_1 5103 6912 = true := by decide +kernel
noncomputable def t89_1_0 : NCover := .two t89_1_0_0 t89_1_0_1
theorem c89_1_0 : gSafe mask 38 38 t89_1_0 1647 3456 = true := pair c89_1_0_0 c89_1_0_1
noncomputable def t89_1_1 : NCover := tree 0xd0cfb540f1a1a3505a672bd63cec964c67d8cfb0d5604bd025ea868c0f1a964d05a71caf19f633ed5550fae150c3eb86ab63ced1caf8e579caf8e579caf50a7e0e6c29f9caf395e72bc169a868c0f1812f4097aa0b4ce57a86ab582a1c150c2a185430a8707d70faf07d70fae1f5e83eb87d70fae1f5c3ebb1e740f1a1a3
theorem c89_1_1 : gSafe mask 38 38 t89_1_1 3375 3456 = true := by decide +kernel
noncomputable def t89_1 : NCover := .two t89_1_0 t89_1_1
theorem c89_1 : gSafe mask 38 38 t89_1 1647 1728 = true := pair c89_1_0 c89_1_1
noncomputable def t89 : NCover := .two t89_0 t89_1
theorem c89 : gSafe mask 38 38 t89 783 864 = true := pair c89_0 c89_1
noncomputable def t127 : NCover := tree 0x2a1cdd459aaa03128eb2b6f56deadbe162e2c5c58baac46dc8db91b79799af335e66d1393272716fb272716fb2df64e4c9c99393660cec19d833c4c9ca23932765b9eb73d6e7c3dcc7b98f7365936b26d64dc345c68b8d17
theorem c127 : gSafe mask 38 38 t127 5119 10368 = true := by decide +kernel
noncomputable def t131 : NCover := tree 0xaaa165d4389d410ff0006166cd339a6729be10ff0006166c21fe000c2cdd2a334ac6958cb7d843fc001859b4a2eb8f3a5466958cb7d9a67581566000c001992b07a380030006a51b400b602ac135b03d1c001800332560ab30006000c00b6029c135a8119c00b8183607a3800300060ab30006000cc958119c00b8183400b63bbc135a3e5c487a0f7e9419aa332df6184b00060bed419d1a6729bf1a6734ce699e54665bee4ac6a8cd2b1a8317c001ad5745278010c005a4737036b7bf417ba5ef
theorem c131 : gSafe mask 38 38 t131 20671 41472 = true := by decide +kernel
noncomputable def t143 : NCover := tree 0x1439ba8b3
theorem c143 : gSafe mask 38 38 t143 127 20736 = true := by decide +kernel
noncomputable def t151 : NCover := tree 0x14173aa82eb55ff230f1d068c3c0f7d4110f0006000e82e4e000c001993f32c610230006000c0c58e5f8cb5d0403137f800300072a2b64ee520e9249a4934926608e423e0b830006000c204e000c001c2c270006000c5316000c001c41fe8c1f8f873c261be30006000e1cfe42bc5846000c0018e8f04f6efcc741abfb
theorem c151 : gSafe mask 38 38 t151 2719 5184 = true := by decide +kernel
noncomputable def t154 : NCover := tree 0x14077ac384c16782cf64167a0b3d059e55bea54167956f059e0b3d3dbc9edd3db81874f6e1bbf00161ddd059ea55bc16782cf5059e82cf2ade0b3d20bea55bc16dc0b3c167abf6d07565f6e8167a25ed6a182cf059f02cf059e0b3d8097812f025f281e34346418c16782cf
theorem c154 : gSafe mask 38 38 t154 559 864 = true := by decide +kernel
end CollatzConjecture.TriplingDepthFourInterval
