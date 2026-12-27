import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t49_0 : NCover := tree 0x661eee3ddc7bbb00ef246e03bd87458e8b1d1700ef01de8e932476a8e8b01de03bc7bbc8f77491bb00efa01de03bc91980ef01de03bc745d2122f002e48ac7bb92232446488ea2446488d244e3ddc91192232446488d1eeea3a2c07780ef
theorem c49_0 : gSafe mask 38 38 t49_0 39 144 = true := by decide +kernel
noncomputable def t49_1_0 : NCover := tree 0xc3dde1eee3ddc7bb8f77
theorem c49_1_0 : gSafe mask 38 38 t49_1_0 87 288 = true := by decide +kernel
noncomputable def t49_1_1_0 : NCover := tree 0x1587458e8b1d16c3a4c7498e939a24ae495e24f6495c92b925724aec49ce893b927324e649cc939849bc00b926b1f1ea3e3d492d8f871f0e495e24bf125fa24bf4499c92f925f24be497c92f925f24be497e24be498c92fc48dc91b9237
theorem c49_1_1_0 : gSafe mask 38 38 t49_1_1_0 231 864 = true := by decide +kernel
noncomputable def t49_1_1_1 : NCover := tree 0x3125356248f1247248f124f248e491e2496491c9238e931d1648dd246ea3a4e891fc48fc91f9243247e48fe247e48fe247e48fe247f123f247e48fc91f8e8b
theorem c49_1_1_1 : gSafe mask 38 38 t49_1_1_1 519 864 = true := by decide +kernel
noncomputable def t49_1_1_2 : NCover := tree 0x5587498e931d275128724fe4a1c941927f547bdc4a5c94bd1297894b9297a11864a5c94b9297252e4a5c94b9297509498017251e4a2c945a3e3d47c3925b1f0eaa496c7c38f871f1eb1297894b9297252e4a5c7bda4a2d09498017251e4a2e1d163a2c745c48dc91b9237
theorem c49_1_1_2 : gSafe mask 38 38 t49_1_1_2 807 864 = true := by decide +kernel
noncomputable def t49_1_1 : NCover := .three t49_1_1_0 t49_1_1_1 t49_1_1_2
theorem c49_1_1 : gSafe mask 38 38 t49_1_1 231 288 = true := triple c49_1_1_0 c49_1_1_1 c49_1_1_2
noncomputable def t49_1 : NCover := .two t49_1_0 t49_1_1
theorem c49_1 : gSafe mask 38 38 t49_1 87 144 = true := pair c49_1_0 c49_1_1
noncomputable def t49_2_0_0_0 : NCover := tree 0xc3a2c745c3a2c7458e8b
theorem c49_2_0_0_0 : gSafe mask 38 38 t49_2_0_0_0 135 1152 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_0 : NCover := tree 0x8e93
theorem c49_2_0_0_1_0_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_0 711 20736 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_0_0_0 : NCover := tree 0x2a4a2d09498017251e4c5d1ef6929b4971a92df5496792d3495da92bf496192c7259692d725b6a4a9d2556a92af25664abc95b84a8c00b929f
theorem c49_2_0_0_1_0_0_1_0_0_0_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0_0_0 11079 3359232 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_0_0_1 : NCover := tree 0xca3ded253692e3509518017253ea92b75255e4acc95792ab254eaaa92c3258e4afc96592bb496992cf496b92db25be928b498b84a4c00b928f04a58f772636aa4b8d5496b92db5259e4b4d4965a92c725864afc95d92df5254e92ab495ba4abd255e4acc2546005c94f929b1ef6a1293002e4a3c98b928b
theorem c49_2_0_0_1_0_0_1_0_0_0_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0_0_1 1130823 3359232 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_0_0_2 : NCover := tree 0x84c7c00b8017
theorem c49_2_0_0_1_0_0_1_0_0_0_0_2 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0_0_2 2250567 3359232 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_0_0 : NCover := .three t49_2_0_0_1_0_0_1_0_0_0_0_0 t49_2_0_0_1_0_0_1_0_0_0_0_1 t49_2_0_0_1_0_0_1_0_0_0_0_2
theorem c49_2_0_0_1_0_0_1_0_0_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0_0 11079 1119744 = true := triple c49_2_0_0_1_0_0_1_0_0_0_0_0 c49_2_0_0_1_0_0_1_0_0_0_0_1 c49_2_0_0_1_0_0_1_0_0_0_0_2
noncomputable def t49_2_0_0_1_0_0_1_0_0_0_1 : NCover := tree 0x9323
theorem c49_2_0_0_1_0_0_1_0_0_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0_1 570951 1119744 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_0 : NCover := .two t49_2_0_0_1_0_0_1_0_0_0_0 t49_2_0_0_1_0_0_1_0_0_0_1
theorem c49_2_0_0_1_0_0_1_0_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_0 11079 559872 = true := pair c49_2_0_0_1_0_0_1_0_0_0_0 c49_2_0_0_1_0_0_1_0_0_0_1
noncomputable def t49_2_0_0_1_0_0_1_0_0_1 : NCover := tree 0x19084f04272646109c2138427
theorem c49_2_0_0_1_0_0_1_0_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_1 197703 559872 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0_2 : NCover := tree 0x2a3e3c99584c9c217842b
theorem c49_2_0_0_1_0_0_1_0_0_2 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0_2 384327 559872 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_0 : NCover := .three t49_2_0_0_1_0_0_1_0_0_0 t49_2_0_0_1_0_0_1_0_0_1 t49_2_0_0_1_0_0_1_0_0_2
theorem c49_2_0_0_1_0_0_1_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_0 11079 186624 = true := triple c49_2_0_0_1_0_0_1_0_0_0 c49_2_0_0_1_0_0_1_0_0_1 c49_2_0_0_1_0_0_1_0_0_2
noncomputable def t49_2_0_0_1_0_0_1_0_1 : NCover := tree 0xc4cbc211c4ccc997932f
theorem c49_2_0_0_1_0_0_1_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_1 73287 186624 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0_2 : NCover := tree 0xa932b1f1ea3ded4971aa92ab5255e92af25664adc95384a8c00b929f5496d92d75259e4b4d2576a4afd258e4b0c96592df2536a4c5c2526005c947928b
theorem c49_2_0_0_1_0_0_1_0_2 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0_2 135495 186624 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_0 : NCover := .three t49_2_0_0_1_0_0_1_0_0 t49_2_0_0_1_0_0_1_0_1 t49_2_0_0_1_0_0_1_0_2
theorem c49_2_0_0_1_0_0_1_0 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_0 11079 62208 = true := triple c49_2_0_0_1_0_0_1_0_0 c49_2_0_0_1_0_0_1_0_1 c49_2_0_0_1_0_0_1_0_2
noncomputable def t49_2_0_0_1_0_0_1_1 : NCover := tree 0x6899bc4cdd266ea4b9c7c38f8f266e4cdc99bc24ac99b9337
theorem c49_2_0_0_1_0_0_1_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_1 31815 62208 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1_2 : NCover := tree 0x651f1e8f8725ce4cec00dc006e2676006c00d801b
theorem c49_2_0_0_1_0_0_1_2 : gSafe mask 38 38 t49_2_0_0_1_0_0_1_2 52551 62208 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_0_1 : NCover := .three t49_2_0_0_1_0_0_1_0 t49_2_0_0_1_0_0_1_1 t49_2_0_0_1_0_0_1_2
theorem c49_2_0_0_1_0_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_0_1 11079 20736 = true := triple c49_2_0_0_1_0_0_1_0 c49_2_0_0_1_0_0_1_1 c49_2_0_0_1_0_0_1_2
noncomputable def t49_2_0_0_1_0_0 : NCover := .two t49_2_0_0_1_0_0_0 t49_2_0_0_1_0_0_1
theorem c49_2_0_0_1_0_0 : gSafe mask 38 38 t49_2_0_0_1_0_0 711 10368 = true := pair c49_2_0_0_1_0_0_0 c49_2_0_0_1_0_0_1
noncomputable def t49_2_0_0_1_0_1 : NCover := tree 0xa3a4e80a1933f80a18143267e4cfe267ea3e3d1f0e4b9c99f933f
theorem c49_2_0_0_1_0_1 : gSafe mask 38 38 t49_2_0_0_1_0_1 4167 10368 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0_2 : NCover := tree 0x6a11d68e9341fda8f8725ce3e3c475934b11d68e9355253692e3525bea92cf25a6aa4b0c96392bf25964aed25b64b5d09518017253ea4aad4957a4acc95792b7254e3ded498b84a4c00b928f2516a3e1c9738f8f68268e005c8df93432687134309a38017237e4d0c9a18e93
theorem c49_2_0_0_1_0_2 : gSafe mask 38 38 t49_2_0_0_1_0_2 7623 10368 = true := by decide +kernel
noncomputable def t49_2_0_0_1_0 : NCover := .three t49_2_0_0_1_0_0 t49_2_0_0_1_0_1 t49_2_0_0_1_0_2
theorem c49_2_0_0_1_0 : gSafe mask 38 38 t49_2_0_0_1_0 711 3456 = true := triple c49_2_0_0_1_0_0 c49_2_0_0_1_0_1 c49_2_0_0_1_0_2
noncomputable def t49_2_0_0_1_1 : NCover := tree 0x2c3a4c7498e939525ce3e1c7c7aa92e3525bea4b6c96ba92d3259ea4b2d496392c3257e4aed5495ba92b3255e4abc95592a709518017253e4a6c7bda4a2d09498017251e4a2d52516928b09498017251e8f7b554953a4aad256e92af495992af09518017253eaa4b3c969a4aed495fa4b0c96392cb496b92db25be4b8c94da12eb002e49ac7c7d12ef25df12ef097b8017237e4bbe25de4bcc97792ef
theorem c49_2_0_0_1_1 : gSafe mask 38 38 t49_2_0_0_1_1 1863 3456 = true := by decide +kernel
noncomputable def t49_2_0_0_1_2 : NCover := tree 0xaa3e3d1f0e4b9d6494da4b8c989aa92df5495daa4b1c96192bf259692d3259e92db25aea4a9d495ba4abd255e4acc95584a8c00b929f25c64a6e625364a6c94db12e325c64b8e01498017002e0293002e005c0526005c00bd1303260713032606a09ac971929b8981d130b494da130f002e005c971930b26164c2c985c4c1c9819303494da4bfc9718f7b5251704a4c00b928f09498017251e12fb002e4a3c9458e93
theorem c49_2_0_0_1_2 : gSafe mask 38 38 t49_2_0_0_1_2 3015 3456 = true := by decide +kernel
noncomputable def t49_2_0_0_1 : NCover := .three t49_2_0_0_1_0 t49_2_0_0_1_1 t49_2_0_0_1_2
theorem c49_2_0_0_1 : gSafe mask 38 38 t49_2_0_0_1 711 1152 = true := triple c49_2_0_0_1_0 c49_2_0_0_1_1 c49_2_0_0_1_2
noncomputable def t49_2_0_0 : NCover := .two t49_2_0_0_0 t49_2_0_0_1
theorem c49_2_0_0 : gSafe mask 38 38 t49_2_0_0 135 576 = true := pair c49_2_0_0_0 c49_2_0_0_1
noncomputable def t49_2_0_1 : NCover := tree 0x35448dc91b9343246e48dc91b92379474bc48dd6246e4bbc9778ec78977923725de4bbd625df12ef246e4bbc91b8f73a25de48dc97792ef246e48dc91b9237
theorem c49_2_0_1 : gSafe mask 38 38 t49_2_0_1 423 576 = true := by decide +kernel
noncomputable def t49_2_0 : NCover := .two t49_2_0_0 t49_2_0_1
theorem c49_2_0 : gSafe mask 38 38 t49_2_0 135 288 = true := pair c49_2_0_0 c49_2_0_1
noncomputable def t49_2_1 : NCover := tree 0x8f77
theorem c49_2_1 : gSafe mask 38 38 t49_2_1 279 288 = true := by decide +kernel
noncomputable def t49_2 : NCover := .two t49_2_0 t49_2_1
theorem c49_2 : gSafe mask 38 38 t49_2 135 144 = true := pair c49_2_0 c49_2_1
noncomputable def t49 : NCover := .three t49_0 t49_1 t49_2
theorem c49 : gSafe mask 38 38 t49 39 48 = true := triple c49_0 c49_1 c49_2
noncomputable def t103_0 : NCover := tree 0x991f
theorem c103_0 : gSafe mask 38 38 t103_0 1375 10368 = true := by decide +kernel
noncomputable def t103_1_0_0_0_0 : NCover := tree 0x354d13da2bb44f9a29b44f689ed13d9a25b4476887343f6876d0dc631d342b6866d0ae6856d0bda15b42b66681f340fa681ed03e681ed03da13b40f681ed03da07ab4235a0fb41b682f340f681f3413681ed03da07cd03e9a07b40f681ed03da07d340f681ed04da07b40f
theorem c103_1_0_0_0_0 : gSafe mask 38 38 t103_1_0_0_0_0 6559 248832 = true := by decide +kernel
noncomputable def t103_1_0_0_0_1 : NCover := tree 0x154c75aad1fd6906d1fd68f6d1dd68e6d1bcc79aab46b68ce3463002ed17d33f80bcc005b45b
theorem c103_1_0_0_0_1 : gSafe mask 38 38 t103_1_0_0_0_1 130975 248832 = true := by decide +kernel
noncomputable def t103_1_0_0_0 : NCover := .two t103_1_0_0_0_0 t103_1_0_0_0_1
theorem c103_1_0_0_0 : gSafe mask 38 38 t103_1_0_0_0 6559 124416 = true := pair c103_1_0_0_0_0 c103_1_0_0_0_1
noncomputable def t103_1_0_0_1 : NCover := tree 0xd062f690e18bc317c18bc317c436c317862f
theorem c103_1_0_0_1 : gSafe mask 38 38 t103_1_0_0_1 48031 124416 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_0 : NCover := tree 0x155007b417682ead07da0db423
theorem c103_1_0_0_2_0_0_0 : gSafe mask 38 38 t103_1_0_0_2_0_0_0 89503 995328 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_1_0_0 : NCover := tree 0xab4b35a57b4ab5a53aad28da4fb49b43f8e000da4bd34936927349367e6d24da47b48b
theorem c103_1_0_0_2_0_0_1_0_0 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_0_0 587167 3981312 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_1_0_1_0 : NCover := tree 0x5556a0ed40cc37b4ff569f734f39a7bb4f369e6d3cd4c4fb4ef69d6aad39ea69970d33c00b801769a70c5f1a6b8017002e06e70006d36d9f9b4df1a638017002ed23da71cd38da47cd37ea18be06e70006d36c69ae005c00bb4d31a678017002ed32d9f98d31c00b8017469863a1da5fb4bb5a5bb4b7
theorem c103_1_0_0_2_0_0_1_0_1_0 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_0_1_0 2577823 7962624 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_1_0_1_1 : NCover := tree 0x1555a9bb434c7002e005da6fd34d31a678017002f0c5f0373800369b634d7002e005da65b3f369c6d23da99ad4bc241681ada95ad49da91b51f56a2ed45d5a8db51769a87b50f6a26d43da87b50b
theorem c103_1_0_0_2_0_0_1_0_1_1 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_0_1_1 6559135 7962624 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_1_0_1 : NCover := .two t103_1_0_0_2_0_0_1_0_1_0 t103_1_0_0_2_0_0_1_0_1_1
theorem c103_1_0_0_2_0_0_1_0_1 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_0_1 2577823 3981312 = true := pair c103_1_0_0_2_0_0_1_0_1_0 c103_1_0_0_2_0_0_1_0_1_1
noncomputable def t103_1_0_0_2_0_0_1_0 : NCover := .two t103_1_0_0_2_0_0_1_0_0 t103_1_0_0_2_0_0_1_0_1
theorem c103_1_0_0_2_0_0_1_0 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_0 587167 1990656 = true := pair c103_1_0_0_2_0_0_1_0_0 c103_1_0_0_2_0_0_1_0_1
noncomputable def t103_1_0_0_2_0_0_1_1 : NCover := tree 0x556af6ad5dd6ae6d5bdab5ab5676ac6d57d5aadb5575aa9ad53d56a963547002ed50da9fb53b
theorem c103_1_0_0_2_0_0_1_1 : gSafe mask 38 38 t103_1_0_0_2_0_0_1_1 1582495 1990656 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0_0_1 : NCover := .two t103_1_0_0_2_0_0_1_0 t103_1_0_0_2_0_0_1_1
theorem c103_1_0_0_2_0_0_1 : gSafe mask 38 38 t103_1_0_0_2_0_0_1 587167 995328 = true := pair c103_1_0_0_2_0_0_1_0 c103_1_0_0_2_0_0_1_1
noncomputable def t103_1_0_0_2_0_0 : NCover := .two t103_1_0_0_2_0_0_0 t103_1_0_0_2_0_0_1
theorem c103_1_0_0_2_0_0 : gSafe mask 38 38 t103_1_0_0_2_0_0 89503 497664 = true := pair c103_1_0_0_2_0_0_0 c103_1_0_0_2_0_0_1
noncomputable def t103_1_0_0_2_0_1 : NCover := tree 0x155ac5a613d308eb5875ac1832bc00bb57f4c2998574c939923
theorem c103_1_0_0_2_0_1 : gSafe mask 38 38 t103_1_0_0_2_0_1 338335 497664 = true := by decide +kernel
noncomputable def t103_1_0_0_2_0 : NCover := .two t103_1_0_0_2_0_0 t103_1_0_0_2_0_1
theorem c103_1_0_0_2_0 : gSafe mask 38 38 t103_1_0_0_2_0 89503 248832 = true := pair c103_1_0_0_2_0_0 c103_1_0_0_2_0_1
noncomputable def t103_1_0_0_2_1 : NCover := tree 0x554cfe3463002ed17e0179800b68b700bcc005b45b0179800b68b700bcc005b45b0179800b68b700bcc005b45b0179800b68b72b58f5339a66f533da6770179800b68b602f30016d16c05e6002da2da63cd31d6ad1bda39aad1fda41b47f5a3bb47b
theorem c103_1_0_0_2_1 : gSafe mask 38 38 t103_1_0_0_2_1 213919 248832 = true := by decide +kernel
noncomputable def t103_1_0_0_2 : NCover := .two t103_1_0_0_2_0 t103_1_0_0_2_1
theorem c103_1_0_0_2 : gSafe mask 38 38 t103_1_0_0_2 89503 124416 = true := pair c103_1_0_0_2_0 c103_1_0_0_2_1
noncomputable def t103_1_0_0 : NCover := .three t103_1_0_0_0 t103_1_0_0_1 t103_1_0_0_2
theorem c103_1_0_0 : gSafe mask 38 38 t103_1_0_0 6559 41472 = true := triple c103_1_0_0_0 c103_1_0_0_1 c103_1_0_0_2
noncomputable def t103_1_0_1_0_0 : NCover := tree 0x2ad68d42ba6005dacfb59b5acbb5935349a68f
theorem c103_1_0_1_0_0 : gSafe mask 38 38 t103_1_0_1_0_0 27295 165888 = true := by decide +kernel
noncomputable def t103_1_0_1_0_1_0 : NCover := tree 0x556c36aab60f6c2ead84db07b60f5b05b607621b6ad80d56bceb5ff46bf610bdafbad7cd6bded7adaf3ad79daf1ab5df5aeda868ddae5b5c71aeb842f6b9ea35d3085ed73c346ed72dae3868ddae5b5c75ae1b5bf9addb5b7681ed6cdad7b5ab421ce005dad3a68b
theorem c103_1_0_1_0_1_0 : gSafe mask 38 38 t103_1_0_1_0_1_0 110239 331776 = true := by decide +kernel
noncomputable def t103_1_0_1_0_1_1_0 : NCover := tree 0x15b11b61f
theorem c103_1_0_1_0_1_1_0 : gSafe mask 38 38 t103_1_0_1_0_1_1_0 276127 663552 = true := by decide +kernel
noncomputable def t103_1_0_1_0_1_1_1 : NCover := tree 0xaadb6e9a47b66f9a6f8d31c00b801799f9b66b55b6bab6d35b67ab6cb1b6380036d86dafd46d7610bdafbab6b75b59adabd1b55b6a76d46da7d5b4db6976d26da3db45ab677556d0eda0db3fb67b6ceed9ce681f0d91c00b801718c6d92dadb90db621b7366fa67e6d9ad56cce897bc00bb6636cbe03f3002ed96d465c6005db29ad95c65c6005db29b64f69be34c7002e005da47d364b1b238017002e318dadbb40f6c86a363f002e005d55b1db6371b198017002e362f002e005db15b627
theorem c103_1_0_1_0_1_1_1 : gSafe mask 38 38 t103_1_0_1_0_1_1_1 607903 663552 = true := by decide +kernel
noncomputable def t103_1_0_1_0_1_1 : NCover := .two t103_1_0_1_0_1_1_0 t103_1_0_1_0_1_1_1
theorem c103_1_0_1_0_1_1 : gSafe mask 38 38 t103_1_0_1_0_1_1 276127 331776 = true := pair c103_1_0_1_0_1_1_0 c103_1_0_1_0_1_1_1
noncomputable def t103_1_0_1_0_1 : NCover := .two t103_1_0_1_0_1_0 t103_1_0_1_0_1_1
theorem c103_1_0_1_0_1 : gSafe mask 38 38 t103_1_0_1_0_1 110239 165888 = true := pair c103_1_0_1_0_1_0 c103_1_0_1_0_1_1
noncomputable def t103_1_0_1_0 : NCover := .two t103_1_0_1_0_0 t103_1_0_1_0_1
theorem c103_1_0_1_0 : gSafe mask 38 38 t103_1_0_1_0 27295 82944 = true := pair c103_1_0_1_0_0 c103_1_0_1_0_1
noncomputable def t103_1_0_1_1_0 : NCover := tree 0x56e4eaadc8db8fadc6d5b8bb7136e26b70f5b85aaadc1db81adbfdb7db6f756de6dbbdb75adb9db71b6df
theorem c103_1_0_1_1_0 : gSafe mask 38 38 t103_1_0_1_1_0 68767 165888 = true := by decide +kernel
noncomputable def t103_1_0_1_1_1 : NCover := tree 0x556e76dcde9b93b7279b93d3727a18bedc9db93b7276e4edc9db93b7276e4eb7335b99b72f6e4eb37278317b7279b93862f0c5f4dc9e6e4f37276e4f37276e4f372718bedc9db93b7276e4edc9e9b93b7279b93b7279b93b727a6e4f0c5f6e4edc9db93b7276e4edc9e8317862f6e4e18bdb93b72b
theorem c103_1_0_1_1_1 : gSafe mask 38 38 t103_1_0_1_1_1 151711 165888 = true := by decide +kernel
noncomputable def t103_1_0_1_1 : NCover := .two t103_1_0_1_1_0 t103_1_0_1_1_1
theorem c103_1_0_1_1 : gSafe mask 38 38 t103_1_0_1_1 68767 82944 = true := pair c103_1_0_1_1_0 c103_1_0_1_1_1
noncomputable def t103_1_0_1 : NCover := .two t103_1_0_1_0 t103_1_0_1_1
theorem c103_1_0_1 : gSafe mask 38 38 t103_1_0_1 27295 41472 = true := pair c103_1_0_1_0 c103_1_0_1_1
noncomputable def t103_1_0 : NCover := .two t103_1_0_0 t103_1_0_1
theorem c103_1_0 : gSafe mask 38 38 t103_1_0 6559 20736 = true := pair c103_1_0_0 c103_1_0_1
noncomputable def t103_1_1_0_0 : NCover := tree 0xc18be886d862f0c5e18bc317c18be0c5e18bdb9f862f
theorem c103_1_1_0_0 : gSafe mask 38 38 t103_1_1_0_0 16927 124416 = true := by decide +kernel
noncomputable def t103_1_1_0_1_0 : NCover := tree 0xa98ffaa6eaf0c5f6eaedd5dbabb7576eaedd5dbabb7576eaf37439ba1d37435ba9add1d6e9664cdba1b7436e86dd0e9ba1cdd0dba1cdd0dba1add3d4c99b74b6e8edd0dba1b743
theorem c103_1_1_0_1_0 : gSafe mask 38 38 t103_1_1_0_1_0 58399 373248 = true := by decide +kernel
noncomputable def t103_1_1_0_1_1 : NCover := tree 0x1556e9664cdba38dd8dbafb75b5bab98ff
theorem c103_1_1_0_1_1 : gSafe mask 38 38 t103_1_1_0_1_1 182815 373248 = true := by decide +kernel
noncomputable def t103_1_1_0_1_2 : NCover := tree 0xcadd5cc7fa8646c00b99176ee637636ebedd6e86f0ede0dbbf8de1dbc1b77f1bc3b7836efeadd5cc7fa37636ebedd6d6ee6191b002e645e9bbbb777a6eeeddde6eef377b6eeeddddbbbb7776eeeadd5cc7fa8646c00b99176ee637636ebedd6c6ede000da6dcdd9e6ecedd9dbb3d37679bb3d376b6ecedd9dbb3b7676ecedd9dbb3b767
theorem c103_1_1_0_1_2 : gSafe mask 38 38 t103_1_1_0_1_2 307231 373248 = true := by decide +kernel
noncomputable def t103_1_1_0_1 : NCover := .three t103_1_1_0_1_0 t103_1_1_0_1_1 t103_1_1_0_1_2
theorem c103_1_1_0_1 : gSafe mask 38 38 t103_1_1_0_1 58399 124416 = true := triple c103_1_1_0_1_0 c103_1_1_0_1_1 c103_1_1_0_1_2
noncomputable def t103_1_1_0_2 : NCover := tree 0x155ba3a64cdba5c37936f2ede2e1bc9b7976f16d6dc6f26de5dbc5c37936f1ede2c6ec6dd7dbad8c634c7fb757
theorem c103_1_1_0_2 : gSafe mask 38 38 t103_1_1_0_2 99871 124416 = true := by decide +kernel
noncomputable def t103_1_1_0 : NCover := .three t103_1_1_0_0 t103_1_1_0_1 t103_1_1_0_2
theorem c103_1_1_0 : gSafe mask 38 38 t103_1_1_0 16927 41472 = true := triple c103_1_1_0_0 c103_1_1_0_1 c103_1_1_0_2
noncomputable def t103_1_1_1 : NCover := tree 0x98fb
theorem c103_1_1_1 : gSafe mask 38 38 t103_1_1_1 37663 41472 = true := by decide +kernel
noncomputable def t103_1_1 : NCover := .two t103_1_1_0 t103_1_1_1
theorem c103_1_1 : gSafe mask 38 38 t103_1_1 16927 20736 = true := pair c103_1_1_0 c103_1_1_1
noncomputable def t103_1 : NCover := .two t103_1_0 t103_1_1
theorem c103_1 : gSafe mask 38 38 t103_1 6559 10368 = true := pair c103_1_0 c103_1_1
noncomputable def t103 : NCover := .two t103_0 t103_1
theorem c103 : gSafe mask 38 38 t103 1375 5184 = true := pair c103_0 c103_1
noncomputable def t80_0_0_0_0_0_0 : NCover := tree 0xaaa7afd1fbaa8fcd47de9e2f3c6678ac3c4e788cf0f9ec3a91f3a3e747d68fad1f3c8eee260e8eed1ddd026b47768eed1dda3bba47b68f6e47b68f6e47c68f6d1edd23db47b68f7d1eda3db47b6aa3d747a6a3cf51e5a3c755512da036f47868efd12da25b44bea8a0d143a8a2e01498017002e8eed55455e8aad153a2a3453eaa29745368a4d147aa23b447ea2435123a24b
theorem c80_0_0_0_0_0_0 : gSafe mask 38 38 t80_0_0_0_0_0_0 639 165888 = true := by decide +kernel
noncomputable def t80_0_0_0_0_0_1_0 : NCover := tree 0x2ac911e48a624cf002e005d257a4c35135a26f550effa2773bee89ed49a6d0933c00b80174956914d261a44749966a9e44ff24bf44fe89fd13faa1e273c46787ea48ae931d22ba4c748af4930d261a4c34986930e497f2453925da45348a692de496692bd255a7afe47ee8fde47ee8fdd22b9ec3
theorem c80_0_0_0_0_0_1_0 : gSafe mask 38 38 t80_0_0_0_0_0_1_0 55935 331776 = true := by decide +kernel
noncomputable def t80_0_0_0_0_0_1_1 : NCover := tree 0x2aa3cf51e3a3cb51e9a3d75511fa23b5448e892e9121a243497e890d121aa8a2d5514ba29b45268a3d5151a8a9d455e8aad14fa8a1d141aa25b512da896c06de8f0d1dfa25f
theorem c80_0_0_0_0_0_1_1 : gSafe mask 38 38 t80_0_0_0_0_0_1_1 221823 331776 = true := by decide +kernel
noncomputable def t80_0_0_0_0_0_1 : NCover := .two t80_0_0_0_0_0_1_0 t80_0_0_0_0_0_1_1
theorem c80_0_0_0_0_0_1 : gSafe mask 38 38 t80_0_0_0_0_0_1 55935 165888 = true := pair c80_0_0_0_0_0_1_0 c80_0_0_0_0_0_1_1
noncomputable def t80_0_0_0_0_0_2 : NCover := tree 0xc4c4e26264c4e16762cec989c4c4c989c4c4d21f9313
theorem c80_0_0_0_0_0_2 : gSafe mask 38 38 t80_0_0_0_0_0_2 111231 165888 = true := by decide +kernel
noncomputable def t80_0_0_0_0_0 : NCover := .three t80_0_0_0_0_0_0 t80_0_0_0_0_0_1 t80_0_0_0_0_0_2
theorem c80_0_0_0_0_0 : gSafe mask 38 38 t80_0_0_0_0_0 639 55296 = true := triple c80_0_0_0_0_0_0 c80_0_0_0_0_0_1 c80_0_0_0_0_0_2
noncomputable def t80_0_0_0_0_1_0 : NCover := tree 0x1632ae655ccabca9a8f4d439a8b35266a5d352ea9a8b350e6a3cd49d090ec00b9aaf26264c4c989c243b002e6abc9899313
theorem c80_0_0_0_0_1_0 : gSafe mask 38 38 t80_0_0_0_0_1_0 28287 110592 = true := by decide +kernel
noncomputable def t80_0_0_0_0_1_1 : NCover := tree 0xb4911d9229a4db12678017002f0933c00b801748a6936d26bc0293002e005d1dda40326275131389899313487e4c4c989c4c4e16762cec98993135545be9bbb377e6f0e91fda3fb497e8fed1fd9a9b4d4da9bc3516fa6efcdddd23fb47f748ffd1fda3fb47f68fed1fda3fb
theorem c80_0_0_0_0_1_1 : gSafe mask 38 38 t80_0_0_0_0_1_1 83583 110592 = true := by decide +kernel
noncomputable def t80_0_0_0_0_1 : NCover := .two t80_0_0_0_0_1_0 t80_0_0_0_0_1_1
theorem c80_0_0_0_0_1 : gSafe mask 38 38 t80_0_0_0_0_1 28287 55296 = true := pair c80_0_0_0_0_1_0 c80_0_0_0_0_1_1
noncomputable def t80_0_0_0_0 : NCover := .two t80_0_0_0_0_0 t80_0_0_0_0_1
theorem c80_0_0_0_0 : gSafe mask 38 38 t80_0_0_0_0 639 27648 = true := pair c80_0_0_0_0_0 c80_0_0_0_0_1
noncomputable def t80_0_0_0_1 : NCover := tree 0x6a26271313262690fc989d0b3b26262cec98993132626aa40f349ea68ad345e902d5343e689d4d0f9a23343e686d9203c901d203c8ffe47fe8ffd203a40791ddc901d1dda3bb480e6a0d4d41a929d5251a49f549368925c00ba493491ea48b490ea693e481f2457481e903d207a9a1b5343e9a23343e920d3456c902d205a247f002e91ecd179a2f
theorem c80_0_0_0_1 : gSafe mask 38 38 t80_0_0_0_1 14463 27648 = true := by decide +kernel
noncomputable def t80_0_0_0 : NCover := .two t80_0_0_0_0 t80_0_0_0_1
theorem c80_0_0_0 : gSafe mask 38 38 t80_0_0_0 639 13824 = true := pair c80_0_0_0_0 c80_0_0_0_1
noncomputable def t80_0_0_1 : NCover := tree 0xc658ccb19963
theorem c80_0_0_1 : gSafe mask 38 38 t80_0_0_1 7551 13824 = true := by decide +kernel
noncomputable def t80_0_0 : NCover := .two t80_0_0_0 t80_0_0_1
theorem c80_0_0 : gSafe mask 38 38 t80_0_0 639 6912 = true := pair c80_0_0_0 c80_0_0_1
noncomputable def t80_0_1_0 : NCover := tree 0x16327e64fcc9fb193f327e64fd8c9f993f327eb193f327e64fe482f1313482f13132626905e482e905d209c64fcc9f993f
theorem c80_0_1_0 : gSafe mask 38 38 t80_0_1_0 4095 13824 = true := by decide +kernel
noncomputable def t80_0_1_1_0 : NCover := tree 0x2994b4cd7aa99cb54cd999b70ee58017002e672d339e9dcf0ee58017002e99e343b96005c00ba1dcb002e005ccefaa99f70cff801733f6a9a0b341e682cd03a67ac33e6005ccf799e7
theorem c80_0_1_1_0 : gSafe mask 38 38 t80_0_1_1_0 11007 41472 = true := by decide +kernel
noncomputable def t80_0_1_1_1 : NCover := tree 0x54cd7ad5244f489f491dd23ba44f489e91dd6489e91cd227a19ff002e67eccfba67ac33e6005ccf7c913e48de913e48de91bd227a44f9229a46b9229a45348ce912e9231a46348c6916e48be916d22dc915d223c911d22ba44733cf2a1dcb002e005d0ee58017002e677ccf1aa1dcb002e005cee799cf543b96005c00ba66dccd999cb33972453489e912d223994b
theorem c80_0_1_1_1 : gSafe mask 38 38 t80_0_1_1_1 24831 41472 = true := by decide +kernel
noncomputable def t80_0_1_1_2 : NCover := tree 0xd44c4c59d8b3b26264c4e262713132626994b52626a44333ce66bc9899313
theorem c80_0_1_1_2 : gSafe mask 38 38 t80_0_1_1_2 38655 41472 = true := by decide +kernel
noncomputable def t80_0_1_1 : NCover := .three t80_0_1_1_0 t80_0_1_1_1 t80_0_1_1_2
theorem c80_0_1_1 : gSafe mask 38 38 t80_0_1_1 11007 13824 = true := triple c80_0_1_1_0 c80_0_1_1_1 c80_0_1_1_2
noncomputable def t80_0_1 : NCover := .two t80_0_1_0 t80_0_1_1
theorem c80_0_1 : gSafe mask 38 38 t80_0_1 4095 6912 = true := pair c80_0_1_0 c80_0_1_1
noncomputable def t80_0 : NCover := .two t80_0_0 t80_0_1
theorem c80_0 : gSafe mask 38 38 t80_0 639 3456 = true := pair c80_0_0 c80_0_1
noncomputable def t80_1_0 : NCover := tree 0xc659ccb39967
theorem c80_1_0 : gSafe mask 38 38 t80_1_0 2367 6912 = true := by decide +kernel
noncomputable def t80_1_1_0 : NCover := tree 0x1a2627090dc005a43326264c4d1217801732de4c4d54f9ba7cdcf9d9f3f53e667cbd4f8b9f1353e3e9f2b0f9380173e467c6d4e039c0337fea6ffd3806701d4f9fa7cdd3e767cdd553e561f27002e7c8cf8f9f1b4f899f174f999f2f
theorem c80_1_1_0 : gSafe mask 38 38 t80_1_1_0 5823 13824 = true := by decide +kernel
noncomputable def t80_1_1_1 : NCover := tree 0x163306660ccc1cb2423a47fe909e47fe8ffd1ffa42348472423477723bb4776908d54cc5998f330e907cccba65fd520da1cb334eaa872d20d99a732feb24e749cf24e749ce938d4846937d332ea661d3316663ccc9c4c4e262690ac989a42b
theorem c80_1_1_1 : gSafe mask 38 38 t80_1_1_1 12735 13824 = true := by decide +kernel
noncomputable def t80_1_1 : NCover := .two t80_1_1_0 t80_1_1_1
theorem c80_1_1 : gSafe mask 38 38 t80_1_1 5823 6912 = true := pair c80_1_1_0 c80_1_1_1
noncomputable def t80_1 : NCover := .two t80_1_0 t80_1_1
theorem c80_1 : gSafe mask 38 38 t80_1 2367 3456 = true := pair c80_1_0 c80_1_1
noncomputable def t80 : NCover := .two t80_0 t80_1
theorem c80 : gSafe mask 38 38 t80 639 1728 = true := pair c80_0 c80_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
