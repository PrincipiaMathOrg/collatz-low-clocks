import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t29_0_0_0_0_0 : NCover := tree 0x801f
theorem c29_0_0_0_0_0 : gSafe mask 38 38 t29_0_0_0_0_0 1563 82944 = true := by decide +kernel
noncomputable def t29_0_0_0_0_1_0 : NCover := tree 0x815b
theorem c29_0_0_0_0_1_0 : gSafe mask 38 38 t29_0_0_0_0_1_0 43035 165888 = true := by decide +kernel
noncomputable def t29_0_0_0_0_1_1_0 : NCover := tree 0xc218e10c6218e10c74218c431c218e10d7086310d621ac431886310c6218c431c218e10c6218e10c708638433886310c6218c4318863
theorem c29_0_0_0_0_1_1_0 : gSafe mask 38 38 t29_0_0_0_0_1_1_0 125979 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_0_1_1_1 : NCover := tree 0xd421be10df087710de21bc437886f10de21be10df086f10df086f8437c21bc439886f10de21bc437886f
theorem c29_0_0_0_0_1_1_1 : gSafe mask 38 38 t29_0_0_0_0_1_1_1 291867 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_0_1_1_2 : NCover := tree 0xc21ee10f621ee10f621ee10f7087b843d887b843d887b8441887b10f621ec43dc21ec43dc21ec43dd087b10f621fc43d887b
theorem c29_0_0_0_0_1_1_2 : gSafe mask 38 38 t29_0_0_0_0_1_1_2 457755 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_0_1_1 : NCover := .three t29_0_0_0_0_1_1_0 t29_0_0_0_0_1_1_1 t29_0_0_0_0_1_1_2
theorem c29_0_0_0_0_1_1 : gSafe mask 38 38 t29_0_0_0_0_1_1 125979 165888 = true := triple c29_0_0_0_0_1_1_0 c29_0_0_0_0_1_1_1 c29_0_0_0_0_1_1_2
noncomputable def t29_0_0_0_0_1 : NCover := .two t29_0_0_0_0_1_0 t29_0_0_0_0_1_1
theorem c29_0_0_0_0_1 : gSafe mask 38 38 t29_0_0_0_0_1 43035 82944 = true := pair c29_0_0_0_0_1_0 c29_0_0_0_0_1_1
noncomputable def t29_0_0_0_0 : NCover := .two t29_0_0_0_0_0 t29_0_0_0_0_1
theorem c29_0_0_0_0 : gSafe mask 38 38 t29_0_0_0_0 1563 41472 = true := pair c29_0_0_0_0_0 c29_0_0_0_0_1
noncomputable def t29_0_0_0_1_0 : NCover := tree 0x150127088b10c621bd06c6a036f110e0d9c1b18363
theorem c29_0_0_0_1_0 : gSafe mask 38 38 t29_0_0_0_1_0 22299 82944 = true := by decide +kernel
noncomputable def t29_0_0_0_1_1_0 : NCover := tree 0x8023
theorem c29_0_0_0_1_1_0 : gSafe mask 38 38 t29_0_0_0_1_1_0 63771 165888 = true := by decide +kernel
noncomputable def t29_0_0_0_1_1_1_0 : NCover := tree 0xd088f8447888fa111f088f8447888f8447888f1106223c447888f111e223e111f088f111f088f111f088f10fe223c447888f
theorem c29_0_0_0_1_1_1_0 : gSafe mask 38 38 t29_0_0_0_1_1_1_0 146715 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_1_1_1_1 : NCover := tree 0xc218e10c70863843188638431d086b8431886b10c6218c431886310c6218c431d086310c74218e10c6218c433886310c6218c4318863
theorem c29_0_0_0_1_1_1_1 : gSafe mask 38 38 t29_0_0_0_1_1_1_1 312603 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_1_1_1_2 : NCover := tree 0xd086f10de089b112e224e8437886fa10df087310de21bc437886f10de21bc437886f
theorem c29_0_0_0_1_1_1_2 : gSafe mask 38 38 t29_0_0_0_1_1_1_2 478491 497664 = true := by decide +kernel
noncomputable def t29_0_0_0_1_1_1 : NCover := .three t29_0_0_0_1_1_1_0 t29_0_0_0_1_1_1_1 t29_0_0_0_1_1_1_2
theorem c29_0_0_0_1_1_1 : gSafe mask 38 38 t29_0_0_0_1_1_1 146715 165888 = true := triple c29_0_0_0_1_1_1_0 c29_0_0_0_1_1_1_1 c29_0_0_0_1_1_1_2
noncomputable def t29_0_0_0_1_1 : NCover := .two t29_0_0_0_1_1_0 t29_0_0_0_1_1_1
theorem c29_0_0_0_1_1 : gSafe mask 38 38 t29_0_0_0_1_1 63771 82944 = true := pair c29_0_0_0_1_1_0 c29_0_0_0_1_1_1
noncomputable def t29_0_0_0_1 : NCover := .two t29_0_0_0_1_0 t29_0_0_0_1_1
theorem c29_0_0_0_1 : gSafe mask 38 38 t29_0_0_0_1 22299 41472 = true := pair c29_0_0_0_1_0 c29_0_0_0_1_1
noncomputable def t29_0_0_0 : NCover := .two t29_0_0_0_0 t29_0_0_0_1
theorem c29_0_0_0 : gSafe mask 38 38 t29_0_0_0 1563 20736 = true := pair c29_0_0_0_0 c29_0_0_0_1
noncomputable def t29_0_0_1_0_0_0 : NCover := tree 0xcb5086fa10e621bc437886f10de21bc437886f10de21bd0277421bc437c21bc437d086f10de21cc437886f10de21be10df086f114621bc437c88a3113e21bc437886f
theorem c29_0_0_1_0_0_0 : gSafe mask 38 38 t29_0_0_1_0_0_0 11931 248832 = true := by decide +kernel
noncomputable def t29_0_0_1_0_0_1 : NCover := tree 0xd08a7a114f08a78453886710ce219c45388a7114e229e114e229e114f08a7845388a7a114f08a7114e21ac45388a7114e229c45388a7
theorem c29_0_0_1_0_0_1 : gSafe mask 38 38 t29_0_0_1_0_0_1 94875 248832 = true := by decide +kernel
noncomputable def t29_0_0_1_0_0_2 : NCover := tree 0x656115708ab115708ab11575422ac44188ab115622ac45588ab115622ac455813ba8455d08ab115708ab844188ab115622ac45588ab115622ac45588ab115622cc455c22ac455d08ab115708ab115708ab115e22ac45588ab
theorem c29_0_0_1_0_0_2 : gSafe mask 38 38 t29_0_0_1_0_0_2 177819 248832 = true := by decide +kernel
noncomputable def t29_0_0_1_0_0 : NCover := .three t29_0_0_1_0_0_0 t29_0_0_1_0_0_1 t29_0_0_1_0_0_2
theorem c29_0_0_1_0_0 : gSafe mask 38 38 t29_0_0_1_0_0 11931 82944 = true := triple c29_0_0_1_0_0_0 c29_0_0_1_0_0_1 c29_0_0_1_0_0_2
noncomputable def t29_0_0_1_0_1 : NCover := tree 0x2a1ecc01b802b
theorem c29_0_0_1_0_1 : gSafe mask 38 38 t29_0_0_1_0_1 53403 82944 = true := by decide +kernel
noncomputable def t29_0_0_1_0 : NCover := .two t29_0_0_1_0_0 t29_0_0_1_0_1
theorem c29_0_0_1_0 : gSafe mask 38 38 t29_0_0_1_0 11931 41472 = true := pair c29_0_0_1_0_0 c29_0_0_1_0_1
noncomputable def t29_0_0_1_1 : NCover := tree 0x803f
theorem c29_0_0_1_1 : gSafe mask 38 38 t29_0_0_1_1 32667 41472 = true := by decide +kernel
noncomputable def t29_0_0_1 : NCover := .two t29_0_0_1_0 t29_0_0_1_1
theorem c29_0_0_1 : gSafe mask 38 38 t29_0_0_1 11931 20736 = true := pair c29_0_0_1_0 c29_0_0_1_1
noncomputable def t29_0_0 : NCover := .two t29_0_0_0 t29_0_0_1
theorem c29_0_0 : gSafe mask 38 38 t29_0_0 1563 10368 = true := pair c29_0_0_0 c29_0_0_1
noncomputable def t29_0_1 : NCover := tree 0x500d6a018d5501e600ef002e03ac01de005c07580f75008f80170236045d50226043c085a041d0077801701d6010301fe03ec0fde1fac07daa013d00a6a8133c00b8017026d84d709a6807fc00b801740f9a07dc0fd81ef50086011c025a015e10df086310c7086310c6218d4071a037c06d80e7
theorem c29_0_1 : gSafe mask 38 38 t29_0_1 6747 10368 = true := by decide +kernel
noncomputable def t29_0 : NCover := .two t29_0_0 t29_0_1
theorem c29_0 : gSafe mask 38 38 t29_0 1563 5184 = true := pair c29_0_0 c29_0_1
noncomputable def t29_1_0 : NCover := tree 0x806f
theorem c29_1_0 : gSafe mask 38 38 t29_1_0 4155 10368 = true := by decide +kernel
noncomputable def t29_1_1_0 : NCover := tree 0xc026c04d809b
theorem c29_1_1_0 : gSafe mask 38 38 t29_1_1_0 9339 20736 = true := by decide +kernel
noncomputable def t29_1_1_1_0_0 : NCover := tree 0x886f
theorem c29_1_1_1_0_0 : gSafe mask 38 38 t29_1_1_1_0_0 19707 124416 = true := by decide +kernel
noncomputable def t29_1_1_1_0_1 : NCover := tree 0x8a07
theorem c29_1_1_1_0_1 : gSafe mask 38 38 t29_1_1_1_0_1 61179 124416 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_0 : NCover := tree 0x684adaaa255c4a9894f04a58003128eaa250d4127e002c49da0937002e005c1266005c00b82e7505ee80bcc00b82ef125e0bed5504958017124e0923002e005d5048f80031236245c489890f016b8017044e8242c00b801754483a890311fe23ec11ee005c00b823cc00b8017058e02dd5018e82ff6047788eb11cf08e311be236c46ba234c46788cb017e231e846188c3118608bf002e005c45d88b7
theorem c29_1_1_1_0_2_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_0 102651 1119744 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_1 : NCover := tree 0x8257c00b8017
theorem c29_1_1_1_0_2_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_1 475899 1119744 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_0 : NCover := tree 0xaa253d12a6255c1296000c4a3aa0b1d5411ee005c00ba241d447f890311f608f3002e005c1216005c00baa89134123e000c48d8917121e8248c00b801704958017124e02d7002e089d5504998017002e0937002e005c127e002c49d82e7128682fb50179801705de24bc17b80b7
theorem c29_1_1_1_0_2_0_2_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_0 849147 2239488 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_0 : NCover := tree 0x88cb
theorem c29_1_1_1_0_2_0_2_1_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_0 1968891 8957952 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_0 : NCover := tree 0x144b38963
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_0 6447867 286654464 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_0 : NCover := tree 0x896b
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_0 149775099 859963392 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_1 : NCover := tree 0xc27cc13de005c00bc09eb002e005d5134689a751386271d5136689ab04a58017135e26dd137e26ed512fea260d04c7898b130e264c1336005c4cba825dc001897312de25ec4cfa272d13ce89cf513be278d44e989d713b6a89e7544f189df44eda275c4e989cf1396aa89c71386a26fc4dda26dd13668252c00b89af1356269c4d1a267d504cd8017132ea264c131e262c4c3898312fe897b412ee000c4b9896f
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_1 436429563 859963392 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_2 : NCover := tree 0x2a89a344d3aa26ec4dfaa26ac1296005c4d789b3136e89c3138ea897f544c98263c4c589871306099b002e265d412ee000c4b9896f12f6267d139689e75513ae274c4eda278c4ef89cf
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_2 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_2 723084027 859963392 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1 : NCover := .three t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_0 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_1 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_2
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1 149775099 286654464 = true := triple c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_0 c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_1 c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1_2
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0 : NCover := .two t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_0 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0 6447867 143327232 = true := pair c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_0 c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0_1
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0_1 : NCover := tree 0x144fd89f7
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_1 78111483 143327232 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_0 : NCover := .two t29_1_1_1_0_2_0_2_1_0_1_0_0_0_0 t29_1_1_1_0_2_0_2_1_0_1_0_0_0_1
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_0 6447867 71663616 = true := pair c29_1_1_1_0_2_0_2_1_0_1_0_0_0_0 c29_1_1_1_0_2_0_2_1_0_1_0_0_0_1
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0_1 : NCover := tree 0x1446788d3
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0_1 42279675 71663616 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_0 : NCover := .two t29_1_1_1_0_2_0_2_1_0_1_0_0_0 t29_1_1_1_0_2_0_2_1_0_1_0_0_1
theorem c29_1_1_1_0_2_0_2_1_0_1_0_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_0 6447867 35831808 = true := pair c29_1_1_1_0_2_0_2_1_0_1_0_0_0 c29_1_1_1_0_2_0_2_1_0_1_0_0_1
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0_1 : NCover := tree 0x82ff
theorem c29_1_1_1_0_2_0_2_1_0_1_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0_1 24363771 35831808 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_0 : NCover := .two t29_1_1_1_0_2_0_2_1_0_1_0_0 t29_1_1_1_0_2_0_2_1_0_1_0_1
theorem c29_1_1_1_0_2_0_2_1_0_1_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_0 6447867 17915904 = true := pair c29_1_1_1_0_2_0_2_1_0_1_0_0 c29_1_1_1_0_2_0_2_1_0_1_0_1
noncomputable def t29_1_1_1_0_2_0_2_1_0_1_1 : NCover := tree 0x80c7
theorem c29_1_1_1_0_2_0_2_1_0_1_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1_1 15405819 17915904 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1_0_1 : NCover := .two t29_1_1_1_0_2_0_2_1_0_1_0 t29_1_1_1_0_2_0_2_1_0_1_1
theorem c29_1_1_1_0_2_0_2_1_0_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0_1 6447867 8957952 = true := pair c29_1_1_1_0_2_0_2_1_0_1_0 c29_1_1_1_0_2_0_2_1_0_1_1
noncomputable def t29_1_1_1_0_2_0_2_1_0 : NCover := .two t29_1_1_1_0_2_0_2_1_0_0 t29_1_1_1_0_2_0_2_1_0_1
theorem c29_1_1_1_0_2_0_2_1_0 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_0 1968891 4478976 = true := pair c29_1_1_1_0_2_0_2_1_0_0 c29_1_1_1_0_2_0_2_1_0_1
noncomputable def t29_1_1_1_0_2_0_2_1_1 : NCover := tree 0x80bf
theorem c29_1_1_1_0_2_0_2_1_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1_1 4208379 4478976 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_0_2_1 : NCover := .two t29_1_1_1_0_2_0_2_1_0 t29_1_1_1_0_2_0_2_1_1
theorem c29_1_1_1_0_2_0_2_1 : gSafe mask 38 38 t29_1_1_1_0_2_0_2_1 1968891 2239488 = true := pair c29_1_1_1_0_2_0_2_1_0 c29_1_1_1_0_2_0_2_1_1
noncomputable def t29_1_1_1_0_2_0_2 : NCover := .two t29_1_1_1_0_2_0_2_0 t29_1_1_1_0_2_0_2_1
theorem c29_1_1_1_0_2_0_2 : gSafe mask 38 38 t29_1_1_1_0_2_0_2 849147 1119744 = true := pair c29_1_1_1_0_2_0_2_0 c29_1_1_1_0_2_0_2_1
noncomputable def t29_1_1_1_0_2_0 : NCover := .three t29_1_1_1_0_2_0_0 t29_1_1_1_0_2_0_1 t29_1_1_1_0_2_0_2
theorem c29_1_1_1_0_2_0 : gSafe mask 38 38 t29_1_1_1_0_2_0 102651 373248 = true := triple c29_1_1_1_0_2_0_0 c29_1_1_1_0_2_0_1 c29_1_1_1_0_2_0_2
noncomputable def t29_1_1_1_0_2_1 : NCover := tree 0x89ff
theorem c29_1_1_1_0_2_1 : gSafe mask 38 38 t29_1_1_1_0_2_1 227067 373248 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2_2 : NCover := tree 0x8a03
theorem c29_1_1_1_0_2_2 : gSafe mask 38 38 t29_1_1_1_0_2_2 351483 373248 = true := by decide +kernel
noncomputable def t29_1_1_1_0_2 : NCover := .three t29_1_1_1_0_2_0 t29_1_1_1_0_2_1 t29_1_1_1_0_2_2
theorem c29_1_1_1_0_2 : gSafe mask 38 38 t29_1_1_1_0_2 102651 124416 = true := triple c29_1_1_1_0_2_0 c29_1_1_1_0_2_1 c29_1_1_1_0_2_2
noncomputable def t29_1_1_1_0 : NCover := .three t29_1_1_1_0_0 t29_1_1_1_0_1 t29_1_1_1_0_2
theorem c29_1_1_1_0 : gSafe mask 38 38 t29_1_1_1_0 19707 41472 = true := triple c29_1_1_1_0_0 c29_1_1_1_0_1 c29_1_1_1_0_2
noncomputable def t29_1_1_1_1 : NCover := tree 0x580416005c103a020b002e081d0bb6177c0416005c103c028c05180a3
theorem c29_1_1_1_1 : gSafe mask 38 38 t29_1_1_1_1 40443 41472 = true := by decide +kernel
noncomputable def t29_1_1_1 : NCover := .two t29_1_1_1_0 t29_1_1_1_1
theorem c29_1_1_1 : gSafe mask 38 38 t29_1_1_1 19707 20736 = true := pair c29_1_1_1_0 c29_1_1_1_1
noncomputable def t29_1_1 : NCover := .two t29_1_1_0 t29_1_1_1
theorem c29_1_1 : gSafe mask 38 38 t29_1_1 9339 10368 = true := pair c29_1_1_0 c29_1_1_1
noncomputable def t29_1 : NCover := .two t29_1_0 t29_1_1
theorem c29_1 : gSafe mask 38 38 t29_1 4155 5184 = true := pair c29_1_0 c29_1_1
noncomputable def t29 : NCover := .two t29_0 t29_1
theorem c29 : gSafe mask 38 38 t29 1563 2592 = true := pair c29_0 c29_1
noncomputable def t113_0 : NCover := tree 0x991f
theorem c113_0 : gSafe mask 38 38 t113_0 3679 10368 = true := by decide +kernel
noncomputable def t113_1_0_0_0_0 : NCover := tree 0x154d269a3d56b3615d3002ed67dd0bb5a3
theorem c113_1_0_0_0_0 : gSafe mask 38 38 t113_1_0_0_0_0 8863 165888 = true := by decide +kernel
noncomputable def t113_1_0_0_0_1 : NCover := tree 0x2aab5af57536ab60f6c26d83d6c2ed83c7bfef7edefbba17742ebdf3742f53def5ef7b9d35ce9bdef556db6e6cd5d4fc3e7def5bde76c86f78dce9ae74c67db3ddf9eefbddf19c73ddf7bbf3ddf7bbef77dce9d0c9b1936326d7bb6e74d73a6ad89d1b1f8017002eb62b46c5e005c00ba3633002e005d6c6ed8ed5b6db9b367baf4f6bded5bdb37ba6f73dec5b643
theorem c113_1_0_0_0_1 : gSafe mask 38 38 t113_1_0_0_0_1 91807 165888 = true := by decide +kernel
noncomputable def t113_1_0_0_0 : NCover := .two t113_1_0_0_0_0 t113_1_0_0_0_1
theorem c113_1_0_0_0 : gSafe mask 38 38 t113_1_0_0_0 8863 82944 = true := pair c113_1_0_0_0_0 c113_1_0_0_0_1
noncomputable def t113_1_0_0_1_0 : NCover := tree 0x5555b89adc4db8bb71b5b91b71f6572f6adbdd5b83b7035b7db6ff56ddedbcdb75b97f81f4e005c00bbddf9eefbddf19c6aab6f36ddedbad56df6dbfd6e06dc1db7bb97b72fedc3dcb9abab75755eeaadd59bab7
theorem c113_1_0_0_1_0 : gSafe mask 38 38 t113_1_0_0_1_0 50335 165888 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_0_0 : NCover := tree 0xcadccd6e66dcbd6e76f83e7c1633edf03d3e037bdef80def7cf7bdf01bdef
theorem c113_1_0_0_1_1_0_0 : gSafe mask 38 38 t113_1_0_0_1_1_0_0 133279 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_0_1 : NCover := tree 0xd4327c64d8c9b19370c9b1936327d56e66dcbdb99af76db9dd3dd77c4f3dd77baef89e9ee7cf88dee7bdcf7c474f6cdf0fbdb37b5f2be1b6e76b7335b97b73355b97b7336e66bdab6e76f6ae9ee9bdd37c2ef74df0bd3e137b16f62df09bd8b
theorem c113_1_0_0_1_1_0_1 : gSafe mask 38 38 t113_1_0_0_1_1_0_1 465055 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_0_2 : NCover := tree 0xcf77e7bbf3ddf7bbef77deefc338deefbddf
theorem c113_1_0_0_1_1_0_2 : gSafe mask 38 38 t113_1_0_0_1_1_0_2 796831 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_0 : NCover := .three t113_1_0_0_1_1_0_0 t113_1_0_0_1_1_0_1 t113_1_0_0_1_1_0_2
theorem c113_1_0_0_1_1_0 : gSafe mask 38 38 t113_1_0_0_1_1_0 133279 331776 = true := triple c113_1_0_0_1_1_0_0 c113_1_0_0_1_1_0_1 c113_1_0_0_1_1_0_2
noncomputable def t113_1_0_0_1_1_1_0 : NCover := tree 0x169eef8ce37bbf3ddf9eefbddf7bbef77deefb72b
theorem c113_1_0_0_1_1_1_0 : gSafe mask 38 38 t113_1_0_0_1_1_1_0 299167 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_1_1 : NCover := tree 0x6867dbe077c173def9f01bdef7bdf3e037c06f7bd6e56af8ec7c6e005df19d02ffdf17be2b05ffbe2f7c560bff7c5ef8ac17fef8bdf1582ffdf17be2b
theorem c113_1_0_0_1_1_1_1 : gSafe mask 38 38 t113_1_0_0_1_1_1_1 630943 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_1_2 : NCover := tree 0x2caf8ec7c6e005df1982ffdf17be2ba1936326c64f8c9b864f8c9b19374f84e7b16f62df09bd8ba7ba73e177ba6f74df0bcbe3f05ffbe2f7c56f6be7b6682ffdf17be2b7c7ef87d05ffbe2f7c573dcf7b9f3dcf1ee58017002ef73e7baf3e277baef75df13b72b
theorem c113_1_0_0_1_1_1_2 : gSafe mask 38 38 t113_1_0_0_1_1_1_2 962719 995328 = true := by decide +kernel
noncomputable def t113_1_0_0_1_1_1 : NCover := .three t113_1_0_0_1_1_1_0 t113_1_0_0_1_1_1_1 t113_1_0_0_1_1_1_2
theorem c113_1_0_0_1_1_1 : gSafe mask 38 38 t113_1_0_0_1_1_1 299167 331776 = true := triple c113_1_0_0_1_1_1_0 c113_1_0_0_1_1_1_1 c113_1_0_0_1_1_1_2
noncomputable def t113_1_0_0_1_1 : NCover := .two t113_1_0_0_1_1_0 t113_1_0_0_1_1_1
theorem c113_1_0_0_1_1 : gSafe mask 38 38 t113_1_0_0_1_1 133279 165888 = true := pair c113_1_0_0_1_1_0 c113_1_0_0_1_1_1
noncomputable def t113_1_0_0_1 : NCover := .two t113_1_0_0_1_0 t113_1_0_0_1_1
theorem c113_1_0_0_1 : gSafe mask 38 38 t113_1_0_0_1 50335 82944 = true := pair c113_1_0_0_1_0 c113_1_0_0_1_1
noncomputable def t113_1_0_0 : NCover := .two t113_1_0_0_0 t113_1_0_0_1
theorem c113_1_0_0 : gSafe mask 38 38 t113_1_0_0 8863 41472 = true := pair c113_1_0_0_0 c113_1_0_0_1
noncomputable def t113_1_0_1_0 : NCover := tree 0x5a7bdf3e4719f633edf23af90c05e6002da2dcf77c1f4e005c00b83e9c00b80174c79aad1bda39aeb2dd6798eb
theorem c113_1_0_1_0 : gSafe mask 38 38 t113_1_0_1_0 29599 82944 = true := by decide +kernel
noncomputable def t113_1_0_1_1_0 : NCover := tree 0x557586aeb1d2a1a00f5683ef98da11cc83e9c00b80177cb6f77e7bbef77c671d3ddf19c6f77e7bbef97deefbddfa7bb6f76e7bb6f76deedd3dd37b9f3db37b5ef6adec5bdd761936326c64da326df2dcf92e7caef92e7caef94df27d3e4b7c96f92df25be4b
theorem c113_1_0_1_1_0 : gSafe mask 38 38 t113_1_0_1_1_0 71071 165888 = true := by decide +kernel
noncomputable def t113_1_0_1_1_1_0 : NCover := tree 0x14c919927
theorem c113_1_0_1_1_1_0 : gSafe mask 38 38 t113_1_0_1_1_1_0 154015 331776 = true := by decide +kernel
noncomputable def t113_1_0_1_1_1_1_0 : NCover := tree 0x14c2b9853
theorem c113_1_0_1_1_1_1_0 : gSafe mask 38 38 t113_1_0_1_1_1_1_0 319903 663552 = true := by decide +kernel
noncomputable def t113_1_0_1_1_1_1_1_0 : NCover := tree 0x34f9bdf37bdef81f4e005c00bbddf07d38017002e984f4c23c326deedaaf9adf33d3dd37b9f3db37b5ef6adec5bdd74195e005dabfb583
theorem c113_1_0_1_1_1_1_1_0 : gSafe mask 38 38 t113_1_0_1_1_1_1_1_0 651679 1327104 = true := by decide +kernel
noncomputable def t113_1_0_1_1_1_1_1_1 : NCover := tree 0x69eef83e9c00b801707d38017002f3ddb9eeba9f8b557d86bebf57d76beb79ee9bdcf9ed7bdab7b66facd5f57aafaadf53bea35f4fafa6df4bbe934316afa3df45be8753ef6be834fbfaaf9fe9ed9bdaf7b56f74dee7cf73dee9cf6bded9bdab5f3dcf74e7b56f6bded9bdcf7ceef62c64dcf7bdf39be73
theorem c113_1_0_1_1_1_1_1_1 : gSafe mask 38 38 t113_1_0_1_1_1_1_1_1 1315231 1327104 = true := by decide +kernel
noncomputable def t113_1_0_1_1_1_1_1 : NCover := .two t113_1_0_1_1_1_1_1_0 t113_1_0_1_1_1_1_1_1
theorem c113_1_0_1_1_1_1_1 : gSafe mask 38 38 t113_1_0_1_1_1_1_1 651679 663552 = true := pair c113_1_0_1_1_1_1_1_0 c113_1_0_1_1_1_1_1_1
noncomputable def t113_1_0_1_1_1_1 : NCover := .two t113_1_0_1_1_1_1_0 t113_1_0_1_1_1_1_1
theorem c113_1_0_1_1_1_1 : gSafe mask 38 38 t113_1_0_1_1_1_1 319903 331776 = true := pair c113_1_0_1_1_1_1_0 c113_1_0_1_1_1_1_1
noncomputable def t113_1_0_1_1_1 : NCover := .two t113_1_0_1_1_1_0 t113_1_0_1_1_1_1
theorem c113_1_0_1_1_1 : gSafe mask 38 38 t113_1_0_1_1_1 154015 165888 = true := pair c113_1_0_1_1_1_0 c113_1_0_1_1_1_1
noncomputable def t113_1_0_1_1 : NCover := .two t113_1_0_1_1_0 t113_1_0_1_1_1
theorem c113_1_0_1_1 : gSafe mask 38 38 t113_1_0_1_1 71071 82944 = true := pair c113_1_0_1_1_0 c113_1_0_1_1_1
noncomputable def t113_1_0_1 : NCover := .two t113_1_0_1_0 t113_1_0_1_1
theorem c113_1_0_1 : gSafe mask 38 38 t113_1_0_1 29599 41472 = true := pair c113_1_0_1_0 c113_1_0_1_1
noncomputable def t113_1_0 : NCover := .two t113_1_0_0 t113_1_0_1
theorem c113_1_0 : gSafe mask 38 38 t113_1_0 8863 20736 = true := pair c113_1_0_0 c113_1_0_1
noncomputable def t113_1_1_0 : NCover := tree 0x98fb
theorem c113_1_1_0 : gSafe mask 38 38 t113_1_1_0 19231 41472 = true := by decide +kernel
noncomputable def t113_1_1_1_0_0 : NCover := tree 0xa8fb9df71bedf57db6fb5cc99ab3ecf9ef7becf9f67cf7bdef7cfb4def7bdef7bdf3ecf7d9f3ecf7d9efb3e9f67cfb3df67becf7d9efb3ea7bdf3def7bdefb4def7bdef7d9ef7bdf67b53ecf53a76866d3a7e750def7bdef7d9ea74ed0cda74fcea1becf7246c9f734fb787dac00b9f677bde9f7319f69d1f5f65bec7
theorem c113_1_1_1_0_0 : gSafe mask 38 38 t113_1_1_1_0_0 39967 248832 = true := by decide +kernel
noncomputable def t113_1_1_1_0_1 : NCover := tree 0x154c87990b4c81a640e7dde9d4b4ea39d4b94ea59d473a96f7bdf7598ff
theorem c113_1_1_1_0_1 : gSafe mask 38 38 t113_1_1_1_0_1 164383 248832 = true := by decide +kernel
noncomputable def t113_1_1_1_0 : NCover := .two t113_1_1_1_0_0 t113_1_1_1_0_1
theorem c113_1_1_1_0 : gSafe mask 38 38 t113_1_1_1_0 39967 124416 = true := pair c113_1_1_1_0_0 c113_1_1_1_0_1
noncomputable def t113_1_1_1_1 : NCover := tree 0xd3ddf7bbe338e7bbf3ddf7bbef77deefbddf
theorem c113_1_1_1_1 : gSafe mask 38 38 t113_1_1_1_1 81439 124416 = true := by decide +kernel
noncomputable def t113_1_1_1_2 : NCover := tree 0x1a1f7b80177dfef62e7df6cf6cded7bdab9ed5bdb37b5e3ef7002efbce9eedbddb7bb6f76deedc326c64d8c9b
theorem c113_1_1_1_2 : gSafe mask 38 38 t113_1_1_1_2 122911 124416 = true := by decide +kernel
noncomputable def t113_1_1_1 : NCover := .three t113_1_1_1_0 t113_1_1_1_1 t113_1_1_1_2
theorem c113_1_1_1 : gSafe mask 38 38 t113_1_1_1 39967 41472 = true := triple c113_1_1_1_0 c113_1_1_1_1 c113_1_1_1_2
noncomputable def t113_1_1 : NCover := .two t113_1_1_0 t113_1_1_1
theorem c113_1_1 : gSafe mask 38 38 t113_1_1 19231 20736 = true := pair c113_1_1_0 c113_1_1_1
noncomputable def t113_1 : NCover := .two t113_1_0 t113_1_1
theorem c113_1 : gSafe mask 38 38 t113_1 8863 10368 = true := pair c113_1_0 c113_1_1
noncomputable def t113 : NCover := .two t113_0 t113_1
theorem c113 : gSafe mask 38 38 t113 3679 5184 = true := pair c113_0 c113_1
noncomputable def t135_0_0_0_0 : NCover := tree 0x2ab5128e36fd1b6e36dc4a38db71b6da22898017002f143e34fd46ab8d571aae28bc6ab0b538017002ec6d788a26005c00b85a9c00b80178d5746ab0b538017002e4513002e005d305aad45178d5746ab8d571aac2d4e005c00bb469f8a1f1a7e369ac6cf6367c6cb8d8f1b0d635fac6b7635dc6b7635bc6b38d5ec16a7002e005e8d3f1a7e287c6ab68d57450f8d3f1a7c2d4e005c00bc16a7002e005e355d1a7e287c69f
theorem c135_0_0_0_0 : gSafe mask 38 38 t135_0_0_0_0 124351 3981312 = true := by decide +kernel
noncomputable def t135_0_0_0_1_0 : NCover := tree 0x2ab1c6e38bab1c4e387b1c2d8e0f1c0d8dff1bed637bb1bcd8ddf1bae373c6e3
theorem c135_0_0_0_1_0 : gSafe mask 38 38 t135_0_0_0_1_0 2115007 7962624 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1_0 : NCover := tree 0xaaac16a7002e005e355d143e34fc69f6a34fc50f8d3f1aac2d4e005c00bb05a9c00b80178d57469f8d3f143ea34fc50f8d3e16a7002e005e355d1aac2d4e005c00bd1a7e34fc50fa8d3f143e34f85a9c00b80178d56d1aae8a1f1a7e34f85a9c00b801782d4e005c00bc6aba34fc50f8d3ed450f8d3f1a7e35585a9c00b8017582d4e005c00bd143e34fc69f8d5746ab0b538017002f469f8a1f1a7ea34fc69f8a1e16a7002e005e355d1aac2d4e005c00bc4513002e005e287c69f
theorem c135_0_0_0_1_1_0 : gSafe mask 38 38 t135_0_0_0_1_1_0 6096319 15925248 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1_1 : NCover := tree 0x15568d5616a7002e005e8d3f143e34fad450f8d3f1a7e35585a9c00b80178e3f1c7d82d4e005c00bd1a7e34fc50f8d5746ab0b538017002f450f8d3f1a7da8d3f143e34f85a9c00b80178d56b46aba34fc50f8d3e16a7002e005e38fd469f8a1f1a7e35585a9c00b801782d4e005c00bc6aba34fc69f8a1ed469f8d3f143c2d4e005c00bc6ab68d5616a7002e005e8d3f143e34fd450f8d3f1a7e35585a9c00b8017
theorem c135_0_0_0_1_1_1 : gSafe mask 38 38 t135_0_0_0_1_1_1 14058943 15925248 = true := by decide +kernel
noncomputable def t135_0_0_0_1_1 : NCover := .two t135_0_0_0_1_1_0 t135_0_0_0_1_1_1
theorem c135_0_0_0_1_1 : gSafe mask 38 38 t135_0_0_0_1_1 6096319 7962624 = true := pair c135_0_0_0_1_1_0 c135_0_0_0_1_1_1
noncomputable def t135_0_0_0_1 : NCover := .two t135_0_0_0_1_0 t135_0_0_0_1_1
theorem c135_0_0_0_1 : gSafe mask 38 38 t135_0_0_0_1 2115007 3981312 = true := pair c135_0_0_0_1_0 c135_0_0_0_1_1
noncomputable def t135_0_0_0 : NCover := .two t135_0_0_0_0 t135_0_0_0_1
theorem c135_0_0_0 : gSafe mask 38 38 t135_0_0_0 124351 1990656 = true := pair c135_0_0_0_0 c135_0_0_0_1
noncomputable def t135_0_0_1 : NCover := tree 0x1560b538017002f1aae8a1f1a7e34fd469f8d3f143c2d4e005c00bc6ab68d57469f8a1f1a7c2d4e005c00bc19f563d5aac7a7a35585a9c00b801722898017002eb1e8e3cfac79b8f2f1e4daa355c6ab8d571aae28bd143e34fc69f0b538017002e478f002f1e2d63c3c78363bfb1dfe3bdab1dde3b9c76f63b5c767548ec6002e3afb1d6e3abb1d4e3a7ac74b58e8f1d0c8e7f1cee39bb1ccd6397b1cae393c723
theorem c135_0_0_1 : gSafe mask 38 38 t135_0_0_1 1119679 1990656 = true := by decide +kernel
noncomputable def t135_0_0 : NCover := .two t135_0_0_0 t135_0_0_1
theorem c135_0_0 : gSafe mask 38 38 t135_0_0 124351 995328 = true := pair c135_0_0_0 c135_0_0_1
noncomputable def t135_0_1_0 : NCover := tree 0xaab5143e34fc69f0b538017002f1aae8d57469f8a1f1a7c2d4e005c00bc16a7002e005e8d3f143e34fc6aba3dbd1a7e287c7b70b538017002eb05a9c00b801722898017002f1aae8d5616a7002e005e8d3f143e34fc47b3002f1ebc2d4e005c00b91ecc00bc7af68d5616a7002e005e8a1f1a7e34fd469f8d3f143e35585a9c00b8017
theorem c135_0_1_0 : gSafe mask 38 38 t135_0_1_0 622015 1990656 = true := by decide +kernel
noncomputable def t135_0_1_1 : NCover := tree 0x155a8d5746ab8d571aae28b85a9c00b8017a287c69f8d3ec7e358fbf1f6e3ebc7d358f9f05a9c00b801722898017002f1aaea28bd1aae355c6ab8d57450f8d3f1a7c2d4e005c00baac7cb8f8f1f0e3dfc7bb
theorem c135_0_1_1 : gSafe mask 38 38 t135_0_1_1 1617343 1990656 = true := by decide +kernel
noncomputable def t135_0_1 : NCover := .two t135_0_1_0 t135_0_1_1
theorem c135_0_1 : gSafe mask 38 38 t135_0_1 622015 995328 = true := pair c135_0_1_0 c135_0_1_1
noncomputable def t135_0 : NCover := .two t135_0_0 t135_0_1
theorem c135_0 : gSafe mask 38 38 t135_0 124351 497664 = true := pair c135_0_0 c135_0_1
noncomputable def t135_1_0_0 : NCover := tree 0x169017132c8fee005e3f9ccb200e3e9b480723f7c7eb8fce47ef8fd71f9c8fdf1fae3f3a47ef8fd71f9d90071f4e58fa7200c8b86005dc2fc7fba3ffc7fba3ffc7ff8ff6ab1f2e3e3c7c38f7f1eec8fdf1fae3f3c47ef8fd71f9e8997132c8fdf1fae3f3c4cb
theorem c135_1_0_0 : gSafe mask 38 38 t135_1_0_0 290239 2985984 = true := by decide +kernel
noncomputable def t135_1_0_1_0 : NCover := tree 0xaaab1d0e3a391cfe39dc7378e96484b1257211c9086005e41fa3e37002f20ed548f1e005e3c5ac8379066920bc44bc82b6413b208d9047207d58f26c79b8f2ec79f8f46c81b8f4e131f002f205e3d59204c00bc80f
theorem c135_1_0_1_0 : gSafe mask 38 38 t135_1_0_1_0 1783231 5971968 = true := by decide +kernel
noncomputable def t135_1_0_1_1 : NCover := tree 0x554c16b1b6c9136005e44bc89356357b1afd6359c6b758d771ade35bb1b0d56365c6cf8d9f1b1d5911eb222e443b220d90ff21ed643bb21cd90df21ae433c6d3243184ff90be9216c27fc8576371aab1bbe375c6f38def1b9d638dc7176429ac7138e1eb1c1e381c84f
theorem c135_1_0_1_1 : gSafe mask 38 38 t135_1_0_1_1 4769215 5971968 = true := by decide +kernel
noncomputable def t135_1_0_1 : NCover := .two t135_1_0_1_0 t135_1_0_1_1
theorem c135_1_0_1 : gSafe mask 38 38 t135_1_0_1 1783231 2985984 = true := pair c135_1_0_1_0 c135_1_0_1_1
noncomputable def t135_1_0 : NCover := .two t135_1_0_0 t135_1_0_1
theorem c135_1_0 : gSafe mask 38 38 t135_1_0 290239 1492992 = true := pair c135_1_0_0 c135_1_0_1
noncomputable def t135_1_1 : NCover := tree 0xd44eb89d744eb89d744eb89d744eb89d713ae31dd13ae275d13ae89d7513ae275c63f89d713ae275c4eb
theorem c135_1_1 : gSafe mask 38 38 t135_1_1 787903 1492992 = true := by decide +kernel
noncomputable def t135_1_2 : NCover := tree 0xd5130e261d130e261c4c38987130ea8987190e261c4c38987130e261c4c3
theorem c135_1_2 : gSafe mask 38 38 t135_1_2 1285567 1492992 = true := by decide +kernel
noncomputable def t135_1 : NCover := .three t135_1_0 t135_1_1 t135_1_2
theorem c135_1 : gSafe mask 38 38 t135_1 290239 497664 = true := triple c135_1_0 c135_1_1 c135_1_2
noncomputable def t135_2 : NCover := tree 0xd46378c6f227e44fd18de31bc89f
theorem c135_2 : gSafe mask 38 38 t135_2 456127 497664 = true := by decide +kernel
noncomputable def t135 : NCover := .three t135_0 t135_1 t135_2
theorem c135 : gSafe mask 38 38 t135 124351 165888 = true := triple c135_0 c135_1 c135_2
end CollatzConjecture.TriplingClockTwoNineKernelInterval
