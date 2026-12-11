import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t12_0_0 : NCover := tree 0xac722e3916722e3916114f000662cce45ab08f8e459c8b88bd9c8b3916a327d27ff31c8b22f6722e3916722c8bd9c8b39160ace038e071c0e3ab520bf33de82fd05fa0bf905fc82fcb4da0bf417e82fe0f8e1f1c3e3d0415c001802f8050e000c01780a1c001802f082b8003005e0287000600bd4513aa775576e2f9e33cf19e733de67bccf78415c001802f60a5614ac295d1ed33da71ed33da667bcf69c7b4e28067b4cf699ed3
theorem c12_0_0 : gSafe mask 38 38 t12_0_0 27 3456 = true := by decide +kernel
noncomputable def t12_0_1 : NCover := tree 0x2d19ff8cffc762ccff99ff33fe67fccffac67fccffc67fccff8f2f0386a081b00165e0c157aa22ec050e000c0179d9f433dabd8c6edc047c08f811f
theorem c12_0_1 : gSafe mask 38 38 t12_0_1 1755 3456 = true := by decide +kernel
noncomputable def t12_0 : NCover := .two t12_0_0 t12_0_1
theorem c12_0 : gSafe mask 38 38 t12_0 27 1728 = true := pair c12_0_0 c12_0_1
noncomputable def t12_1 : NCover := tree 0x1601b6036c06dd433ccbcb97972f2e5e5cbcbc5e5cbcbc5e5e2f2eb5fcbcb9797
theorem c12_1 : gSafe mask 38 38 t12_1 891 1728 = true := by decide +kernel
noncomputable def t12 : NCover := .two t12_0 t12_1
theorem c12 : gSafe mask 38 38 t12 27 864 = true := pair c12_0 c12_1
noncomputable def t15 : NCover := tree 0x2b41eec55f8abf855fc2afc55f8517157e2afc06dad0cf7867b8cf70a2e33de0f7633dc67b8cf7023ead117f0f7645fc8bfc45fc8bf9d630a56c01ab000600be3ac62f6c5edc2f6c3dd8bdb43e3c501e280e1eeca03c758ca03940740e3d0f330f763cce1e66114f000670ec7998f33
theorem c15 : gSafe mask 38 38 t15 1179 2592 = true := by decide +kernel
noncomputable def t30_0 : NCover := tree 0xa036d41956000c051b4261b000605bc86fc286c86f90df130d800302de261b000605bc0dd811b
theorem c30_0 : gSafe mask 38 38 t30_0 2427 5184 = true := by decide +kernel
noncomputable def t30_1_0_0 : NCover := tree 0x668f5f97af3d7f1ebf6a867afcf5f81c79038f10df1436437e21bf10df21bf233f21be437c86f90df54159a327d395d4a1cd439866f50e6287d77271c6f5766b14c3df81c7
theorem c30_1_0_0 : gSafe mask 38 38 t30_1_0_0 5019 20736 = true := by decide +kernel
noncomputable def t30_1_0_1_0 : NCover := tree 0x2852b4e07d32d933d86b64d59be1d0f0006000e5687066f5686ad0c50f87bf97dbeaeb8c86fc22f21bf10df886fc437c86fa33f21be437e560899ebf845e9ebf58f5f9ebf34171a0b3d7e7afd8f5f9a0b3d7f1ebf3d7e682d566f9ebf642e96000c001c1133d7e7afe1179ebf
theorem c30_1_0_1_0 : gSafe mask 38 38 t30_1_0_1_0 15387 41472 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0 : NCover := tree 0xa1f1d50d4599231156aaa0c32786b35d6db67b7d11ae910c1b1e000d8b9aab27f559b62b2d5b3da85f7bceac437cf5f8254c003846b1cf580030006c73e83df81d4ce839c4b03a99d07389607533a0e712c0ea6741ce25c07930626673e03c98313339e07930626673c3df81e4c18999cf545e188d3513d7800300063e470006000d886f8254c003846b3d7e361f0006000d0d2e2b9f000614dd05c9800308fea05df18fe198d21188a7
theorem c30_1_0_1_1_0 : gSafe mask 38 38 t30_1_0_1_1_0 36123 82944 = true := by decide +kernel
noncomputable def t30_1_0_1_1_1 : NCover := tree 0x1554ee32fd5197e019f459e36ac65f8cbf
theorem c30_1_0_1_1_1 : gSafe mask 38 38 t30_1_0_1_1_1 77595 82944 = true := by decide +kernel
noncomputable def t30_1_0_1_1 : NCover := .two t30_1_0_1_1_0 t30_1_0_1_1_1
theorem c30_1_0_1_1 : gSafe mask 38 38 t30_1_0_1_1 36123 41472 = true := pair c30_1_0_1_1_0 c30_1_0_1_1_1
noncomputable def t30_1_0_1 : NCover := .two t30_1_0_1_0 t30_1_0_1_1
theorem c30_1_0_1 : gSafe mask 38 38 t30_1_0_1 15387 20736 = true := pair c30_1_0_1_0 c30_1_0_1_1
noncomputable def t30_1_0 : NCover := .two t30_1_0_0 t30_1_0_1
theorem c30_1_0 : gSafe mask 38 38 t30_1_0 5019 10368 = true := pair c30_1_0_0 c30_1_0_1
noncomputable def t30_1_1 : NCover := tree 0x1549f981c35055e5a3e36571b2b21be6cac12a6001c235811f
theorem c30_1_1 : gSafe mask 38 38 t30_1_1 10203 10368 = true := by decide +kernel
noncomputable def t30_1 : NCover := .two t30_1_0 t30_1_1
theorem c30_1 : gSafe mask 38 38 t30_1 5019 5184 = true := pair c30_1_0 c30_1_1
noncomputable def t30 : NCover := .two t30_0 t30_1
theorem c30 : gSafe mask 38 38 t30 2427 2592 = true := pair c30_0 c30_1
noncomputable def t31 : NCover := tree 0x18237aa036d503768986c001816f4151af77a1e4e410c7938f272086046d5687938f272f665ecc793852b602778003005e3c9e1e4e3c9c74da1f1e341f1a0f1e4e3c9c793a071e8aa78f271e4e3c9caa7a047d52f4e2ddb3766196c0e1a82af879392a76254e3c9c79387a7a254e3c9c79392a71e4e01dd00eea410c06da92a7023eaa1f1cd07813bc001802f4bd9852b4aa781c7
theorem c31 : gSafe mask 38 38 t31 411 432 = true := by decide +kernel
noncomputable def t34_0 : NCover := tree 0x8077
theorem c34_0 : gSafe mask 38 38 t34_0 43 864 = true := by decide +kernel
noncomputable def t34_1_0 : NCover := tree 0xad41113000600bc7f58feb1fd63fae87f5c3fac7f5c3fac7f58f1b1fd63fac7f58feb6038e071c0e3d0d931b26b61c6c9cb61c6c98d936a3fb67f6e09c5800301be7f6cfed9fdb3fb71fdb3fb71fdb3fb674ae58967f6cfedc047c08f811f
theorem c34_1_0 : gSafe mask 38 38 t34_1_0 475 1728 = true := by decide +kernel
noncomputable def t34_1_1_0 : NCover := tree 0xc036c06d80db
theorem c34_1_1_0 : gSafe mask 38 38 t34_1_1_0 1339 3456 = true := by decide +kernel
noncomputable def t34_1_1_1_0_0 : NCover := tree 0x2d5136f26de1d4b0006028c145936f8b0184430ea5800301461d4b0006028e3a566c6e3a5674acd8dd42aec55dc2aec55dc2aee15770abb15765bbc55d8abb855db4931576d24d526585c6c40b8e7741538fef51fde0a9d4996867352b9af4f40ddb5f3
theorem c34_1_1_1_0_0 : gSafe mask 38 38 t34_1_1_1_0_0 3067 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0_1 : NCover := tree 0xd008ecb6f93db011d96df27b7008ecb6f93db5253ad7cc0dd9283a011d96df27b6791cf23d0f1b3c8e791cf239e47011d96df27b7008ecb6f93db011d96df27b70df3011d96df27b70df31be6a06edaf9a4a7
theorem c34_1_1_1_0_1 : gSafe mask 38 38 t34_1_1_1_0_1 9979 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0_2 : NCover := tree 0xab24cb4996932da52b9af4f57a7a57380ffabd3d2b9a95cd7a7abd3d2b9a95cd7a7c19cc33986736054e0a9c153c3fbc7f7c3fbe03fe3fbc7f78fef66be6d7cdaf9c06ec0dd81bb
theorem c34_1_1_1_0_2 : gSafe mask 38 38 t34_1_1_1_0_2 16891 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0 : NCover := .three t34_1_1_1_0_0 t34_1_1_1_0_1 t34_1_1_1_0_2
theorem c34_1_1_1_0 : gSafe mask 38 38 t34_1_1_1_0 3067 6912 = true := triple c34_1_1_1_0_0 c34_1_1_1_0_1 c34_1_1_1_0_2
noncomputable def t34_1_1_1_1 : NCover := tree 0xc046c08dc046c08d811b
theorem c34_1_1_1_1 : gSafe mask 38 38 t34_1_1_1_1 6523 6912 = true := by decide +kernel
noncomputable def t34_1_1_1 : NCover := .two t34_1_1_1_0 t34_1_1_1_1
theorem c34_1_1_1 : gSafe mask 38 38 t34_1_1_1 3067 3456 = true := pair c34_1_1_1_0 c34_1_1_1_1
noncomputable def t34_1_1 : NCover := .two t34_1_1_0 t34_1_1_1
theorem c34_1_1 : gSafe mask 38 38 t34_1_1 1339 1728 = true := pair c34_1_1_0 c34_1_1_1
noncomputable def t34_1 : NCover := .two t34_1_0 t34_1_1
theorem c34_1 : gSafe mask 38 38 t34_1 475 864 = true := pair c34_1_0 c34_1_1
noncomputable def t34 : NCover := .two t34_0 t34_1
theorem c34 : gSafe mask 38 38 t34 43 432 = true := pair c34_0 c34_1
noncomputable def t46 : NCover := tree 0x6580e5ab01cb217e072c0efab2ca30396072e03972a170396072c0e5853b31bf01cb0396d01cb80e5c072c0e5c924c0e581cb0396072c0e581cb0256072d80e5a049ca0d81cb807380e701ce01ee0126a072d0396039c03da01ed039680e70396ac039c07380e79024e506c0e581cb80e581cb60396812b368e072d4c6fa7fbc29da76bc0ef807b
theorem c46 : gSafe mask 38 38 t46 55 144 = true := by decide +kernel
noncomputable def t47 : NCover := tree 0x801f
theorem c47 : gSafe mask 38 38 t47 103 144 = true := by decide +kernel
noncomputable def t66_0 : NCover := tree 0xa0b9d41a9aa0bbd0c660f2c279aa809c1e9aa1d30afec439c873d10e721ce2a9c87390e751cda26fc377a86375556b18ba79009c804d009c804d0098aa7402626ce4027201340270aa74026804d009ac83ae41d683ae154e83ad075a0eb135e217e1ad635ae86b58d6b154e35ac6b5ab2c2a6e15362a6c5538a9b549f42a9d2e9a5d34ba6974d22fa45f4435a0f0c31da0baea29762a9cb1f94bb359e52ecc4781ef
theorem c66_0 : gSafe mask 38 38 t66_0 1311 5184 = true := by decide +kernel
noncomputable def t66_1_0 : NCover := tree 0x1591d5a3ab91d5c8eac553a3ab4756b50aa747568ead1d5a3ab47568ead09eeb9dc1ab84bb
theorem c66_1_0 : gSafe mask 38 38 t66_1_0 3903 10368 = true := by decide +kernel
noncomputable def t66_1_1_0 : NCover := tree 0x5569291b48b4a46948d291ac948e4a46d22d291a52356356859e4a46948e4a46948da45d25236916948d291a52359291c948d291b48b4a46192da6916948d291a5234a466b4e4a4725234a46d22d2918737
theorem c66_1_1_0 : gSafe mask 38 38 t66_1_1_0 9087 20736 = true := by decide +kernel
noncomputable def t66_1_1_1 : NCover := tree 0xab26cba154e9b2d365a6cb4d969b2c27f96474b23a9647552c8ea61bcb2396472c8e591cb239647
theorem c66_1_1_1 : gSafe mask 38 38 t66_1_1_1 19455 20736 = true := by decide +kernel
noncomputable def t66_1_1 : NCover := .two t66_1_1_0 t66_1_1_1
theorem c66_1_1 : gSafe mask 38 38 t66_1_1 9087 10368 = true := pair c66_1_1_0 c66_1_1_1
noncomputable def t66_1 : NCover := .two t66_1_0 t66_1_1
theorem c66_1 : gSafe mask 38 38 t66_1 3903 5184 = true := pair c66_1_0 c66_1_1
noncomputable def t66 : NCover := .two t66_0 t66_1
theorem c66 : gSafe mask 38 38 t66 1311 2592 = true := pair c66_0 c66_1
noncomputable def t70 : NCover := tree 0x2a2b4c1738018c0018003
theorem c70 : gSafe mask 38 38 t70 1599 2592 = true := by decide +kernel
noncomputable def t114 : NCover := tree 0xaa912c097aa5af482fa82db2adea0eacbedaa60f55fae8bad19fe7c0d347e155c70980ef
theorem c114 : gSafe mask 38 38 t114 2383 2592 = true := by decide +kernel
noncomputable def t134_0 : NCover := tree 0x656a36f13d54395b85f3706aa9b7d4776b85d552f6852d409a1e35ab6947b3bee1a9b00066ace2df716fba30f65becb7d96fb2df65bee2df716fb8b7d96fb7ece5becb7dd2563a92b1a56394a1a5634ac6958d2b1a5634ac6958e92b1c958e4ac6255d2b1a5634ac6958d2b1addf
theorem c134_0 : gSafe mask 38 38 t134_0 41407 497664 = true := by decide +kernel
noncomputable def t134_1 : NCover := tree 0xd1a678c039a6734ce699e8d339a675a66699cd33c699e98679a6734ce699cd339a67
theorem c134_1 : gSafe mask 38 38 t134_1 207295 497664 = true := by decide +kernel
noncomputable def t134_2 : NCover := tree 0x15a789e487e243ef13c90fb23ef39b6f13cdbfbc4f617e7800b4bcf1cdb17e7800b4bce8fbda8d8200d6a385b354dc1a144f000616bc395aaa1e36a243ea04d409a8135026a04d409a852d4bdaa3bb5c2f26df4dbf49b7d36f921f4dbe9b7d6ada77de28f651ee28f651ee243e51eca3d86a6c0019ab3
theorem c134_2 : gSafe mask 38 38 t134_2 373183 497664 = true := by decide +kernel
noncomputable def t134 : NCover := .three t134_0 t134_1 t134_2
theorem c134 : gSafe mask 38 38 t134 41407 165888 = true := triple c134_0 c134_1 c134_2
noncomputable def t145 : NCover := tree 0x155018947
theorem c145 : gSafe mask 38 38 t145 10495 41472 = true := by decide +kernel
noncomputable def t147 : NCover := tree 0x547d5a3ead2c16aaa582d2c16aa582d2c16a960b4b05a960b52c16a960b52c16960b552c16a582d2c16ab035581aaab03555606aac0d5581c3a0e1d06582c741c582c7418e835606ac0d581ab035606ac0d581ab032c16582cb05960b2c16582cb05960b2c16582cb05960b2c16582cb05960b2c16582cb058fab
theorem c147 : gSafe mask 38 38 t147 31231 124416 = true := by decide +kernel
noncomputable def t157 : NCover := tree 0x800b
theorem c157 : gSafe mask 38 38 t157 47 48 = true := by decide +kernel
noncomputable def t158 : NCover := tree 0x801b
theorem c158 : gSafe mask 38 38 t158 5 4 = true := by decide +kernel
end CollatzConjecture.TriplingDepthFourInterval
