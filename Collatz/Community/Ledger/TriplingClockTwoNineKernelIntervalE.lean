import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t155_0 : NCover := tree 0x15626b64d6e26b64d6c9add2d02d2c06581d4b0396036816b40b4b03960352c06581da05ad02d2c06581d6a627cc4f989f4c4f989f313d59f5d313e627cc5f567cf4c4fa627cc5b989f313e62bcb4c5f989f313d27764edda01d317e62fb313d989e93b7989f4c5f98bf317ea627cc4f989f4c4f989f313d9a3934f
theorem c155_0 : gSafe mask 38 38 t155_0 271 864 = true := by decide +kernel
noncomputable def t155_1_0_0_0_0 : NCover := tree 0x19a631cc63a631cc63a759cf579eaf2bfe98c7318e98c7269f98c69d3e631cc63
theorem c155_1_0_0_0_0 : gSafe mask 38 38 t155_1_0_0_0_0 703 13824 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_0_0 : NCover := tree 0x2ab4c7798ef347e9d6731de63bd31de63bacd23833eb3b0e759b349e695b34ebf98ef31de759cc7798ef4c779d6731dd5a63bcb2f98ef4c7798ef3aed6961f31de63bc7bfa63bacb1796273ade63bd31de63bceb3
theorem c155_1_0_0_0_1_0_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_0_0_0 7615 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_0_1 : NCover := tree 0xcc77
theorem c155_1_0_0_0_1_0_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_0_0_1 62911 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_0_2 : NCover := tree 0x2ab31dda63bcc77a661cc7798eecd3f9a76acd3798ee982da63bcc7798ef34cd5a63bcc779a5ecd2b9a4ecd23833eb4d1f98ef31de98ef346e63bb4c7798ee3e37002f20ee98ef31de63baacb3b33172cdd63dbd31de63bcc77668bd31de63bcc7756689d31de687cc7763dfcd0b6683cd03
theorem c155_1_0_0_0_1_0_0_2 : gSafe mask 38 38 t155_1_0_0_0_1_0_0_2 118207 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0_0 : NCover := .three t155_1_0_0_0_1_0_0_0 t155_1_0_0_0_1_0_0_1 t155_1_0_0_0_1_0_0_2
theorem c155_1_0_0_0_1_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_0_0 7615 55296 = true := triple c155_1_0_0_0_1_0_0_0 c155_1_0_0_0_1_0_0_1 c155_1_0_0_0_1_0_0_2
noncomputable def t155_1_0_0_0_1_0_1 : NCover := tree 0x2d319d57096d33fe67fccff7086b4cf399e733ee327accf399ef4cf399df33bd5c1dcceb7056ae0ad99d6e0ed5708733fdc25ccef698f6ad31ee63dcce76671ccdf666dccd7849f31ee98ff31fd99a6cccf6665ccc7
theorem c155_1_0_0_0_1_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_0_1 35263 55296 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_0 : NCover := .two t155_1_0_0_0_1_0_0 t155_1_0_0_0_1_0_1
theorem c155_1_0_0_0_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_0 7615 27648 = true := pair c155_1_0_0_0_1_0_0 c155_1_0_0_0_1_0_1
noncomputable def t155_1_0_0_0_1_1_0 : NCover := tree 0xd4c6798cf4c67a98cf31ce633cc6798cf319d698cf4c6798cf319e633cb73598df2d6e635cc67
theorem c155_1_0_0_0_1_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_0 21439 82944 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_0 : NCover := tree 0x1946f9e005dbe5a6436637cb5b596b73b1e769d3b3e596b73b1e769cecf9d9ececb65adcec7
theorem c155_1_0_0_0_1_1_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_0 49087 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_1_0 : NCover := tree 0xcb73
theorem c155_1_0_0_0_1_1_1_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1_0 132031 331776 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_1_1_0 : NCover := tree 0x354f17a78bcf1b9e2f3c5da789cf139e27380d9c06ab3b9d9e1f36be6d3cd8b407e6005e785acef79ac73bcda9df6b362e9df73bee781b3bbe783cefb5a77dcf039df7362d66a3cd9fa77dceff9df73bee701b380d5677bcd639de73bbd9b173369d9dd73b9ea76dcee39dc73b6e771d4edf9db73b5e76dced7
theorem c155_1_0_0_0_1_1_1_1_1_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1_1_0 297919 995328 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_1_1_1 : NCover := tree 0x5969e7f3cee9e673cfe79fb367e6a3b362e9e6f3cee9e6f3cde799d3c9e793d4f2ba795cf2f9e573cae795cf279e4ea992e791ace07678fcdfb6707ce0b
theorem c155_1_0_0_0_1_1_1_1_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1_1_1 629695 995328 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_1_1_2 : NCover := tree 0x59c06b362d567a9cdef9e9ecdaf9e1f369d6779b358d9ab6cf4b67a3cf4366cfcd47
theorem c155_1_0_0_0_1_1_1_1_1_2 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1_1_2 961471 995328 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_1_1_1 : NCover := .three t155_1_0_0_0_1_1_1_1_1_0 t155_1_0_0_0_1_1_1_1_1_1 t155_1_0_0_0_1_1_1_1_1_2
theorem c155_1_0_0_0_1_1_1_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1_1 297919 331776 = true := triple c155_1_0_0_0_1_1_1_1_1_0 c155_1_0_0_0_1_1_1_1_1_1 c155_1_0_0_0_1_1_1_1_1_2
noncomputable def t155_1_0_0_0_1_1_1_1 : NCover := .two t155_1_0_0_0_1_1_1_1_0 t155_1_0_0_0_1_1_1_1_1
theorem c155_1_0_0_0_1_1_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_1_1 132031 165888 = true := pair c155_1_0_0_0_1_1_1_1_0 c155_1_0_0_0_1_1_1_1_1
noncomputable def t155_1_0_0_0_1_1_1 : NCover := .two t155_1_0_0_0_1_1_1_0 t155_1_0_0_0_1_1_1_1
theorem c155_1_0_0_0_1_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_1 49087 82944 = true := pair c155_1_0_0_0_1_1_1_0 c155_1_0_0_0_1_1_1_1
noncomputable def t155_1_0_0_0_1_1_2_0_0_0_0 : NCover := tree 0x5566cbb365e9987362e6c5b364d9b1f4d8b9987362d66c3cd836998735fe9af735de6b9cd6f5566b5cd6766b1cd5f66add32fe6619355e041cd5366a7cd4b66a3cd43
theorem c155_1_0_0_0_1_1_2_0_0_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0_0_0 76735 1990656 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_0_0_1 : NCover := tree 0x349c5e4e2e9c5e6cdcd9b5569b7736de6d9cdaf9b57369e6c5aacd9b9ab7358e6d1b367e6a3cd9b
theorem c155_1_0_0_0_1_1_2_0_0_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0_0_1 740287 1990656 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_0_0_2 : NCover := tree 0x1599b4eb37de6d7b37cd9bdf37ad66b7b36bd9bcecde366efcddb9b4f375e6c5acd479b3f3368d49ba610be6e7cd5b9ac6b358d9ab7372e6d1c4dc7002f370e6dfcca7
theorem c155_1_0_0_0_1_1_2_0_0_0_2 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0_0_2 1403839 1990656 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_0_0 : NCover := .three t155_1_0_0_0_1_1_2_0_0_0_0 t155_1_0_0_0_1_1_2_0_0_0_1 t155_1_0_0_0_1_1_2_0_0_0_2
theorem c155_1_0_0_0_1_1_2_0_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0_0 76735 663552 = true := triple c155_1_0_0_0_1_1_2_0_0_0_0 c155_1_0_0_0_1_1_2_0_0_0_1 c155_1_0_0_0_1_1_2_0_0_0_2
noncomputable def t155_1_0_0_0_1_1_2_0_0_1 : NCover := tree 0x2ace0f9c16d380e703ce0366ffcdfb5bf1a64b
theorem c155_1_0_0_0_1_1_2_0_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0_1 408511 663552 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0_0 : NCover := .two t155_1_0_0_0_1_1_2_0_0_0 t155_1_0_0_0_1_1_2_0_0_1
theorem c155_1_0_0_0_1_1_2_0_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_0 76735 331776 = true := pair c155_1_0_0_0_1_1_2_0_0_0 c155_1_0_0_0_1_1_2_0_0_1
noncomputable def t155_1_0_0_0_1_1_2_0_1 : NCover := tree 0x2ab4e3396e72dce717c8b35a5b9ce2b96e7229e451ab2dce9c4f2dce5b9b4b739c472dce96e72dce70fac8dba5b9ce1b96e6d2dce5b9ce176471ce13
theorem c155_1_0_0_0_1_1_2_0_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0_1 242623 331776 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2_0 : NCover := .two t155_1_0_0_0_1_1_2_0_0 t155_1_0_0_0_1_1_2_0_1
theorem c155_1_0_0_0_1_1_2_0 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_0 76735 165888 = true := pair c155_1_0_0_0_1_1_2_0_0 c155_1_0_0_0_1_1_2_0_1
noncomputable def t155_1_0_0_0_1_1_2_1 : NCover := tree 0x154c86ace43a635cc6b1be780176f9738fe71dab31be637b075e71bcb5b
theorem c155_1_0_0_0_1_1_2_1 : gSafe mask 38 38 t155_1_0_0_0_1_1_2_1 159679 165888 = true := by decide +kernel
noncomputable def t155_1_0_0_0_1_1_2 : NCover := .two t155_1_0_0_0_1_1_2_0 t155_1_0_0_0_1_1_2_1
theorem c155_1_0_0_0_1_1_2 : gSafe mask 38 38 t155_1_0_0_0_1_1_2 76735 82944 = true := pair c155_1_0_0_0_1_1_2_0 c155_1_0_0_0_1_1_2_1
noncomputable def t155_1_0_0_0_1_1 : NCover := .three t155_1_0_0_0_1_1_0 t155_1_0_0_0_1_1_1 t155_1_0_0_0_1_1_2
theorem c155_1_0_0_0_1_1 : gSafe mask 38 38 t155_1_0_0_0_1_1 21439 27648 = true := triple c155_1_0_0_0_1_1_0 c155_1_0_0_0_1_1_1 c155_1_0_0_0_1_1_2
noncomputable def t155_1_0_0_0_1 : NCover := .two t155_1_0_0_0_1_0 t155_1_0_0_0_1_1
theorem c155_1_0_0_0_1 : gSafe mask 38 38 t155_1_0_0_0_1 7615 13824 = true := pair c155_1_0_0_0_1_0 c155_1_0_0_0_1_1
noncomputable def t155_1_0_0_0 : NCover := .two t155_1_0_0_0_0 t155_1_0_0_0_1
theorem c155_1_0_0_0 : gSafe mask 38 38 t155_1_0_0_0 703 6912 = true := pair c155_1_0_0_0_0 c155_1_0_0_0_1
noncomputable def t155_1_0_0_1 : NCover := tree 0xc659ccb39967
theorem c155_1_0_0_1 : gSafe mask 38 38 t155_1_0_0_1 4159 6912 = true := by decide +kernel
noncomputable def t155_1_0_0 : NCover := .two t155_1_0_0_0 t155_1_0_0_1
theorem c155_1_0_0 : gSafe mask 38 38 t155_1_0_0 703 3456 = true := pair c155_1_0_0_0 c155_1_0_0_1
noncomputable def t155_1_0_1 : NCover := tree 0x16595bdba65764b36966e4e9e966d2cda685dbd5a59b4b36b7bb4ca6b7bf3296a652dbdfb259b4b37259b9d5e966d4ca6deed2cdb4c839d5eceabaa655ccb356753b3a8d9d469a27343f3a7e9d374e97a749d3a3e745ce879d074e7fa73dce779ce739bc9cd6000e733cca7a731ce5fa9cb7395c0416005e5cbce532727944b9c974cbb997f330e723c658ccb19963
theorem c155_1_0_1 : gSafe mask 38 38 t155_1_0_1 2431 3456 = true := by decide +kernel
noncomputable def t155_1_0 : NCover := .two t155_1_0_0 t155_1_0_1
theorem c155_1_0 : gSafe mask 38 38 t155_1_0 703 1728 = true := pair c155_1_0_0 c155_1_0_1
noncomputable def t155_1_1_0_0 : NCover := tree 0x5a31f663ecc7d98fb31f754c879917321e645cc87a7afb327d31ff326d65c798ff993ecc9f4c7fd2e3e64dcb8f
theorem c155_1_1_0_0 : gSafe mask 38 38 t155_1_1_0_0 1567 6912 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_0 : NCover := tree 0xcf5b
theorem c155_1_1_0_1_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_0 5023 62208 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_1 : NCover := tree 0x16a807d00fa01f403e807d402ea017402e805d00b
theorem c155_1_1_0_1_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_1 25759 62208 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_0 : NCover := tree 0x2b30ada53cc27
theorem c155_1_1_0_1_0_2_0_0_0_0_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_0 46495 3981312 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_0 : NCover := tree 0x2ad47d9edeb52759ed73d9e7b1cc3b
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_0 2037151 7962624 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_0 : NCover := tree 0x155552055cf939ee640ab9fdf3dcc81573e4e7b9a902ae7c9cf73a9fd753f9e7f1cfdf9fb73f5e27e98017002f4fcf9f9713f1c001cfc39f7e4fbb002e005e27db801770bf3ecc9f5e005e5cbd3eae7d3cfa3a7cfcf3b27cd80039f2e40ab9f273dce7c7acf8b2055cf879ee640ab9f073dcd69de627e7bfaacf7b2055cf779ee6d41cc37b4ff
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_0 6018463 15925248 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_0 : NCover := tree 0xcc2f
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_0 13981087 31850496 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_0 : NCover := tree 0xd4f9f9e764f9b00073e5ea7edcfd7a7f3cfe39fbf53f2e27dd8017002e4fc700073f0e7dfcfcfa7d993ebc00bcb9727db801770be4fd3002e005e7f5d3e9e7d1cfab
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_0 29906335 63700992 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_0 : NCover := tree 0x8d30c743b4bf
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_0 61756831 127401984 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_0 : NCover := tree 0x1689f36000e7cbcf3b9f3f4fa39f4f3eaea9f9f13f1c001cfc327dd8017002f3efe7e593f4c00b801789f5e005e5cbcfb327db801770bf4fdba7efcfe39fcf3f5e7f5cff3
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_0 125457823 254803968 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_0 : NCover := tree 0x567fda50039fff3dce7fdcff7
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_0 252859807 509607936 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_0 : NCover := tree 0xb54fd7a7efcfe79fc73f6ea7d993ebc00bcb9727db801770be4fd3002e005e89f76005c00b93f1c001cfc39f7f3f3e7e5cfeba7d3cfa39f574f3b27cd80039f2f3e7d54056809ea7d5cfa79f474f3b27cd80039f2f3e7e9fd753f8e7efcfe79fb73f5ea7e5c4fbb002e005c9f8e000e7e1cfbf9f9f13ebc00bcb9727db801770bf3ecc9fa6005c00ba033
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_0 507663775 2038431744 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_1 : NCover := tree 0x538eea80eeaa7f1cfdf9fcf3f6e7ebd4fcba7df93eec00b801727e380039f873f3e27d78017972e4fb7002ee17e7d993f4c00b80179fd74fa39f573e9e9f3f3cec9f36000e7cba043
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_1 1526879647 2038431744 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0 507663775 1019215872 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_1 : NCover := tree 0x29c5f438d6719ce319c6f
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_1 1017271711 1019215872 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1 507663775 509607936 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1 252859807 254803968 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1 125457823 127401984 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1 61756831 63700992 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1 29906335 31850496 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1 13981087 15925248 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1_1 6018463 7962624 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0_1 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_1_0 t155_1_1_0_1_0_2_0_0_0_0_0_1_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0_1 2037151 3981312 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_1_0 c155_1_1_0_1_0_2_0_0_0_0_0_1_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_0 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0_0 t155_1_1_0_1_0_2_0_0_0_0_0_1
theorem c155_1_1_0_1_0_2_0_0_0_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_0 46495 1990656 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0_0 c155_1_1_0_1_0_2_0_0_0_0_0_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_0_1 : NCover := tree 0xcc23
theorem c155_1_1_0_1_0_2_0_0_0_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0_1 1041823 1990656 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0_0 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0_0 t155_1_1_0_1_0_2_0_0_0_0_1
theorem c155_1_1_0_1_0_2_0_0_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_0 46495 995328 = true := pair c155_1_1_0_1_0_2_0_0_0_0_0 c155_1_1_0_1_0_2_0_0_0_0_1
noncomputable def t155_1_1_0_1_0_2_0_0_0_1 : NCover := tree 0xcc3f
theorem c155_1_1_0_1_0_2_0_0_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0_1 544159 995328 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0_0 : NCover := .two t155_1_1_0_1_0_2_0_0_0_0 t155_1_1_0_1_0_2_0_0_0_1
theorem c155_1_1_0_1_0_2_0_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_0 46495 497664 = true := pair c155_1_1_0_1_0_2_0_0_0_0 c155_1_1_0_1_0_2_0_0_0_1
noncomputable def t155_1_1_0_1_0_2_0_0_1 : NCover := tree 0x140c5e005cc2dacc4759886611cc2787e9c0019f9f
theorem c155_1_1_0_1_0_2_0_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0_1 295327 497664 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0_0 : NCover := .two t155_1_1_0_1_0_2_0_0_0 t155_1_1_0_1_0_2_0_0_1
theorem c155_1_1_0_1_0_2_0_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_0 46495 248832 = true := pair c155_1_1_0_1_0_2_0_0_0 c155_1_1_0_1_0_2_0_0_1
noncomputable def t155_1_1_0_1_0_2_0_1 : NCover := tree 0x5405e6002da2da02f30016d16c68c6005da2fcc93
theorem c155_1_1_0_1_0_2_0_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_0_1 170911 248832 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2_0 : NCover := .two t155_1_1_0_1_0_2_0_0 t155_1_1_0_1_0_2_0_1
theorem c155_1_1_0_1_0_2_0 : gSafe mask 38 38 t155_1_1_0_1_0_2_0 46495 124416 = true := pair c155_1_1_0_1_0_2_0_0 c155_1_1_0_1_0_2_0_1
noncomputable def t155_1_1_0_1_0_2_1 : NCover := tree 0xd007
theorem c155_1_1_0_1_0_2_1 : gSafe mask 38 38 t155_1_1_0_1_0_2_1 108703 124416 = true := by decide +kernel
noncomputable def t155_1_1_0_1_0_2 : NCover := .two t155_1_1_0_1_0_2_0 t155_1_1_0_1_0_2_1
theorem c155_1_1_0_1_0_2 : gSafe mask 38 38 t155_1_1_0_1_0_2 46495 62208 = true := pair c155_1_1_0_1_0_2_0 c155_1_1_0_1_0_2_1
noncomputable def t155_1_1_0_1_0 : NCover := .three t155_1_1_0_1_0_0 t155_1_1_0_1_0_1 t155_1_1_0_1_0_2
theorem c155_1_1_0_1_0 : gSafe mask 38 38 t155_1_1_0_1_0 5023 20736 = true := triple c155_1_1_0_1_0_0 c155_1_1_0_1_0_1 c155_1_1_0_1_0_2
noncomputable def t155_1_1_0_1_1 : NCover := tree 0x19a65fccbb99874cc3997f32ee65bd4cb3995f32ae653cca3
theorem c155_1_1_0_1_1 : gSafe mask 38 38 t155_1_1_0_1_1 11935 20736 = true := by decide +kernel
noncomputable def t155_1_1_0_1_2 : NCover := tree 0x14991f325dd6faa8d18c00bb45f0179800b68b602f30016d16e6499323c27fbadf
theorem c155_1_1_0_1_2 : gSafe mask 38 38 t155_1_1_0_1_2 18847 20736 = true := by decide +kernel
noncomputable def t155_1_1_0_1 : NCover := .three t155_1_1_0_1_0 t155_1_1_0_1_1 t155_1_1_0_1_2
theorem c155_1_1_0_1 : gSafe mask 38 38 t155_1_1_0_1 5023 6912 = true := triple c155_1_1_0_1_0 c155_1_1_0_1_1 c155_1_1_0_1_2
noncomputable def t155_1_1_0 : NCover := .two t155_1_1_0_0 t155_1_1_0_1
theorem c155_1_1_0 : gSafe mask 38 38 t155_1_1_0 1567 3456 = true := pair c155_1_1_0_0 c155_1_1_0_1
noncomputable def t155_1_1_1 : NCover := tree 0xc647cc8f991f
theorem c155_1_1_1 : gSafe mask 38 38 t155_1_1_1 3295 3456 = true := by decide +kernel
noncomputable def t155_1_1 : NCover := .two t155_1_1_0 t155_1_1_1
theorem c155_1_1 : gSafe mask 38 38 t155_1_1 1567 1728 = true := pair c155_1_1_0 c155_1_1_1
noncomputable def t155_1 : NCover := .two t155_1_0 t155_1_1
theorem c155_1 : gSafe mask 38 38 t155_1 703 864 = true := pair c155_1_0 c155_1_1
noncomputable def t155 : NCover := .two t155_0 t155_1
theorem c155 : gSafe mask 38 38 t155 271 432 = true := pair c155_0 c155_1
noncomputable def t108_0_0_0 : NCover := tree 0x991f
theorem c108_0_0_0 : gSafe mask 38 38 t108_0_0_0 223 10368 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_0 : NCover := tree 0xc63ecc7d98fb
theorem c108_0_0_1_0_0_0 : gSafe mask 38 38 t108_0_0_1_0_0_0 5407 124416 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_0 : NCover := tree 0x195c8798ff5c8b8d371a6f0d371a6f434dc69ba98ff721e3943727ede2c69b8d37
theorem c108_0_0_1_0_0_1_0 : gSafe mask 38 38 t108_0_0_1_0_0_1_0 67615 373248 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_1 : NCover := tree 0x565049580173a36e4bd723eb9235c95b927969c9db93b7276e4dd7246b92b724ee47d725e092b002e746d41256005ce8db92f55c93b92b7246e47dc99ab92f049580173a36ab92b724ee48dc8fce46dc8bb9174c7fce44dc87b90f
theorem c108_0_0_1_0_0_1_1 : gSafe mask 38 38 t108_0_0_1_0_0_1_1 192031 373248 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_2_0 : NCover := tree 0xab91331feb9175049580173a36e4bd723eb9235c93b92b
theorem c108_0_0_1_0_0_1_2_0 : gSafe mask 38 38 t108_0_0_1_0_0_1_2_0 316447 1119744 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_2_1 : NCover := tree 0x35395772a73957531fee43d72a6e45dca9ab91331feb9175049580173a36e4bd723eae49dc95b92355725e092b002e746d57256e49dc91b91f722ee53d4c7fb91350c8d8017322ee52d55c93b92b7246e47d725e092b002e746d5ca3b9174c7fb913
theorem c108_0_0_1_0_0_1_2_1 : gSafe mask 38 38 t108_0_0_1_0_0_1_2_1 689695 1119744 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_2_2 : NCover := tree 0x6a1caf801772b6a350dc8ba63fdc898e57c00bb95b872be005dcadb96772c6395f002ee56d55c97824ac00b9d1b5c8fae48d7256e49dc8ba63fdc89ab91331feaae48d724ee4adc8fae4bc1256005ce8db917
theorem c108_0_0_1_0_0_1_2_2 : gSafe mask 38 38 t108_0_0_1_0_0_1_2_2 1062943 1119744 = true := by decide +kernel
noncomputable def t108_0_0_1_0_0_1_2 : NCover := .three t108_0_0_1_0_0_1_2_0 t108_0_0_1_0_0_1_2_1 t108_0_0_1_0_0_1_2_2
theorem c108_0_0_1_0_0_1_2 : gSafe mask 38 38 t108_0_0_1_0_0_1_2 316447 373248 = true := triple c108_0_0_1_0_0_1_2_0 c108_0_0_1_0_0_1_2_1 c108_0_0_1_0_0_1_2_2
noncomputable def t108_0_0_1_0_0_1 : NCover := .three t108_0_0_1_0_0_1_0 t108_0_0_1_0_0_1_1 t108_0_0_1_0_0_1_2
theorem c108_0_0_1_0_0_1 : gSafe mask 38 38 t108_0_0_1_0_0_1 67615 124416 = true := triple c108_0_0_1_0_0_1_0 c108_0_0_1_0_0_1_1 c108_0_0_1_0_0_1_2
noncomputable def t108_0_0_1_0_0 : NCover := .two t108_0_0_1_0_0_0 t108_0_0_1_0_0_1
theorem c108_0_0_1_0_0 : gSafe mask 38 38 t108_0_0_1_0_0 5407 62208 = true := pair c108_0_0_1_0_0_0 c108_0_0_1_0_0_1
noncomputable def t108_0_0_1_0_1_0 : NCover := tree 0x155731ee5bdcc58e61c00bb9835556e1eb97f5cbdab6eb5b77b6f355b7fb6fb5b81b7076deee5ddcb9b96f72deb96f5cb5b96b
theorem c108_0_0_1_0_1_0 : gSafe mask 38 38 t108_0_0_1_0_1_0 36511 186624 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_0 : NCover := tree 0x1557326e64dcb7ae5bd72deab70f5cbfaadbdd5b7fb6fb5b83b70356de6dbbdb75b97b72eee5cd1cc380177306ae63dcb7b98b
theorem c108_0_0_1_0_1_1_0 : gSafe mask 38 38 t108_0_0_1_0_1_1_0 98719 559872 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_1_0_0 : NCover := tree 0x19ccfb39337336e4ce7266e4cdccbb933
theorem c108_0_0_1_0_1_1_1_0_0 : gSafe mask 38 38 t108_0_0_1_0_1_1_1_0_0 285343 3359232 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_1_0_1 : NCover := tree 0x655cd3b9a772deb96f5cd1b96f957356e5bdcb7ae5bd7356e6ae9cd5b9af7356e6adcd7b9ab5cd3b9a3
theorem c108_0_0_1_0_1_1_1_0_1 : gSafe mask 38 38 t108_0_0_1_0_1_1_1_0_1 1405087 3359232 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_1_0_2 : NCover := tree 0xaae5bd5cbbaae5ed5b7bab6ff6df6b7036e0eb6eb5b77b6f372fedc3dcb9b96f5cb7b39b7726f4e6edce38e70c4a5b9bf739ee72d73a6ab643a739ee72e738e39c31296e6fdcddb9b7726eb6db7366b62746c7e005c00bad8ad56c6ed8ec6c66005c00b8d8bc00b8017
theorem c108_0_0_1_0_1_1_1_0_2 : gSafe mask 38 38 t108_0_0_1_0_1_1_1_0_2 2524831 3359232 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_1_0 : NCover := .three t108_0_0_1_0_1_1_1_0_0 t108_0_0_1_0_1_1_1_0_1 t108_0_0_1_0_1_1_1_0_2
theorem c108_0_0_1_0_1_1_1_0 : gSafe mask 38 38 t108_0_0_1_0_1_1_1_0 285343 1119744 = true := triple c108_0_0_1_0_1_1_1_0_0 c108_0_0_1_0_1_1_1_0_1 c108_0_0_1_0_1_1_1_0_2
noncomputable def t108_0_0_1_0_1_1_1_1 : NCover := tree 0x51cc380177306b9df5cedb9d7
theorem c108_0_0_1_0_1_1_1_1 : gSafe mask 38 38 t108_0_0_1_0_1_1_1_1 845215 1119744 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1_1 : NCover := .two t108_0_0_1_0_1_1_1_0 t108_0_0_1_0_1_1_1_1
theorem c108_0_0_1_0_1_1_1 : gSafe mask 38 38 t108_0_0_1_0_1_1_1 285343 559872 = true := pair c108_0_0_1_0_1_1_1_0 c108_0_0_1_0_1_1_1_1
noncomputable def t108_0_0_1_0_1_1_2 : NCover := tree 0xd4e8fdd1fba3f9d1fba3f9d1fba3f9d1fba3f7486e8fea74673a3374673a3b7466e8cdd19ba377466ac39f773e6e7bc73eee7cdcf7b0e7ddcf9b9ef8745ee8add138e7ddcf9b9ef1cfbb9f373de39f773e6e7be72dee5be72dee5bdcb7b96f51d1181c7743eaba175ad7ba1b742e10e7002ed69dcb7aba13741ee78e73ff39ff7416e81e73fee80dcffd39eb73d6e7edcf5aae5bc73eee7cdcf7ae5bd73d6e7ad572dee79dcefb9e3
theorem c108_0_0_1_0_1_1_2 : gSafe mask 38 38 t108_0_0_1_0_1_1_2 471967 559872 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1_1 : NCover := .three t108_0_0_1_0_1_1_0 t108_0_0_1_0_1_1_1 t108_0_0_1_0_1_1_2
theorem c108_0_0_1_0_1_1 : gSafe mask 38 38 t108_0_0_1_0_1_1 98719 186624 = true := triple c108_0_0_1_0_1_1_0 c108_0_0_1_0_1_1_1 c108_0_0_1_0_1_1_2
noncomputable def t108_0_0_1_0_1_2 : NCover := tree 0x2d0d3774a634dc69bba535a1a6e34ddd27b96f1a6f0d3795ce98d37421ce005dad3ae85c69b8d371a6e8d371a6f434dd1cfbba4b73dee5bc69bc34dc69ba39f77496e7bdd238d37
theorem c108_0_0_1_0_1_2 : gSafe mask 38 38 t108_0_0_1_0_1_2 160927 186624 = true := by decide +kernel
noncomputable def t108_0_0_1_0_1 : NCover := .three t108_0_0_1_0_1_0 t108_0_0_1_0_1_1 t108_0_0_1_0_1_2
theorem c108_0_0_1_0_1 : gSafe mask 38 38 t108_0_0_1_0_1 36511 62208 = true := triple c108_0_0_1_0_1_0 c108_0_0_1_0_1_1 c108_0_0_1_0_1_2
noncomputable def t108_0_0_1_0 : NCover := .two t108_0_0_1_0_0 t108_0_0_1_0_1
theorem c108_0_0_1_0 : gSafe mask 38 38 t108_0_0_1_0 5407 31104 = true := pair c108_0_0_1_0_0 c108_0_0_1_0_1
noncomputable def t108_0_0_1_1 : NCover := tree 0xd3a571a5634ac695c34ae1a5634ac6958d2b
theorem c108_0_0_1_1 : gSafe mask 38 38 t108_0_0_1_1 15775 31104 = true := by decide +kernel
noncomputable def t108_0_0_1_2_0 : NCover := tree 0xd3a5b74b6e96dd2dba5b
theorem c108_0_0_1_2_0 : gSafe mask 38 38 t108_0_0_1_2_0 26143 93312 = true := by decide +kernel
noncomputable def t108_0_0_1_2_1 : NCover := tree 0xba5f
theorem c108_0_0_1_2_1 : gSafe mask 38 38 t108_0_0_1_2_1 57247 93312 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_0 : NCover := tree 0xba63
theorem c108_0_0_1_2_2_0_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_0 88351 839808 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_0 : NCover := tree 0xd3a7374e6e9bdd35ba67
theorem c108_0_0_1_2_2_0_1_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_0 368287 2519424 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_1 : NCover := tree 0x8e9ec217ba77
theorem c108_0_0_1_2_2_0_1_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_1 1208095 2519424 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_0 : NCover := tree 0xba7f
theorem c108_0_0_1_2_2_0_1_2_0_0_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_0 2047903 45349632 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_1 : NCover := tree 0xba83
theorem c108_0_0_1_2_2_0_1_2_0_0_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_1 17164447 45349632 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_0 : NCover := tree 0x8ea1c00b90bf
theorem c108_0_0_1_2_2_0_1_2_0_0_2_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_0 32280991 136048896 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_0 : NCover := tree 0x8ea4dd47ba8b
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_0 77630623 408146688 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_1 : NCover := tree 0x8ea5c00b90bf
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_1 213679519 408146688 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_0 : NCover := tree 0x551d5380037546ba175acd8574c00bb59f5347a693573a6ab9b36db6aa32e3002ed94d6cae32e3002ed94db27ba9f6c86b62756c568d8bc00b801756c6ed8ec6c66005c00b8d8fc00b80175742ead6bd55550d1bb5cb6b8e35d3085ed73c346ed72dae3a35d7085ed73c346ed72dae3b5db6bbeb5bf6b86ab5e36bcead79d6bfe8d7ec217b5f75af9ad7bdaf5b5e76c06d6cd55b09b60f6c1eb60f6c2eea6db0d8439c00bb5a7
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_0 349728415 1632586752 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_1 : NCover := tree 0x2aadcedd5fb7335b95babb55cbbaaadbad6ddedbcd6deeadc1db81adbedb7fb97b6e16dc3dcb9aeadd756ebab35d57baab
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_1 1166021791 1632586752 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0 : NCover := .two t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_0 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_1
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0 349728415 816293376 = true := pair c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_0 c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0_1
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_2_1 : NCover := tree 0x154c79aaeb3dd65ad1cda3798eb405e6002da2da02f30016d16c68c6005da2fab98f56846b41f6836a803d758e950dd61b98b
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_2_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_1 757875103 816293376 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1_2 : NCover := .two t108_0_0_1_2_2_0_1_2_0_0_2_1_2_0 t108_0_0_1_2_2_0_1_2_0_0_2_1_2_1
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1_2 349728415 408146688 = true := pair c108_0_0_1_2_2_0_1_2_0_0_2_1_2_0 c108_0_0_1_2_2_0_1_2_0_0_2_1_2_1
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_1 : NCover := .three t108_0_0_1_2_2_0_1_2_0_0_2_1_0 t108_0_0_1_2_2_0_1_2_0_0_2_1_1 t108_0_0_1_2_2_0_1_2_0_0_2_1_2
theorem c108_0_0_1_2_2_0_1_2_0_0_2_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_1 77630623 136048896 = true := triple c108_0_0_1_2_2_0_1_2_0_0_2_1_0 c108_0_0_1_2_2_0_1_2_0_0_2_1_1 c108_0_0_1_2_2_0_1_2_0_0_2_1_2
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_2_0 : NCover := tree 0x155cc7ab4235a0fb41b5d61aa543758e803dcc5aaaeb2dd67ad1cda3798eb31e680bcc005b45b405e6002da2d8d18c00bb45f
theorem c108_0_0_1_2_2_0_1_2_0_0_2_2_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_2_0 122980255 272097792 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_2_1_0 : NCover := tree 0x2aaeadd5d57baab7566eadd72e6aae5ed5b7bab6ff6df6b7036e0eb6eb5b77b6f36e16dc3dcbbab72b7576aeafdb9db733
theorem c108_0_0_1_2_2_0_1_2_0_0_2_2_1_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_2_1_0 259029151 544195584 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_2_1_1 : NCover := tree 0x5573a6aad8ad46c66005c00bad8ddb1d8d8bc00b80171b1f8017002ed89d5b21aea7d6c9e8cb8c00bb6535b2b8cb8c00bb6535b6db9b3421ce005dad3ae85d5ad7aab60356bceaad7cd6bd6d7bc6bf610bdafbb5ff6bceb5e76bc6ad6fdae1ab5db50d1bb5cb6b8e868ddae5b5c71ae9842f6b9e8d75c217b5cf0d1bb5cb6b8ed77dad9aea6d5b0bb60f5b07ad84db07b61b550ae980176b3ed66dd0b8ea9c001baa35347a693
theorem c108_0_0_1_2_2_0_1_2_0_0_2_2_1_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_2_1_1 531126943 544195584 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_2_1 : NCover := .two t108_0_0_1_2_2_0_1_2_0_0_2_2_1_0 t108_0_0_1_2_2_0_1_2_0_0_2_2_1_1
theorem c108_0_0_1_2_2_0_1_2_0_0_2_2_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_2_1 259029151 272097792 = true := pair c108_0_0_1_2_2_0_1_2_0_0_2_2_1_0 c108_0_0_1_2_2_0_1_2_0_0_2_2_1_1
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2_2 : NCover := .two t108_0_0_1_2_2_0_1_2_0_0_2_2_0 t108_0_0_1_2_2_0_1_2_0_0_2_2_1
theorem c108_0_0_1_2_2_0_1_2_0_0_2_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2_2 122980255 136048896 = true := pair c108_0_0_1_2_2_0_1_2_0_0_2_2_0 c108_0_0_1_2_2_0_1_2_0_0_2_2_1
noncomputable def t108_0_0_1_2_2_0_1_2_0_0_2 : NCover := .three t108_0_0_1_2_2_0_1_2_0_0_2_0 t108_0_0_1_2_2_0_1_2_0_0_2_1 t108_0_0_1_2_2_0_1_2_0_0_2_2
theorem c108_0_0_1_2_2_0_1_2_0_0_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0_2 32280991 45349632 = true := triple c108_0_0_1_2_2_0_1_2_0_0_2_0 c108_0_0_1_2_2_0_1_2_0_0_2_1 c108_0_0_1_2_2_0_1_2_0_0_2_2
noncomputable def t108_0_0_1_2_2_0_1_2_0_0 : NCover := .three t108_0_0_1_2_2_0_1_2_0_0_0 t108_0_0_1_2_2_0_1_2_0_0_1 t108_0_0_1_2_2_0_1_2_0_0_2
theorem c108_0_0_1_2_2_0_1_2_0_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_0 2047903 15116544 = true := triple c108_0_0_1_2_2_0_1_2_0_0_0 c108_0_0_1_2_2_0_1_2_0_0_1 c108_0_0_1_2_2_0_1_2_0_0_2
noncomputable def t108_0_0_1_2_2_0_1_2_0_1 : NCover := tree 0xbad3
theorem c108_0_0_1_2_2_0_1_2_0_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_1 7086751 15116544 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0_2 : NCover := tree 0xc3ae775c6eb7dd6dbad7
theorem c108_0_0_1_2_2_0_1_2_0_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0_2 12125599 15116544 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2_0 : NCover := .three t108_0_0_1_2_2_0_1_2_0_0 t108_0_0_1_2_2_0_1_2_0_1 t108_0_0_1_2_2_0_1_2_0_2
theorem c108_0_0_1_2_2_0_1_2_0 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_0 2047903 5038848 = true := triple c108_0_0_1_2_2_0_1_2_0_0 c108_0_0_1_2_2_0_1_2_0_1 c108_0_0_1_2_2_0_1_2_0_2
noncomputable def t108_0_0_1_2_2_0_1_2_1 : NCover := tree 0x55721e63fdd7598fb
theorem c108_0_0_1_2_2_0_1_2_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2_1 4567327 5038848 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0_1_2 : NCover := .two t108_0_0_1_2_2_0_1_2_0 t108_0_0_1_2_2_0_1_2_1
theorem c108_0_0_1_2_2_0_1_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_1_2 2047903 2519424 = true := pair c108_0_0_1_2_2_0_1_2_0 c108_0_0_1_2_2_0_1_2_1
noncomputable def t108_0_0_1_2_2_0_1 : NCover := .three t108_0_0_1_2_2_0_1_0 t108_0_0_1_2_2_0_1_1 t108_0_0_1_2_2_0_1_2
theorem c108_0_0_1_2_2_0_1 : gSafe mask 38 38 t108_0_0_1_2_2_0_1 368287 839808 = true := triple c108_0_0_1_2_2_0_1_0 c108_0_0_1_2_2_0_1_1 c108_0_0_1_2_2_0_1_2
noncomputable def t108_0_0_1_2_2_0_2 : NCover := tree 0xbaef
theorem c108_0_0_1_2_2_0_2 : gSafe mask 38 38 t108_0_0_1_2_2_0_2 648223 839808 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_0 : NCover := .three t108_0_0_1_2_2_0_0 t108_0_0_1_2_2_0_1 t108_0_0_1_2_2_0_2
theorem c108_0_0_1_2_2_0 : gSafe mask 38 38 t108_0_0_1_2_2_0 88351 279936 = true := triple c108_0_0_1_2_2_0_0 c108_0_0_1_2_2_0_1 c108_0_0_1_2_2_0_2
noncomputable def t108_0_0_1_2_2_1 : NCover := tree 0x8ebcc00b90bf
theorem c108_0_0_1_2_2_1 : gSafe mask 38 38 t108_0_0_1_2_2_1 181663 279936 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2_2 : NCover := tree 0xbaf7
theorem c108_0_0_1_2_2_2 : gSafe mask 38 38 t108_0_0_1_2_2_2 274975 279936 = true := by decide +kernel
noncomputable def t108_0_0_1_2_2 : NCover := .three t108_0_0_1_2_2_0 t108_0_0_1_2_2_1 t108_0_0_1_2_2_2
theorem c108_0_0_1_2_2 : gSafe mask 38 38 t108_0_0_1_2_2 88351 93312 = true := triple c108_0_0_1_2_2_0 c108_0_0_1_2_2_1 c108_0_0_1_2_2_2
noncomputable def t108_0_0_1_2 : NCover := .three t108_0_0_1_2_0 t108_0_0_1_2_1 t108_0_0_1_2_2
theorem c108_0_0_1_2 : gSafe mask 38 38 t108_0_0_1_2 26143 31104 = true := triple c108_0_0_1_2_0 c108_0_0_1_2_1 c108_0_0_1_2_2
noncomputable def t108_0_0_1 : NCover := .three t108_0_0_1_0 t108_0_0_1_1 t108_0_0_1_2
theorem c108_0_0_1 : gSafe mask 38 38 t108_0_0_1 5407 10368 = true := triple c108_0_0_1_0 c108_0_0_1_1 c108_0_0_1_2
noncomputable def t108_0_0 : NCover := .two t108_0_0_0 t108_0_0_1
theorem c108_0_0 : gSafe mask 38 38 t108_0_0 223 5184 = true := pair c108_0_0_0 c108_0_0_1
noncomputable def t108_0_1_0 : NCover := tree 0x55d83996355bdda65365342edead55c73aec2dc73b8e75c71a65f5333b7b35760ebb0755d83d3b0b1a5634add858d2b760eec1dd83d3afb75f753b0375f6ebedd7dbafb75f6ebee1a6f0d37869bc34dc69bd434ddd7f8d371a6e34dc69b8d371a6e34ddd7dbafb532bb7b74ca5b7bf
theorem c108_0_1_0 : gSafe mask 38 38 t108_0_1_0 2815 10368 = true := by decide +kernel
noncomputable def t108_0_1_1_0 : NCover := tree 0x9967
theorem c108_0_1_1_0 : gSafe mask 38 38 t108_0_1_1_0 7999 20736 = true := by decide +kernel
noncomputable def t108_0_1_1_1_0 : NCover := tree 0x56760f3b07760f3b23760eec1e760eec1e760eec1dd83d3b079d83bb07760eec1dd83ccec1dd8fbb077636ec1dd83b4bb175d89adf7dbedbb07760f4ec1dd83bb07760eec1dd83cec1e760f3b07aa760eec1dd87bb07760eec1dd83bb07760eec1dd83cec1e760eec1dd83bb07
theorem c108_0_1_1_1_0 : gSafe mask 38 38 t108_0_1_1_1_0 18367 41472 = true := by decide +kernel
noncomputable def t108_0_1_1_1_1 : NCover := tree 0x5569d83bb07764f3b079d83bb07760eec1dd839f3353e369f1f47656005cf919f2b5d83cec1dd83bb079d83cec9dd83bb07a760eec1dd83bb07760ebb074e019c07
theorem c108_0_1_1_1_1 : gSafe mask 38 38 t108_0_1_1_1_1 39103 41472 = true := by decide +kernel
noncomputable def t108_0_1_1_1 : NCover := .two t108_0_1_1_1_0 t108_0_1_1_1_1
theorem c108_0_1_1_1 : gSafe mask 38 38 t108_0_1_1_1 18367 20736 = true := pair c108_0_1_1_1_0 c108_0_1_1_1_1
noncomputable def t108_0_1_1 : NCover := .two t108_0_1_1_0 t108_0_1_1_1
theorem c108_0_1_1 : gSafe mask 38 38 t108_0_1_1 7999 10368 = true := pair c108_0_1_1_0 c108_0_1_1_1
noncomputable def t108_0_1 : NCover := .two t108_0_1_0 t108_0_1_1
theorem c108_0_1 : gSafe mask 38 38 t108_0_1 2815 5184 = true := pair c108_0_1_0 c108_0_1_1
noncomputable def t108_0 : NCover := .two t108_0_0 t108_0_1
theorem c108_0 : gSafe mask 38 38 t108_0 223 2592 = true := pair c108_0_0 c108_0_1
noncomputable def t108_1 : NCover := tree 0x5269ec935b769ec34ddda7bb4f26b6935b769eb347559d99bb339d99bb331a6f4eccc69bbb337666eccd9d99a953b2a7eabb4b00a18017768ebb435d9fceccdd998d374a21a50fd767602f3002eecddd99b3e759f5b3b337666b0d377666eccd4bed97d72afe552da766634ddd99bb337666569d600a1801728070d2b86958d2b1a5634ae00a180172806ecbc0286005ca01a4edc9ddb403
theorem c108_1 : gSafe mask 38 38 t108_1 1519 2592 = true := by decide +kernel
noncomputable def t108 : NCover := .two t108_0 t108_1
theorem c108 : gSafe mask 38 38 t108 223 1296 = true := pair c108_0 c108_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
