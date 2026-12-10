import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t120_0_0 : NCover := tree 0x9967
theorem c120_0_0 : gSafe mask 38 38 t120_0_0 3391 20736 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_0 : NCover := tree 0xd417b81df03be0bdc0ef
theorem c120_0_1_0_0_0_0 : gSafe mask 38 38 t120_0_1_0_0_0_0 13759 1119744 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_1 : NCover := tree 0xd05fe82ff05fe0bfc17f
theorem c120_0_1_0_0_0_1 : gSafe mask 38 38 t120_0_1_0_0_0_1 387007 1119744 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_0 : NCover := tree 0xd503ee07dd40fb81f7061e07dc0fb830703eea07fc0ff81ff40ff81ff03fe07fc103
theorem c120_0_1_0_0_0_2_0 : gSafe mask 38 38 t120_0_1_0_0_0_2_0 760255 3359232 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_1 : NCover := tree 0xd40f781ef40f781ef062e07bc0f7
theorem c120_0_1_0_0_0_2_1 : gSafe mask 38 38 t120_0_1_0_0_0_2_1 1879999 3359232 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_0_0 : NCover := tree 0xc18f
theorem c120_0_1_0_0_0_2_2_0_0 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0_0 2999743 30233088 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_0_1 : NCover := tree 0xc18f
theorem c120_0_1_0_0_0_2_2_0_1 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0_1 13077439 30233088 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_0_2_0 : NCover := tree 0x2ac1af8356c1a760d1b063d833f063d51bfdc19b6fe7418f831f4197831f063ea0cbc18f831f063e0c7c193
theorem c120_0_1_0_0_0_2_2_0_2_0 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0_2_0 23155135 60466176 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_0_2_1 : NCover := tree 0xaab418f831f4197831f063ea0c7c18f832f063e0c7ad063e0c7d065e0c7c18f839f063d831e991d54c7f418f831f4197831f063da832f063e0c7c18f831f418fa0c7c197831f063d321a9072c00bc1c7831ea41c3837f06ee831f063e831f065e0c7d418f831f065e0c7906dc00bc1b3
theorem c120_0_1_0_0_0_2_2_0_2_1 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0_2_1 53388223 60466176 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_0_2 : NCover := .two t120_0_1_0_0_0_2_2_0_2_0 t120_0_1_0_0_0_2_2_0_2_1
theorem c120_0_1_0_0_0_2_2_0_2 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0_2 23155135 30233088 = true := pair c120_0_1_0_0_0_2_2_0_2_0 c120_0_1_0_0_0_2_2_0_2_1
noncomputable def t120_0_1_0_0_0_2_2_0 : NCover := .three t120_0_1_0_0_0_2_2_0_0 t120_0_1_0_0_0_2_2_0_1 t120_0_1_0_0_0_2_2_0_2
theorem c120_0_1_0_0_0_2_2_0 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_0 2999743 10077696 = true := triple c120_0_1_0_0_0_2_2_0_0 c120_0_1_0_0_0_2_2_0_1 c120_0_1_0_0_0_2_2_0_2
noncomputable def t120_0_1_0_0_0_2_2_1 : NCover := tree 0xc18f
theorem c120_0_1_0_0_0_2_2_1 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_1 6358975 10077696 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_2_0 : NCover := tree 0x2ac1ab835ec1a7560cfc18f831f068d8326d418f831f063e0c7c18f6831f063e831f063e0c78dfee0e9b7f3
theorem c120_0_1_0_0_0_2_2_2_0 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_2_0 9718207 20155392 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_2_1 : NCover := tree 0xab106dc00bc1b3a0c7c18f20db8017836641b7002f06cd20e1c1bf8377418f831f418f831f063d831e41cb002f071d56831f063e831f063c6f9e005dbe5a63f6831f0df3c00bb7cb831f063e0c7d063e0c7d063c6f9e005dbe5c18f4c86ab418f831f1076c00b8017831f063e0e7c18f6a0c7c18f831f063e0c7d063e83af063e0c7c18f60c7a647
theorem c120_0_1_0_0_0_2_2_2_1 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_2_1 19795903 20155392 = true := by decide +kernel
noncomputable def t120_0_1_0_0_0_2_2_2 : NCover := .two t120_0_1_0_0_0_2_2_2_0 t120_0_1_0_0_0_2_2_2_1
theorem c120_0_1_0_0_0_2_2_2 : gSafe mask 38 38 t120_0_1_0_0_0_2_2_2 9718207 10077696 = true := pair c120_0_1_0_0_0_2_2_2_0 c120_0_1_0_0_0_2_2_2_1
noncomputable def t120_0_1_0_0_0_2_2 : NCover := .three t120_0_1_0_0_0_2_2_0 t120_0_1_0_0_0_2_2_1 t120_0_1_0_0_0_2_2_2
theorem c120_0_1_0_0_0_2_2 : gSafe mask 38 38 t120_0_1_0_0_0_2_2 2999743 3359232 = true := triple c120_0_1_0_0_0_2_2_0 c120_0_1_0_0_0_2_2_1 c120_0_1_0_0_0_2_2_2
noncomputable def t120_0_1_0_0_0_2 : NCover := .three t120_0_1_0_0_0_2_0 t120_0_1_0_0_0_2_1 t120_0_1_0_0_0_2_2
theorem c120_0_1_0_0_0_2 : gSafe mask 38 38 t120_0_1_0_0_0_2 760255 1119744 = true := triple c120_0_1_0_0_0_2_0 c120_0_1_0_0_0_2_1 c120_0_1_0_0_0_2_2
noncomputable def t120_0_1_0_0_0 : NCover := .three t120_0_1_0_0_0_0 t120_0_1_0_0_0_1 t120_0_1_0_0_0_2
theorem c120_0_1_0_0_0 : gSafe mask 38 38 t120_0_1_0_0_0 13759 373248 = true := triple c120_0_1_0_0_0_0 c120_0_1_0_0_0_1 c120_0_1_0_0_0_2
noncomputable def t120_0_1_0_0_1 : NCover := tree 0x2d002ea005c00b8017002e005d002e8017002e8017002e8017078e005c00b6a005c00b8017002e005d002e80175002e005d002e0f1c00b8017002e005d077e005c00b
theorem c120_0_1_0_0_1 : gSafe mask 38 38 t120_0_1_0_0_1 138175 373248 = true := by decide +kernel
noncomputable def t120_0_1_0_0_2 : NCover := tree 0x16a013d009e013c02b804f009e013d009e804f009e8057009e013c027
theorem c120_0_1_0_0_2 : gSafe mask 38 38 t120_0_1_0_0_2 262591 373248 = true := by decide +kernel
noncomputable def t120_0_1_0_0 : NCover := .three t120_0_1_0_0_0 t120_0_1_0_0_1 t120_0_1_0_0_2
theorem c120_0_1_0_0 : gSafe mask 38 38 t120_0_1_0_0 13759 124416 = true := triple c120_0_1_0_0_0 c120_0_1_0_0_1 c120_0_1_0_0_2
noncomputable def t120_0_1_0_1_0 : NCover := tree 0x555bedb7df5bf39072c00bc1c7983ff085e48427083e105c1ff60ffc2078407307fe0fdd07ec5bfc1fb83f6b41fba0fbc1f383de4053002e42fd4c8ec1eb5e09bc1753219079c00bb7cb
theorem c120_0_1_0_1_0 : gSafe mask 38 38 t120_0_1_0_1_0 55231 248832 = true := by decide +kernel
noncomputable def t120_0_1_0_1_1 : NCover := tree 0x56a12bc25384a7094e84a7094e84a7425384a708ae117ac24f6125c24755c03adffdc01ae02d848708fc6ff6dfddbf9d4217a10bc217842f4217842e2e2e846f4237846e2dfe846f08de846f4237846f08ee11bd4233845f422b844e4223002e42fe843f087c553c21b
theorem c120_0_1_0_1_1 : gSafe mask 38 38 t120_0_1_0_1_1 179647 248832 = true := by decide +kernel
noncomputable def t120_0_1_0_1 : NCover := .two t120_0_1_0_1_0 t120_0_1_0_1_1
theorem c120_0_1_0_1 : gSafe mask 38 38 t120_0_1_0_1 55231 124416 = true := pair c120_0_1_0_1_0 c120_0_1_0_1_1
noncomputable def t120_0_1_0_2 : NCover := tree 0x55aa139c27384c709ce139d427384e7427384bf09ce139c27384e6a41cb002f071dbf3adf6dbefaa643213780176f96ac1eb5e0bbc134c8f09ada133d099ea133c25f84cf099e133c267a84c7099e133c26784ced425ba12dc25b84c7096e84b7425b84b7425b84b7097e12dc25b51bfdb7f76fe6ac243847ee02d700eb8036ffec24f6123c24b
theorem c120_0_1_0_2 : gSafe mask 38 38 t120_0_1_0_2 96703 124416 = true := by decide +kernel
noncomputable def t120_0_1_0 : NCover := .three t120_0_1_0_0 t120_0_1_0_1 t120_0_1_0_2
theorem c120_0_1_0 : gSafe mask 38 38 t120_0_1_0 13759 41472 = true := triple c120_0_1_0_0 c120_0_1_0_1 c120_0_1_0_2
noncomputable def t120_0_1_1_0_0 : NCover := tree 0xaab0bfd485170bee1438482e02dc28756a1519014c00b90bf5217b801785e690bdc00bc2f3617790a2e175c28756173c2e385c70b7e14fd009e81df05fe81ef063e81f7040e07fc00b616dab0b5c85a70b3e143c2cb2145c2c7850f0b0ea005c027a077c17fa820703fe07dc0f7831f2b0afc0286005e15da90a2e15bc28785670acd2145c2af850ec2ab854f0a8c80a6005c85fc29f5614da120b00e70a1e14bb0a4e14790a2c003c2875e59ab0a0e13fc27b795e9f1b4f8fa7cac3e4e005cf91c277
theorem c120_0_1_1_0_0 : gSafe mask 38 38 t120_0_1_1_0_0 34495 165888 = true := by decide +kernel
noncomputable def t120_0_1_1_0_1 : NCover := tree 0x15862ec31321878003861690c1c00bc3035e1dbc3f
theorem c120_0_1_1_0_1 : gSafe mask 38 38 t120_0_1_1_0_1 117439 165888 = true := by decide +kernel
noncomputable def t120_0_1_1_0 : NCover := .two t120_0_1_1_0_0 t120_0_1_1_0_1
theorem c120_0_1_1_0 : gSafe mask 38 38 t120_0_1_1_0 34495 82944 = true := pair c120_0_1_1_0_0 c120_0_1_1_0_1
noncomputable def t120_0_1_1_1 : NCover := tree 0x290c6c00b996f4e019c07
theorem c120_0_1_1_1 : gSafe mask 38 38 t120_0_1_1_1 75967 82944 = true := by decide +kernel
noncomputable def t120_0_1_1 : NCover := .two t120_0_1_1_0 t120_0_1_1_1
theorem c120_0_1_1 : gSafe mask 38 38 t120_0_1_1 34495 41472 = true := pair c120_0_1_1_0 c120_0_1_1_1
noncomputable def t120_0_1 : NCover := .two t120_0_1_0 t120_0_1_1
theorem c120_0_1 : gSafe mask 38 38 t120_0_1 13759 20736 = true := pair c120_0_1_0 c120_0_1_1
noncomputable def t120_0 : NCover := .two t120_0_0 t120_0_1
theorem c120_0 : gSafe mask 38 38 t120_0 3391 10368 = true := pair c120_0_0 c120_0_1
noncomputable def t120_1 : NCover := tree 0x2a994b6f7eaadeacd0baae38d32fbf375333b7b3532bb7b75329b7bb55bcdaa90d0ca99c32b219f95338656433f2a670cae19dc3376199aaa432f28970cad43bfe89dcefba1dff44ee77dd6df877fce959df761939aa786470c8e18f9963
theorem c120_1 : gSafe mask 38 38 t120_1 8575 10368 = true := by decide +kernel
noncomputable def t120 : NCover := .two t120_0 t120_1
theorem c120 : gSafe mask 38 38 t120 3391 5184 = true := pair c120_0 c120_1
noncomputable def t109_0 : NCover := tree 0x55668eaa4edc9ddaabb5f5c4db897713e97332e6e94e329bed00e9d99bb339d99bb339d99ceccdd99bb5b7666ecce76673b337666ed5dd99b50ed4c00b9367769eed3dda7bb4f769f0ed4c00b9367769eed3c9ad934f
theorem c109_0 : gSafe mask 38 38 t109_0 655 2592 = true := by decide +kernel
noncomputable def t109_1_0_0_0_0 : NCover := tree 0xd3ba71a272ee8d5dbfaab41b683ed08d5007a950dd63bac376febb834c79a63ad5a37b4735d65bacf8773e005c00bcee6e772eee4c771e3ddddc5aee1e5770698f355d67bacb5a39b46f31d6bb7f5dbfabac35007a950dd63ad08d683ed06ddbdbb7776e6edbe1db5842f1b86ed9c76c610bc6e18d17
theorem c109_1_0_0_0_0 : gSafe mask 38 38 t109_1_0_0_0_0 1951 62208 = true := by decide +kernel
noncomputable def t109_1_0_0_0_1 : NCover := tree 0xd53bab1a3e347c68f8d1f1a3e347c68f8d1f
theorem c109_1_0_0_0_1 : gSafe mask 38 38 t109_1_0_0_0_1 22687 62208 = true := by decide +kernel
noncomputable def t109_1_0_0_0_2 : NCover := tree 0x1a3ed73bc34775eeecdd6fa3baf09feeb7d770698f355a37b4735d65bacf31d72aee0d31e6ab47368debacb759e63ac775e13fdd6f8eebddd9badf4775eeecdd6faaabacb759eb46f68e663acc79bb831dd784ff75beeefd1dd7bbb375be8eebc27fbadf555a37b4735d67bacb31d663cddc1c3bb7002e005d77763bb7002e005c776e005c00ba3baf7766eb7d5dc1a98eb5759eeb2d68ded1ccc798eebc27fbadf
theorem c109_1_0_0_0_2 : gSafe mask 38 38 t109_1_0_0_0_2 43423 62208 = true := by decide +kernel
noncomputable def t109_1_0_0_0 : NCover := .three t109_1_0_0_0_0 t109_1_0_0_0_1 t109_1_0_0_0_2
theorem c109_1_0_0_0 : gSafe mask 38 38 t109_1_0_0_0 1951 20736 = true := triple c109_1_0_0_0_0 c109_1_0_0_0_1 c109_1_0_0_0_2
noncomputable def t109_1_0_0_1 : NCover := tree 0x14c7dad2aa751cea59d4b3206640d3216643e1a26ee9d4c85990f553a96751cea599033206345e1a3f0d1f1a3f0d1f1a3f3bab1a3e347c68fd3bc71ddb8017002eef1dde3bbc731ff54347e1a3eef4c68f8d1f1a3e347e868fceeac68f8d1f1a3e347c68f8d1f54c998646c00b99175572eae6d5cba824ac00b9d1b4fb9a7dbc3ed6005cfb3bbcf9de3bbc791ddb8017002eef2dde3bbc7
theorem c109_1_0_0_1 : gSafe mask 38 38 t109_1_0_0_1 12319 20736 = true := by decide +kernel
noncomputable def t109_1_0_0 : NCover := .two t109_1_0_0_0 t109_1_0_0_1
theorem c109_1_0_0 : gSafe mask 38 38 t109_1_0_0 1951 10368 = true := pair c109_1_0_0_0 c109_1_0_0_1
noncomputable def t109_1_0_1 : NCover := tree 0x991f
theorem c109_1_0_1 : gSafe mask 38 38 t109_1_0_1 7135 10368 = true := by decide +kernel
noncomputable def t109_1_0 : NCover := .two t109_1_0_0 t109_1_0_1
theorem c109_1_0 : gSafe mask 38 38 t109_1_0 1951 5184 = true := pair c109_1_0_0 c109_1_0_1
noncomputable def t109_1_1_0_0_0_0 : NCover := tree 0x5a1a3eefdc68fd3bd777ae3bb7002e005ddebbbd7a77beef6c6898d17877de10bc6e1bbeb77feca37fb6feedfcd9d8dc344ddd3d3b1b7636efedd8dbb1b1a2ebb1b1c098017701eec6ddebbb1ba1a3eefdc68fcaefcdc15c3bef085e370ddf5a3be7085e370d477c610bc6e1b8437096345e77be344ddedd0eedc00b801777aeef5ddebbbd7
theorem c109_1_1_0_0_0_0 : gSafe mask 38 38 t109_1_1_0_0_0_0 4543 82944 = true := by decide +kernel
noncomputable def t109_1_1_0_0_0_1 : NCover := tree 0xb554344de198d131a26344c689d4f0bc6898d131a26344c6898d139dd3bbdf7856af01d77b6991d4c863c03002edf2e9e138d171a2ef09c68bcaf01d4c8eabc23783ef06d782ef04d4c8637cf002edf2e1df7842f1b863bef085e370de07cefaddf5cefaddf5bbeb9e05cf02c68f8d1f1a3eaf01d77ae991d4c863c03002edf2d56fbedf6dd89bb17
theorem c109_1_1_0_0_0_1 : gSafe mask 38 38 t109_1_1_0_0_0_1 46015 82944 = true := by decide +kernel
noncomputable def t109_1_1_0_0_0 : NCover := .two t109_1_1_0_0_0_0 t109_1_1_0_0_0_1
theorem c109_1_1_0_0_0 : gSafe mask 38 38 t109_1_1_0_0_0 4543 41472 = true := pair c109_1_1_0_0_0_0 c109_1_1_0_0_0_1
noncomputable def t109_1_1_0_0_1_0_0 : NCover := tree 0x56868f8d1f79174ef5ddeb8eedc00b80179debbbd777aeef5d5e43bc839406fe005de3f8f1ec00b8017578ee3c73002e005d9df5cf16d578cef1ade31bc6f5e37abc6b78cef18c77de10bc6e1af17e77d63bef085e370e78b6bc435788ebc4b5e29bc4f1e2b8017002ea3c57002e005d578a6f13de25bc477886345e77b6ee9c689af0fde1dcef5de1bd3c37786f3c37786ef0dde1bbc37
theorem c109_1_1_0_0_1_0_0 : gSafe mask 38 38 t109_1_1_0_0_1_0_0 25279 165888 = true := by decide +kernel
noncomputable def t109_1_1_0_0_1_0_1 : NCover := tree 0x559deb8d1f9e558d178689af2cd795ef2addd38f29de51bc9f543e4e005cf919f2b3e3e7c6d94084e005de4dbc9779270d1f1a3ef23e8776e005c00bbbd777aeef5ddeb9f33
theorem c109_1_1_0_0_1_0_1 : gSafe mask 38 38 t109_1_1_0_0_1_0_1 108223 165888 = true := by decide +kernel
noncomputable def t109_1_1_0_0_1_0 : NCover := .two t109_1_1_0_0_1_0_0 t109_1_1_0_0_1_0_1
theorem c109_1_1_0_0_1_0 : gSafe mask 38 38 t109_1_1_0_0_1_0 25279 82944 = true := pair c109_1_1_0_0_1_0_0 c109_1_1_0_0_1_0_1
noncomputable def t109_1_1_0_0_1_1 : NCover := tree 0x2a700ce03d3cbf8689bba71e5d800b796e345c68fbbd7
theorem c109_1_1_0_0_1_1 : gSafe mask 38 38 t109_1_1_0_0_1_1 66751 82944 = true := by decide +kernel
noncomputable def t109_1_1_0_0_1 : NCover := .two t109_1_1_0_0_1_0 t109_1_1_0_0_1_1
theorem c109_1_1_0_0_1 : gSafe mask 38 38 t109_1_1_0_0_1 25279 41472 = true := pair c109_1_1_0_0_1_0 c109_1_1_0_0_1_1
noncomputable def t109_1_1_0_0 : NCover := .two t109_1_1_0_0_0 t109_1_1_0_0_1
theorem c109_1_1_0_0 : gSafe mask 38 38 t109_1_1_0_0 4543 20736 = true := pair c109_1_1_0_0_0 c109_1_1_0_0_1
noncomputable def t109_1_1_0_1 : NCover := tree 0x9967
theorem c109_1_1_0_1 : gSafe mask 38 38 t109_1_1_0_1 14911 20736 = true := by decide +kernel
noncomputable def t109_1_1_0 : NCover := .two t109_1_1_0_0 t109_1_1_0_1
theorem c109_1_1_0 : gSafe mask 38 38 t109_1_1_0 4543 10368 = true := pair c109_1_1_0_0 c109_1_1_0_1
noncomputable def t109_1_1_1 : NCover := tree 0x1532c74345e79aef34c799e005de65cee9de638d131a3ef30d4ca5b7bf5532bb7b75571ceaec2dc73b8e75c71a65f5bd9a6674d0bb7ab5bdda653
theorem c109_1_1_1 : gSafe mask 38 38 t109_1_1_1 9727 10368 = true := by decide +kernel
noncomputable def t109_1_1 : NCover := .two t109_1_1_0 t109_1_1_1
theorem c109_1_1 : gSafe mask 38 38 t109_1_1 4543 5184 = true := pair c109_1_1_0 c109_1_1_1
noncomputable def t109_1 : NCover := .two t109_1_0 t109_1_1
theorem c109_1 : gSafe mask 38 38 t109_1 1951 2592 = true := pair c109_1_0 c109_1_1
noncomputable def t109 : NCover := .two t109_0 t109_1
theorem c109 : gSafe mask 38 38 t109 655 1296 = true := pair c109_0 c109_1
noncomputable def t116_0_0_0 : NCover := tree 0x156567cecfc7df8fa54fca9daa50fd767602f3002eecdca21cfc7c7e56fc9df91bf1f67e3efc7e7e062e3df81d0b8f7e06fc0df8fbf1f9f8fbf1f9f8fbf1f7e36fc7d9f83ad3f077e0efc6df83bf172a9695a767e26fc4df83a568c7e1e005df85d3f03171efc0df83cfc1df81bf0367d6a93bb276ea538ca6fa97332e6eb89f500a1801728060143002e500d7136e25da01b347
theorem c116_0_0_0 : gSafe mask 38 38 t116_0_0_0 367 10368 = true := by decide +kernel
noncomputable def t116_0_0_1 : NCover := tree 0x552c06581da05935b
theorem c116_0_0_1 : gSafe mask 38 38 t116_0_0_1 5551 10368 = true := by decide +kernel
noncomputable def t116_0_0 : NCover := .two t116_0_0_0 t116_0_0_1
theorem c116_0_0 : gSafe mask 38 38 t116_0_0 367 5184 = true := pair c116_0_0_0 c116_0_0_1
noncomputable def t116_0_1 : NCover := tree 0x934f
theorem c116_0_1 : gSafe mask 38 38 t116_0_1 2959 5184 = true := by decide +kernel
noncomputable def t116_0 : NCover := .two t116_0_0 t116_0_1
theorem c116_0 : gSafe mask 38 38 t116_0 367 2592 = true := pair c116_0_0 c116_0_1
noncomputable def t116_1_0_0 : NCover := tree 0x2aa994dbddab7b74caea685dbd5d4fcbdfa1bf437e873f2f7e86fd0e9f99cfcee7e76fcfdf9dbf3b7e76fcee7e7753f3b7e773f3b7e773f3b7e76a999dbd9afcdd7e66e38df9dbf3b7e76fcedf99d3f0395f9bae38c3b46005c00badecd333bf037e06fc0e7e06fc0c5c7ab7b34ccea997dc71bf374ca5b7bf4cb1cfccdf97bf03
theorem c116_1_0_0 : gSafe mask 38 38 t116_1_0_0 1663 10368 = true := by decide +kernel
noncomputable def t116_1_0_1_0_0 : NCover := tree 0x69fc1cfe0dfc1bf839fc1bf837f074fc0dfadbf039f81cfc0df81bf037e06aa8f58c005bd5f7876c2e3df81bf0367e06fc0c5c7c2e3df81bf037e06a7ccc7eae005dfa9cfc0c5c7bf035380e700df81d4fcee7e76fcedf9fbf3b7e66fcee7e76fcce9f9dbf477e76fcedf9dbf3b
theorem c116_1_0_1_0_0 : gSafe mask 38 38 t116_1_0_1_0_0 6847 41472 = true := by decide +kernel
noncomputable def t116_1_0_1_0_1_0 : NCover := tree 0x1a7efefdee7eef3f737ee6fdcdfb7cfd9d9fb3bf679fb3bf677ed74fd9dfb5bf677ecefd9dfb3cfd7dfb1cfd7e7ebf3f5f7ebefd7dfafbf5f
theorem c116_1_0_1_0_1_0 : gSafe mask 38 38 t116_1_0_1_0_1_0 27583 124416 = true := by decide +kernel
noncomputable def t116_1_0_1_0_1_1 : NCover := tree 0x5a7e66fcee7e76fcee7e76fcedfa3cfcedf99cfcedf9dcfcedf9fbf3b7e773f3b97e96fd3df99bf3b67e9efccdf9dcfcedfa5bf33
theorem c116_1_0_1_0_1_1 : gSafe mask 38 38 t116_1_0_1_0_1_1 69055 124416 = true := by decide +kernel
noncomputable def t116_1_0_1_0_1_2 : NCover := tree 0x1a67e06fc0df81cfc0df81bf037e06fc0e7e062e3df81cfc0df81bf5b
theorem c116_1_0_1_0_1_2 : gSafe mask 38 38 t116_1_0_1_0_1_2 110527 124416 = true := by decide +kernel
noncomputable def t116_1_0_1_0_1 : NCover := .three t116_1_0_1_0_1_0 t116_1_0_1_0_1_1 t116_1_0_1_0_1_2
theorem c116_1_0_1_0_1 : gSafe mask 38 38 t116_1_0_1_0_1 27583 41472 = true := triple c116_1_0_1_0_1_0 c116_1_0_1_0_1_1 c116_1_0_1_0_1_2
noncomputable def t116_1_0_1_0 : NCover := .two t116_1_0_1_0_0 t116_1_0_1_0_1
theorem c116_1_0_1_0 : gSafe mask 38 38 t116_1_0_1_0 6847 20736 = true := pair c116_1_0_1_0_0 c116_1_0_1_0_1
noncomputable def t116_1_0_1_1 : NCover := tree 0xc659ccb39967
theorem c116_1_0_1_1 : gSafe mask 38 38 t116_1_0_1_1 17215 20736 = true := by decide +kernel
noncomputable def t116_1_0_1 : NCover := .two t116_1_0_1_0 t116_1_0_1_1
theorem c116_1_0_1 : gSafe mask 38 38 t116_1_0_1 6847 10368 = true := pair c116_1_0_1_0 c116_1_0_1_1
noncomputable def t116_1_0 : NCover := .two t116_1_0_0 t116_1_0_1
theorem c116_1_0 : gSafe mask 38 38 t116_1_0 1663 5184 = true := pair c116_1_0_0 c116_1_0_1
noncomputable def t116_1_1_0_0_0_0_0 : NCover := tree 0x5a85c7bf037e073f038006fc0e7e07001df81aadcbdb99b7337f46bf339fffb7337e772cfffdf9dbf337e66dcaea003bf037e073f03171efc0e7e06fc0e001abf9f557f36fe5d7f26fe3dfc5afe1c7c6e005df19b72b
theorem c116_1_1_0_0_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0_0_0 4255 165888 = true := by decide +kernel
noncomputable def t116_1_1_0_0_0_0_1 : NCover := tree 0x165fd5cfffdf99bf3b99f81c0037e06fead7f561da3002e005e171efc0df81afeadfd3d3fcb9fe3bf7f97f86bfbf57f76feddfd9bf777edefebdf99d3f037e062e3df818768c00b8017
theorem c116_1_1_0_0_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_0_0_1 87199 165888 = true := by decide +kernel
noncomputable def t116_1_1_0_0_0_0 : NCover := .two t116_1_1_0_0_0_0_0 t116_1_1_0_0_0_0_1
theorem c116_1_1_0_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0_0 4255 82944 = true := pair c116_1_1_0_0_0_0_0 c116_1_1_0_0_0_0_1
noncomputable def t116_1_1_0_0_0_1 : NCover := tree 0xb4fc0e7e06fc0c5c78768c00b80177e66ff3eaa7fa6ff5dfe9bfd37fa6ff4dfe9bfd39fe9cff4e7ec6ff4dfe9bfd37fa6cb5a39f81bf03800f0b8f7e06fc0e7e07000df81a9a3d349cfccdf9dbfff
theorem c116_1_1_0_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_0_1 45727 82944 = true := by decide +kernel
noncomputable def t116_1_1_0_0_0 : NCover := .two t116_1_1_0_0_0_0 t116_1_1_0_0_0_1
theorem c116_1_1_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0 4255 41472 = true := pair c116_1_1_0_0_0_0 c116_1_1_0_0_0_1
noncomputable def t116_1_1_0_0_1 : NCover := tree 0x34fcedfffbf335ff9b53fe77fceffbdff3bfe77fcf3fe77fcf3fe79ff3bfe77fd6ff9d31e698eb568e6d1be9ff1bfdf7fb6ff7dfedad40077e06fc0e7e06fc0e001cfc0df818b8f554cde99cdac7a99ed33ba99fc68c6005da2fbff3
theorem c116_1_1_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_1 24991 41472 = true := by decide +kernel
noncomputable def t116_1_1_0_0 : NCover := .two t116_1_1_0_0_0 t116_1_1_0_0_1
theorem c116_1_1_0_0 : gSafe mask 38 38 t116_1_1_0_0 4255 20736 = true := pair c116_1_1_0_0_0 c116_1_1_0_0_1
noncomputable def t116_1_1_0_1 : NCover := tree 0x1683b46005c00bcfc0df81bf037e06bffb67e66fcedf99acfccdf99bf3b7e673f337e66fcee7f5f4fdddffbbf6f7efeff1dfe5c63ecc7d98fb
theorem c116_1_1_0_1 : gSafe mask 38 38 t116_1_1_0_1 14623 20736 = true := by decide +kernel
noncomputable def t116_1_1_0 : NCover := .two t116_1_1_0_0 t116_1_1_0_1
theorem c116_1_1_0 : gSafe mask 38 38 t116_1_1_0 4255 10368 = true := pair c116_1_1_0_0 c116_1_1_0_1
noncomputable def t116_1_1_1 : NCover := tree 0x991f
theorem c116_1_1_1 : gSafe mask 38 38 t116_1_1_1 9439 10368 = true := by decide +kernel
noncomputable def t116_1_1 : NCover := .two t116_1_1_0 t116_1_1_1
theorem c116_1_1 : gSafe mask 38 38 t116_1_1 4255 5184 = true := pair c116_1_1_0 c116_1_1_1
noncomputable def t116_1 : NCover := .two t116_1_0 t116_1_1
theorem c116_1 : gSafe mask 38 38 t116_1 1663 2592 = true := pair c116_1_0 c116_1_1
noncomputable def t116 : NCover := .two t116_0 t116_1
theorem c116 : gSafe mask 38 38 t116 367 1296 = true := pair c116_0 c116_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
