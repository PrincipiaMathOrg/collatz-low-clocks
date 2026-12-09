import Collatz.Community.Ledger.Native113RiseCheck
import Collatz.Community.Ledger.Native134Low
import Collatz.Community.Ledger.Native134Mid
import Collatz.Community.Ledger.Native113RiseRows

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native134High
section

/-! Exact134/144 proof, finer kernel ranges only. GPT-6.1-Sol.
Original Lee Marshall checker/soundness and C4/C6 row work retain credit.
Every original parameter is fixed: N134,B144,E1=16,W512. Untrusted inverse
literals are checked by rangeOK3 itself. No checker or statement is weakened.
-/
namespace CollatzConjecture.Native134High
open Collatz.ThreeRise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
private def inv3 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private theorem c73 : rangeOK3 134 144 16 512 inv3 73 0xd5e058d10b58c1156cd9ff74a77b6f8687a39a3a46318c9b0e7cbe49f74a02074b05f7334cd2812b4d5318b80f20a0ceb40f94ed670c05d0163cbc9f1cb76d61 1=true := by decide +kernel
private theorem r73 : RangeCond3 134 144 73 74 := rangeOK3_sound c73
private theorem c74 : rangeOK3 134 144 16 512 inv3 74 0x9ca01d9b03c8405c799dffd18d29252cd7e13368c2108433af7eea18a7c356026e5752666ef0d5b919c65d92afb58aef915a86f9cd0401f007699435099279cb 1=true := by decide +kernel
private theorem r74 : RangeCond3 134 144 74 75 := rangeOK3_sound c74
private theorem c75 : rangeOK3 134 144 16 512 inv3 75 0x898ab4890142c01ed334aa9b2f0db70ef2a0667840b02c113a7fa35d8d411cab7a1d1b777a50473db3421f30e53c83a5307382534456ab50027886bc58862899 1=true := by decide +kernel
private theorem r75 : RangeCond3 134 144 75 76 := rangeOK3_sound c75
private theorem c76 : rangeOK3 134 144 16 512 inv3 76 0x832e3c2dab16400a4666e3890faf3d04fb8accd2c03ab95b137fe11f2f15b43928b45e7d28c56d1491160a65a1bed68c657bd61bc172391aab7d823ec82cb833 1=true := by decide +kernel
private theorem r76 : RangeCond3 134 144 76 77 := rangeOK3_sound c76
private theorem c77 : rangeOK3 134 144 16 512 inv3 77 0x810f69648e5cc0036cccf683053a69ac53d8eef0eabe3dc9067ff5b50fb1e6bdb83c1f7f0d97245c305cae21e094f22ecc7e9cb3eb261308e3d480bf980ee811 1=true := by decide +kernel
private theorem r77 : RangeCond3 134 144 77 78 := rangeOK3_sound c77
private theorem c78 : rangeOK3 134 144 16 512 inv3 78 0x805a7876da1eeaabceeefcd65713788ec69da4faf8ea1498577ffc91afe5f79492beb52a59dd0c1ebac98f60a031a60f997f89914e6206584bf1803fdd5a4d5b 1=true := by decide +kernel
private theorem r78 : RangeCond3 134 144 78 79 := rangeOK3_sound c78
private theorem c79 : rangeOK3 134 144 16 512 inv3 79 0xd5737d7cf35fa38e9a4fa99cc7b1282f9789e1a8fda35c32c7d554308ff75286db94e70e1df4595f939885203565e205332a83306f76021d6ea5d56a9f1e19c9 1=true := by decide +kernel
private theorem r79 : RangeCond3 134 144 79 80 := rangeOK3_sound c79
private theorem c80 : rangeOK3 134 144 16 512 inv3 80 0xf1d129d4511fe12f88c5388997e5b80fdd2df5e2ff367410ed471c102ffd1b824931a25a09fc1dca86882c6011cca0ac6663811025275609cf8c9c78dfb4b343 1=true := by decide +kernel
private theorem r80 : RangeCond3 134 144 80 81 := rangeOK3_sound c80
private theorem c81 : rangeOK3 134 144 16 512 inv3 81 0x509b0df1705ff5ba82ec682ddd4c92aff464a74baa677c05a46d095abaa9b3d61865e0c8adfeb498d782b9755b44358ecccbd5b00c627203452eded2f53c3bc1 1=true := by decide +kernel
private theorem r81 : RangeCond3 134 144 81 82 := rangeOK3_sound c81
private theorem c82 : rangeOK3 134 144 16 512 inv3 82 0x7033af507acaa73e2ba422b9f46edb8ffc218d1938cd295736cf031e3e3891475d774aed8f54e6dd9d2b93271e6c11da4443f1e559762601170f9f9ba71413eb 1=true := by decide +kernel
private theorem r82 : RangeCond3 134 144 82 83 := rangeOK3_sound c82
private theorem c83 : rangeOK3 134 144 16 512 inv3 83 0x25668fc57e438d14b936b63dfc24f3daa960845dbd99b872679a565f6a12db17c9d26e4f2fc6f79f3463dbb7b4ceb09e16c150a1c87cb755b25a8a8937b15bf9 1=true := by decide +kernel
private theorem r83 : RangeCond3 134 144 83 84 := rangeOK3_sound c83
private theorem c84 : rangeOK3 134 144 16 512 inv3 84 0xc778541d4c12f06e8679214a961a69e38758174948892d0cd33721fce064907edf0cf6fba97a7dfbc21493d3c44e58a0795c58b42d43d1c90c8d8d867e5c953 1=true := by decide +kernel
private theorem r84 : RangeCond3 134 144 84 85 := rangeOK3_sound c84
private theorem c85 : rangeOK3 134 144 16 512 inv3 85 0x427d715f195ba57a2cd30b18dcb378a12d1d5d186d830f044667b5fef576dad4f5045253e328d4a940b1869bec1a1d8ad31ec83c0f169b43042f2f2cd4c9871 1=true := by decide +kernel
private theorem r85 : RangeCond3 134 144 85 86 := rangeOK3_sound c85
private theorem c86 : rangeOK3 134 144 16 512 inv3 86 0x1629d0750873e1d36446590849912835b9b4745d79d65a56c22291ffa7279e46fc56c61bf662f18dc03b2cdea408b4839bb4ed695a5cde6bac0fba6446edd7b 1=true := by decide +kernel
private theorem r86 : RangeCond3 134 144 86 87 := rangeOK3_sound c86
private theorem c87 : rangeOK3 134 144 16 512 inv3 87 0xab20df02702d14b4676c21dad6ddb0d673de6d1747df21e1ceb60db5537b7df6cfec7975ea776508495690ef4e1583c2bde91a47873744a23e4053e216cf9f29 1=true := by decide +kernel
private theorem r87 : RangeCond3 134 144 87 88 := rangeOK3_sound c87
private theorem c88 : rangeOK3 134 144 16 512 inv3 88 0xe3b59fab7ab9b19177ceb5f39cf490477bf4cf07c29fb5f5ef920491c67e7f52454ed3274e27cc581872304fc4b1d6963f4db36d2d126c3614c01bf6079a8a63 1=true := by decide +kernel
private theorem r88 : RangeCond3 134 144 88 89 := rangeOK3_sound c88
private theorem c89 : rangeOK3 134 144 16 512 inv3 89 0x4be7353928e89085d29a3ca689a6dac27ea6efad40dfe751fa860185ecd4d51b6c6f9bb7c4b7eec80826101a96e5f2321519e679b9b0cebcb1955ea757de2e21 1=true := by decide +kernel
private theorem r89 : RangeCond3 134 144 89 90 := rangeOK3_sound c89
private theorem c90 : rangeOK3 134 144 16 512 inv3 90 0x194d11bdb84d8581f0de143783379e40d4e24fe46af54d1b53820081f99c4709242533e7ec3d4f9802b75ab387a1fb660708a228933aef943b31ca37c7f4ba0b 1=true := by decide +kernel
private theorem r90 : RangeCond3 134 144 90 91 := rangeOK3_sound c90
private theorem c91 : rangeOK3 134 144 16 512 inv3 91 0xb319b09492c481d5faf4b167d667df6af1a0c54c23a719b3c680aad5fddec2586161bbf7f969c532ab9273912d35fe7757ad8b62dbbe4fdc13bb4367ed519359 1=true := by decide +kernel
private theorem r91 : RangeCond3 134 144 91 92 := rangeOK3_sound c91
private theorem c92 : rangeOK3 134 144 16 512 inv3 92 0x910890318641809ca8fc3b229ccd4a78fb3597196137b33becd58e47549f961d75cb3ea7fdcdec663930d130646754d2728f2e76493f6ff40693c122a4708673 1=true := by decide +kernel
private theorem r92 : RangeCond3 134 144 92 93 := rangeOK3_sound c92
private theorem c93 : rangeOK3 134 144 16 512 inv3 93 0x305830108215d5898da9690b8999c37da911dd0875bd3bbea4472f6d1c353209d1ee6a37ff44a422131045bacc22719b7b850f7cc3152551578695b636d02cd1 1=true := by decide +kernel
private theorem r93 : RangeCond3 134 144 93 94 := rangeOK3_sound c93
private theorem c94 : rangeOK3 134 144 16 512 inv3 94 0x6572bab02b5c9c832f3878592dddebd48db09f02d1e9be94e16d0fcf096710adf0a4ce12aa6c36b6065ac1e8eeb625de7e81afd441070c70728231e7679ab99b 1=true := by decide +kernel
private theorem r94 : RangeCond3 134 144 94 95 := rangeOK3_sound c94
private theorem c95 : rangeOK3 134 144 16 512 inv3 95 0xcc7b93900e74342bba68281db9f4a3f184903500f0a33f86f5cf054503225ae4a58c44b0e3796792021e40a2fa3cb74a2a2b3a9c15ad04257b80bb4d2288e889 1=true := by decide +kernel
private theorem r95 : RangeCond3 134 144 95 96 := rangeOK3_sound c95
private theorem c96 : rangeOK3 134 144 16 512 inv3 96 0x4429313004d166b93e22b809e8a6e1508185670050366a8251efac6c5660c8f6e1d96c3af67dcd30ab5f6ae0fe143d18b8b913895c8f0161d3d593c460d84d83 1=true := by decide +kernel
private theorem r96 : RangeCond3 134 144 96 97 := rangeOK3_sound c96
private theorem c97 : rangeOK3 134 144 16 512 inv3 97 0xc163106556f0779314b63d58a2e24b1ad5d7225570122380c5fa8ecec77598524b487968fcd499bae3ca78f5aa06bf083d9306831eda55cb469c8696caf2c481 1=true := by decide +kernel
private theorem r97 : RangeCond3 134 144 97 98 := rangeOK3_sound c97
private theorem c98 : rangeOK3 134 144 16 512 inv3 98 0xeb2105771cfad2865c3cbf1d8ba0c3b39c9d0b71d0060bd5975384ef97d1dd70c3c2d322fef18893a1437da738acea58148657810a48c743c2342cdcee50ec2b 1=true := by decide +kernel
private theorem r98 : RangeCond3 134 144 98 99 := rangeOK3_sound c98
private theorem c99 : rangeOK3 134 144 16 512 inv3 99 0xf90b01d25efe462cc9699509d935969134345925f00203f1dd1bd6fa87f09f2596964660ffa5d83135c129e26839a372b1821d2b036d97c140bc0ef44f704eb9 1=true := by decide +kernel
private theorem r99 : RangeCond3 134 144 99 100 := rangeOK3_sound c99
private theorem c100 : rangeOK3 134 144 16 512 inv3 100 0xa859009b74ff6cb9987887034867323066bc1db75000abfb49b3f25382a58a61dcdcc220553748106740634b7813367b9080b463abcf3295c03eafa6c5256f93 1=true := by decide +kernel
private theorem r100 : RangeCond3 134 144 100 101 := rangeOK3_sound c100
private theorem c101 : rangeOK3 134 144 16 512 inv3 101 0xe2c8558926ffcee888282d0118226610223eb49270003953c33bfb712b8c8375f449960ac7126d5acd15766e7d5bbcd3dad591768e9a6631eabf8fe241b72531 1=true := by decide +kernel
private theorem r101 : RangeCond3 134 144 101 102 := rangeOK3_sound c101
private theorem c102 : rangeOK3 134 144 16 512 inv3 102 0x4b981c830cffefa2d80d6455b2b6220560bf9186255568714113fe7b0e842bd1fc188758ed06247399b1d224d473e99bf39c85d22f88ccbb4e3fdaa0c09261bb 1=true := by decide +kernel
private theorem r102 : RangeCond3 134 144 102 103 := rangeOK3_sound c102
private theorem c103 : rangeOK3 134 144 16 512 inv3 103 0xc3dd5ed659aaa536480476c73b920b57203fdb2cb71c7825c05bff7e5a2c0e9b54082d1da457617bdde5f0b6f17bf88951342c9b652d9993c4bff38aeadb75e9 1=true := by decide +kernel
private theorem r103 : RangeCond3 134 144 103 104 := rangeOK3_sound c103
private theorem c104 : rangeOK3 134 144 16 512 inv3 104 0x969f1f9cc88e371218017ced13db591d0abff3b9925ed2b7401eaa7f736404de71580f09e17275d3f4a1fae7a5d3fd831b116433cc64888696eaa683a39e7ca3 1=true := by decide +kernel
private theorem r104 : RangeCond3 134 144 104 105 := rangeOK3_sound c104
private theorem c105 : rangeOK3 134 144 16 512 inv3 105 0x32350a89982f67b0b2ab29a45bf3c85f0395513ddb74f0e7c00a38d52676ac4a25c805034b262746a6e0a8f7e1f154810905cc11442182d787a38cd68bdf7ee1 1=true := by decide +kernel
private theorem r105 : RangeCond3 134 144 105 106 := rangeOK3_sound c105
private theorem c106 : rangeOK3 134 144 16 512 inv3 106 0x10bc58d8880fcd3ae6390de173fbed750131c5bf4926faf7eaae12f1b77ce418b742ac566e620d178cf58da7f5fb1c2b0301eeb06c0b2b9d2d36844783f52a4b 1=true := by decide +kernel
private theorem r106 : RangeCond3 134 144 106 107 := rangeOK3_sound c106
private theorem c107 : rangeOK3 134 144 16 512 inv3 107 0x5ae972f2d8054468f76859f5d153f9d1ab10973fc30cfe52a38f5ba5e7d44c083d16397224cb59b28451d9e2a753b40e5655fa3aceae63df0f122c17d6a70e19 1=true := by decide +kernel
private theorem r107 : RangeCond3 134 144 107 108 := rangeOK3_sound c107
private theorem c108 : rangeOK3 134 144 16 512 inv3 108 0xc8f87ba64801c17852781dfc9b1bfdf08e5add15410454c636851e8ca29c1958145cbdd0b6ee733b81709df637c6915a1cc75368ef8f769fafb0b95d478d04b3 1=true := by decide +kernel
private theorem r108 : RangeCond3 134 144 108 109 := rangeOK3_sound c108
private theorem c109 : rangeOK3 134 144 16 512 inv3 109 0x42fd7e8cc2ab407d70d2b4a9890954a584c8f45c6b0171976781b4d98b895dc806c9949ae7a4d113d5d034a767ecdb1e0997c6784fda7cdfe53ae8746d2f0191 1=true := by decide +kernel
private theorem r109 : RangeCond3 134 144 109 110 := rangeOK3_sound c109
private theorem c110 : rangeOK3 134 144 16 512 inv3 110 0x16547f8440e3c029d0463c3883031c372c42fc1ece55d087cd2b3c4883d8749802433188f7e19b069c9abc37cd4ef3b4addd42281a9e299ff713a2d179ba55db 1=true := by decide +kernel
private theorem r110 : RangeCond3 134 144 110 111 := rangeOK3_sound c110
private theorem c111 : rangeOK3 134 144 16 512 inv3 111 0x5cc6d52c15a1400df01769682babb4126416540a44c7458299b914182bf2d18800c11082fd4b33acdede3ebd446fa6918f49c0b808df6335525be0f07de8c749 1=true := by decide +kernel
private theorem r111 : RangeCond3 134 144 111 112 := rangeOK3_sound c111
private theorem c112 : rangeOK3 134 144 16 512 inv3 112 0x7442470eb1e06aaf5007cdcd63e3e6b0cc077158c197c1d6333db15d63fb9b2d5595b02ba9c3bbe44a4a14e9c17a8cdb2fc3403d584a76671b73f5a57f4d97c3 1=true := by decide +kernel
private theorem r112 : RangeCond3 134 144 112 113 := rangeOK3_sound c112
private theorem c113 : rangeOK3 134 144 16 512 inv3 113 0x7c1617af90a0238fc557ef4476a14ce59957d072eb3295f21114907476a933b9c731e563e3413ea16e18b1a3407e2ef3ba966abf1d6e2777b3d151e1d519dd41 1=true := by decide +kernel
private theorem r113 : RangeCond3 134 144 113 114 := rangeOK3_sound c113
private theorem c114 : rangeOK3 134 144 16 512 inv3 114 0xd4075d3a858ab68541c7fa6c278b19a1ddc7f0264e6631fb5b06dad17ce3113ded10a1cbf66b14e07a083b366ad4ba513e32239509cf627d3bf070a09c5df46b 1=true := by decide +kernel
private theorem r114 : RangeCond3 134 144 114 115 := rangeOK3_sound c114
private theorem c115 : rangeOK3 134 144 16 512 inv3 115 0x9c027468d72e3cd715ed53796283b335f497fab76f7765fe73acf39b29a105bf4f058b43fcce5c4ad35813bcce46e8c5bf660bdc589a7629bea57ae0341f5179 1=true := by decide +kernel
private theorem r115 : RangeCond3 134 144 115 116 := rangeOK3_sound c115
private theorem c116 : rangeOK3 134 144 16 512 inv3 116 0x895626cd9d0f699d074f1bd320d69111fc32a8e7cfd27754d139a6890de0573fc501d916a99a1ec39bc8069444c24d973fccae9ec8337cb894e1d3a0115fc5d3 1=true := by decide +kernel
private theorem r116 : RangeCond3 134 144 116 117 := rangeOK3_sound c116
private theorem c117 : rangeOK3 134 144 16 512 inv3 117 0x831cb799df05233457c50946604785b0a966384d454627c6f0688cd859f5726a97009db23888b4ebde9802316c40c487bfeee4df98112992dc4b468ab07541f1 1=true := by decide +kernel
private theorem r117 : RangeCond3 134 144 117 118 := rangeOK3_sound c117
private theorem c118 : rangeOK3 134 144 16 512 inv3 118 0x810992889fac611172970317756d2c9038776819c1c20d425022d99d7351d0ce325589e612d83c4e9f8800bb241596d7eaa4f6f532b06330f4191783902715fb 1=true := by decide +kernel
private theorem r118 : RangeCond3 134 144 118 119 := rangeOK3_sound c118
private theorem c119 : rangeOK3 134 144 16 512 inv3 119 0x2b0330d8353975b07b87abb27c79b9856827cd5deb40af161ab64889d11b459a10c72df75b9d696f8a82aae90c073247f8e1a7a710e57665a6b307d685625ca9 1=true := by decide +kernel
private theorem r119 : RangeCond3 134 144 119 120 := rangeOK3_sound c119
private theorem c120 : rangeOK3 134 144 16 512 inv3 120 0xb901104811bdd1e57e828e90d428932c780d4474a3c03a5cb392182df05e6c88b04264a7c934787a8380e3a304026617fda08d37b04c7ccc8ce657f22c761ee3 1=true := by decide +kernel
private theorem r120 : RangeCond3 134 144 120 121 := rangeOK3_sound c120
private theorem c121 : rangeOK3 134 144 16 512 inv3 121 0x3dab056d5b3f45f72a2b84daf162dbb97d59c17c369568c99130b2b9faca242d9016218d43117d7e2bd5a13656ab775d548ad9bd3ac42999844cc7fb64275fa1 1=true := by decide +kernel
private theorem r121 : RangeCond3 134 144 121 122 := rangeOK3_sound c121
private theorem c122 : rangeOK3 134 144 16 512 inv3 122 0x148e572473bfc1fd0e0e819e5076493dd473407ebcdc7843306590e8a8ee0c0f300760846bb07f2a0e9c8b121ce3d27471839de9be4163332c1997fe76b7ca8b 1=true := by decide +kernel
private theorem r122 : RangeCond3 134 144 122 123 := rangeOK3_sound c122
private theorem c123 : rangeOK3 134 144 16 512 inv3 123 0xb184c7b6d13feb545a04d5df70276dbf46d1157f94497d6bbacc85a2e2fa040510027581793ad50e04ded90609a14626d08134a33f6b21110eb332aa279298d9 1=true := by decide +kernel
private theorem r123 : RangeCond3 134 144 123 124 := rangeOK3_sound c123
private theorem c124 : rangeOK3 134 144 16 512 inv3 124 0x908197e79b154e717356f1f5256279ea6cf05c7fdc187f23e8eed7364ba8ac01b000d1d5d3139c5a019f9dacade06cb79ad5bc366a790b05af9110e3628632f3 1=true := by decide +kernel
private theorem r124 : RangeCond3 134 144 124 125 := rangeOK3_sound c124
private theorem c125 : rangeOK3 134 144 16 512 inv3 125 0xdad5dd4d33b1c4d07bc7a5fc61cb7df8cefac97ff4082a614da4f2676e8d8eab3aaaf09c9bb1341e008a89e439f5799288f1e96778d303ac8fdb05a120d76651 1=true := by decide +kernel
private theorem r125 : RangeCond3 134 144 125 126 := rangeOK3_sound c125
private theorem c126 : rangeOK3 134 144 16 512 inv3 126 0xf39c9f19bbe5ec457e97e1fecb43d4a844fe432aa6ad6375c48c50cd24d9da39138e503433e5bc0a002e2df6bdfc7ddb82fb4dcd2846568eda9e5735b59d221b 1=true := by decide +kernel
private theorem r126 : RangeCond3 134 144 126 127 := rangeOK3_sound c126
private theorem c127 : rangeOK3 134 144 16 512 inv3 127 0xa6898a5de94ca4172a32a0aa43c146e2c1aa16638ce4767c96d97044619df3685bda1abc114c94035564b9fce9fed49e80fe6f4462c21cda48df72673c89b609 1=true := by decide +kernel
private theorem r127 : RangeCond3 134 144 127 128 := rangeOK3_sound c127
private theorem c128 : rangeOK3 134 144 16 512 inv3 128 0x8cd88374a3198c07b8bb8ae36beb17a0eb38b2212ef6d229879dd016cb34a6781e9e08e95b1986abc72193544dff9c34d5aa2516cb96099e184a7b77bed89203 1=true := by decide +kernel
private theorem r128 : RangeCond3 134 144 128 129 := rangeOK3_sound c128
private theorem c129 : rangeOK3 134 144 16 512 inv3 129 0xd99d8126e108840292e92e4bcea3b28af912e60b0fa79b632d349ab243bc377d5f8a02f873b32ce3ed0b311c19ffdebc4738b70799320334b2c37e7d3f9d8601 1=true := by decide +kernel
private theorem r129 : RangeCond3 134 144 129 130 := rangeOK3_sound c129
private theorem c130 : rangeOK3 134 144 16 512 inv3 130 0x4889d5b7a0582c00dba30f6e9a3690d8fdb0f7590537de766466de3b6be967d4752e00fd7be6644bf9ae65b408aa9f9417bd9257ddbb5666e6412a29bfdf2cab 1=true := by decide +kernel
private theorem r130 : RangeCond3 134 144 130 131 := rangeOK3_sound c130
private theorem c131 : rangeOK3 134 144 16 512 inv3 131 0x6d83473d3572b9559e8bafcf88bcdaf2ff3afd1dac67f4d221779f6923f877f17c64aaff294ccc19533a21e6ad8e35315d3f30c7f493c777a215b8b8954a6439 1=true := by decide +kernel
private theorem r131 : RangeCond3 134 144 131 132 := rangeOK3_sound c131
private theorem c132 : rangeOK3 134 144 16 512 inv3 132 0x248117bf11d0e871df83e5452d9448fbaa68ff09e422a6f0b5d28a786152d2a5d4218e550dc44408711360a239da11bb1f151042a6dbed27e0b1e83d8718cc13 1=true := by decide +kernel
private theorem r132 : RangeCond3 134 144 132 133 := rangeOK3_sound c132
private theorem c133 : rangeOK3 134 144 16 512 inv3 133 0xb6d5b29505f04d7b4a814c6c6486c2fe8e22ffadf6b637a591f0d8d2cb1b9b8c9c0b2f71af416c02d05bcae0bdf35b3e5fb1b016379ea462a03b4d69d7b2eeb1 1=true := by decide +kernel
private theorem r133 : RangeCond3 134 144 133 134 := rangeOK3_sound c133
private theorem c134 : rangeOK3 134 144 16 512 inv3 134 0xe79c90dc575019d3c3806ececc2cebaa2f60ffe4a792128c85faf2f0ee5e892edeae6525e515ceab9ac943a03f511e6a1fe5e55cbd34e176356919cdf290fa3b 1=true := by decide +kernel
private theorem r134 : RangeCond3 134 144 134 135 := rangeOK3_sound c134
theorem range : RangeCond3 134 144 73 135 := r73.trans (r74.trans (r75.trans (r76.trans (r77.trans (r78.trans (r79.trans (r80.trans (r81.trans (r82.trans (r83.trans (r84.trans (r85.trans (r86.trans (r87.trans (r88.trans (r89.trans (r90.trans (r91.trans (r92.trans (r93.trans (r94.trans (r95.trans (r96.trans (r97.trans (r98.trans (r99.trans (r100.trans (r101.trans (r102.trans (r103.trans (r104.trans (r105.trans (r106.trans (r107.trans (r108.trans (r109.trans (r110.trans (r111.trans (r112.trans (r113.trans (r114.trans (r115.trans (r116.trans (r117.trans (r118.trans (r119.trans (r120.trans (r121.trans (r122.trans (r123.trans (r124.trans (r125.trans (r126.trans (r127.trans (r128.trans (r129.trans (r130.trans (r131.trans (r132.trans (r133.trans (r134)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms range
end CollatzConjecture.Native134High

end
-- END Collatz.Community.Ledger.Native134High

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native134Certificate
section

/-! Same complete134/144 natural-row certificate, assembled from the three
finer checked ranges. All original mathematical/checker credit is retained. -/
namespace CollatzConjecture.Native134Certificate
open Collatz.ThreeRise
theorem checked : AllTriples 134 144 :=
  allTriples_of_range (Native134Low.range.trans (Native134Mid.range.trans Native134High.range))
#print axioms checked
end CollatzConjecture.Native134Certificate

end
-- END Collatz.Community.Ledger.Native134Certificate

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native134Actual
section

/-!
Actual-cycle application of the universal (3,134,144) Marshall certificate.
The imported AllTriples certificate must be closed and kernel checked before this
module is checked. No certificate premise remains in the theorems below.
Original 206/247 numerical, sparse-coverage, ThreeRise76/ThreeRiseBatch,
actual-run and exact-height-window authors retain their proof credit.
The published Alick/Marshall checker and C6's exact AllTriples-to-Run adapter
retain their authors' credit; the checker is pinned at commit4c5dfafd under
Apache-2.0. The former sparse-client draft was archived without compilation.
-/
namespace CollatzConjecture.Native134Actual
open Finset HeavyCyclic ActualTrueTrough CompleteRunNormalization
open ThreeRiseArithmetic
open Fin.CommRing
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
noncomputable section

/-- Universal finite-path statement, with no cycle or convergence premise. -/
theorem universal {a b c e f g x y z u : ℕ}
    (r₁ : Run a e x y) (r₂ : Run b f y z) (r₃ : Run c g z u)
    (hx : x+1 ≤ 2^134) : a+b+c ≤ 144 :=
  MarshallThreeRiseActual.universal_of_allTriples (N := 134) (B := 144)
    Native134Certificate.checked r₁ r₂ r₃ hx

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1)
include ha hd hi

/-- All actual phases and chronological positions, at arbitrary heavy count.
Only structural positive integral-cycle data and the source ceiling remain. -/
theorem actual (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 134) :
    (∑ i ∈ range 3, rise w s (j+i)) ≤ 144 :=
  MarshallThreeRiseActual.actual_of_allTriples (N := 134) (B := 144)
    Native134Certificate.checked w ha hd hi s j hh

/-- Exact-clock form for the existing consumer. Finite verification and
nontriviality enter only this conversion, not the natural-rise theorem. -/
theorem clock_rows
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w ≠ 1) (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 134) :
    height w s (j+3) ≤ height w s j+(theta-1)*144-3+4/(2:ℝ)^71 := by
  have hs : (∑ i ∈ range 3,
      episodeLength w (phase w s j+(i:Fin (heavy w).card))) ≤ 144 := by
    simpa only [rise, phase, Nat.cast_add, add_assoc] using actual w ha hd hi s j hh
  have h := ExactHeightWindow.required_window_from_natural_bound w ha hd hi
    verified hne (phase w s j) 3 144 hs
  simpa only [height, phase, Nat.cast_add, add_assoc,
    ExactHeightWindow.consumerError, Nat.cast_ofNat] using h

#check @universal
#check @actual
#check @clock_rows
#print axioms universal
#print axioms actual
#print axioms clock_rows
end
end CollatzConjecture.Native134Actual

end
-- END Collatz.Community.Ledger.Native134Actual
