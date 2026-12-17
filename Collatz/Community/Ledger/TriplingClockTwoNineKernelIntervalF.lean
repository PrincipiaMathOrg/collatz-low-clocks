import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t93_0_0_0_0 : NCover := tree 0xcaa679d433e6005ccf799eb50cff801733f667dd340e9a0b4d059a0f553b9e1dcb002e005cce7a672d339627a74f469e7d533b6677cced99e3335e652e244712234ca5a9ab244712232447122324471223244e488d4cd7aaa67dc33fe005ccfda9a0b4d079a0b340e99eb0cf9801733de679d4cf1a676d33b6677d4ce7c9eae4f560713002e005d3d5a7ab513d3a7a34f3e672cce5994b
theorem c93_0_0_0_0 : gSafe mask 38 38 t93_0_0_0_0 255 13824 = true := by decide +kernel
noncomputable def t93_0_0_0_1 : NCover := tree 0x350a68c00b80172446488e24471223891392232446488c911922355327e993fa327e64fe327e64fe4f5e64fcc9f993f327e64fcc9f993f4c9fa993f4c9fa64fcc9f993f
theorem c93_0_0_0_1 : gSafe mask 38 38 t93_0_0_0_1 7167 13824 = true := by decide +kernel
noncomputable def t93_0_0_0 : NCover := .two t93_0_0_0_0 t93_0_0_0_1
theorem c93_0_0_0 : gSafe mask 38 38 t93_0_0_0 255 6912 = true := pair c93_0_0_0_0 c93_0_0_0_1
noncomputable def t93_0_0_1_0 : NCover := tree 0x1a2447122389119223244e488c911c488d32c6a69c9119223
theorem c93_0_0_1_0 : gSafe mask 38 38 t93_0_0_1_0 3711 20736 = true := by decide +kernel
noncomputable def t93_0_0_1_1_0 : NCover := tree 0x9963
theorem c93_0_0_1_1_0 : gSafe mask 38 38 t93_0_0_1_1_0 10623 41472 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0_0_0_0 : NCover := tree 0x163d867b0e3d867b0cf61d29f2d4f8e7afd4f5fa7b74f6f27c34f7e9eed53e79ebf4f9ea7b353d99ebf
theorem c93_0_0_1_1_1_0_0_0_0 : gSafe mask 38 38 t93_0_0_1_1_1_0_0_0_0 31359 663552 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0_0_0_1 : NCover := tree 0x15a94f86aa80b5405aa03d409a7fb4f869eed4f7ea7bf53dfa7fb553dba7fb4f6e9edd4f96a9fed5405aa04d407a80b4f96aa01d4ff6a01d401a9ffd4ffea7ff4ff69aa755553fba7f34fe6a7ef13f5a7e74fc6a7df4fb6932d269a1dff44ee77dd13db09f5c00b80174fa749eed3dfa7c34f6e9f2e5137a26b5135a26f5137a26b
theorem c93_0_0_1_1_1_0_0_0_1 : gSafe mask 38 38 t93_0_0_1_1_1_0_0_0_1 363135 663552 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0_0_0 : NCover := .two t93_0_0_1_1_1_0_0_0_0 t93_0_0_1_1_1_0_0_0_1
theorem c93_0_0_1_1_1_0_0_0 : gSafe mask 38 38 t93_0_0_1_1_1_0_0_0 31359 331776 = true := pair c93_0_0_1_1_1_0_0_0_0 c93_0_0_1_1_1_0_0_0_1
noncomputable def t93_0_0_1_1_1_0_0_1 : NCover := tree 0x334a11d421a84b5086a11d421aa00d5507ea08d5507ea09d41faa0cd41fa8f3d41fcd28375076a0ed41da8374f6f27bb53e1a7c353dfa7bf555419aa0bd415aa7cb504e9f2d50469f2d479ea3c75503ea06d40ba7cb
theorem c93_0_0_1_1_1_0_0_1 : gSafe mask 38 38 t93_0_0_1_1_1_0_0_1 197247 331776 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0_0 : NCover := .two t93_0_0_1_1_1_0_0_0 t93_0_0_1_1_1_0_0_1
theorem c93_0_0_1_1_1_0_0 : gSafe mask 38 38 t93_0_0_1_1_1_0_0 31359 165888 = true := pair c93_0_0_1_1_1_0_0_0 c93_0_0_1_1_1_0_0_1
noncomputable def t93_0_0_1_1_1_0_1 : NCover := tree 0xaaa2c74e799cf7555146a27d450f6a26d439a897554498482d4479cfb50905a88b39f6a21d441aa1fc50f6a1dd4399d03550de1cff09fe73ed437c9a9b423fea1ad433a6f0d4ddd9bbf550b6aa15c346e16ad3f1868dc2d5a7e3542fa863a4f7e9a9b55377e6eed5431a85f542da868dc2d5a7e350ae1a370b569f8cde18a14c00b80174f769edd3e5a84f64d4ba6a4d4d459a87351eaa6a1cd459a8f35266a5e4f6e9f2d352ea9a8735166a3cd499957
theorem c93_0_0_1_1_1_0_1 : gSafe mask 38 38 t93_0_0_1_1_1_0_1 114303 165888 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1_0 : NCover := .two t93_0_0_1_1_1_0_0 t93_0_0_1_1_1_0_1
theorem c93_0_0_1_1_1_0 : gSafe mask 38 38 t93_0_0_1_1_1_0 31359 82944 = true := pair c93_0_0_1_1_1_0_0 c93_0_0_1_1_1_0_1
noncomputable def t93_0_0_1_1_1_1 : NCover := tree 0x15a5457a8b35459a8af942587035457a8b355343e689d343e9a23343e686d457aa2bd54d119a1f343e9a1f344e686d455ca29d453ca29d453ca29d3dda8a7
theorem c93_0_0_1_1_1_1 : gSafe mask 38 38 t93_0_0_1_1_1_1 72831 82944 = true := by decide +kernel
noncomputable def t93_0_0_1_1_1 : NCover := .two t93_0_0_1_1_1_0 t93_0_0_1_1_1_1
theorem c93_0_0_1_1_1 : gSafe mask 38 38 t93_0_0_1_1_1 31359 41472 = true := pair c93_0_0_1_1_1_0 c93_0_0_1_1_1_1
noncomputable def t93_0_0_1_1 : NCover := .two t93_0_0_1_1_0 t93_0_0_1_1_1
theorem c93_0_0_1_1 : gSafe mask 38 38 t93_0_0_1_1 10623 20736 = true := pair c93_0_0_1_1_0 c93_0_0_1_1_1
noncomputable def t93_0_0_1_2 : NCover := tree 0x532c6caa9d794f9a9f794f9a9f753e6d29ef53cea7ad4f5a9e794efca76d4f1a9df53b6a75ea538ea71e538ea71e538ea74d4e3a9c7538ea71d5366aa6cd4e7a9ec3539729c70d66a71d5a0c6ea6ed4dda9c3537729bb94dd86375376a70d03178017002f4a6ed4dd8637537ea6ec0c5e005c00baa8ab5457a686d4d139a1f4d0fa688cd0fa8a7
theorem c93_0_0_1_2 : gSafe mask 38 38 t93_0_0_1_2 17535 20736 = true := by decide +kernel
noncomputable def t93_0_0_1 : NCover := .three t93_0_0_1_0 t93_0_0_1_1 t93_0_0_1_2
theorem c93_0_0_1 : gSafe mask 38 38 t93_0_0_1 3711 6912 = true := triple c93_0_0_1_0 c93_0_0_1_1 c93_0_0_1_2
noncomputable def t93_0_0 : NCover := .two t93_0_0_0 t93_0_0_1
theorem c93_0_0 : gSafe mask 38 38 t93_0_0 255 3456 = true := pair c93_0_0_0 c93_0_0_1
noncomputable def t93_0_1_0 : NCover := tree 0x14cb3aaa7cbcf99a9f1b50f9380173e467cacf8fa7c5cf89a7cfd3e6e9f373e769bff4e019c076536ea6cc0c5e005c00b9983
theorem c93_0_1_0 : gSafe mask 38 38 t93_0_1_0 1983 10368 = true := by decide +kernel
noncomputable def t93_0_1_1 : NCover := tree 0x15537fe9c073806a9f374f9d9f373e7ea7cccf97a9f133e2e9f1b4f8fa1f27002e7c8cf95a660d5461997fa545da665d45b8703545daa2dcccbca665d45ba8bb945fa7bf545da665d45ba7b7545da665d45b9967
theorem c93_0_1_1 : gSafe mask 38 38 t93_0_1_1 5439 10368 = true := by decide +kernel
noncomputable def t93_0_1_2 : NCover := tree 0x1a24471223891392232446488c91192238911aa6bccb39223
theorem c93_0_1_2 : gSafe mask 38 38 t93_0_1_2 8895 10368 = true := by decide +kernel
noncomputable def t93_0_1 : NCover := .three t93_0_1_0 t93_0_1_1 t93_0_1_2
theorem c93_0_1 : gSafe mask 38 38 t93_0_1 1983 3456 = true := triple c93_0_1_0 c93_0_1_1 c93_0_1_2
noncomputable def t93_0 : NCover := .two t93_0_0 t93_0_1
theorem c93_0 : gSafe mask 38 38 t93_0 255 1728 = true := pair c93_0_0 c93_0_1
noncomputable def t93_1_0 : NCover := tree 0xc647cc8f991f
theorem c93_1_0 : gSafe mask 38 38 t93_1_0 1119 3456 = true := by decide +kernel
noncomputable def t93_1_1_0_0_0 : NCover := tree 0x2caa31d551bea36d9477a8e70e461d2f3a5662fd4fb9a8cf049580173a36ca642cc87aa9d4b3a8e752cc81990351d6a39cc7fca38d5463aa9efd46fa7bf41256005ce8daa33cfb9a7bf5553a969d4b3a8e640cc81a643cc8598ff5463aaa33cfb9824ac00b9d1b551bea36d0e979d2b317ea962d12c78017002ea35d4fa1aa1f473a5662fd0fa78017002ea34cfa99f573eb6aaa8cf3ee6092b002e746d4f6ea8cb4f6ea31d3db98fb
theorem c93_1_1_0_0_0 : gSafe mask 38 38 t93_1_1_0_0_0 2847 62208 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_0 : NCover := tree 0x1651de1c8e0e36a3ee51eea3cc38f983f
theorem c93_1_1_0_0_1_0 : gSafe mask 38 38 t93_1_1_0_0_1_0 33951 186624 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_0 : NCover := tree 0xa8e3
theorem c93_1_1_0_0_1_1_0 : gSafe mask 38 38 t93_1_1_0_0_1_1_0 96159 559872 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_1 : NCover := tree 0xa7bf
theorem c93_1_1_0_0_1_1_1 : gSafe mask 38 38 t93_1_1_0_0_1_1_1 282783 559872 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_2_0_0_0 : NCover := tree 0x154520ea40d47fa98473096613c3f4e000cfcf818bc00b985b
theorem c93_1_1_0_0_1_1_2_0_0_0 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_0_0_0 469407 4478976 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_2_0_0_1 : NCover := tree 0x552f698e354c59a977315eaa6dcd00daaaa97352deaa5ad4b3aa96354afaa56d4aba953529ea52d55528ea50d49faa4ec526ea4cd47fa92f1483a92b524ea51f3956619d55491a8a47c00b801743946a46ce4da8728d48b9c9b14898017002ea43d485a61acc37aa188f002e622d312e624d3136627cc43aa70ad4385e005ce0daa80dd5404e80ad017a03354394680fce4da03b408671dd38be9c6f0e359c6738c68728ce4f9c9b394ea1c27002e706d0e0f80173836708ce0b98a7
theorem c93_1_1_0_0_1_1_2_0_0_1 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_0_0_1 2708895 4478976 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_2_0_0 : NCover := .two t93_1_1_0_0_1_1_2_0_0_0 t93_1_1_0_0_1_1_2_0_0_1
theorem c93_1_1_0_0_1_1_2_0_0 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_0_0 469407 2239488 = true := pair c93_1_1_0_0_1_1_2_0_0_0 c93_1_1_0_0_1_1_2_0_0_1
noncomputable def t93_1_1_0_0_1_1_2_0_1 : NCover := tree 0x5531d663bcc7998f7
theorem c93_1_1_0_0_1_1_2_0_1 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_0_1 1589151 2239488 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_2_0 : NCover := .two t93_1_1_0_0_1_1_2_0_0 t93_1_1_0_0_1_1_2_0_1
theorem c93_1_1_0_0_1_1_2_0 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_0 469407 1119744 = true := pair c93_1_1_0_0_1_1_2_0_0 c93_1_1_0_0_1_1_2_0_1
noncomputable def t93_1_1_0_0_1_1_2_1 : NCover := tree 0x983f
theorem c93_1_1_0_0_1_1_2_1 : gSafe mask 38 38 t93_1_1_0_0_1_1_2_1 1029279 1119744 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1_1_2 : NCover := .two t93_1_1_0_0_1_1_2_0 t93_1_1_0_0_1_1_2_1
theorem c93_1_1_0_0_1_1_2 : gSafe mask 38 38 t93_1_1_0_0_1_1_2 469407 559872 = true := pair c93_1_1_0_0_1_1_2_0 c93_1_1_0_0_1_1_2_1
noncomputable def t93_1_1_0_0_1_1 : NCover := .three t93_1_1_0_0_1_1_0 t93_1_1_0_0_1_1_1 t93_1_1_0_0_1_1_2
theorem c93_1_1_0_0_1_1 : gSafe mask 38 38 t93_1_1_0_0_1_1 96159 186624 = true := triple c93_1_1_0_0_1_1_0 c93_1_1_0_0_1_1_1 c93_1_1_0_0_1_1_2
noncomputable def t93_1_1_0_0_1_2 : NCover := tree 0xa7b7
theorem c93_1_1_0_0_1_2 : gSafe mask 38 38 t93_1_1_0_0_1_2 158367 186624 = true := by decide +kernel
noncomputable def t93_1_1_0_0_1 : NCover := .three t93_1_1_0_0_1_0 t93_1_1_0_0_1_1 t93_1_1_0_0_1_2
theorem c93_1_1_0_0_1 : gSafe mask 38 38 t93_1_1_0_0_1 33951 62208 = true := triple c93_1_1_0_0_1_0 c93_1_1_0_0_1_1 c93_1_1_0_0_1_2
noncomputable def t93_1_1_0_0 : NCover := .two t93_1_1_0_0_0 t93_1_1_0_0_1
theorem c93_1_1_0_0 : gSafe mask 38 38 t93_1_1_0_0 2847 31104 = true := pair c93_1_1_0_0_0 c93_1_1_0_0_1
noncomputable def t93_1_1_0_1 : NCover := tree 0x1a0e0707030e061c0e0e061c0c381d2983531f6a60d4c1a9835306a60d4c7daaa640d3a969d473a96640d3216643cc7faa092b002e746d3ee6a33d546fa8db54fada7d0d3eaea87d3c00b801751a61f473a5662fcfa9aa8d712c78017002e962c3a5e74acc5fa8c74c1fa290752fea49d31ee98f34c7798eb
theorem c93_1_1_0_1 : gSafe mask 38 38 t93_1_1_0_1 13215 31104 = true := by decide +kernel
noncomputable def t93_1_1_0_2 : NCover := tree 0x34a61e530f298794c3a98794c3a987a530f2a61d31f6a67d4c3a987530ea61d4c3a987530ea61e531f6a66c0e26005c00ba987530f4a61d4c3ca61d4c3ca61e5532e63ec5326a63d4c5a987530ea61d4c3a987
theorem c93_1_1_0_2 : gSafe mask 38 38 t93_1_1_0_2 23583 31104 = true := by decide +kernel
noncomputable def t93_1_1_0 : NCover := .three t93_1_1_0_0 t93_1_1_0_1 t93_1_1_0_2
theorem c93_1_1_0 : gSafe mask 38 38 t93_1_1_0 2847 10368 = true := triple c93_1_1_0_0 c93_1_1_0_1 c93_1_1_0_2
noncomputable def t93_1_1_1 : NCover := tree 0x312238911922345346005c00ba29a3002e005cc7dc488e891192272446488c9119223
theorem c93_1_1_1 : gSafe mask 38 38 t93_1_1_1 6303 10368 = true := by decide +kernel
noncomputable def t93_1_1_2 : NCover := tree 0x5653ae062f002e005d4d9983f4c7daaa1d2f3a5662fd53e869f5750fa39d2b317e87d3c00b801751a67d4cfada962d12c78017002ea35d553f624f7002e93cd27da9d433a7e9d3b4336824ac00b9d1b4fb9a8cf518f018bc00b8017953206a9d4b3a8e752cc81a643cc8598ff4c7faa640d3a969d4b3a8e640d3216643c34fa9b3
theorem c93_1_1_2 : gSafe mask 38 38 t93_1_1_2 9759 10368 = true := by decide +kernel
noncomputable def t93_1_1 : NCover := .three t93_1_1_0 t93_1_1_1 t93_1_1_2
theorem c93_1_1 : gSafe mask 38 38 t93_1_1 2847 3456 = true := triple c93_1_1_0 c93_1_1_1 c93_1_1_2
noncomputable def t93_1 : NCover := .two t93_1_0 t93_1_1
theorem c93_1 : gSafe mask 38 38 t93_1 1119 1728 = true := pair c93_1_0 c93_1_1
noncomputable def t93 : NCover := .two t93_0 t93_1
theorem c93 : gSafe mask 38 38 t93 255 864 = true := pair c93_0 c93_1
noncomputable def t21_0_0_0 : NCover := tree 0xd04830916120ea090e120c24184830906120c2418483
theorem c21_0_0_0 : gSafe mask 38 38 t21_0_0_0 219 5184 = true := by decide +kernel
noncomputable def t21_0_0_1_0_0 : NCover := tree 0x16829bc14dc29f8537829b853b0a6f505330a5614ac295852ba0a5e14ac295852b0a5614ae0a37051b0a4e146e80a46002c28f851b0a36146c28d803f
theorem c21_0_0_1_0_0 : gSafe mask 38 38 t21_0_0_1_0_0 1947 20736 = true := by decide +kernel
noncomputable def t21_0_0_1_0_1 : NCover := tree 0x1542e1a16fc049a85bb5550b6ea16cd0b5e05ab002e163d02d380170b46859f582b785730a6e166c2cbc0593002e163c0b26005c2c7c0593002e163c2b98164c00b858f0b16161e0b06160e0b0705830a6e14dc29baa15fd0af615de0ae614dc2b7856b0046801f550acec14dc2ad855750ac605cc2afc156c2ab853750a86a154d0a9e8152c00b80170a8e150c0396071c0e1815b
theorem c21_0_0_1_0_1 : gSafe mask 38 38 t21_0_0_1_0_1 12315 20736 = true := by decide +kernel
noncomputable def t21_0_0_1_0 : NCover := .two t21_0_0_1_0_0 t21_0_0_1_0_1
theorem c21_0_0_1_0 : gSafe mask 38 38 t21_0_0_1_0 1947 10368 = true := pair c21_0_0_1_0_0 c21_0_0_1_0_1
noncomputable def t21_0_0_1_1 : NCover := tree 0xaa171c031aa80e3406f80db01ce015e829b85c70b8f05c782e385cf0b8e171e82e385cb0b8e171c2e3806b
theorem c21_0_0_1_1 : gSafe mask 38 38 t21_0_0_1_1 7131 10368 = true := by decide +kernel
noncomputable def t21_0_0_1 : NCover := .two t21_0_0_1_0 t21_0_0_1_1
theorem c21_0_0_1 : gSafe mask 38 38 t21_0_0_1 1947 5184 = true := pair c21_0_0_1_0 c21_0_0_1_1
noncomputable def t21_0_0_2_0_0 : NCover := tree 0xc12ac259c12ac255c12bc25584ab
theorem c21_0_0_2_0_0 : gSafe mask 38 38 t21_0_0_2_0_0 3675 46656 = true := by decide +kernel
noncomputable def t21_0_0_2_0_1 : NCover := tree 0x8497
theorem c21_0_0_2_0_1 : gSafe mask 38 38 t21_0_0_2_0_1 19227 46656 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_0_0 : NCover := tree 0x2a138d007e84df5006e80335015b801707fe100d4082e005c209841b4203a102c207802b5500ae80e7501b6037c071aa014d5503ee07ec0f9807fc00b8017409b6135c2698133c00b801703de013d402380430096a804ac00b8127024684cb550226043c085a803bc00b80eb008180ff01f6041d098e045c031806b
theorem c21_0_0_2_0_2_0_0_0 : gSafe mask 38 38 t21_0_0_2_0_2_0_0_0 34779 1259712 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_0_1 : NCover := tree 0x2aaa132d426381175020e8040c07f80fb0077801701d6a043c089810b4091804ac00b812700c6aa010c023804b4027a014d03dea01ff002e005d40fd81f703e68133c00b8017026d84d709a68057501c680df01b6039c035aa137d0056aa100c056e005c1ffa84074207840b420d8105c00b8413006600dc01f84e3
theorem c21_0_0_2_0_2_0_0_1 : gSafe mask 38 38 t21_0_0_2_0_2_0_0_1 454683 1259712 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_0_2 : NCover := tree 0x84e7
theorem c21_0_0_2_0_2_0_0_2 : gSafe mask 38 38 t21_0_0_2_0_2_0_0_2 874587 1259712 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_0 : NCover := .three t21_0_0_2_0_2_0_0_0 t21_0_0_2_0_2_0_0_1 t21_0_0_2_0_2_0_0_2
theorem c21_0_0_2_0_2_0_0 : gSafe mask 38 38 t21_0_0_2_0_2_0_0 34779 419904 = true := triple c21_0_0_2_0_2_0_0_0 c21_0_0_2_0_2_0_0_1 c21_0_0_2_0_2_0_0_2
noncomputable def t21_0_0_2_0_2_0_1 : NCover := tree 0x2aaa80e3406d80df01ce015d540f7a8133c00b8017026d84d709a6807fc00b8017503f607dc0f98053009e804b402180474031aa84c7022ea042d021e044d401de005c0758040c07f80fb020e132d0246012b002e049c035a138d007ea00ad006e803354203a103c205a0417002e104c20da100c056e005c1ff84df
theorem c21_0_0_2_0_2_0_1 : gSafe mask 38 38 t21_0_0_2_0_2_0_1 174747 419904 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_0 : NCover := tree 0x2aaa00dd0066aa102c20784074082e005c209841b4056e005c1ff84030056137c01f84e34035aa80e7501be036c07180575402380430096804f503dea81f340fd81f700ff8017002e8136c26b84d302678017002e014d50996a8107401de005c0758040c07f80fb50226043c085a045c263a048c0256005c0938063
theorem c21_0_0_2_0_2_0_2_0 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_0 314715 1259712 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_1 : NCover := tree 0x813ac00b8017
theorem c21_0_0_2_0_2_0_2_1 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_1 734619 1259712 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_2_0 : NCover := tree 0x3013dc00b84f35500c6a012b002e049c091a132d54089810f0216a00ef002e03ac020603fc07d810742638117500aea038d01b6037c073a804f503dea81f340fd81f700ff8017002e8136c26b84d302678017002e014d00968043008e01ad509bea00dd0066a84074205840f420d8105c00b84134056e005c1ff8403005600fc27184ef
theorem c21_0_0_2_0_2_0_2_2_0 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_2_0 1154523 3779136 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_2_1 : NCover := tree 0x8140c27f84fb
theorem c21_0_0_2_0_2_0_2_2_1 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_2_1 2414235 3779136 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_2_2 : NCover := tree 0x2a138d50056aa02b7002e0ffc201aa103c2058407420d8105c00b8413006600dc26f803f4035aa015d4071a036c06f80e75402180470096a014d502678017002e04db09ae134d00ff8017002ea07ec0fb81f303de013d00c6a048c0256005c093a132d408b8047c00b811b5020e8040c07f80fb0077801701d6810b4089810f
theorem c21_0_0_2_0_2_0_2_2_2 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_2_2 3673947 3779136 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_0_2_2 : NCover := .three t21_0_0_2_0_2_0_2_2_0 t21_0_0_2_0_2_0_2_2_1 t21_0_0_2_0_2_0_2_2_2
theorem c21_0_0_2_0_2_0_2_2 : gSafe mask 38 38 t21_0_0_2_0_2_0_2_2 1154523 1259712 = true := triple c21_0_0_2_0_2_0_2_2_0 c21_0_0_2_0_2_0_2_2_1 c21_0_0_2_0_2_0_2_2_2
noncomputable def t21_0_0_2_0_2_0_2 : NCover := .three t21_0_0_2_0_2_0_2_0 t21_0_0_2_0_2_0_2_1 t21_0_0_2_0_2_0_2_2
theorem c21_0_0_2_0_2_0_2 : gSafe mask 38 38 t21_0_0_2_0_2_0_2 314715 419904 = true := triple c21_0_0_2_0_2_0_2_0 c21_0_0_2_0_2_0_2_1 c21_0_0_2_0_2_0_2_2
noncomputable def t21_0_0_2_0_2_0 : NCover := .three t21_0_0_2_0_2_0_0 t21_0_0_2_0_2_0_1 t21_0_0_2_0_2_0_2
theorem c21_0_0_2_0_2_0 : gSafe mask 38 38 t21_0_0_2_0_2_0 34779 139968 = true := triple c21_0_0_2_0_2_0_0 c21_0_0_2_0_2_0_1 c21_0_0_2_0_2_0_2
noncomputable def t21_0_0_2_0_2_1 : NCover := tree 0xc0507002e004e0283801700260507002e004c0a0e005c0098141c00b8013
theorem c21_0_0_2_0_2_1 : gSafe mask 38 38 t21_0_0_2_0_2_1 81435 139968 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2_2 : NCover := tree 0x2a803f426fa00ad006ea8403015b801707fea840b081e101d020b80170826106c01984e34035a8063500958017024e048d0996a810b408781134083a010301fe03ec01de005c075a131c08ba80575406d80df01c6039d4027a014d03dea04db09ae134c099e005c00ba01ff002e005d03e681f703f6804b40238043
theorem c21_0_0_2_0_2_2 : gSafe mask 38 38 t21_0_0_2_0_2_2 128091 139968 = true := by decide +kernel
noncomputable def t21_0_0_2_0_2 : NCover := .three t21_0_0_2_0_2_0 t21_0_0_2_0_2_1 t21_0_0_2_0_2_2
theorem c21_0_0_2_0_2 : gSafe mask 38 38 t21_0_0_2_0_2 34779 46656 = true := triple c21_0_0_2_0_2_0 c21_0_0_2_0_2_1 c21_0_0_2_0_2_2
noncomputable def t21_0_0_2_0 : NCover := .three t21_0_0_2_0_0 t21_0_0_2_0_1 t21_0_0_2_0_2
theorem c21_0_0_2_0 : gSafe mask 38 38 t21_0_0_2_0 3675 15552 = true := triple c21_0_0_2_0_0 c21_0_0_2_0_1 c21_0_0_2_0_2
noncomputable def t21_0_0_2_1 : NCover := tree 0xc12ee097704bb0977412ec25dc142c25d84bb097612ec25dc12ec25d84bf
theorem c21_0_0_2_1 : gSafe mask 38 38 t21_0_0_2_1 8859 15552 = true := by decide +kernel
noncomputable def t21_0_0_2_2 : NCover := tree 0xd050f8287850f0a2e145e0a1f05130a1e143c287850f
theorem c21_0_0_2_2 : gSafe mask 38 38 t21_0_0_2_2 14043 15552 = true := by decide +kernel
noncomputable def t21_0_0_2 : NCover := .three t21_0_0_2_0 t21_0_0_2_1 t21_0_0_2_2
theorem c21_0_0_2 : gSafe mask 38 38 t21_0_0_2 3675 5184 = true := triple c21_0_0_2_0 c21_0_0_2_1 c21_0_0_2_2
noncomputable def t21_0_0 : NCover := .three t21_0_0_0 t21_0_0_1 t21_0_0_2
theorem c21_0_0 : gSafe mask 38 38 t21_0_0 219 1728 = true := triple c21_0_0_0 c21_0_0_1 c21_0_0_2
noncomputable def t21_0_1_0 : NCover := tree 0xc01bc037806f
theorem c21_0_1_0 : gSafe mask 38 38 t21_0_1_0 1083 3456 = true := by decide +kernel
noncomputable def t21_0_1_1_0 : NCover := tree 0x18241aa028c08de005c103c8493091e120c241809b404dc120c241848b
theorem c21_0_1_1_0 : gSafe mask 38 38 t21_0_1_1_0 2811 10368 = true := by decide +kernel
noncomputable def t21_0_1_1_1 : NCover := tree 0xab011bc00b8207808de005c10384c302378017040f04bb01058017040f04bb097612fc051a80bf9825b84bba097612ec25d84bb0976126d093612de825984ab825584ab825784ab0956125d025384a3093e126e8247848f092e123c247809b
theorem c21_0_1_1_1 : gSafe mask 38 38 t21_0_1_1_1 6267 10368 = true := by decide +kernel
noncomputable def t21_0_1_1_2 : NCover := tree 0x50136a123d424daa86070c0617fd0bf6a17dd0be617bc2f5a179c2f180bf542ef85db50bae174c08de005c10380a3
theorem c21_0_1_1_2 : gSafe mask 38 38 t21_0_1_1_2 9723 10368 = true := by decide +kernel
noncomputable def t21_0_1_1 : NCover := .three t21_0_1_1_0 t21_0_1_1_1 t21_0_1_1_2
theorem c21_0_1_1 : gSafe mask 38 38 t21_0_1_1 2811 3456 = true := triple c21_0_1_1_0 c21_0_1_1_1 c21_0_1_1_2
noncomputable def t21_0_1 : NCover := .two t21_0_1_0 t21_0_1_1
theorem c21_0_1 : gSafe mask 38 38 t21_0_1 1083 1728 = true := pair c21_0_1_0 c21_0_1_1
noncomputable def t21_0 : NCover := .two t21_0_0 t21_0_1
theorem c21_0 : gSafe mask 38 38 t21_0 219 864 = true := pair c21_0_0 c21_0_1
noncomputable def t21_1 : NCover := tree 0x8463
theorem c21_1 : gSafe mask 38 38 t21_1 651 864 = true := by decide +kernel
noncomputable def t21 : NCover := .two t21_0 t21_1
theorem c21 : gSafe mask 38 38 t21 219 432 = true := pair c21_0 c21_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
