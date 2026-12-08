import Collatz.Community.Ledger.TriplingLowClockNinthPacking

namespace CollatzConjecture.TriplingLowClockNinthTree
open TriplingLowClockListRank (NCover nSafe)
open TriplingLowClockNinthRank (banned)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def c2 : NCover := tree 0x2cf7
theorem h2 : nSafe banned 38 38 c2 2 2=true := by decide +kernel

def c6 : NCover := tree 0x2d03
theorem h6 : nSafe banned 38 38 c6 3 16=true := by decide +kernel

def c8 : NCover := tree 0x28c7
theorem h8 : nSafe banned 38 38 c8 11 48=true := by decide +kernel

def c13 : NCover := tree 0x2b4def1c78e3c71e38f047a83ed48a634b522d8bad528398eca6693ecc6ea137536fc3971cbce531cb8e5d4e36a54e5616f831cb8e5cdfea0ab6259c4b375d92cc9663ef43ef12be74392bc95e4af
theorem h13 : nSafe banned 38 38 c13 27 2592=true := by decide +kernel

def c14 : NCover := tree 0xab176e2edcf9f2ed976cbb65db07daad12ccbae4b325992cc7deb40ab055975c1560ab8157175c1560ab055ac0ab81565d705582ae05582ae05582acbaf40ab2eb82ac1560ab625792be25792bcbae1f761cb8e5e1cbc9fc72e137411f0e3c71f0e3e1c7c94c71e38f
theorem h14 : nSafe banned 38 38 c14 891 2592=true := by decide +kernel

def c15 : NCover := tree 0xa823c71ea8e5c26ea1f7257a8fbc9660ab4bb60fb
theorem h15 : nSafe banned 38 38 c15 1755 2592=true := by decide +kernel

def c16 : NCover := tree 0x6541f7472f3979d3ce5f204ce5e72f509bd1d0ce8674f8e868133a19d0d51f7d204cebe75f3afc75f3a79d7c156a98b98b6e74f2dbc5b72db9d3e40996dcb6e5b70fba08f417ea87bcabe41342ce67f596bf241d6be907483823d6922eb8b48bae2d22e0fb56843a4fe49fa4fd6ce1f741568fbe4abc36e5b3a55d2ae84de5d3c92f5d3a4bd25f096e12dce1712d896c4b7425b84b7096c4b7096dde625b12d896c4b625b
theorem h16 : nSafe banned 38 38 c16 315 864=true := by decide +kernel

def c18 : NCover := tree 0x15047c36b343c36b1b59a1d543ef05ae0b58dac2d616b60b585ae1b585ac2d60ab426f436b3438dac6d668741f746871b58dacd0e36b
theorem h18 : nSafe banned 38 38 c18 603 2592=true := by decide +kernel

def c19 : NCover := tree 0x2aa13753a59b7d37fa71b52a66db0b5aa4531a5a8bac8b6a63727da941cc7653307da82fd482687bcabe99fc2ce08f
theorem h19 : nSafe banned 38 38 c19 1467 2592=true := by decide +kernel

def c20 : NCover := tree 0x15550f7c55fa2afa48cabe55f2af957c826859e33fd19fc23e11f33f847ccfe0bf047a83ed549f66374a6698eca0e916c5d6914c696aa6ff54a9c6db823e6db608f9b6c23eb0b8db692336d9c6d8dbe6df92466df36fc74b3a5c74b823e74b08f847c26eb05ac2d705ac2d705ac23e16b0fba0ab60b5c16b0b5c16b0b5847c2d63ef
theorem h20 : nSafe banned 38 38 c20 2331 2592=true := by decide +kernel

def c21 : NCover := tree 0x2133
theorem h21 : nSafe banned 38 38 c21 171 288=true := by decide +kernel

def c23 : NCover := tree 0xcb049c24f049c24f38dc24e1275cde08f099a133682fe17f09385fc24e823e417eb05fc24e17f0b3c1270bf85fc24e17f5411eb049c24f2a5a730387bc826127093a167824f049c24f30f09382fe824f049dc66127093849c24e133
theorem h23 : nSafe banned 38 38 c23 75 432=true := by decide +kernel

def c26 : NCover := tree 0x15047c2a3542cf0d3943de969cc0e4131518a8c17e82fe1518a8d4af42a352b8a8ea8f38a8c5462a31518a8c5462a3
theorem h26 : nSafe banned 38 38 c26 219 2592=true := by decide +kernel

def c27 : NCover := tree 0x168417483c41620b105c20b105c20b105a99c416ab082e9c9882c417082c417082c416a670b3a87be4c0e5a74b4e607105904c17e08f
theorem h27 : nSafe banned 38 38 c27 1083 2592=true := by decide +kernel

def c28 : NCover := tree 0xaa0bf5209a969cc0e1ef5943af37819859c11eaa4531a5a916c5d7448329d94ee29d95cca77453b58d94eca7653b07daa0ab57e7aac3be01f2b7910e887910f221c906483241aaedb667ef9789fbadc7de87dd558c719f631ab27d9cbb27e2f698b68907120e0b64838906ff7241d4e4f26b935c9ae4d7a58d935c9ae4d726b935e589cb132b995ccae6137
theorem h28 : nSafe banned 38 38 c28 1947 2592=true := by decide +kernel

def c29 : NCover := tree 0x2133
theorem h29 : nSafe banned 38 38 c29 651 864=true := by decide +kernel

def c30 : NCover := tree 0x2ca08f417eaa5a730387bc826859e0a5b2de0a5b2dc296d414b829614b5e670a70a5852c297052ea8296ed70a5852c29614b0a5852c29614b0a5c14b41f6993829614b53260fb553260fb55e7e1f74156be8c7de84dddee823da2cd966de27459b68f966cb3659b2cd82fd5601dc03b01dca981cb4e1ef20980ec0768f36479d00ee50603b01d80ec07616705f823e807603b8f580ed1e6133
theorem h30 : nSafe banned 38 38 c30 363 432=true := by decide +kernel

def c32 : NCover := tree 0x321335047c7af64959ebcf5e0bf3d7aa1375a13d89ed25627b13dc27b925627b13d89ed57e671b37fa82ac8ae87de5b79c9ce4ea914c696a45b175a94cd31d941d31b93ec1f6aa72744f613741f65cf4f5e08f099a133555175916e2e7c5cf2e7c5cf531b93ed299a50731d973cb9e8d2c8a60fb543ef1c9ce4eb6f48ae0ab426f09ee13dc27b13dc5fc4f627b411eac9ec2cec9dc8260bf
theorem h32 : nSafe banned 38 38 c32 123 432=true := by decide +kernel

def c34 : NCover := tree 0x2133
theorem h34 : nSafe banned 38 38 c34 267 864=true := by decide +kernel

def c36 : NCover := tree 0x2b11cd226c4734a191cd43ef250c8e647341564575688e64734a1a44c8e6916c5d6914c6960fb6489aa1674d866d735982fc8e608f
theorem h36 : nSafe banned 38 38 c36 699 2592=true := by decide +kernel

def c40 : NCover := tree 0x15622b868c8ae3ef055ad068e0d1868e0d1868e0d1c1a383461a383461a3931e1a30d1868c3461a38347034c3460d3069868d3161f7
theorem h40 : nSafe banned 38 38 c40 1563 20736=true := by decide +kernel

def c41 : NCover := tree 0x509baabf338d9bfe95815f02bc15f02bc15f540af4c782bc15e0af05782bc15e0af057abbea057d02bc15f02be4c782bc15e0af05782bc15e0af05782bc15f0cf057c0af057d02bc15f0af05782be836f498c36e1b70dbc1b70dbc1b7836f06dc36f41b7836e1b779d86dc36e1b70db86dc36f2d40d3a56d834c1a60d3069834c1a60d3069834d577d034c1a7034c1a740d3069ab6c1a60d3069834e069c0d3665834c1a72ccb9b9834c1a60d3
theorem h41 : nSafe banned 38 38 c41 11931 20736=true := by decide +kernel

def c42 : NCover := tree 0x141f6a34b229aa5334a0e63b4c6e4fb45d645b
theorem h42 : nSafe banned 38 38 c42 6747 10368=true := by decide +kernel

def c43 : NCover := tree 0x165536b9b0c2ce6b305fa0bf50b3a6d73619acd4d66a6c336b859c17e08f
theorem h43 : nSafe banned 38 38 c43 4155 5184=true := by decide +kernel

def c44 : NCover := tree 0x2aa914c696a2eb22dc997932e2674cba98dc9f694cd31d941c1f6a82ac8ae87dd22bc89f913e26784cf099e133899d78e267133c89f44fae1e6455a2ad70e137909ba2ae133c267133cbc7133899c4ce2675156137411ea6b353619b5c2ce0bf
theorem h44 : nSafe banned 38 38 c44 2427 2592=true := by decide +kernel

def c45 : NCover := tree 0x19a66a823d50b3a6c336b9acc17eab4403201a5ed2f64030fba0ab47df115c8ae403426f4967201900c80696741f6a4531a5a8bac8b74947201900d28e403099a133571d823d528e0fb548ae0ab52f61f752ce137
theorem h45 : nSafe banned 38 38 c45 411 432=true := by decide +kernel

def c49 : NCover := tree 0x2133
theorem h49 : nSafe banned 38 38 c49 43 864=true := by decide +kernel

def c50 : NCover := tree 0x19505fc2dba16d8b6df7f4ad716d8b6c5b62db16dc2db16dc2db16dcdff16d8b6c11eb452ca8654307db426384c626384c626356b898c4c6263426f319ce4672356a1318b9c4c6263131898c4c6c723391b19c26e83ee90f950ca86caa52749eec68e52eb89c3dea2b05fa0bf543de5f34a4e97ec9eea2b54f3616754bf64f7293a1ef2f982fc11ea08f417ed50c6d527b97eca4e97cc3de31b18d8c6c63631b18dd0c6e18da87bcbe6a5fb27b949c63631b18d8c6d456a84dce4626362a1950e2a1950df0e0fb
theorem h50 : nSafe banned 38 38 c50 475 864=true := by decide +kernel

def c52 : NCover := tree 0x14266aa38309babfd546de2eba245922e733922c917122e535922c91648b245963c1f6a0bfa317c62f317a9adc2662fa8ef98bcc5e62f53cd859d4be61ef4a4e97ec9ee08f
theorem h52 : nSafe banned 38 38 c52 187 1296=true := by decide +kernel

def c53 : NCover := tree 0x5558b1ec49c69658f685ef0bdc5ef21b17bc2f785ef42f778b8bdc5ee2f717b8bdc5eec36f86df0dbd95dc55c6de36f1b78bac1f6caffa0a7853e0a7853eaa829e14f829f053c29eab20e366c8343eefd30a7853c29e14f0a7853c29e14f0a7853c29e14f0a7853d87070e0c7070e0e8706f731c18e0c7063831c184dd047aa87bcbe6a5fb27b949d0b39e6c17e133
theorem h53 : nSafe banned 38 38 c53 619 1296=true := by decide +kernel

def c54 : NCover := tree 0x284cd550b3cc32e02679b3cda949d27b97ed0f797cc17e08f507db4b6b2c7963cb1e58f5175c36f1b7c36f5b58dbd61064fb5283c35ca67087e10f887e3f3887c43f087e10f887e843e21fa10f87fc43e21f10f887c43e21f
theorem h54 : nSafe banned 38 38 c54 1051 1296=true := by decide +kernel

def c55 : NCover := tree 0x1644dea0bf57b823d411ecaf7267c4cf92f933c17f09be13789be84df10713789bc4de26f613789be137cadf13789bc4de823e267c4cf899e4cf56f933c99e133
theorem h55 : nSafe banned 38 38 c55 331 432=true := by decide +kernel

def c56 : NCover := tree 0x1a42660cb5a065c0cb065c0cb8197293065832c1960cb065b032c196c0cb6fb832c17e08f099a133065ca823e6065832e3260bf065832e065832ea72d832c1960cb065832c19613342660cb419613342660cb
theorem h56 : nSafe banned 38 38 c56 91 144=true := by decide +kernel

def c57 : NCover := tree 0x28cb
theorem h57 : nSafe banned 38 38 c57 139 144=true := by decide +kernel

def c62 : NCover := tree 0x3215f5470e0d705bb2223a5ae733399a733111a2238e671ccc32e1970cbaab44cb832e197265865c9964cb6265870c3866c74d769adccce998cd5e32751abaaa6f5a3c4ff27f980d59b668b8c066033df841d555375927d9df95dd24d939c446a980c6ae107464e4cb416e8e1c1ae15f42beaa32789964cb95e60df265a1076301980e579980c1be357549ce49b524f9bad2bbaa2be496863111a835c70e0b7
theorem h62 : nSafe banned 38 38 c62 7 432=true := by decide +kernel

def c63 : NCover := tree 0x2b2a5d3193a8d5cbc61074b5e2235111a926c9cea5775f3c5af8b5e5af76196bd464eab070c3873bfc3861c3363c5d32e9b33780ba9adccce6bb4cc66af420e8d5d690993fc9fead1d4dec5e32f1c5e37a5978d345b36d5083a93fd4d167f78bc65e33df8d5d53319abd4d76999cd6f174cba72870cd8ea1c3425870cba65d3193c888cb5eaa6eb24fa5775f3a4e724d888d11196bd05bc835c70e8e1c1ae835c70e15f
theorem h63 : nSafe banned 38 38 c63 151 432=true := by decide +kernel

def c66 : NCover := tree 0x2a0b741ae387554d5e663550e1a12c3869b1c3869aed3339adc64eaa7bf4d167f727f8d5c20eaa49f375a57750c6a2bd68b565ab8f7c5ab8b5705f2d596acb56ca2e2b6c95e34e926c9ce223
theorem h66 : nSafe banned 38 38 c66 295 2592=true := by decide +kernel

def c67 : NCover := tree 0x2aa8d5d27fa7bf4fee68b083a32753319abd53339adcd76a1c3438684b43866c74446a4e724da9bac93eaa2be9d3ac9e32fbbed64e8632bba8e1c1ae0b7
theorem h67 : nSafe banned 38 38 c67 1159 2592=true := by decide +kernel

def c68 : NCover := tree 0xaa0d71c382dd555a2efd78936f1b24d939d5431c4a781264a7253d129c94f129d457cecc94e4a725395dda24f927dd3649f24f9bac446ab041e820e107820e1078df841c20e1075b67041c20f3f6c20e1076820ef77083841c20ed7746aea9fdcd167bf27faa9aed35b999d43866c75425870c3869abccc6327
theorem h68 : nSafe banned 38 38 c68 2023 2592=true := by decide +kernel

end CollatzConjecture.TriplingLowClockNinthTree
