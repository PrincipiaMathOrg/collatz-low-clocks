import Collatz.Community.Ledger.TriplingEightCommonPackedCover
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t116_0_0_0 : NCover := tree 0x156533e763f1f3f1f454fc54ed5143f4ecec02f300173b3714438fc7c3f2b3f273f233f1f63f1f3f1f8fc0c2e3cfc0e82e3cfc0cfc0cfc7cfc7e3f1f3f1f8fc7cfc7cfc6cfc7d8fc1d68fc1cfc1cfc6cfc1cfc5c552d15a763f133f133f074568c3f0f00173f0ba3f030b8f3f033f078fc1cfc0cfc0ccfad513bb13b7514e314df5173317374e27d40143001714030050c005c500d389b389734033347
theorem c116_0_0_0 : gSafe mask 38 38 t116_0_0_0 367 10368=true := by decide +kernel
noncomputable def t116_0_0_1 : NCover := tree 0x5516031607340b135b
theorem c116_0_0_1 : gSafe mask 38 38 t116_0_0_1 5551 10368=true := by decide +kernel
noncomputable def t116_0_0 : NCover := .two t116_0_0_0 t116_0_0_1
theorem c116_0_0 : gSafe mask 38 38 t116_0_0 367 5184=true := pair c116_0_0_0 c116_0_0_1
noncomputable def t116_0_1 : NCover := tree 0x1134f
theorem c116_0_1 : gSafe mask 38 38 t116_0_1 2959 5184=true := by decide +kernel
noncomputable def t116_0 : NCover := .two t116_0_0 t116_0_1
theorem c116_0 : gSafe mask 38 38 t116_0 367 2592=true := pair c116_0_0 c116_0_1
noncomputable def t116_1_0_0 : NCover := tree 0x554994cdeed4dedc995d4685cdeaea3f2f3f433f433f438fcbcfd0cfd0e8fcce3f3b8fcecfcfcfcecfcecfcecfcee3f3ba8fcecfcee3f3b3f3b8fcecfced4999cdecd3f334fccce38cfcecfcecfcecfcecfcce8fc0e50768c005c005d38e30768c005c005d37b326673f033f033f038fc0cfc0c2e3d4decc999d4997ce38cfc0d194b37bf4658e3f333f2f3f03
theorem c116_1_0_0 : gSafe mask 38 38 t116_1_0_0 1663 10368=true := by decide +kernel
noncomputable def t116_1_0_1_0_0 : NCover := tree 0x1a3f838fe0cfe0cfe0e3f833f833f83a3f033f5b3f038fc0e3f033f033f033f035543d63000b3d5f3c3b60b8f3f033f0363f033f030b8f82e3cfc0cfc0cfc0d47ccc3f5700173f538fc0c2e3cfc0d4701c700cfc0ea3f3b8fcecfcecfcfcfcecfcccfcee3f3b3f33a3f3b3f473f3b3f3b3f3b3f3b
theorem c116_1_0_1_0_0 : gSafe mask 38 38 t116_1_0_1_0_0 6847 41472=true := by decide +kernel
noncomputable def t116_1_0_1_0_1_0 : NCover := tree 0x1a3f7f3f7b8fdde3f733f733f733f6f8fd9d8fd9cfd9e3f673f673f6ba3f673f6b3f673f673f673f678fd7cfd8e3f5f8fd7e3f5f3f5f3f5f3f5f3f5f
theorem c116_1_0_1_0_1_0 : gSafe mask 38 38 t116_1_0_1_0_1_0 27583 124416=true := by decide +kernel
noncomputable def t116_1_0_1_0_1_1 : NCover := tree 0x168fcccfcee3f3b3f3b8fcecfcecfd1e3f3b3f338fcecfcee3f3b3f3f3f3b3f3b8fcee4fd2cfd3cfcccfced8fd3cfcccfcee3f3b3f4b3f33
theorem c116_1_0_1_0_1_1 : gSafe mask 38 38 t116_1_0_1_0_1_1 69055 124416=true := by decide +kernel
noncomputable def t116_1_0_1_0_1_2 : NCover := tree 0x698fc0cfc0cfc0e3f033f033f033f033f038fc0c2e3cfc0e3f033f033f5b
theorem c116_1_0_1_0_1_2 : gSafe mask 38 38 t116_1_0_1_0_1_2 110527 124416=true := by decide +kernel
noncomputable def t116_1_0_1_0_1 : NCover := .three t116_1_0_1_0_1_0 t116_1_0_1_0_1_1 t116_1_0_1_0_1_2
theorem c116_1_0_1_0_1 : gSafe mask 38 38 t116_1_0_1_0_1 27583 41472=true := triple c116_1_0_1_0_1_0 c116_1_0_1_0_1_1 c116_1_0_1_0_1_2
noncomputable def t116_1_0_1_0 : NCover := .two t116_1_0_1_0_0 t116_1_0_1_0_1
theorem c116_1_0_1_0 : gSafe mask 38 38 t116_1_0_1_0 6847 20736=true := pair c116_1_0_1_0_0 c116_1_0_1_0_1
noncomputable def t116_1_0_1_1 : NCover := tree 0x6196719671967
theorem c116_1_0_1_1 : gSafe mask 38 38 t116_1_0_1_1 17215 20736=true := by decide +kernel
noncomputable def t116_1_0_1 : NCover := .two t116_1_0_1_0 t116_1_0_1_1
theorem c116_1_0_1 : gSafe mask 38 38 t116_1_0_1 6847 10368=true := pair c116_1_0_1_0 c116_1_0_1_1
noncomputable def t116_1_0 : NCover := .two t116_1_0_0 t116_1_0_1
theorem c116_1_0 : gSafe mask 38 38 t116_1_0 1663 5184=true := pair c116_1_0_0 c116_1_0_1
noncomputable def t116_1_1_0_0_0_0_0 : NCover := tree 0x16a0b8f3f033f038fc0d000cfc0e3f0340073f0354dcbcdcccdcccfe8d3f338fffcdcccfcee58fffcfcecfcccfcccdcae9001cfc0cfc0e3f030b8f3f038fc0cfc0d000d4fe7d8febe3f7f3fc78fdbcfddcffdc540b0017385f4fe1c3e3700173e33372b
theorem c116_1_1_0_0_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0_0_0 4255 165888=true := by decide +kernel
noncomputable def t116_1_1_0_0_0_0_1 : NCover := tree 0x164fcce3fff3f333f3b98fc0d000cfc0cfc0d0768c005c005c1da30017001782e3cfc0cfc0e3faf1502c005ce17e8fddcfdbcffdcff1cfdfe8ff2e3fc73f7f8ffdcfddcfdbcfebcfcce8fc0cfc0c2e3cfc0c1da300170017
theorem c116_1_1_0_0_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_0_0_1 87199 165888=true := by decide +kernel
noncomputable def t116_1_1_0_0_0_0 : NCover := .two t116_1_1_0_0_0_0_0 t116_1_1_0_0_0_0_1
theorem c116_1_1_0_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0_0 4255 82944=true := pair c116_1_1_0_0_0_0_0 c116_1_1_0_0_0_0_1
noncomputable def t116_1_1_0_0_0_1 : NCover := tree 0x5a3f038fc0cfc0c2e3c1da3001700173f333fcfaa8ff4cff5cff4cff4cff4cff4cff4cff4e3fd38ff4e3f633fd33fd33fd33fd364d68e3f033f03400782e3cfc0cfc0e3f0340033f0349a3c9a4e3f333f3b3fff
theorem c116_1_1_0_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_0_1 45727 82944=true := by decide +kernel
noncomputable def t116_1_1_0_0_0 : NCover := .two t116_1_1_0_0_0_0 t116_1_1_0_0_0_1
theorem c116_1_1_0_0_0 : gSafe mask 38 38 t116_1_1_0_0_0 4255 41472=true := pair c116_1_1_0_0_0_0 c116_1_1_0_0_0_1
noncomputable def t116_1_1_0_0_1 : NCover := tree 0x68fcecfffcfccd3ff36a3fe73fe73faf3fe73fe73fe78ff9cff9e3fe78ff9cff9cffacff9d18f3463ad4d1ccd1be8ff8cff7cff6cff7cff6d69001cfc0cfc0e3f033f0340038fc0cfc0c2e3d5499bc99ccd63d267b2677499fc34630017345f3ff3
theorem c116_1_1_0_0_1 : gSafe mask 38 38 t116_1_1_0_0_1 24991 41472=true := by decide +kernel
noncomputable def t116_1_1_0_0 : NCover := .two t116_1_1_0_0_0 t116_1_1_0_0_1
theorem c116_1_1_0_0 : gSafe mask 38 38 t116_1_1_0_0 4255 20736=true := pair c116_1_1_0_0_0 c116_1_1_0_0_1
noncomputable def t116_1_1_0_1 : NCover := tree 0x1681da3001700178fc0cfc0cfc0cfc0d3f3363f333f3b3f3358fcccfcccfcecfcce3f333f333f3b8febe8fddcffdcfdbcfdfcff1cff2e18fb18fb18fb
theorem c116_1_1_0_1 : gSafe mask 38 38 t116_1_1_0_1 14623 20736=true := by decide +kernel
noncomputable def t116_1_1_0 : NCover := .two t116_1_1_0_0 t116_1_1_0_1
theorem c116_1_1_0 : gSafe mask 38 38 t116_1_1_0 4255 10368=true := pair c116_1_1_0_0 c116_1_1_0_1
noncomputable def t116_1_1_1 : NCover := tree 0x1191f
theorem c116_1_1_1 : gSafe mask 38 38 t116_1_1_1 9439 10368=true := by decide +kernel
noncomputable def t116_1_1 : NCover := .two t116_1_1_0 t116_1_1_1
theorem c116_1_1 : gSafe mask 38 38 t116_1_1 4255 5184=true := pair c116_1_1_0 c116_1_1_1
noncomputable def t116_1 : NCover := .two t116_1_0 t116_1_1
theorem c116_1 : gSafe mask 38 38 t116_1 1663 2592=true := pair c116_1_0 c116_1_1
noncomputable def t116 : NCover := .two t116_0 t116_1
theorem c116 : gSafe mask 38 38 t116 367 1296=true := pair c116_0 c116_1
noncomputable def t106_0_0_0 : NCover := tree 0x5516071603340b135b
theorem c106_0_0_0 : gSafe mask 38 38 t106_0_0_0 943 10368=true := by decide +kernel
noncomputable def t106_0_0_1_0_0 : NCover := tree 0x14d00d514df14e3634078d01cd01e4e27d40143001714030050c005c500d389b389734073407340745ccc5cdd13b713bb
theorem c106_0_0_1_0_0 : gSafe mask 38 38 t106_0_0_1_0_0 6127 41472=true := by decide +kernel
noncomputable def t106_0_0_1_0_1 : NCover := tree 0x1558cfbccfbe0e2ec005ce2dccfbccfbc569d154b950fd50fe38b338b38e2cce2cce2cccfad554e2accdce335b335b8cd6ccd6ce2accd5ccd4d54cded4ce0ce2accdfd54e2ace2acce6e339f339f8ce7ce2acce7d68e2bce2ace2ac1ccf001733a738ab33a333ab4e2ad33d333cf33775454ec54fe8cf5d38a74510d143f38a333d733d733d733e7
theorem c106_0_0_1_0_1 : gSafe mask 38 38 t106_0_0_1_0_1 26863 41472=true := by decide +kernel
noncomputable def t106_0_0_1_0 : NCover := .two t106_0_0_1_0_0 t106_0_0_1_0_1
theorem c106_0_0_1_0 : gSafe mask 38 38 t106_0_0_1_0 6127 20736=true := pair c106_0_0_1_0_0 c106_0_0_1_0_1
noncomputable def t106_0_0_1_1 : NCover := tree 0x13347
theorem c106_0_0_1_1 : gSafe mask 38 38 t106_0_0_1_1 16495 20736=true := by decide +kernel
noncomputable def t106_0_0_1 : NCover := .two t106_0_0_1_0 t106_0_0_1_1
theorem c106_0_0_1 : gSafe mask 38 38 t106_0_0_1 6127 10368=true := pair c106_0_0_1_0 c106_0_0_1_1
noncomputable def t106_0_0 : NCover := .two t106_0_0_0 t106_0_0_1
theorem c106_0_0 : gSafe mask 38 38 t106_0_0 943 5184=true := pair c106_0_0_0 c106_0_0_1
noncomputable def t106_0_1 : NCover := tree 0x1134f
theorem c106_0_1 : gSafe mask 38 38 t106_0_1 3535 5184=true := by decide +kernel
noncomputable def t106_0 : NCover := .two t106_0_0 t106_0_1
theorem c106_0 : gSafe mask 38 38 t106_0 943 2592=true := pair c106_0_0 c106_0_1
noncomputable def t106_1_0_0_0_0 : NCover := tree 0x5547cce385b8e16ce16e385b385b385b385b6385b385b8e16e8e16ce16ce16ce16ce16ce16ea385b385b8e16ce16ce16ce16ce16ce16ce16e385b8e16ce16e8e16ce16ce16ce16ce16ce16d8e16ce16ce15e91c031c07385b385b385b385b
theorem c106_1_0_0_0_0 : gSafe mask 38 38 t106_1_0_0_0_0 2239 41472=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_0 : NCover := tree 0x58dfae37eba37eb37eb37eb37eb37eb37eb37eb95382b4e0ed0e0bc005c005ce13d383f538433847384b4dfbd381b54dffce00ce01d0e04c005ce03ce02d5381b38d337ef38d3a8e31ce31ce31ce31ce31e8e31ce31e38c738c738c738c738c78e31e38c738c738c738c7
theorem c106_1_0_0_0_1_0 : gSafe mask 38 38 t106_1_0_0_0_1_0 22975 82944=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1_0 : NCover := tree 0x1a29a338d729a329a3a38d329a329a329a329a3
theorem c106_1_0_0_0_1_1_0 : gSafe mask 38 38 t106_1_0_0_0_1_1_0 64447 248832=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1_1_0 : NCover := tree 0x6526430df3c005cdf2d37d34991d73de54991cdf5cdf4d0df3c005cdf2c990d4990c37cf001737cb537d7264737d3537d34991cdf5d26430df3c005cdf2d438db001737cb2643537d7264737d3
theorem c106_1_0_0_0_1_1_1_0 : gSafe mask 38 38 t106_1_0_0_0_1_1_1_0 147391 497664=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1_1_1 : NCover := tree 0x6937c3537e74992cdf8d37df37db9537df37db4df9d37e3264b37c34df0d4df6cdf7d4992cdf8cdf9e5537e3264b37e74df6cdf7cdf0d37c3537e74df8c992d37df37db54df7cdf6d4992cdf8cdf9cdf0d37c3537db37df4df9d37e3264b54df9d264b37e34df6cdf7cdf0d8df0e37c337c337c337c35cf7
theorem c106_1_0_0_0_1_1_1_1 : gSafe mask 38 38 t106_1_0_0_0_1_1_1_1 396223 497664=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1_1 : NCover := .two t106_1_0_0_0_1_1_1_0 t106_1_0_0_0_1_1_1_1
theorem c106_1_0_0_0_1_1_1 : gSafe mask 38 38 t106_1_0_0_0_1_1_1 147391 248832=true := pair c106_1_0_0_0_1_1_1_0 c106_1_0_0_0_1_1_1_1
noncomputable def t106_1_0_0_0_1_1_2 : NCover := tree 0x550e37c005cdf2c990d37d34df5c991d537df37db5264b37e337e737c3
theorem c106_1_0_0_0_1_1_2 : gSafe mask 38 38 t106_1_0_0_0_1_1_2 230335 248832=true := by decide +kernel
noncomputable def t106_1_0_0_0_1_1 : NCover := .three t106_1_0_0_0_1_1_0 t106_1_0_0_0_1_1_1 t106_1_0_0_0_1_1_2
theorem c106_1_0_0_0_1_1 : gSafe mask 38 38 t106_1_0_0_0_1_1 64447 82944=true := triple c106_1_0_0_0_1_1_0 c106_1_0_0_0_1_1_1 c106_1_0_0_0_1_1_2
noncomputable def t106_1_0_0_0_1 : NCover := .two t106_1_0_0_0_1_0 t106_1_0_0_0_1_1
theorem c106_1_0_0_0_1 : gSafe mask 38 38 t106_1_0_0_0_1 22975 41472=true := pair c106_1_0_0_0_1_0 c106_1_0_0_0_1_1
noncomputable def t106_1_0_0_0 : NCover := .two t106_1_0_0_0_0 t106_1_0_0_0_1
theorem c106_1_0_0_0 : gSafe mask 38 38 t106_1_0_0_0 2239 20736=true := pair c106_1_0_0_0_0 c106_1_0_0_0_1
noncomputable def t106_1_0_0_1 : NCover := tree 0x11967
theorem c106_1_0_0_1 : gSafe mask 38 38 t106_1_0_0_1 12607 20736=true := by decide +kernel
noncomputable def t106_1_0_0 : NCover := .two t106_1_0_0_0 t106_1_0_0_1
theorem c106_1_0_0 : gSafe mask 38 38 t106_1_0_0 2239 10368=true := pair c106_1_0_0_0 c106_1_0_0_1
noncomputable def t106_1_0_1 : NCover := tree 0x154de7cde8c658d54dedc995d4deac685d55637af37af8debcdebe37af37af38eb38e738e738e738e74997ce38d37b326674deec994d37bf194b
theorem c106_1_0_1 : gSafe mask 38 38 t106_1_0_1 7423 10368=true := by decide +kernel
noncomputable def t106_1_0 : NCover := .two t106_1_0_0 t106_1_0_1
theorem c106_1_0 : gSafe mask 38 38 t106_1_0 2239 5184=true := pair c106_1_0_0 c106_1_0_1
noncomputable def t106_1_1_0 : NCover := tree 0x1191f
theorem c106_1_1_0 : gSafe mask 38 38 t106_1_1_0 4831 10368=true := by decide +kernel
noncomputable def t106_1_1_1_0 : NCover := tree 0x165375718ff537474dd2c64ce8e3dce3dce3dce3dce3dea38d329a329a329a329a329a38e35ca68ca68e8e3cce3cce3ce38f338f38e3cce3cce3ce8e3cce3ce38f338f338f338f338f318fb
theorem c106_1_1_1_0 : gSafe mask 38 38 t106_1_1_1_0 10015 20736=true := by decide +kernel
noncomputable def t106_1_1_1_1_0 : NCover := tree 0x58e3ee8e3ece3ee38fb38fb390738fb38fb68e3ece3ece3ece3ece3ee38fb8e3ece3ece3ece3ed463ce8e3ece40ce3ed18eb38ff38fb50d18c005cd17c99fe8e3ee38fb00bcc002cd16ce3ece3ece3ec02f3000b345b
theorem c106_1_1_1_1_0 : gSafe mask 38 38 t106_1_1_1_1_0 20383 41472=true := by decide +kernel
noncomputable def t106_1_1_1_1_1 : NCover := tree 0x55a8e3ece3ece3ece3ece3ece3ece3ee38fb8e3ee38fb38fb38fb38fb38fb52693268f68e3ee38fb38fb38fb38fb388738fb35a358e3ee38fb38fb38fb38fb8e3ece3ee38fb38fb38fb68e3ee38fb38fb38fb38fb38fb638fb38fb390b3737a390b38fb38fb8e3ece3ee38fb38fb38fb38fb
theorem c106_1_1_1_1_1 : gSafe mask 38 38 t106_1_1_1_1_1 41119 41472=true := by decide +kernel
noncomputable def t106_1_1_1_1 : NCover := .two t106_1_1_1_1_0 t106_1_1_1_1_1
theorem c106_1_1_1_1 : gSafe mask 38 38 t106_1_1_1_1 20383 20736=true := pair c106_1_1_1_1_0 c106_1_1_1_1_1
noncomputable def t106_1_1_1 : NCover := .two t106_1_1_1_0 t106_1_1_1_1
theorem c106_1_1_1 : gSafe mask 38 38 t106_1_1_1 10015 10368=true := pair c106_1_1_1_0 c106_1_1_1_1
noncomputable def t106_1_1 : NCover := .two t106_1_1_0 t106_1_1_1
theorem c106_1_1 : gSafe mask 38 38 t106_1_1 4831 5184=true := pair c106_1_1_0 c106_1_1_1
noncomputable def t106_1 : NCover := .two t106_1_0 t106_1_1
theorem c106_1 : gSafe mask 38 38 t106_1 2239 2592=true := pair c106_1_0 c106_1_1
noncomputable def t106 : NCover := .two t106_0 t106_1
theorem c106 : gSafe mask 38 38 t106 943 1296=true := pair c106_0 c106_1
noncomputable def t88_0_0_0 : NCover := tree 0x518fb55190b190f258718ff55074bc74ac62fd50963c005c005c964c962c269700170017524fb093dc005c93cd474dc74ed1d431d3f51d1f024ac005c746d1f7341f6b00171f671f6f464dd192f1933
theorem c88_0_0_0 : gSafe mask 38 38 t88_0_0_0 2079 20736=true := by decide +kernel
noncomputable def t88_0_0_1_0 : NCover := tree 0x1183f
theorem c88_0_0_1_0 : gSafe mask 38 38 t88_0_0_1_0 12447 41472=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0_0 : NCover := tree 0x5951847184b184f507edc005c7ecc7e2c9a6e5269b49acc7e2d184f4612c611c9ace26b326b389adc9acc9ace94613d1847184b49a6d07edc005c7ecc7e2e9507edc005c7ecc7e2c9a6d184f4612c611c9abc26ab001700175184f4611c612d47e2c1fb700171fb3269b5269b49a9c7e2d184f4612c611d5184b1847184f51f8b09a8c005c005c9a6d49a6d1f8b09a7c005c005d184f4611c612d51847184b184f49a6d07edc005c7ecc7e2d18531857
theorem c88_0_0_1_1_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_0_0 33183 331776=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0_1 : NCover := tree 0x519271923
theorem c88_0_0_1_1_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_0_1 199071 331776=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0 : NCover := .two t88_0_0_1_1_0_0_0 t88_0_0_1_1_0_0_1
theorem c88_0_0_1_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_0 33183 165888=true := pair c88_0_0_1_1_0_0_0 c88_0_0_1_1_0_0_1
noncomputable def t88_0_0_1_1_0_1_0_0 : NCover := tree 0x118e3
theorem c88_0_0_1_1_0_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_0_0 116127 663552=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_0_1_0 : NCover := tree 0x1a59f789c3c9c2d551b73201b201f186755555204341ca3203f1c9b203b1c77480dd2033480bd202b20274717d1c6f071ac719c718c1c2f00171c1b41ca31c9f1c9b1ca71c2b54708c1c1f00171c1b0709c005c706c705c629d5186f186b202355189318970623c005c622d189b189f18875204718b318af09c1c005c005d89b3c9b3c9b3e26c326c326c389aec27170017001789aec27170017001726bb
theorem c88_0_0_1_1_0_1_0_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_0_1_0 447903 1990656=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_0_1_1 : NCover := tree 0x6a26d326d3a89a9c9a9c9a9c9a9c9a9c9bbe26a726a789a9c9bac9a9c26a30017001726d3518af462cc811d89b9c9b8c9b7e26df26db26d726d3
theorem c88_0_0_1_1_0_1_0_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_0_1_1 1111455 1990656=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_0_1_2 : NCover := tree 0x19a26b326b326b326b326b389ace26b326b326b326b326b389ace26b726b326b326b3
theorem c88_0_0_1_1_0_1_0_1_2 : gSafe mask 38 38 t88_0_0_1_1_0_1_0_1_2 1775007 1990656=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_0_1 : NCover := .three t88_0_0_1_1_0_1_0_1_0 t88_0_0_1_1_0_1_0_1_1 t88_0_0_1_1_0_1_0_1_2
theorem c88_0_0_1_1_0_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_0_1 447903 663552=true := triple c88_0_0_1_1_0_1_0_1_0 c88_0_0_1_1_0_1_0_1_1 c88_0_0_1_1_0_1_0_1_2
noncomputable def t88_0_0_1_1_0_1_0 : NCover := .two t88_0_0_1_1_0_1_0_0 t88_0_0_1_1_0_1_0_1
theorem c88_0_0_1_1_0_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_0 116127 331776=true := pair c88_0_0_1_1_0_1_0_0 c88_0_0_1_1_0_1_0_1
noncomputable def t88_0_0_1_1_0_1_1_0 : NCover := tree 0x426f30017256b
theorem c88_0_0_1_1_0_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_0 282015 663552=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_0 : NCover := tree 0x18269f001700172703a826ab00170017951fdf41feb000318bf07f9c10bc7f8c7f6d1ffb507fcc13fc7fbc7fdc7fec9bfd47f6d1fdf41fe7042f1fe307fac000c62fd47fed1ff707fcc13fc7fbc7fec9abe26fb5507fcc13fc7fbc7fdc7fec7fed1fdb507fac000c62fc1fe7042f1fe31fdf5507f9c10bc7f8c1feb000318bf1fdf1fdb51ffb41ff304ff1fef1ff71ffb26a709a8c005c005e51ffb51ff707fcc13fc7fbc7fed1fdb507fac000c62fc1fe7042f1fe31fdf26f7547fed07fcc13fc7fbc7fdc7fed47f7d07f9c10bc7f8c1feb000318bf1fdb
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_0 613791 31850496=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_1 : NCover := tree 0x126b3
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_1 11230623 31850496=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0_2 : NCover := tree 0x609c5c005c005e27139547fdc1ff304ff1fef1ffb1ffb541feb000318bf07f9c10bc7f8c7f7c7f6c9c3c9c2c27070017001751ffb47fed1ff707fcc13fc7fbd1fdb47f7d07f9c10bc7f8c1feb000318bf
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0_2 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0_2 21847455 31850496=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_0 : NCover := .three t88_0_0_1_1_0_1_1_1_0_0_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_0_0_1 t88_0_0_1_1_0_1_1_1_0_0_0_0_2
theorem c88_0_0_1_1_0_1_1_1_0_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_0 613791 10616832=true := triple c88_0_0_1_1_0_1_1_1_0_0_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_0_0_1 c88_0_0_1_1_0_1_1_1_0_0_0_0_2
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0_1 : NCover := tree 0x41fff00170017
theorem c88_0_0_1_1_0_1_1_1_0_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0_1 5922207 10616832=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_0_1
theorem c88_0_0_1_1_0_1_1_1_0_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_0 613791 5308416=true := pair c88_0_0_1_1_0_1_1_1_0_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_0_0_1 : NCover := tree 0x11fd7
theorem c88_0_0_1_1_0_1_1_1_0_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0_1 3267999 5308416=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0_0 t88_0_0_1_1_0_1_1_1_0_0_1
theorem c88_0_0_1_1_0_1_1_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_0 613791 2654208=true := pair c88_0_0_1_1_0_1_1_1_0_0_0 c88_0_0_1_1_0_1_1_1_0_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_0_1 : NCover := tree 0x50801c005c005c200300170017
theorem c88_0_0_1_1_0_1_1_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0_1 1940895 2654208=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1_0 : NCover := .two t88_0_0_1_1_0_1_1_1_0_0 t88_0_0_1_1_0_1_1_1_0_1
theorem c88_0_0_1_1_0_1_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_0 613791 1327104=true := pair c88_0_0_1_1_0_1_1_1_0_0 c88_0_0_1_1_0_1_1_1_0_1
noncomputable def t88_0_0_1_1_0_1_1_1_1 : NCover := tree 0x1947f3d1fcf094ac949c948d51fbf07f1c000c7f0c7eec7f2e51fcb09a7c005c005d4252b252725231fcf1fcfa51fcf47f3c252b2527252347f2c9c7e26af47f3d271f1fcb09aac005c005d5094ac949c948c7f3c7f3d26a71fcb51fcb271f47f3d1fcf094ac949c948d51fcf094ac949c948c7f3d1fcb09a8c005c005d49c0c7f2d1fcf4252b252725231fcf95094ac949c948c7f3c7f3d09c6c005c005c7f2c9acd47f3d094ac949c948c7f3d1fcb26b3
theorem c88_0_0_1_1_0_1_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1_1 1277343 1327104=true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1_1_1 : NCover := .two t88_0_0_1_1_0_1_1_1_0 t88_0_0_1_1_0_1_1_1_1
theorem c88_0_0_1_1_0_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1_1 613791 663552=true := pair c88_0_0_1_1_0_1_1_1_0 c88_0_0_1_1_0_1_1_1_1
noncomputable def t88_0_0_1_1_0_1_1 : NCover := .two t88_0_0_1_1_0_1_1_0 t88_0_0_1_1_0_1_1_1
theorem c88_0_0_1_1_0_1_1 : gSafe mask 38 38 t88_0_0_1_1_0_1_1 282015 331776=true := pair c88_0_0_1_1_0_1_1_0 c88_0_0_1_1_0_1_1_1
noncomputable def t88_0_0_1_1_0_1 : NCover := .two t88_0_0_1_1_0_1_0 t88_0_0_1_1_0_1_1
theorem c88_0_0_1_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1 116127 165888=true := pair c88_0_0_1_1_0_1_0 c88_0_0_1_1_0_1_1
noncomputable def t88_0_0_1_1_0 : NCover := .two t88_0_0_1_1_0_0 t88_0_0_1_1_0_1
theorem c88_0_0_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0 33183 82944=true := pair c88_0_0_1_1_0_0 c88_0_0_1_1_0_1
noncomputable def t88_0_0_1_1_1 : NCover := tree 0x518f7463cc1d0b00171b9b
theorem c88_0_0_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_1 74655 82944=true := by decide +kernel
noncomputable def t88_0_0_1_1 : NCover := .two t88_0_0_1_1_0 t88_0_0_1_1_1
theorem c88_0_0_1_1 : gSafe mask 38 38 t88_0_0_1_1 33183 41472=true := pair c88_0_0_1_1_0 c88_0_0_1_1_1
noncomputable def t88_0_0_1 : NCover := .two t88_0_0_1_0 t88_0_0_1_1
theorem c88_0_0_1 : gSafe mask 38 38 t88_0_0_1 12447 20736=true := pair c88_0_0_1_0 c88_0_0_1_1
noncomputable def t88_0_0 : NCover := .two t88_0_0_0 t88_0_0_1
theorem c88_0_0 : gSafe mask 38 38 t88_0_0 2079 10368=true := pair c88_0_0_0 c88_0_0_1
noncomputable def t88_0_1 : NCover := tree 0x1191f
theorem c88_0_1 : gSafe mask 38 38 t88_0_1 7263 10368=true := by decide +kernel
noncomputable def t88_0 : NCover := .two t88_0_0 t88_0_1
theorem c88_0 : gSafe mask 38 38 t88_0 2079 5184=true := pair c88_0_0 c88_0_1
noncomputable def t88_1_0 : NCover := tree 0x5554669d509d1c54cc54bc9d0c273f00170017509cec9cdc68cc873c875c65fd524df626b3272382717001700172733272f1b2f46c5d49cad89acc9c8e5a5b09c5c005c005c9cce827170017001727335a5b26b32723496fc970d4664d19874663c662c665c660d51c071c031bff498cd1f3f47cdd1f371f3b1967
theorem c88_1_0 : gSafe mask 38 38 t88_1_0 4671 10368=true := by decide +kernel
noncomputable def t88_1_1 : NCover := tree 0x15a8274f001700170966c005c005c269f001700170966c005c005c259b001700170966c005c005c259b001700174652da25a7909a7c005c005d09d3c005c005c679c969c969c969c969c969c66bd196368965e274b259725972597259725976259725978965c965e274b25972597519578965e259725978965c965c9d2c965d0966c005c005ea25972597274b2597259725972597
theorem c88_1_1 : gSafe mask 38 38 t88_1_1 9855 10368=true := by decide +kernel
noncomputable def t88_1 : NCover := .two t88_1_0 t88_1_1
theorem c88_1 : gSafe mask 38 38 t88_1 4671 5184=true := pair c88_1_0 c88_1_1
noncomputable def t88 : NCover := .two t88_0 t88_1
theorem c88 : gSafe mask 38 38 t88 2079 2592=true := pair c88_0 c88_1
noncomputable def t75_0_0_0_0 : NCover := tree 0x155514375143b143f1443050cc000c50bc76bc76ad8769c4d0c0fed541da300171d9f1d9b1d97550764c10bc763e1d8b134303fb5075dc005c005e1d8b03fb134384d0c0fec762d1d87584d0c762c0fec1d8315331d7f075dc005c005d41d770017001741d7b00170017075dc005c005d075dc005c005c1d7300170017475bd15e74578d1753174f40143001714031d67
theorem c75_0_0_0_0 : gSafe mask 38 38 t75_0_0_0_0 495 20736=true := by decide +kernel
noncomputable def t75_0_0_0_1 : NCover := tree 0x144e3e6876fc76fe876fc76fc76fc76fc76fd5162b1d5b476fc506e1dc31dc38770c771c770c76fc4e0e1343584d0e134313431dbb13435162b1d5b403f300170017141b1383a84d0e13431db713431343134313431343134355141b03fb4756c58ad80fec4d2e1db303fb03fb03fb1383
theorem c75_0_0_0_1 : gSafe mask 38 38 t75_0_0_0_1 10863 20736=true := by decide +kernel
noncomputable def t75_0_0_0 : NCover := .two t75_0_0_0_0 t75_0_0_0_1
theorem c75_0_0_0 : gSafe mask 38 38 t75_0_0_0 495 10368=true := pair c75_0_0_0_0 c75_0_0_0_1
noncomputable def t75_0_0_1 : NCover := tree 0x5135b516031607515fb457cd15f715f35516bf16ef16c316bb16b7
theorem c75_0_0_1 : gSafe mask 38 38 t75_0_0_1 5679 10368=true := by decide +kernel
noncomputable def t75_0_0 : NCover := .two t75_0_0_0 t75_0_0_1
theorem c75_0_0 : gSafe mask 38 38 t75_0_0 495 5184=true := pair c75_0_0_0 c75_0_0_1
noncomputable def t75_0_1 : NCover := tree 0x1134f
theorem c75_0_1 : gSafe mask 38 38 t75_0_1 3087 5184=true := by decide +kernel
noncomputable def t75_0 : NCover := .two t75_0_0 t75_0_1
theorem c75_0 : gSafe mask 38 38 t75_0 495 2592=true := pair c75_0_0 c75_0_1
noncomputable def t75_1_0_0_0 : NCover := tree 0x5464fd193f5193f61d078741c741c4d0c741c64fc64fd194b65541dcb001700171dcf19cf541dcb00170017466cc66dc672c672d19e350772c005c005c677c1dcb001700174679d467ac19f3001719ef5067fc005c67ec67dd51a0f1a0b1a0b1a07134303fb19af
theorem c75_1_0_0_0 : gSafe mask 38 38 t75_1_0_0_0 1791 20736=true := by decide +kernel
noncomputable def t75_1_0_0_1_0 : NCover := tree 0x11963
theorem c75_1_0_0_1_0 : gSafe mask 38 38 t75_1_0_0_1_0 12159 41472=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_0 : NCover := tree 0x11343
theorem c75_1_0_0_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_0 32895 124416=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_0 : NCover := tree 0x11dd3
theorem c75_1_0_0_1_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_1_0 74367 373248=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_0 : NCover := tree 0x607b6c005c005d541a5b1ed71a531ed31a8307b3c7b2c7b1d547b0d47afd5551eb71ebb1eb71eb347abd47aac1ea7001700171ea347a7d547a6d1e9747a4d1e8f47a2c7a1c7a0d1e7f479ec79dc79cc79bd5479ad1e670798c797c697c796d4795c794c793d1e4b4791d1e471e43551e3f1e3b4120b03db1e37478cc78bc78ac1e271e231e1f5077fc77ec77dd0786c000c785d41e1b04ff1e174784d1e0f4782c781c780c1dff1dfb1df741df31def1deb1de74778c1ddf00171ddb1dd7
theorem c75_1_0_0_1_1_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_0 198783 1119744=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_1 : NCover := tree 0x11edf
theorem c75_1_0_0_1_1_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_1 572031 1119744=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_2 : NCover := tree 0x61ef787bcc1eef00031eeb1ee71ee3
theorem c75_1_0_0_1_1_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_2 945279 1119744=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1 : NCover := .three t75_1_0_0_1_1_1_1_0 t75_1_0_0_1_1_1_1_1 t75_1_0_0_1_1_1_1_2
theorem c75_1_0_0_1_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1_1 198783 373248=true := triple c75_1_0_0_1_1_1_1_0 c75_1_0_0_1_1_1_1_1 c75_1_0_0_1_1_1_1_2
noncomputable def t75_1_0_0_1_1_1_2 : NCover := tree 0x507c2c7c1c7c0c1eff00031efb
theorem c75_1_0_0_1_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_1_2 323199 373248=true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1 : NCover := .three t75_1_0_0_1_1_1_0 t75_1_0_0_1_1_1_1 t75_1_0_0_1_1_1_2
theorem c75_1_0_0_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1 74367 124416=true := triple c75_1_0_0_1_1_1_0 c75_1_0_0_1_1_1_1 c75_1_0_0_1_1_1_2
noncomputable def t75_1_0_0_1_1_2 : NCover := tree 0x103fb
theorem c75_1_0_0_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_2 115839 124416=true := by decide +kernel
noncomputable def t75_1_0_0_1_1 : NCover := .three t75_1_0_0_1_1_0 t75_1_0_0_1_1_1 t75_1_0_0_1_1_2
theorem c75_1_0_0_1_1 : gSafe mask 38 38 t75_1_0_0_1_1 32895 41472=true := triple c75_1_0_0_1_1_0 c75_1_0_0_1_1_1 c75_1_0_0_1_1_2
noncomputable def t75_1_0_0_1 : NCover := .two t75_1_0_0_1_0 t75_1_0_0_1_1
theorem c75_1_0_0_1 : gSafe mask 38 38 t75_1_0_0_1 12159 20736=true := pair c75_1_0_0_1_0 c75_1_0_0_1_1
noncomputable def t75_1_0_0 : NCover := .two t75_1_0_0_0 t75_1_0_0_1
theorem c75_1_0_0 : gSafe mask 38 38 t75_1_0_0 1791 10368=true := pair c75_1_0_0_0 c75_1_0_0_1
noncomputable def t75_1_0_1 : NCover := tree 0x59547cfd47cdc7cec7cdd47ccc7cbd547cac1f2700171f231f1f1f1b47c5c7c4d1bff4700c701d19831f0f03fb13431967
theorem c75_1_0_1 : gSafe mask 38 38 t75_1_0_1 6975 10368=true := by decide +kernel
noncomputable def t75_1_0 : NCover := .two t75_1_0_0 t75_1_0_1
theorem c75_1_0 : gSafe mask 38 38 t75_1_0 1791 5184=true := pair c75_1_0_0 c75_1_0_1
noncomputable def t75_1_1_0_0 : NCover := tree 0x558745c745e1d171d17134354747c092b00171d1b47dcd1f6f07dac005c7d9d47d8d474fc750d1d371d3b84d0c0fed47d7d1f5b51f5747d4d41f4f0017001707d2c005c005c1f471d2b18bf1f43074bc74ac62fd5190354752c751c752c640d190f190b18ff18fb
theorem c75_1_1_0_0 : gSafe mask 38 38 t75_1_1_0_0 4383 20736=true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_0 : NCover := tree 0x58648c648c648e192719271927
theorem c75_1_1_0_1_0_0_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_0 14751 331776=true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1_0 : NCover := tree 0x58614c614c614e185718571857
theorem c75_1_1_0_1_0_0_0_1_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1_0 180639 663552=true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1_1 : NCover := tree 0x6987e6c7e6e1f9b87e6d184f4611c612c7e6c7e6e07e9c7e8c7e7c1fa71fa31f9f941fb700171fb31f8b51f7b1faf1f7707e9c7e8c7e7c1fab00170017907e9c7e8c7e7d4612c611c613d1f9b07e9c7e8c7e7e41fa71fa31f9f1f9b47e6c1fa71fa31f9f907e9c7e8c7e7c7e6d1f9b07e9c7e8c7e7d07e9c7e8c7e7c7e6e1f9341fa71fa31f9f1f9ba1516c005c005c545b001700171f931516c005c005c7e4d51f8b1343584d0e84d0c4d0c7e1c4d0c4d0d84d0c4d0c7e0d13431f7f1f7b1f774613d1847184ba1f8f08eb08eb134b08eb
theorem c75_1_1_0_1_0_0_0_1_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1_1 512415 663552=true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1 : NCover := .two t75_1_1_0_1_0_0_0_1_0 t75_1_1_0_1_0_0_0_1_1
theorem c75_1_1_0_1_0_0_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1 180639 331776=true := pair c75_1_1_0_1_0_0_0_1_0 c75_1_1_0_1_0_0_0_1_1
noncomputable def t75_1_1_0_1_0_0_0 : NCover := .two t75_1_1_0_1_0_0_0_0 t75_1_1_0_1_0_0_0_1
theorem c75_1_1_0_1_0_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0 14751 165888=true := pair c75_1_1_0_1_0_0_0_0 c75_1_1_0_1_0_0_0_1
noncomputable def t75_1_1_0_1_0_0_1 : NCover := tree 0x55518b3204718af80fec4d0d551c1751c230707c005c706c1c2700171c1b470ad41ca31c9f1c9b1ca7551c774810d0728c80fc726c80ed2037480cd202f480ac809d41c6b1c671c631c6f1c5f070bc005c706c629d4621d4626c627d4625c624c188f0017188b4808d186f186b5201f4806c6dcc619c638d50805c005c804c803c802d84d0d42007001700170800c005c005d41fff0017001751ffb47fed1ff707fcc13fc7fbd507fac000c62fc1fe7042f1fe31fdf1fdb1fd703fb51fcf51fd31fcf1fcf47f2d41fc700031fc31fbf1fbb
theorem c75_1_1_0_1_0_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_1 97695 165888=true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0 : NCover := .two t75_1_1_0_1_0_0_0 t75_1_1_0_1_0_0_1
theorem c75_1_1_0_1_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0 14751 82944=true := pair c75_1_1_0_1_0_0_0 c75_1_1_0_1_0_0_1
noncomputable def t75_1_1_0_1_0_1 : NCover := tree 0x518f741d0b00171b9b18f3
theorem c75_1_1_0_1_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_1 56223 82944=true := by decide +kernel
noncomputable def t75_1_1_0_1_0 : NCover := .two t75_1_1_0_1_0_0 t75_1_1_0_1_0_1
theorem c75_1_1_0_1_0 : gSafe mask 38 38 t75_1_1_0_1_0 14751 41472=true := pair c75_1_1_0_1_0_0 c75_1_1_0_1_0_1
noncomputable def t75_1_1_0_1_1 : NCover := tree 0x1183f
theorem c75_1_1_0_1_1 : gSafe mask 38 38 t75_1_1_0_1_1 35487 41472=true := by decide +kernel
noncomputable def t75_1_1_0_1 : NCover := .two t75_1_1_0_1_0 t75_1_1_0_1_1
theorem c75_1_1_0_1 : gSafe mask 38 38 t75_1_1_0_1 14751 20736=true := pair c75_1_1_0_1_0 c75_1_1_0_1_1
noncomputable def t75_1_1_0 : NCover := .two t75_1_1_0_0 t75_1_1_0_1
theorem c75_1_1_0 : gSafe mask 38 38 t75_1_1_0 4383 10368=true := pair c75_1_1_0_0 c75_1_1_0_1
noncomputable def t75_1_1_1 : NCover := tree 0x1191f
theorem c75_1_1_1 : gSafe mask 38 38 t75_1_1_1 9567 10368=true := by decide +kernel
noncomputable def t75_1_1 : NCover := .two t75_1_1_0 t75_1_1_1
theorem c75_1_1 : gSafe mask 38 38 t75_1_1 4383 5184=true := pair c75_1_1_0 c75_1_1_1
noncomputable def t75_1 : NCover := .two t75_1_0 t75_1_1
theorem c75_1 : gSafe mask 38 38 t75_1 1791 2592=true := pair c75_1_0 c75_1_1
noncomputable def t75 : NCover := .two t75_0 t75_1
theorem c75 : gSafe mask 38 38 t75 495 1296=true := pair c75_0 c75_1
noncomputable def t121_0_0 : NCover := tree 0x5135b516071603340b
theorem c121_0_0 : gSafe mask 38 38 t121_0_0 2095 10368=true := by decide +kernel
noncomputable def t121_0_1_0 : NCover := tree 0x13347
theorem c121_0_1_0 : gSafe mask 38 38 t121_0_1_0 7279 20736=true := by decide +kernel
noncomputable def t121_0_1_1_0_0 : NCover := tree 0x1564027435b9009d009e4027402b402744eec4edcd00d4cfad6435743574027154b50d4c569d59009d0d3d153b153fa9009d009d00ad009d009d009d0d3ccf9da4027900ad009d009d009d0d2d009d335364027434740273357
theorem c121_0_1_1_0_0 : gSafe mask 38 38 t121_0_1_1_0_0 17647 186624=true := by decide +kernel
noncomputable def t121_0_1_1_0_1 : NCover := tree 0x1a435f90d7d0d7d0d7d0d7e90d7ea435f4363435f435f435f435f435f435f435f435f435f
theorem c121_0_1_1_0_1 : gSafe mask 38 38 t121_0_1_1_0_1 79855 186624=true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0_0 : NCover := tree 0x1550d4c569d154b435733eb
theorem c121_0_1_1_0_2_0_0 : gSafe mask 38 38 t121_0_1_1_0_2_0_0 142063 746496=true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0_1 : NCover := tree 0x1533e755a43af90ecd0ebd0ebd0ebd0ebd0ebced2d8ed0ced0e3b438ed0ced0d43ab0fcacfc9cfc8ced0d0fcacfc9cfc8cecfd500bcc005cecdcecec50fc510d153b153f990e8e43a343a343a790e8d0e8d0e7e439b439390e5d0e4d0e4d4cdde40ef438f438ba40ef40ef40ef438740efa43839060d03ed0dfe437b4377437390dbe436b436f436b436b903de436740f740f740f7
theorem c121_0_1_1_0_2_0_1 : gSafe mask 38 38 t121_0_1_1_0_2_0_1 515311 746496=true := by decide +kernel
noncomputable def t121_0_1_1_0_2_0 : NCover := .two t121_0_1_1_0_2_0_0 t121_0_1_1_0_2_0_1
theorem c121_0_1_1_0_2_0 : gSafe mask 38 38 t121_0_1_1_0_2_0 142063 373248=true := pair c121_0_1_1_0_2_0_0 c121_0_1_1_0_2_0_1
noncomputable def t121_0_1_1_0_2_1 : NCover := tree 0x53403513b713bb545ccc5cdd389f50050c005c500c0143001714034e26ce25d14df14e3
theorem c121_0_1_1_0_2_1 : gSafe mask 38 38 t121_0_1_1_0_2_1 328687 373248=true := by decide +kernel
noncomputable def t121_0_1_1_0_2 : NCover := .two t121_0_1_1_0_2_0 t121_0_1_1_0_2_1
theorem c121_0_1_1_0_2 : gSafe mask 38 38 t121_0_1_1_0_2 142063 186624=true := pair c121_0_1_1_0_2_0 c121_0_1_1_0_2_1
noncomputable def t121_0_1_1_0 : NCover := .three t121_0_1_1_0_0 t121_0_1_1_0_1 t121_0_1_1_0_2
theorem c121_0_1_1_0 : gSafe mask 38 38 t121_0_1_1_0 17647 62208=true := triple c121_0_1_1_0_0 c121_0_1_1_0_1 c121_0_1_1_0_2
noncomputable def t121_0_1_1_1_0 : NCover := tree 0x1544edc4eee90ede43bf43b743b743b7a43bb43b743b743b743b743b73403
theorem c121_0_1_1_1_0 : gSafe mask 38 38 t121_0_1_1_1_0 38383 124416=true := by decide +kernel
noncomputable def t121_0_1_1_1_1 : NCover := tree 0x1533eb515a7435390ede43b790edd0edd0eed0ede43b790edd0edd0edd0edd5aa43c343b743b743b743b743b743b7643b743b790eed0edd0ede90edd0edd0eed0edd0edd0edccddd550edccdce90f1d0edd0ede43c743b743b743b73357335390ede43b790ede43b743c343b743b743b7a43b743bb43b743b743b7
theorem c121_0_1_1_1_1 : gSafe mask 38 38 t121_0_1_1_1_1 100591 124416=true := by decide +kernel
noncomputable def t121_0_1_1_1 : NCover := .two t121_0_1_1_1_0 t121_0_1_1_1_1
theorem c121_0_1_1_1 : gSafe mask 38 38 t121_0_1_1_1 38383 62208=true := pair c121_0_1_1_1_0 c121_0_1_1_1_1
noncomputable def t121_0_1_1_2_0_0_0_0 : NCover := tree 0x14569e4353435390d4e43cb435343534353
theorem c121_0_1_1_2_0_0_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_0 59119 995328=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0_1_0 : NCover := tree 0x1a421742170b8b4552d9085d0f4d085e4217421743cf4217
theorem c121_0_1_1_2_0_0_0_1_0 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_1_0 556783 2985984=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0_1_1 : NCover := tree 0x64552d0f7e90f2d0f2d0f6d0f2d0f2e43cb90f2d0f2ea43cb43cb43d743cb43cb43cb43cb43cb
theorem c121_0_1_1_2_0_0_0_1_1 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_1_1 1552111 2985984=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0_1_2 : NCover := tree 0x550050c005c560c55fd54553d957bcd57bdd5efb23435f7b5467ff18e75f83555abd56b3519ffc6ddd7e0d7c5d56b7467ff1caf5f835f1b57c2d5f0f55aed5f7f57c4d5afd7c1d57e6c67ff58175f835f6355f9357c0d7e5d7bfd10bd10ad57e1d7e3d5f73910ad622d10bd1109d108d107c555d5106d5105d5104d15eac000d7ddd102d101d5100d43ff50fec10e7001743f7643ef90fbd0fcd0fbd0fbd0fac558d551573156f43e71577156743e3154b
theorem c121_0_1_1_2_0_0_0_1_2 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_1_2 2547439 2985984=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0_0_1 : NCover := .three t121_0_1_1_2_0_0_0_1_0 t121_0_1_1_2_0_0_0_1_1 t121_0_1_1_2_0_0_0_1_2
theorem c121_0_1_1_2_0_0_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_0_0_1 556783 995328=true := triple c121_0_1_1_2_0_0_0_1_0 c121_0_1_1_2_0_0_0_1_1 c121_0_1_1_2_0_0_0_1_2
noncomputable def t121_0_1_1_2_0_0_0 : NCover := .two t121_0_1_1_2_0_0_0_0 t121_0_1_1_2_0_0_0_1
theorem c121_0_1_1_2_0_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0_0 59119 497664=true := pair c121_0_1_1_2_0_0_0_0 c121_0_1_1_2_0_0_0_1
noncomputable def t121_0_1_1_2_0_0_1 : NCover := tree 0x133eb
theorem c121_0_1_1_2_0_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_0_1 307951 497664=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_0 : NCover := .two t121_0_1_1_2_0_0_0 t121_0_1_1_2_0_0_1
theorem c121_0_1_1_2_0_0 : gSafe mask 38 38 t121_0_1_1_2_0_0 59119 248832=true := pair c121_0_1_1_2_0_0_0 c121_0_1_1_2_0_0_1
noncomputable def t121_0_1_1_2_0_1_0 : NCover := tree 0x54cd4d3357533739a448754483336b447f447b442f442b4cd7c044300033363447742175511cd11bd11ad119d54cded61014c005c42fe442b442f446344373383337f533ab5445f445b33a351115c005d114d444f444b4ce6d44474443533d333cf55a443b442f442b1014c005c42fd10dd10fd33c3a442f442b443b1014c005c42fd10dccefd533bb0cedc001ccecc33b7000733b333af3377
theorem c121_0_1_1_2_0_1_0 : gSafe mask 38 38 t121_0_1_1_2_0_1_0 183535 497664=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_1_1 : NCover := tree 0x165153f153b43f2b3f273f234510d143f4ecec02f300173b37a9124d0f6d124d124d124e44939124d0f5d124d124e44930b7f44939454ec54fd448f9085d085d122d085e42170b8b421733e7
theorem c121_0_1_1_2_0_1_1 : gSafe mask 38 38 t121_0_1_1_2_0_1_1 432367 497664=true := by decide +kernel
noncomputable def t121_0_1_1_2_0_1 : NCover := .two t121_0_1_1_2_0_1_0 t121_0_1_1_2_0_1_1
theorem c121_0_1_1_2_0_1 : gSafe mask 38 38 t121_0_1_1_2_0_1 183535 248832=true := pair c121_0_1_1_2_0_1_0 c121_0_1_1_2_0_1_1
noncomputable def t121_0_1_1_2_0 : NCover := .two t121_0_1_1_2_0_0 t121_0_1_1_2_0_1
theorem c121_0_1_1_2_0 : gSafe mask 38 38 t121_0_1_1_2_0 59119 124416=true := pair c121_0_1_1_2_0_0 c121_0_1_1_2_0_1
noncomputable def t121_0_1_1_2_1 : NCover := tree 0x1581773000b176f81773000b176f05dcc002c5dbc1773000b176f05dcc002c5dbd13bb13b73403
theorem c121_0_1_1_2_1 : gSafe mask 38 38 t121_0_1_1_2_1 121327 124416=true := by decide +kernel
noncomputable def t121_0_1_1_2 : NCover := .two t121_0_1_1_2_0 t121_0_1_1_2_1
theorem c121_0_1_1_2 : gSafe mask 38 38 t121_0_1_1_2 59119 62208=true := pair c121_0_1_1_2_0 c121_0_1_1_2_1
noncomputable def t121_0_1_1 : NCover := .three t121_0_1_1_0 t121_0_1_1_1 t121_0_1_1_2
theorem c121_0_1_1 : gSafe mask 38 38 t121_0_1_1 17647 20736=true := triple c121_0_1_1_0 c121_0_1_1_1 c121_0_1_1_2
noncomputable def t121_0_1 : NCover := .two t121_0_1_0 t121_0_1_1
theorem c121_0_1 : gSafe mask 38 38 t121_0_1 7279 10368=true := pair c121_0_1_0 c121_0_1_1
noncomputable def t121_0 : NCover := .two t121_0_0 t121_0_1
theorem c121_0 : gSafe mask 38 38 t121_0 2095 5184=true := pair c121_0_0 c121_0_1
noncomputable def t121_1 : NCover := tree 0x1134f
theorem c121_1 : gSafe mask 38 38 t121_1 4687 5184=true := by decide +kernel
noncomputable def t121 : NCover := .two t121_0 t121_1
theorem c121 : gSafe mask 38 38 t121 2095 2592=true := pair c121_0 c121_1
noncomputable def t58_0_0 : NCover := tree 0x116c7
theorem c58_0_0 : gSafe mask 38 38 t58_0_0 303 5184=true := by decide +kernel
noncomputable def t58_0_1 : NCover := tree 0x544d6e85b3c5b2c5b2c16d70017001785b2c16eb0017001716cb584e3c4e3c4e3e44e0d85b3c5b2c5b2e16cb16cf16cb585b4c5b2c5b2e16cb16d316cb138385b9c5b2c5b2e554569c16d70017001716e305b5c005c005d85b2c5b2e16cb85b2c5b2e16cb16df16cb16cb13df516db44eec4edc16d70017001785b2c5b2c5b4e16cf16cb16cb
theorem c58_0_1 : gSafe mask 38 38 t58_0_1 2031 5184=true := by decide +kernel
noncomputable def t58_0_2_0 : NCover := tree 0x5545add45b0d16bf16ef16bb457ed15f3457cc57dd16031607135b
theorem c58_0_2_0 : gSafe mask 38 38 t58_0_2_0 3759 10368=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0_0 : NCover := tree 0x1613eb13eb13eb5615e315e315e391753174f0577c005c57ac15df001715eb8579c579c579d94572c15d3001715cf17576605c5c005c005d456ac56bc17130003170f05c2c5c1c5c0c571e16fb85bec5bec5bdc16f30017001716ff615cb15cb15cb815d3001715cf0574c005c573c15d3001715cfa1763176717671767515cb0574c005c573c5d6e15d715d715d7
theorem c58_0_2_1_0_0_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_0_0 8943 165888=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0_1 : NCover := tree 0x1916e3695159f159b15a3171b45c6d4566c567c568e515a34566c567c5c6d171b4568d159f159b85d7c5d7c5d7e176385d8c5d8c5d8c5d8e16a7175b175b15a7515a76171f171b171b5159b159f15a316e3a173f173f85cfc5d0c5cfc5cfe85cfc5cfe173f173f85cfc5cfe173f173f174b173f173f
theorem c58_0_2_1_0_0_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_0_1 91887 165888=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0 : NCover := .two t58_0_2_1_0_0_0_0 t58_0_2_1_0_0_0_1
theorem c58_0_2_1_0_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_0 8943 82944=true := pair c58_0_2_1_0_0_0_0 c58_0_2_1_0_0_0_1
noncomputable def t58_0_2_1_0_0_1_0 : NCover := tree 0x613df13df13df
theorem c58_0_2_1_0_0_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_0 50415 165888=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_0 : NCover := tree 0x1681723001713ef05c8c005c4fbc5d6e514f781723001713ef172705c8c005c4fbd81723001713ef05c8c005c4fbc5c9e172705c8c005c4fbc1723001713ef05c8c005c4fbc1723001713ef05c8c005c4fbe13f713f713f7
theorem c58_0_2_1_0_0_1_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_0 133359 331776=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0_0 : NCover := tree 0x64510d143b143f96850fe143f143f143f143f143f143f850ee143b143b850ec50ec50ec50ee1443a1443144314431443144314434510d143f143ba16fb85bed450ec50fc510c5bec5bec5bee85bec5bed450ec50fc510c5bec5bee85d8c5d8e1763176317639450fc50ec510d1443450fc50ee85d7c5d7c5d7d1443450ec50fd450fc50ec510e175b16a7175b
theorem c58_0_2_1_0_0_1_1_1_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0_0 299247 1327104=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0_1 : NCover := tree 0x6143714371437
theorem c58_0_2_1_0_0_1_1_1_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0_1 962799 1327104=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0 : NCover := .two t58_0_2_1_0_0_1_1_1_0_0 t58_0_2_1_0_0_1_1_1_0_1
theorem c58_0_2_1_0_0_1_1_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0 299247 663552=true := pair c58_0_2_1_0_0_1_1_1_0_0 c58_0_2_1_0_0_1_1_1_0_1
noncomputable def t58_0_2_1_0_0_1_1_1_1 : NCover := tree 0x5854fc54fc54fe153b153b153b
theorem c58_0_2_1_0_0_1_1_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_1 631023 663552=true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1 : NCover := .two t58_0_2_1_0_0_1_1_1_0 t58_0_2_1_0_0_1_1_1_1
theorem c58_0_2_1_0_0_1_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1 299247 331776=true := pair c58_0_2_1_0_0_1_1_1_0 c58_0_2_1_0_0_1_1_1_1
noncomputable def t58_0_2_1_0_0_1_1 : NCover := .two t58_0_2_1_0_0_1_1_0 t58_0_2_1_0_0_1_1_1
theorem c58_0_2_1_0_0_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1 133359 165888=true := pair c58_0_2_1_0_0_1_1_0 c58_0_2_1_0_0_1_1_1
noncomputable def t58_0_2_1_0_0_1 : NCover := .two t58_0_2_1_0_0_1_0 t58_0_2_1_0_0_1_1
theorem c58_0_2_1_0_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_1 50415 82944=true := pair c58_0_2_1_0_0_1_0 c58_0_2_1_0_0_1_1
noncomputable def t58_0_2_1_0_0 : NCover := .two t58_0_2_1_0_0_0 t58_0_2_1_0_0_1
theorem c58_0_2_1_0_0 : gSafe mask 38 38 t58_0_2_1_0_0 8943 41472=true := pair c58_0_2_1_0_0_0 c58_0_2_1_0_0_1
noncomputable def t58_0_2_1_0_1 : NCover := tree 0x16505cbc4ebc5cac4ecd04e9c005c4e8c4e7e85cfe173f173f1747173f173fa173f1743173f173f173f513b305cbc4ebc5cad139f04e9c005c4e8e513b713bb514e314df45ced17371733605dcc002c5dbe16a7176b0050c005c500c5dad13b713bba173f173f85cfc5cfc5d0e173f173f8014300171403173f173f173f
theorem c58_0_2_1_0_1 : gSafe mask 38 38 t58_0_2_1_0_1 29679 41472=true := by decide +kernel
noncomputable def t58_0_2_1_0 : NCover := .two t58_0_2_1_0_0 t58_0_2_1_0_1
theorem c58_0_2_1_0 : gSafe mask 38 38 t58_0_2_1_0 8943 20736=true := pair c58_0_2_1_0_0 c58_0_2_1_0_1
noncomputable def t58_0_2_1_1_0 : NCover := tree 0x5555417a3179f179b1473146f85d6e176317631763a505eac005c5e9c59ed4520c521c520e175f175f175f15dec005c005e15ddc005c005d678d4520d14831487417ab001717a7167b9459ec17ab001717a74520d1487148354521c520c520d167b05eac005c5e9d7bbc5e4d85e3c5e3c178b1787178305dfc005c5a8d4177b00171777162b514634517d145b1457141b1383138f
theorem c58_0_2_1_1_0 : gSafe mask 38 38 t58_0_2_1_1_0 19311 62208=true := by decide +kernel
noncomputable def t58_0_2_1_1_1 : NCover := tree 0x5138f44e0d505a9c005c5a8e178f178f05e2c5e1c5e0d55148314871483417ab001717a7167b5147305e8c5e7c5e6c51bc5e4d4506d5145b1457145f14634177b00171777162b
theorem c58_0_2_1_1_1 : gSafe mask 38 38 t58_0_2_1_1_1 40047 62208=true := by decide +kernel
noncomputable def t58_0_2_1_1_2 : NCover := tree 0x6513836173f173f85cfc178b17af1783173fa85cfe173f173f85cfc5cfe173f85cfc5d5c5cfc5cfc5cfc5cfc5cfc5cfc5cfc4e3c5cfd585cfc5cfe173f173f1743a173f1743173f173f173f1383138f
theorem c58_0_2_1_1_2 : gSafe mask 38 38 t58_0_2_1_1_2 60783 62208=true := by decide +kernel
noncomputable def t58_0_2_1_1 : NCover := .three t58_0_2_1_1_0 t58_0_2_1_1_1 t58_0_2_1_1_2
theorem c58_0_2_1_1 : gSafe mask 38 38 t58_0_2_1_1 19311 20736=true := triple c58_0_2_1_1_0 c58_0_2_1_1_1 c58_0_2_1_1_2
noncomputable def t58_0_2_1 : NCover := .two t58_0_2_1_0 t58_0_2_1_1
theorem c58_0_2_1 : gSafe mask 38 38 t58_0_2_1 8943 10368=true := pair c58_0_2_1_0 c58_0_2_1_1
noncomputable def t58_0_2 : NCover := .two t58_0_2_0 t58_0_2_1
theorem c58_0_2 : gSafe mask 38 38 t58_0_2 3759 5184=true := pair c58_0_2_0 c58_0_2_1
noncomputable def t58_0 : NCover := .three t58_0_0 t58_0_1 t58_0_2
theorem c58_0 : gSafe mask 38 38 t58_0 303 1728=true := triple c58_0_0 c58_0_1 c58_0_2
noncomputable def t58_1 : NCover := tree 0x1134f
theorem c58_1 : gSafe mask 38 38 t58_1 1167 1728=true := by decide +kernel
noncomputable def t58 : NCover := .two t58_0 t58_1
theorem c58 : gSafe mask 38 38 t58 303 864=true := pair c58_0 c58_1
noncomputable def t119_0_0_0 : NCover := tree 0x118fb
theorem c119_0_0_0 : gSafe mask 38 38 t119_0_0_0 799 41472=true := by decide +kernel
noncomputable def t119_0_0_1_0_0_0_0 : NCover := tree 0x5900ddaa40fb40ff410340f340f740eb40ef4027400b611f601b9474ec866d1d431d3fa51d3f1d43474ec866d00dd00dd00de900ed00dd00dd00dd00dea40274027900ad009d009e9009d009d009d009d009d009d008e400ba400b400b400b400b400b9002d002e9002e50d8c40174013400f400b400b400b400b400b
theorem c119_0_0_1_0_0_0_0 : gSafe mask 38 38 t119_0_0_1_0_0_0_0 21535 663552=true := by decide +kernel
noncomputable def t119_0_0_1_0_0_0_1 : NCover := tree 0x643b8f405b405784053001710bf9013d012d011d010e4027400b40334037
theorem c119_0_0_1_0_0_0_1 : gSafe mask 38 38 t119_0_0_1_0_0_0_1 353311 663552=true := by decide +kernel
noncomputable def t119_0_0_1_0_0_0 : NCover := .two t119_0_0_1_0_0_0_0 t119_0_0_1_0_0_0_1
theorem c119_0_0_1_0_0_0 : gSafe mask 38 38 t119_0_0_1_0_0_0 21535 331776=true := pair c119_0_0_1_0_0_0_0 c119_0_0_1_0_0_0_1
noncomputable def t119_0_0_1_0_0_1 : NCover := tree 0x1547dbc1f6b00171f671f734747d3ec73ecb
theorem c119_0_0_1_0_0_1 : gSafe mask 38 38 t119_0_0_1_0_0_1 187423 331776=true := by decide +kernel
noncomputable def t119_0_0_1_0_0 : NCover := .two t119_0_0_1_0_0_0 t119_0_0_1_0_0_1
theorem c119_0_0_1_0_0 : gSafe mask 38 38 t119_0_0_1_0_0 21535 165888=true := pair c119_0_0_1_0_0_0 c119_0_0_1_0_0_1
noncomputable def t119_0_0_1_0_1 : NCover := tree 0x552b972b9b2b97464cc191b00171917
theorem c119_0_0_1_0_1 : gSafe mask 38 38 t119_0_0_1_0_1 104479 165888=true := by decide +kernel
noncomputable def t119_0_0_1_0 : NCover := .two t119_0_0_1_0_0 t119_0_0_1_0_1
theorem c119_0_0_1_0 : gSafe mask 38 38 t119_0_0_1_0 21535 82944=true := pair c119_0_0_1_0_0 c119_0_0_1_0_1
noncomputable def t119_0_0_1_1 : NCover := tree 0x518ff54640d1d4b4752c751c640d190b190f
theorem c119_0_0_1_1 : gSafe mask 38 38 t119_0_0_1_1 63007 82944=true := by decide +kernel
noncomputable def t119_0_0_1 : NCover := .two t119_0_0_1_0 t119_0_0_1_1
theorem c119_0_0_1 : gSafe mask 38 38 t119_0_0_1 21535 41472=true := pair c119_0_0_1_0 c119_0_0_1_1
noncomputable def t119_0_0 : NCover := .two t119_0_0_0 t119_0_0_1
theorem c119_0_0 : gSafe mask 38 38 t119_0_0 799 20736=true := pair c119_0_0_0 c119_0_0_1
noncomputable def t119_0_1_0_0 : NCover := tree 0x15434630017345f267f52677267b4d63d266f2673553473346f54d20cd1fcd1fd347b347718eb18f3
theorem c119_0_1_0_0 : gSafe mask 38 38 t119_0_1_0_0 11167 82944=true := by decide +kernel
noncomputable def t119_0_1_0_1_0_0 : NCover := tree 0x154d06cd07cd08d4803d55029ec005c804c00ef00172013003bc005c804d84bd5835d60d7400ef00172013901ac409b001720139009d002d019d60d71025d024d023c950d5684053001710bf901cd01bd01dd01ed01ae400b40274067580bc1a3f0003407f44087001700176a4077406f40731014c005c42fd01ee4027400b4067406b440830003407f6901ee4077406f40731014c005c42fe4027400b4067406b61371018c005c005d462ab00170017408b518abc005c005e9019d002d009e1014c005c42fe4073406f4077407b406b408b
theorem c119_0_1_0_1_0_0 : gSafe mask 38 38 t119_0_1_0_1_0_0 52639 331776=true := by decide +kernel
noncomputable def t119_0_1_0_1_0_1_0 : NCover := tree 0x5534b34d2bcd2ad5a407b1014c005c42fe40774073406f406b902cd002d009c1fc7000334974d26d349f34a334a75a406b406b406b9002d009d02ce1014c005c42fe406f40774073407ba64077406f4073351f407b1014c005c42fe406b406b406b640b34027400b351f6902cd002d009e407b1014c005c42fe40774073406f901ad01ad01ae406b9009d02cd002e901cd01bd01dd01ec4053001710bf
theorem c119_0_1_0_1_0_1_0 : gSafe mask 38 38 t119_0_1_0_1_0_1_0 218527 663552=true := by decide +kernel
noncomputable def t119_0_1_0_1_0_1_1 : NCover := tree 0x1901ad818e4027400b40b3
theorem c119_0_1_0_1_0_1_1 : gSafe mask 38 38 t119_0_1_0_1_0_1_1 550303 663552=true := by decide +kernel
noncomputable def t119_0_1_0_1_0_1 : NCover := .two t119_0_1_0_1_0_1_0 t119_0_1_0_1_0_1_1
theorem c119_0_1_0_1_0_1 : gSafe mask 38 38 t119_0_1_0_1_0_1 218527 331776=true := pair c119_0_1_0_1_0_1_0 c119_0_1_0_1_0_1_1
noncomputable def t119_0_1_0_1_0 : NCover := .two t119_0_1_0_1_0_0 t119_0_1_0_1_0_1
theorem c119_0_1_0_1_0 : gSafe mask 38 38 t119_0_1_0_1_0 52639 165888=true := pair c119_0_1_0_1_0_0 c119_0_1_0_1_0_1
noncomputable def t119_0_1_0_1_1 : NCover := tree 0x1519231927a903bd03ad80dd002d009e1014c005c42fe40774073406f407b406b
theorem c119_0_1_0_1_1 : gSafe mask 38 38 t119_0_1_0_1_1 135583 165888=true := by decide +kernel
noncomputable def t119_0_1_0_1 : NCover := .two t119_0_1_0_1_0 t119_0_1_0_1_1
theorem c119_0_1_0_1 : gSafe mask 38 38 t119_0_1_0_1 52639 82944=true := pair c119_0_1_0_1_0 c119_0_1_0_1_1
noncomputable def t119_0_1_0 : NCover := .two t119_0_1_0_0 t119_0_1_0_1
theorem c119_0_1_0 : gSafe mask 38 38 t119_0_1_0 11167 41472=true := pair c119_0_1_0_0 c119_0_1_0_1
noncomputable def t119_0_1_1_0_0_0 : NCover := tree 0x5901ad836e4027400b5b275370f54db8cdb9d4dbdda4027a9040d03fd03ed03dd36fb36ff40ef40eb400b6067406b0252c2fcd5a8d36eb4dbbcdbccdc2d540cf4dc5d032cdc6d3723371f
theorem c119_0_1_1_0_0_0 : gSafe mask 38 38 t119_0_1_1_0_0_0 31903 331776=true := by decide +kernel
noncomputable def t119_0_1_1_0_0_1 : NCover := tree 0x5a4027400b56cfe903dd871e410340ff40fb40ef40eb406b84053001710bf40e7901dd01bd01cd3fbf5a5b3f400b40279039c4053001710bf901bd01dd01cd01ad40e35037d40df40db5561a761aba5b3f400b402784053001710bf901cd01bd01dd039d01ad61a3619f619b
theorem c119_0_1_1_0_0_1 : gSafe mask 38 38 t119_0_1_1_0_0_1 197791 331776=true := by decide +kernel
noncomputable def t119_0_1_1_0_0 : NCover := .two t119_0_1_1_0_0_0 t119_0_1_1_0_0_1
theorem c119_0_1_1_0_0 : gSafe mask 38 38 t119_0_1_1_0_0 31903 165888=true := pair c119_0_1_1_0_0_0 c119_0_1_1_0_0_1
noncomputable def t119_0_1_1_0_1 : NCover := tree 0x1553733372f3733a41574027400b406ba40734077406f1014c005c42fd039d372b6406b9055d002d009e901dd01cd01bd039c4053001710bf569039e40734077406f1014c005c42fe400b41534027406b4fe5d0482c13fd045d0482c13fd045d5414f414b1051c13fd045c1ff304ff41175050d41d9300034117413f6a40ef95413b504dd04cd412f412b5049d41235047d1046c000d045d044d03de40fb40ff410340eb4027400b406b410f410b43e3700173e333f87
theorem c119_0_1_1_0_1 : gSafe mask 38 38 t119_0_1_1_0_1 114847 165888=true := by decide +kernel
noncomputable def t119_0_1_1_0 : NCover := .two t119_0_1_1_0_0 t119_0_1_1_0_1
theorem c119_0_1_1_0 : gSafe mask 38 38 t119_0_1_1_0 31903 82944=true := pair c119_0_1_1_0_0 c119_0_1_1_0_1
noncomputable def t119_0_1_1_1 : NCover := tree 0x1549a4c9a3d50574c005cd67cd66d3597359335a384173001700179002e40ef905bd03de410340fb40ff416b4027406b
theorem c119_0_1_1_1 : gSafe mask 38 38 t119_0_1_1_1 73375 82944=true := by decide +kernel
noncomputable def t119_0_1_1 : NCover := .two t119_0_1_1_0 t119_0_1_1_1
theorem c119_0_1_1 : gSafe mask 38 38 t119_0_1_1 31903 41472=true := pair c119_0_1_1_0 c119_0_1_1_1
noncomputable def t119_0_1 : NCover := .two t119_0_1_0 t119_0_1_1
theorem c119_0_1 : gSafe mask 38 38 t119_0_1 11167 20736=true := pair c119_0_1_0 c119_0_1_1
noncomputable def t119_0 : NCover := .two t119_0_0 t119_0_1
theorem c119_0 : gSafe mask 38 38 t119_0 799 10368=true := pair c119_0_0 c119_0_1
noncomputable def t119_1 : NCover := tree 0x1191f
theorem c119_1 : gSafe mask 38 38 t119_1 5983 10368=true := by decide +kernel
noncomputable def t119 : NCover := .two t119_0 t119_1
theorem c119 : gSafe mask 38 38 t119 799 5184=true := pair c119_0 c119_1
noncomputable def t63_0_0_0 : NCover := tree 0x16864fe193f193f864fc64fc5fbc64fc64fc64fd6193f464fc685c64fd5864fc684c64fea85ecc5ece85ece17b317b308c317b317b317b3194317b3194317b31943a194319431a13194319438684c64fc64fe193f193f1a13a193fa193f193f17ef193f193f193f193f193f
theorem c63_0_0_0 : gSafe mask 38 38 t63_0_0_0 1023 13824=true := by decide +kernel
noncomputable def t63_0_0_1_0 : NCover := tree 0x5194b55551a0b1a0f1a0b1a078680c680d8680c680c19ff001719fb19f7419f3001719ef19eb19e7519e3519db19df19db619d719d74674c673d8672e19cb19cb8672c672c5fbc672d8672e8672c672c5fbc672c672c672d819c319bf19bb819c319bf19bb0670c66fc66ee0670c66fc66ec5fbc671c19c319bf19bb619b7a17ef19b719b719b719b719b719b319af
theorem c63_0_0_1_0 : gSafe mask 38 38 t63_0_0_1_0 7935 41472=true := by decide +kernel
noncomputable def t63_0_0_1_1 : NCover := tree 0x1a1287128784a1c4a1c653d194b194784a1c4a1e128712871287
theorem c63_0_0_1_1 : gSafe mask 38 38 t63_0_0_1_1 21759 41472=true := by decide +kernel
noncomputable def t63_0_0_1_2 : NCover := tree 0x685ecc5ecc5efc5ecd194b466bea17b317b385ecc6adc5ecc5ecc5ecc5ece17b31aa317b3
theorem c63_0_0_1_2 : gSafe mask 38 38 t63_0_0_1_2 35583 41472=true := by decide +kernel
noncomputable def t63_0_0_1 : NCover := .three t63_0_0_1_0 t63_0_0_1_1 t63_0_0_1_2
theorem c63_0_0_1 : gSafe mask 38 38 t63_0_0_1 7935 13824=true := triple c63_0_0_1_0 c63_0_0_1_1 c63_0_0_1_2
noncomputable def t63_0_0 : NCover := .two t63_0_0_0 t63_0_0_1
theorem c63_0_0 : gSafe mask 38 38 t63_0_0 1023 6912=true := pair c63_0_0_0 c63_0_0_1
noncomputable def t63_0_1_0 : NCover := tree 0x6196319631963
theorem c63_0_1_0 : gSafe mask 38 38 t63_0_1_0 4479 13824=true := by decide +kernel
noncomputable def t63_0_1_1_0_0 : NCover := tree 0x6a12871287128712871287195384a1c4a1e194f12871287
theorem c63_0_1_1_0_0 : gSafe mask 38 38 t63_0_1_1_0_0 11391 82944=true := by decide +kernel
noncomputable def t63_0_1_1_0_1 : NCover := tree 0x561a8386a0c6a0e17ef1a831a831a83555069fc698c697c69ee1a43817fb001700170288c005c005c0a1f0017001781883001700178187f1533152f061ec005c005c61dc5fbc69dd069cc698c697d1a6f61a4385fbe061fc54cc54bc61dc187b001700170620c005c005e05fec005c005c0a1f001700170288c005c005da0287c005c005c17fb001700170288c005c005e0620c005c005e061ec005c005c61dc187f1533152f17ef1a431a6b0699c698c697c1a5b1a571a5351a4f0692c005c691e1a43551a2f41a3f00031a3b068dc16ac68cc68bc68ad51a271a1f51a231a1f1a1f1a1b80a230017001705fec005c005c0a1f00170017
theorem c63_0_1_1_0_1 : gSafe mask 38 38 t63_0_1_1_0_1 39039 82944=true := by decide +kernel
noncomputable def t63_0_1_1_0_2 : NCover := tree 0x617b385ecc5efc5ecea86aac5ecc5ecc5ecc5ecc5ecc5ece1aa317b317b317b3
theorem c63_0_1_1_0_2 : gSafe mask 38 38 t63_0_1_1_0_2 66687 82944=true := by decide +kernel
noncomputable def t63_0_1_1_0 : NCover := .three t63_0_1_1_0_0 t63_0_1_1_0_1 t63_0_1_1_0_2
theorem c63_0_1_1_0 : gSafe mask 38 38 t63_0_1_1_0 11391 27648=true := triple c63_0_1_1_0_0 c63_0_1_1_0_1 c63_0_1_1_0_2
noncomputable def t63_0_1_1_1_0 : NCover := tree 0x6195fa195f195f195f195f195f585ece85ecc5ecc6a8c657c5ecc657d8657d17b317b317b3517b31aa78657c5ecd85ecc657e1aa317b317b368657c6a8c657c657c657c5ece85ecc657e17b317b31aa317b3195f
theorem c63_0_1_1_1_0 : gSafe mask 38 38 t63_0_1_1_1_0 25215 55296=true := by decide +kernel
noncomputable def t63_0_1_1_1_1_0 : NCover := tree 0x58655c655c655e61a9786a5c6a5e1a9717ef1a971a9746a4e1a4351a871a8b1a8f91a8f46a2c6a1e17ef17ef062ac005c005c18830017001785ece17b306acc005c6abe17b317b3a17b31aab17b317b317b385ecc5efc5ece84a1e1287194f128712871953a12871287128712871287
theorem c63_0_1_1_1_1_0 : gSafe mask 38 38 t63_0_1_1_1_1_0 52863 110592=true := by decide +kernel
noncomputable def t63_0_1_1_1_1_1 : NCover := tree 0x161a9f17b31287a195b195b84a1c656c4a1d1a9b8656e195b195b195b8656c690c656e8656c5ece17b31aa317b3195b17b3
theorem c63_0_1_1_1_1_1 : gSafe mask 38 38 t63_0_1_1_1_1_1 108159 110592=true := by decide +kernel
noncomputable def t63_0_1_1_1_1 : NCover := .two t63_0_1_1_1_1_0 t63_0_1_1_1_1_1
theorem c63_0_1_1_1_1 : gSafe mask 38 38 t63_0_1_1_1_1 52863 55296=true := pair c63_0_1_1_1_1_0 c63_0_1_1_1_1_1
noncomputable def t63_0_1_1_1 : NCover := .two t63_0_1_1_1_0 t63_0_1_1_1_1
theorem c63_0_1_1_1 : gSafe mask 38 38 t63_0_1_1_1 25215 27648=true := pair c63_0_1_1_1_0 c63_0_1_1_1_1
noncomputable def t63_0_1_1 : NCover := .two t63_0_1_1_0 t63_0_1_1_1
theorem c63_0_1_1 : gSafe mask 38 38 t63_0_1_1 11391 13824=true := pair c63_0_1_1_0 c63_0_1_1_1
noncomputable def t63_0_1 : NCover := .two t63_0_1_0 t63_0_1_1
theorem c63_0_1 : gSafe mask 38 38 t63_0_1 4479 6912=true := pair c63_0_1_0 c63_0_1_1
noncomputable def t63_0 : NCover := .two t63_0_0 t63_0_1
theorem c63_0 : gSafe mask 38 38 t63_0 1023 3456=true := pair c63_0_0 c63_0_1
noncomputable def t63_1_0 : NCover := tree 0x158660c660c660d6466ac669c4a1c5ece197f197f197fa196ba1287128712871287128784a1e194f12871287128768199f0017199b0667c005c666c199f0017199b8668c668c668c199f0017199b4665d19935198f198b198785ecea17b385ecc5ecc6aec5ecc5ecc5ecc5ece17b31aa317b385efc5ecc5ece9065cc005c65bc5ece17b317b317bf17b3a465ec19770017196f12871287419730017196f194f196b419730017196f197b
theorem c63_1_0 : gSafe mask 38 38 t63_1_0 2751 6912=true := by decide +kernel
noncomputable def t63_1_1 : NCover := tree 0x6196719671967
theorem c63_1_1 : gSafe mask 38 38 t63_1_1 6207 6912=true := by decide +kernel
noncomputable def t63_1 : NCover := .two t63_1_0 t63_1_1
theorem c63_1 : gSafe mask 38 38 t63_1 2751 3456=true := pair c63_1_0 c63_1_1
noncomputable def t63 : NCover := .two t63_0 t63_1
theorem c63 : gSafe mask 38 38 t63 1023 1728=true := pair c63_0 c63_1
noncomputable def t45_0_0_0_0 : NCover := tree 0x60e970e970e97
theorem c45_0_0_0_0 : gSafe mask 38 38 t45_0_0_0_0 295 6912=true := by decide +kernel
noncomputable def t45_0_0_0_1_0_0_0 : NCover := tree 0x60eb30eb30eb3
theorem c45_0_0_0_1_0_0_0 : gSafe mask 38 38 t45_0_0_0_1_0_0_0 3751 55296=true := by decide +kernel
noncomputable def t45_0_0_0_1_0_0_1_0 : NCover := tree 0x190eaf8433c434e0bf310cf10cf8461e062f11871187a118711878461d0eaf118711871187118743abd6841fc41fc41de107f841fc40cc41fc41fc41fd841ee107b841ec40cc41ec41ee107b1077107b841dd1073441bd5106b510674418c417c416c415d551053104f104b4411c410d103f103b1037103340fcf00170fcb102f
theorem c45_0_0_0_1_0_0_1_0 : gSafe mask 38 38 t45_0_0_0_1_0_0_1_0 31399 110592=true := by decide +kernel
noncomputable def t45_0_0_0_1_0_0_1_1 : NCover := tree 0x58420c420c420d8422c422c422e108710871087
theorem c45_0_0_0_1_0_0_1_1 : gSafe mask 38 38 t45_0_0_0_1_0_0_1_1 86695 110592=true := by decide +kernel
noncomputable def t45_0_0_0_1_0_0_1 : NCover := .two t45_0_0_0_1_0_0_1_0 t45_0_0_0_1_0_0_1_1
theorem c45_0_0_0_1_0_0_1 : gSafe mask 38 38 t45_0_0_0_1_0_0_1 31399 55296=true := pair c45_0_0_0_1_0_0_1_0 c45_0_0_0_1_0_0_1_1
noncomputable def t45_0_0_0_1_0_0 : NCover := .two t45_0_0_0_1_0_0_0 t45_0_0_0_1_0_0_1
theorem c45_0_0_0_1_0_0 : gSafe mask 38 38 t45_0_0_0_1_0_0 3751 27648=true := pair c45_0_0_0_1_0_0_0 c45_0_0_0_1_0_0_1
noncomputable def t45_0_0_0_1_0_1 : NCover := tree 0x583aee83aec3aec460c3aec3aec3aee0eb70eb70eb7
theorem c45_0_0_0_1_0_1 : gSafe mask 38 38 t45_0_0_0_1_0_1 17575 27648=true := by decide +kernel
noncomputable def t45_0_0_0_1_0 : NCover := .two t45_0_0_0_1_0_0 t45_0_0_0_1_0_1
theorem c45_0_0_0_1_0 : gSafe mask 38 38 t45_0_0_0_1_0 3751 13824=true := pair c45_0_0_0_1_0_0 c45_0_0_0_1_0_1
noncomputable def t45_0_0_0_1_1 : NCover := tree 0x594465c464e0462c005c3afc463c118b00170ebf040ac005c3afc433e0ec70ec70ec7
theorem c45_0_0_0_1_1 : gSafe mask 38 38 t45_0_0_0_1_1 10663 13824=true := by decide +kernel
noncomputable def t45_0_0_0_1 : NCover := .two t45_0_0_0_1_0 t45_0_0_0_1_1
theorem c45_0_0_0_1 : gSafe mask 38 38 t45_0_0_0_1 3751 6912=true := pair c45_0_0_0_1_0 c45_0_0_0_1_1
noncomputable def t45_0_0_0 : NCover := .two t45_0_0_0_0 t45_0_0_0_1
theorem c45_0_0_0 : gSafe mask 38 38 t45_0_0_0 295 3456=true := pair c45_0_0_0_0 c45_0_0_0_1
noncomputable def t45_0_0_1_0_0 : NCover := tree 0x60f730f730f73
theorem c45_0_0_1_0_0 : gSafe mask 38 38 t45_0_0_1_0_0 2023 13824=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_0 : NCover := tree 0x160feb0feb0feb8424e50458c005c005d0457c005c005d4456d4455d115354453c452c451c450d113f444ed511371133112f444ad112711234447d5111b111754444d110f110b51107110310ff10fb443dc43cd443bc43ac10e7001710e310db10d710cf
theorem c45_0_0_1_0_1_0_0_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_0 8935 110592=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_0 : NCover := tree 0x60feb0feb0feb
theorem c45_0_0_1_0_1_0_0_1_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_0 64231 221184=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_0 : NCover := tree 0x610df50430c005c42fc10bb001700175442dc42cd10af442ad10a74428c427d109b109710cf
theorem c45_0_0_1_0_1_0_0_1_1_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_0 174823 442368=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_1_0 : NCover := tree 0x5a163ac005c48ae0266c005d794d795c57fb001700178dd9d5e1f5e4f557310db10d78435d17aac005c005e163ac005c48ae557385ea700075e4b9662d5e2f5791d790d6b4d785cdd9e0266c005d794c57fb001700175e5710db
theorem c45_0_0_1_0_1_0_0_1_1_1_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1_0 396007 1327104=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_1_1 : NCover := tree 0x110cf
theorem c45_0_0_1_0_1_0_0_1_1_1_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1_1 838375 1327104=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_1_2_0 : NCover := tree 0x1578fe9781e587b55e43578cc1d9300035e1b5e2f95e2f50764c000d786d78cd790d627d5e2f5790c592300035e2b541d9300035e1b5e335e435e2f5e375e5b
theorem c45_0_0_1_0_1_0_0_1_1_1_2_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1_2_0 1280743 2654208=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_1_2_1 : NCover := tree 0x1a5787d4014300175e675e235510d5e27559775e5f579ad457d300175e6f5e735e7755510e55797d65dd5e6b9457d300175e6f5e735e779626d457d300175e6f5e735e77579dd15f4c005d79bd79cd625d789e5789d55e77457d300175e6f5e735e6b565dd797d559775e5f579ad5e77579cc57d300175e6f5e27589f587b5788c014300175e675e1f5e075e5b5e37
theorem c45_0_0_1_0_1_0_0_1_1_1_2_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1_2_1 2607847 2654208=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0_0_1_1_1_2 : NCover := .two t45_0_0_1_0_1_0_0_1_1_1_2_0 t45_0_0_1_0_1_0_0_1_1_1_2_1
theorem c45_0_0_1_0_1_0_0_1_1_1_2 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1_2 1280743 1327104=true := pair c45_0_0_1_0_1_0_0_1_1_1_2_0 c45_0_0_1_0_1_0_0_1_1_1_2_1
noncomputable def t45_0_0_1_0_1_0_0_1_1_1 : NCover := .three t45_0_0_1_0_1_0_0_1_1_1_0 t45_0_0_1_0_1_0_0_1_1_1_1 t45_0_0_1_0_1_0_0_1_1_1_2
theorem c45_0_0_1_0_1_0_0_1_1_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1_1 396007 442368=true := triple c45_0_0_1_0_1_0_0_1_1_1_0 c45_0_0_1_0_1_0_0_1_1_1_1 c45_0_0_1_0_1_0_0_1_1_1_2
noncomputable def t45_0_0_1_0_1_0_0_1_1 : NCover := .two t45_0_0_1_0_1_0_0_1_1_0 t45_0_0_1_0_1_0_0_1_1_1
theorem c45_0_0_1_0_1_0_0_1_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1_1 174823 221184=true := pair c45_0_0_1_0_1_0_0_1_1_0 c45_0_0_1_0_1_0_0_1_1_1
noncomputable def t45_0_0_1_0_1_0_0_1 : NCover := .two t45_0_0_1_0_1_0_0_1_0 t45_0_0_1_0_1_0_0_1_1
theorem c45_0_0_1_0_1_0_0_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_0_1 64231 110592=true := pair c45_0_0_1_0_1_0_0_1_0 c45_0_0_1_0_1_0_0_1_1
noncomputable def t45_0_0_1_0_1_0_0 : NCover := .two t45_0_0_1_0_1_0_0_0 t45_0_0_1_0_1_0_0_1
theorem c45_0_0_1_0_1_0_0 : gSafe mask 38 38 t45_0_0_1_0_1_0_0 8935 55296=true := pair c45_0_0_1_0_1_0_0_0 c45_0_0_1_0_1_0_0_1
noncomputable def t45_0_0_1_0_1_0_1 : NCover := tree 0x16045bc45ac459c423c433d83c0c3c0c3c0e83bfc3bfe0eff0eff10d70eff0eff
theorem c45_0_0_1_0_1_0_1 : gSafe mask 38 38 t45_0_0_1_0_1_0_1 36583 55296=true := by decide +kernel
noncomputable def t45_0_0_1_0_1_0 : NCover := .two t45_0_0_1_0_1_0_0 t45_0_0_1_0_1_0_1
theorem c45_0_0_1_0_1_0 : gSafe mask 38 38 t45_0_0_1_0_1_0 8935 27648=true := pair c45_0_0_1_0_1_0_0 c45_0_0_1_0_1_0_1
noncomputable def t45_0_0_1_0_1_1 : NCover := tree 0x1610c759503c6c000c3c5c3c4c02b700170f0f43c7d50f270f2b43cbd543d2c3d1d43ced0f330f3743d0c3cfd0f5743d3d0f4f0f5343d6d0f5f543dac3d9c3dbc3d8c3c8c436c435c3c2c3c2c433e0f070f070f07
theorem c45_0_0_1_0_1_1 : gSafe mask 38 38 t45_0_0_1_0_1_1 22759 27648=true := by decide +kernel
noncomputable def t45_0_0_1_0_1 : NCover := .two t45_0_0_1_0_1_0 t45_0_0_1_0_1_1
theorem c45_0_0_1_0_1 : gSafe mask 38 38 t45_0_0_1_0_1 8935 13824=true := pair c45_0_0_1_0_1_0 c45_0_0_1_0_1_1
noncomputable def t45_0_0_1_0 : NCover := .two t45_0_0_1_0_0 t45_0_0_1_0_1
theorem c45_0_0_1_0 : gSafe mask 38 38 t45_0_0_1_0 2023 6912=true := pair c45_0_0_1_0_0 c45_0_0_1_0_1
noncomputable def t45_0_0_1_1 : NCover := tree 0x560ecb0ecb0ecb583b6c3b6c3b6d83b4c3b4c3b4e0ed70ed70ed783b3c3b3c3b3e583b8e83b8c3b8e0ee30ee30ee30ee30ee30ee3445fe0ee30ee3845ec3b8c3b8da0ee311770ee30ee30ee311730ee30ee3
theorem c45_0_0_1_1 : gSafe mask 38 38 t45_0_0_1_1 5479 6912=true := by decide +kernel
noncomputable def t45_0_0_1 : NCover := .two t45_0_0_1_0 t45_0_0_1_1
theorem c45_0_0_1 : gSafe mask 38 38 t45_0_0_1 2023 3456=true := pair c45_0_0_1_0 c45_0_0_1_1
noncomputable def t45_0_0 : NCover := .two t45_0_0_0 t45_0_0_1
theorem c45_0_0 : gSafe mask 38 38 t45_0_0 295 1728=true := pair c45_0_0_0 c45_0_0_1
noncomputable def t45_0_1 : NCover := tree 0x560e930e930e938433e11cf10dba11cb11c7811c3001711bf846ec099b001711b711b3846bc46ac469c468d119f4466c3e3c432e0e8b0e8b0e8b
theorem c45_0_1 : gSafe mask 38 38 t45_0_1 1159 1728=true := by decide +kernel
noncomputable def t45_0 : NCover := .two t45_0_0 t45_0_1
theorem c45_0 : gSafe mask 38 38 t45_0 295 864=true := pair c45_0_0 c45_0_1
noncomputable def t45_1 : NCover := tree 0x10f77
theorem c45_1 : gSafe mask 38 38 t45_1 727 864=true := by decide +kernel
noncomputable def t45 : NCover := .two t45_0 t45_1
theorem c45 : gSafe mask 38 38 t45 295 432=true := pair c45_0 c45_1
noncomputable def t81_0 : NCover := tree 0x6191f191f191f
theorem c81_0 : gSafe mask 38 38 t81_0 1503 3456=true := by decide +kernel
noncomputable def t81_1_0_0 : NCover := tree 0x6183f183f183f
theorem c81_1_0_0 : gSafe mask 38 38 t81_1_0_0 3231 13824=true := by decide +kernel
noncomputable def t81_1_0_1_0 : NCover := tree 0x198956d0742c005c6e6c63cc956c63dd18f7463cc1d0b00171b9b255b
theorem c81_1_0_1_0 : gSafe mask 38 38 t81_1_0_1_0 10143 27648=true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0_0 : NCover := tree 0x15200b4803d2543253f547f3d1fcf47f4c7f3d1fcb47eed07f1c000c7f0c7efd42007001700170800c005c005e25375551ff707fcc13fc7fbc7fec7fed1fdb507f9c10bc7f8c1feb000318bf1fdf07ffc005c005c7f5c029300170017
theorem c81_1_0_1_1_0_0_0 : gSafe mask 38 38 t81_1_0_1_1_0_0_0 23967 331776=true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0_1 : NCover := tree 0x1555461ac954c808d5254f25075250f25134946c952c621d18a751c1751c230707c005c706c1c2700171c1b554717d1c6f071ac719c718d480dd20335202b2027202f471dd480ec1ca3203f1c9b2043070bc005c706d0728c727c726c729c70ad4807d201b1b731867462bda2547254704c3c005c005c951e254725478951c8ffe23ff254723ff18b318e3
theorem c81_1_0_1_1_0_0_1 : gSafe mask 38 38 t81_1_0_1_1_0_0_1 189855 331776=true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0 : NCover := .two t81_1_0_1_1_0_0_0 t81_1_0_1_1_0_0_1
theorem c81_1_0_1_1_0_0 : gSafe mask 38 38 t81_1_0_1_1_0_0 23967 165888=true := pair c81_1_0_1_1_0_0_0 c81_1_0_1_1_0_0_1
noncomputable def t81_1_0_1_1_0_1_0 : NCover := tree 0x518e354619d46dcc806d4947c72ac807d5188754946c945d2513250f4942c941d461bc61ae8808c808c940c808c808d550728c727c726c729d070bc005c706d5071ac719c718c71bc717d541ca3203f1c9b203b20431c77480dd480bd2027202b20331c2b50709c005c706d0707c005c706c708c705c629d462cd493fc811d18db520471cb7204718af
theorem c81_1_0_1_1_0_1_0 : gSafe mask 38 38 t81_1_0_1_1_0_1_0 79263 331776=true := by decide +kernel
noncomputable def t81_1_0_1_1_0_1_1 : NCover := tree 0x154803c201700172013200b542003001700170801c005c005d551fdf41fe7042f1fe307fac000c62fc7f6d1ffb507fcc13fc7fbc7fdc7fec1fff001700171fd7547eed1fbf07f1c000c7f0c7f2d1fcf4252b252725231fcf
theorem c81_1_0_1_1_0_1_1 : gSafe mask 38 38 t81_1_0_1_1_0_1_1 245151 331776=true := by decide +kernel
noncomputable def t81_1_0_1_1_0_1 : NCover := .two t81_1_0_1_1_0_1_0 t81_1_0_1_1_0_1_1
theorem c81_1_0_1_1_0_1 : gSafe mask 38 38 t81_1_0_1_1_0_1 79263 165888=true := pair c81_1_0_1_1_0_1_0 c81_1_0_1_1_0_1_1
noncomputable def t81_1_0_1_1_0_2 : NCover := tree 0x6131384c4c4c4e13130b3b0b3b84c4c4c4e131313131313
theorem c81_1_0_1_1_0_2 : gSafe mask 38 38 t81_1_0_1_1_0_2 134559 165888=true := by decide +kernel
noncomputable def t81_1_0_1_1_0 : NCover := .three t81_1_0_1_1_0_0 t81_1_0_1_1_0_1 t81_1_0_1_1_0_2
theorem c81_1_0_1_1_0 : gSafe mask 38 38 t81_1_0_1_1_0 23967 55296=true := triple c81_1_0_1_1_0_0 c81_1_0_1_1_0_1 c81_1_0_1_1_0_2
noncomputable def t81_1_0_1_1_1 : NCover := tree 0x1955184b1847184f547ded47dfc94be252f894bc94cc94bc94bc7ddd1f8b07edc005c7ecd185318574648c649d4649c648d547e2c1fb700171fb347ddd1f7b255751847184b184f4615c614e84c4e13131313131313131313a0b3b0b3b131313131313
theorem c81_1_0_1_1_1 : gSafe mask 38 38 t81_1_0_1_1_1 51615 55296=true := by decide +kernel
noncomputable def t81_1_0_1_1 : NCover := .two t81_1_0_1_1_0 t81_1_0_1_1_1
theorem c81_1_0_1_1 : gSafe mask 38 38 t81_1_0_1_1 23967 27648=true := pair c81_1_0_1_1_0 c81_1_0_1_1_1
noncomputable def t81_1_0_1 : NCover := .two t81_1_0_1_0 t81_1_0_1_1
theorem c81_1_0_1 : gSafe mask 38 38 t81_1_0_1 10143 13824=true := pair c81_1_0_1_0 c81_1_0_1_1
noncomputable def t81_1_0 : NCover := .two t81_1_0_0 t81_1_0_1
theorem c81_1_0 : gSafe mask 38 38 t81_1_0 3231 6912=true := pair c81_1_0_0 c81_1_0_1
noncomputable def t81_1_1_0_0 : NCover := tree 0x16a131384c4c4c4c4c4c4c4c4c4e84c4c2cec2cec4c4c4c4d4643c642d51d4b4752c751c640c640d4640d19034752d1d471d4b4643c642e18ff18ff18ff
theorem c81_1_1_0_0 : gSafe mask 38 38 t81_1_1_0_0 6687 27648=true := by decide +kernel
noncomputable def t81_1_1_0_1_0 : NCover := tree 0x15864be192f192f192f192f864cc64ce193319331933a19371937193719371937
theorem c81_1_1_0_1_0 : gSafe mask 38 38 t81_1_1_0_1_0 20511 55296=true := by decide +kernel
noncomputable def t81_1_1_0_1_1 : NCover := tree 0x65547d6d1f4351f5341f471d2b18bf41f4f0017001707d2c005c005c7d5c93ac1d2f1d2b18bf6893bc93be24ef88ffc8ffc8ffc8ffc93bc93bd24fb093dc005c93cd4092b00171d1b1d1f51f6f07dac005c7d9c7dce131384c4e0b3b0b3b1313131384c4e13131313131313135524fb093dc005c93ce24ef24ef893bd474fc750d1d371d3b24ef524eb47d6d47d5d507d3c005c005c1f4b0017001707d1c74ac62fc7d4c7d0c1d2f1d2b18bf51f7341f6b00171f671f6f4092b00171d1b1d1f
theorem c81_1_1_0_1_1 : gSafe mask 38 38 t81_1_1_0_1_1 48159 55296=true := by decide +kernel
noncomputable def t81_1_1_0_1 : NCover := .two t81_1_1_0_1_0 t81_1_1_0_1_1
theorem c81_1_1_0_1 : gSafe mask 38 38 t81_1_1_0_1 20511 27648=true := pair c81_1_1_0_1_0 c81_1_1_0_1_1
noncomputable def t81_1_1_0 : NCover := .two t81_1_1_0_0 t81_1_1_0_1
theorem c81_1_1_0 : gSafe mask 38 38 t81_1_1_0 6687 13824=true := pair c81_1_1_0_0 c81_1_1_0_1
noncomputable def t81_1_1_1 : NCover := tree 0x618fb18fb18fb
theorem c81_1_1_1 : gSafe mask 38 38 t81_1_1_1 13599 13824=true := by decide +kernel
noncomputable def t81_1_1 : NCover := .two t81_1_1_0 t81_1_1_1
theorem c81_1_1 : gSafe mask 38 38 t81_1_1 6687 6912=true := pair c81_1_1_0 c81_1_1_1
noncomputable def t81_1 : NCover := .two t81_1_0 t81_1_1
theorem c81_1 : gSafe mask 38 38 t81_1 3231 3456=true := pair c81_1_0 c81_1_1
noncomputable def t81 : NCover := .two t81_0 t81_1
theorem c81 : gSafe mask 38 38 t81 1503 1728=true := pair c81_0 c81_1
noncomputable def t59_0 : NCover := tree 0x6134f134f134f
theorem c59_0 : gSafe mask 38 38 t59_0 591 1728=true := by decide +kernel
noncomputable def t59_1_0 : NCover := tree 0x16a17b317b317bf85f9c5ece17e717b317b317b3516031607515fb85fac5fae17eb17eb17eb516bb45b0d16bf16ef16b78182b001713678609c4a1c4a1c608e135b135b135b
theorem c59_1_0 : gSafe mask 38 38 t59_1_0 1455 3456=true := by decide +kernel
noncomputable def t59_1_1_0_0_0_0 : NCover := tree 0x56182395145b1457145f1463817fb001700170288c005c005c0a1f001700175145f4516c515c518e17b385ecc5edc5ecc5ece141b141b141b61417162b162b85ffd85ffc5ffc5ffc504d141317b3
theorem c59_1_1_0_0_0_0 : gSafe mask 38 38 t59_1_1_0_0_0_0 3183 55296=true := by decide +kernel
noncomputable def t59_1_1_0_0_0_1 : NCover := tree 0x65a181f8607c607c0a4b00170017181f8607c607c607c607c16a70017181b5451bd14736181718130603c000c602d147b147f8601c601e18071807180754527c528c526c600e85efc5ecc5ecc5ece17b317b7a17b317b385ecc5eec5ecc5ecc5ece182384a1c4a1c60be182f12871287
theorem c59_1_1_0_0_0_1 : gSafe mask 38 38 t59_1_1_0_0_0_1 30831 55296=true := by decide +kernel
noncomputable def t59_1_1_0_0_0 : NCover := .two t59_1_1_0_0_0_0 t59_1_1_0_0_0_1
theorem c59_1_1_0_0_0 : gSafe mask 38 38 t59_1_1_0_0_0 3183 27648=true := pair c59_1_1_0_0_0_0 c59_1_1_0_0_0_1
noncomputable def t59_1_1_0_0_1 : NCover := tree 0x184e0c4e0e13831383a17ef1383138313831383
theorem c59_1_1_0_0_1 : gSafe mask 38 38 t59_1_1_0_0_1 17007 27648=true := by decide +kernel
noncomputable def t59_1_1_0_0 : NCover := .two t59_1_1_0_0_0 t59_1_1_0_0_1
theorem c59_1_1_0_0 : gSafe mask 38 38 t59_1_1_0_0 3183 13824=true := pair c59_1_1_0_0_0 c59_1_1_0_0_1
noncomputable def t59_1_1_0_1 : NCover := tree 0x6138f138f138f
theorem c59_1_1_0_1 : gSafe mask 38 38 t59_1_1_0_1 10095 13824=true := by decide +kernel
noncomputable def t59_1_1_0 : NCover := .two t59_1_1_0_0 t59_1_1_0_1
theorem c59_1_1_0 : gSafe mask 38 38 t59_1_1_0 3183 6912=true := pair c59_1_1_0_0 c59_1_1_0_1
noncomputable def t59_1_1_1_0 : NCover := tree 0x5a0050c005c500c5ecd17e344edc4eec01430017140345f8d13bb13b7a84a1c60cc4a1c608e183312871287a17b317b317bf85ece17b3a17bb17b317b317b317b317b317df17b3504e9c005c4e8e139f84e7c4e7e139f17ef139f139f413af001713ab13b3
theorem c59_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_0 6639 13824=true := by decide +kernel
noncomputable def t59_1_1_1_1_0 : NCover := tree 0x6585f0e17c317c317c317c35153f153b450dd450fc50ec510c4f7d13df45f0d8608e1287128784a1e1287183b1287128784a1c4a1e860dc4a1c4a1c4a1c4a1e454fc54ec608e454fc54ec4a1c4a1e817cb17c7170317b3a17b385ecc5ecc5eec5ecc5ecc5ecc5ecd45f0d51443450fc50ec50dd153b153f13df
theorem c59_1_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_1_0 13551 27648=true := by decide +kernel
noncomputable def t59_1_1_1_1_1_0 : NCover := tree 0x555158b54564c563c563c565d15a34566c567c569d154ba17f717f785fdc5fdc0a4b0017001785fdc5fdc5fdc5fdd617f317f385fcc5fcc5fcd415df001715eb15e315e713eb
theorem c59_1_1_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_1_1_0 27375 82944=true := by decide +kernel
noncomputable def t59_1_1_1_1_1_1 : NCover := tree 0x185ecd5545f6c5f5c55fe17b317b317bf154b4569e17b317b317bf85efc5ecc5ece85ecc5ece17b317b385eec5ecc5ecd17d317cf17b3
theorem c59_1_1_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1_1_1 55023 82944=true := by decide +kernel
noncomputable def t59_1_1_1_1_1_2 : NCover := tree 0x55154ba128784a1c4a1e1287183b1287128784a1e1287860dc4a1c4a1c4a1c4a1c608d15a7a12871287a12871837128712871287182384a1e128784a1c4a1c60ec4a1c4a1ea1287128784a1c4a1c60ec4a1c4a1e128784a1e183712871287128712871823
theorem c59_1_1_1_1_1_2 : gSafe mask 38 38 t59_1_1_1_1_1_2 82671 82944=true := by decide +kernel
noncomputable def t59_1_1_1_1_1 : NCover := .three t59_1_1_1_1_1_0 t59_1_1_1_1_1_1 t59_1_1_1_1_1_2
theorem c59_1_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1_1 27375 27648=true := triple c59_1_1_1_1_1_0 c59_1_1_1_1_1_1 c59_1_1_1_1_1_2
noncomputable def t59_1_1_1_1 : NCover := .two t59_1_1_1_1_0 t59_1_1_1_1_1
theorem c59_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1 13551 13824=true := pair c59_1_1_1_1_0 c59_1_1_1_1_1
noncomputable def t59_1_1_1 : NCover := .two t59_1_1_1_0 t59_1_1_1_1
theorem c59_1_1_1 : gSafe mask 38 38 t59_1_1_1 6639 6912=true := pair c59_1_1_1_0 c59_1_1_1_1
noncomputable def t59_1_1 : NCover := .two t59_1_1_0 t59_1_1_1
theorem c59_1_1 : gSafe mask 38 38 t59_1_1 3183 3456=true := pair c59_1_1_0 c59_1_1_1
noncomputable def t59_1 : NCover := .two t59_1_0 t59_1_1
theorem c59_1 : gSafe mask 38 38 t59_1 1455 1728=true := pair c59_1_0 c59_1_1
noncomputable def t59 : NCover := .two t59_0 t59_1
theorem c59 : gSafe mask 38 38 t59 591 864=true := pair c59_0 c59_1
noncomputable def t112_0_0 : NCover := tree 0x11967
theorem c112_0_0 : gSafe mask 38 38 t112_0_0 1087 20736=true := by decide +kernel
noncomputable def t112_0_1_0_0 : NCover := tree 0x151c071c033cbf
theorem c112_0_1_0_0 : gSafe mask 38 38 t112_0_1_0_0 11455 82944=true := by decide +kernel
noncomputable def t112_0_1_0_1_0 : NCover := tree 0x151f3354f56d0f55c10bcf53d0f54c10bcf53cf52d54f51cf50d3d3f3d3b543d3700173d333d2f4f4ae03e9c005c005d953cf39cf47d3d1b550f45c10bcf3cc3d13042f3cf350f43c10bcf3cd43d0b3d073d033cff3cfb0f3dc10bcf3ccf3bcf3ad5954d952cf25d63ce7a3ce33ce30ce33ce30f37cf36cf27c3cdf3cdb3c9f3cab47c6d47cac1f2700171f231f1f
theorem c112_0_1_0_1_0 : gSafe mask 38 38 t112_0_1_0_1_0 52927 165888=true := by decide +kernel
noncomputable def t112_0_1_0_1_1 : NCover := tree 0x6a3ce74f0dd4f0ec3d63000b3d5f0f5fc005cf59cf39cf39e8f39cf39cf39cf39cf39d3c3753c3b0f58c002cf57e8f5ec3d7300173d670f5cc005cf59e8327c326c326c3d7700173d670c9b8f5bc3d7300173d678f5bcf5bc3d6b00173d6758f38e3ce33ce30ce38f38cf38e3ce33ce33ce343d63000b3d5f3c3b3c37
theorem c112_0_1_0_1_1 : gSafe mask 38 38 t112_0_1_0_1_1 135871 165888=true := by decide +kernel
noncomputable def t112_0_1_0_1 : NCover := .two t112_0_1_0_1_0 t112_0_1_0_1_1
theorem c112_0_1_0_1 : gSafe mask 38 38 t112_0_1_0_1 52927 82944=true := pair c112_0_1_0_1_0 c112_0_1_0_1_1
noncomputable def t112_0_1_0 : NCover := .two t112_0_1_0_0 t112_0_1_0_1
theorem c112_0_1_0 : gSafe mask 38 38 t112_0_1_0 11455 41472=true := pair c112_0_1_0_0 c112_0_1_0_1
noncomputable def t112_0_1_1_0_0 : NCover := tree 0x1aa0c9b0c9b0c9f0c9b8326c326c327e3d878f61cf61cf62e3d878f61cf61e3d873d873d873d878f5ee3d833d7b3d7b8f60cf5ecf5ee8338cf38cf38e3ce38f38cf38cf38cf38cf38ea3ce73ce73ce73ce73ce7a3ce73ce73ce73ce73ce73ce7
theorem c112_0_1_1_0_0 : gSafe mask 38 38 t112_0_1_1_0_0 32191 165888=true := by decide +kernel
noncomputable def t112_0_1_1_0_1 : NCover := tree 0x64ec6e3ce38f38e3ce33ce33ce33ce38338cf38cf38e8f39cf39d8f39cf39cf39cec6cf39e3ce78f39cf39cf39cf39d3b1ba8326c326c327c326e0c9b0c9f0c9ba3d7b3d833d7b8f5ecf5ecf60cf5ee3d8f8f63e8f61cf63cf63cf63cf63cf63e3d8f3d8b3d8f
theorem c112_0_1_1_0_1 : gSafe mask 38 38 t112_0_1_1_0_1 115135 165888=true := by decide +kernel
noncomputable def t112_0_1_1_0 : NCover := .two t112_0_1_1_0_0 t112_0_1_1_0_1
theorem c112_0_1_1_0 : gSafe mask 38 38 t112_0_1_1_0 32191 82944=true := pair c112_0_1_1_0_0 c112_0_1_1_0_1
noncomputable def t112_0_1_1_1 : NCover := tree 0x1953b134df7cdf6cec5d526478f5ecf65c326cf01d0df3c005cdf2c990e8f39cf39e3ce73ce73ce73ce753ce743d93001737cb264353b134df6cdf7cec5d8f38e3ce33ce30ce3a3ce33ce33ce33ce33ce3a3ce33ce38f38cf38cf38cf38e0ce33ce33ce3
theorem c112_0_1_1_1 : gSafe mask 38 38 t112_0_1_1_1 73663 82944=true := by decide +kernel
noncomputable def t112_0_1_1 : NCover := .two t112_0_1_1_0 t112_0_1_1_1
theorem c112_0_1_1 : gSafe mask 38 38 t112_0_1_1 32191 41472=true := pair c112_0_1_1_0 c112_0_1_1_1
noncomputable def t112_0_1 : NCover := .two t112_0_1_0 t112_0_1_1
theorem c112_0_1 : gSafe mask 38 38 t112_0_1 11455 20736=true := pair c112_0_1_0 c112_0_1_1
noncomputable def t112_0 : NCover := .two t112_0_0 t112_0_1
theorem c112_0 : gSafe mask 38 38 t112_0 1087 10368=true := pair c112_0_0 c112_0_1
noncomputable def t112_1_0 : NCover := tree 0x5196380fa7001700173dbfa63dbb3db78f6acf6ccf6be8f6ccf6bcf6acf69cf68d3d9f3d9b3d8b3d7b0c9b
theorem c112_1_0 : gSafe mask 38 38 t112_1_0 6271 20736=true := by decide +kernel
noncomputable def t112_1_1_0 : NCover := tree 0x537bf194b
theorem c112_1_1_0 : gSafe mask 38 38 t112_1_1_0 16639 41472=true := by decide +kernel
noncomputable def t112_1_1_1_0 : NCover := tree 0x5265337bb
theorem c112_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_0 37375 82944=true := by decide +kernel
noncomputable def t112_1_1_1_1_0 : NCover := tree 0x537b72657
theorem c112_1_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_1_0 78847 165888=true := by decide +kernel
noncomputable def t112_1_1_1_1_1_0 : NCover := tree 0x537ab1a17
theorem c112_1_1_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_1_1_0 161791 331776=true := by decide +kernel
noncomputable def t112_1_1_1_1_1_1 : NCover := tree 0x194decc999d4e39d63b0b8338cec2cec2cec2ce39ce39d265f38e395265f38e34e39d38e74e39cec2d266737b363dc33dc38f70cf70cf70da3dc33dc33dc33dc33dc39538e73b0b38e738e7938e74e39d3b0b38e754ec2ce39ce39ce39e3dc73dc383dcb001700173dc73dc78f62e3d8b3d8b3dc33dc38326e0c9f0c9b0c9b8327c326c326d3dc34f70d38e74e39d3b0b38e7
theorem c112_1_1_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1_1_1 327679 331776=true := by decide +kernel
noncomputable def t112_1_1_1_1_1 : NCover := .two t112_1_1_1_1_1_0 t112_1_1_1_1_1_1
theorem c112_1_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1_1 161791 165888=true := pair c112_1_1_1_1_1_0 c112_1_1_1_1_1_1
noncomputable def t112_1_1_1_1 : NCover := .two t112_1_1_1_1_0 t112_1_1_1_1_1
theorem c112_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1 78847 82944=true := pair c112_1_1_1_1_0 c112_1_1_1_1_1
noncomputable def t112_1_1_1 : NCover := .two t112_1_1_1_0 t112_1_1_1_1
theorem c112_1_1_1 : gSafe mask 38 38 t112_1_1_1 37375 41472=true := pair c112_1_1_1_0 c112_1_1_1_1
noncomputable def t112_1_1 : NCover := .two t112_1_1_0 t112_1_1_1
theorem c112_1_1 : gSafe mask 38 38 t112_1_1 16639 20736=true := pair c112_1_1_0 c112_1_1_1
noncomputable def t112_1 : NCover := .two t112_1_0 t112_1_1
theorem c112_1 : gSafe mask 38 38 t112_1 6271 10368=true := pair c112_1_0 c112_1_1
noncomputable def t112 : NCover := .two t112_0 t112_1
theorem c112 : gSafe mask 38 38 t112 1087 5184=true := pair c112_0 c112_1
noncomputable def t86_0_0_0 : NCover := tree 0x1584bbc4bbd612ef12ef263761f3712ef12ef612ef12ef1f3787cdc4bbc4bbe12ef12ef2637684bbc4bbc98dc4bbc4bbd87cbc4bbe12ef263712ef1f3351c031c0786ffc4bbe12ef1bff12ef
theorem c86_0_0_0 : gSafe mask 38 38 t86_0_0_0 1215 41472=true := by decide +kernel
noncomputable def t86_0_0_1_0 : NCover := tree 0x6a12ef12ef263712ef12ef12ef84bbe12ef84bbe12ef12efa12ef263b12ef12ef12ef12ef12ef12ef
theorem c86_0_0_1_0 : gSafe mask 38 38 t86_0_0_1_0 21951 82944=true := by decide +kernel
noncomputable def t86_0_0_1_1_0 : NCover := tree 0x55198326475568660c4bbc4bbc4bbc660e198384bbc660c4bbc4bbe12ef84bbc660c4bbc660e198384bbc660c4bbc4bbc660e198384bbc660c4bbc4bbd2643619838660c4bbc4bbc4bbd263f8660c4bbe198312ef12ef
theorem c86_0_0_1_1_0 : gSafe mask 38 38 t86_0_0_1_1_0 63423 165888=true := by decide +kernel
noncomputable def t86_0_0_1_1_1 : NCover := tree 0x5612ef84bbc660c4bbc660d58660e198312ef12ef12ef84bbc660e12ef198312ef684bbc660c4bbc4bbc660e198384bbc4bbc660c4bbe12ef198384bbc4bbc660da12ef12ef1983198312ef612ef198384bbc660c4bbda198312ef12ef198312ef264b
theorem c86_0_0_1_1_1 : gSafe mask 38 38 t86_0_0_1_1_1 146367 165888=true := by decide +kernel
noncomputable def t86_0_0_1_1 : NCover := .two t86_0_0_1_1_0 t86_0_0_1_1_1
theorem c86_0_0_1_1 : gSafe mask 38 38 t86_0_0_1_1 63423 82944=true := pair c86_0_0_1_1_0 c86_0_0_1_1_1
noncomputable def t86_0_0_1 : NCover := .two t86_0_0_1_0 t86_0_0_1_1
theorem c86_0_0_1 : gSafe mask 38 38 t86_0_0_1 21951 41472=true := pair c86_0_0_1_0 c86_0_0_1_1
noncomputable def t86_0_0 : NCover := .two t86_0_0_0 t86_0_0_1
theorem c86_0_0 : gSafe mask 38 38 t86_0_0 1215 20736=true := pair c86_0_0_0 c86_0_0_1
noncomputable def t86_0_1 : NCover := tree 0x11967
theorem c86_0_1 : gSafe mask 38 38 t86_0_1 11583 20736=true := by decide +kernel
noncomputable def t86_0 : NCover := .two t86_0_0 t86_0_1
theorem c86_0 : gSafe mask 38 38 t86_0 1215 10368=true := pair c86_0_0 c86_0_1
noncomputable def t86_1_0_0 : NCover := tree 0x155612ef25a725a78969c4bbc969d8969c969c4bbe12ef25a725a758969c4bbc969e25a725a712ef612ef25a725a78969c4bbc969e25a712ef25a7194b
theorem c86_1_0_0 : gSafe mask 38 38 t86_1_0_0 6399 41472=true := by decide +kernel
noncomputable def t86_1_0_1_0 : NCover := tree 0x5265356264f193f193f864fc993c64fd5864fc64fc993d6264f193f193f864fc993c64fd864fc64fc993c4bbd864fc993c64fe193f193f264f6264f193f193f5864fc993c64fe193f193f264f8993c64fc64fd864fc64fc993d58993c64fc64fd864fc64fc993e264f193f193f6193f193f264f8993c64fc64fe193f264f193f
theorem c86_1_0_1_0 : gSafe mask 38 38 t86_1_0_1_0 27135 82944=true := by decide +kernel
noncomputable def t86_1_0_1_1 : NCover := tree 0x165864fc64fc4bbc685d6193f193f12ef26674998d864fc4bbc64fc997c996c4bbd2657a12ef193f193f193f193f
theorem c86_1_0_1_1 : gSafe mask 38 38 t86_1_0_1_1 68607 82944=true := by decide +kernel
noncomputable def t86_1_0_1 : NCover := .two t86_1_0_1_0 t86_1_0_1_1
theorem c86_1_0_1 : gSafe mask 38 38 t86_1_0_1 27135 41472=true := pair c86_1_0_1_0 c86_1_0_1_1
noncomputable def t86_1_0 : NCover := .two t86_1_0_0 t86_1_0_1
theorem c86_1_0 : gSafe mask 38 38 t86_1_0 6399 20736=true := pair c86_1_0_0 c86_1_0_1
noncomputable def t86_1_1 : NCover := tree 0x5551a4f8965c4bbc965d8965c965c4bbe12ef2597259758965c4bbc965e2597259712ef612ef259725978965c4bbc965d58965c965c4bbe12ef259725976259712ef25978965c965c4bbd612ef259725978965c4bbc965d8965c965c4bbe12ef259725971963
theorem c86_1_1 : gSafe mask 38 38 t86_1_1 16767 20736=true := by decide +kernel
noncomputable def t86_1 : NCover := .two t86_1_0 t86_1_1
theorem c86_1 : gSafe mask 38 38 t86_1 6399 10368=true := pair c86_1_0 c86_1_1
noncomputable def t86 : NCover := .two t86_0 t86_1
theorem c86 : gSafe mask 38 38 t86 1215 5184=true := pair c86_0 c86_1
noncomputable def t71_0_0_0_0_0_0 : NCover := tree 0x551857185354611c612c613c610d19271923
theorem c71_0_0_0_0_0_0 : gSafe mask 38 38 t71_0_0_0_0_0_0 2463 165888=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_0 : NCover := tree 0x118e7
theorem c71_0_0_0_0_0_1_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_0 85407 331776=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_0 : NCover := tree 0x1a816f30017001785bec5bdc5bdc5bec704c704e85d8c5d8e1763176317631c13175b1757
theorem c71_0_0_0_0_0_1_1_0_0_0_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_0 251295 5308416=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_1_0_0 : NCover := tree 0x541c2700171c1b4708c1c1f00171c1b1c17
theorem c71_0_0_0_0_0_1_1_0_0_0_1_0_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_1_0_0 2905503 21233664=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_1_0_1 : NCover := tree 0x154729c1ca31c9f1c9b6951c731c771c734717d1c6f071ac719c718c5d8c5d6e16fb8725e51c5f41c6b1c671c631c6f471cd1c731c775471cc71dc71cd1c5f471bc1c6b1c671c630724c005c005e0723c005c005d4717d1c6f071ac719c718d1c73471dc71cea8722c721c720c71fd471cd1c771c734717d071ac719c718c71bc71ed471cd1c771c7351c6f071ac719c718c717e1c5ba8715c714c713c712c711c710c70fc70ec70dc70cc5d5c1c2f00171c1b1c2b
theorem c71_0_0_0_0_0_1_1_0_0_0_1_0_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_1_0_1 13522335 21233664=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_1_0 : NCover := .two t71_0_0_0_0_0_1_1_0_0_0_1_0_0 t71_0_0_0_0_0_1_1_0_0_0_1_0_1
theorem c71_0_0_0_0_0_1_1_0_0_0_1_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_1_0 2905503 10616832=true := pair c71_0_0_0_0_0_1_1_0_0_0_1_0_0 c71_0_0_0_0_0_1_1_0_0_0_1_0_1
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_1_1 : NCover := tree 0x118a7
theorem c71_0_0_0_0_0_1_1_0_0_0_1_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_1_1 8213919 10616832=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0_0_1 : NCover := .two t71_0_0_0_0_0_1_1_0_0_0_1_0 t71_0_0_0_0_0_1_1_0_0_0_1_1
theorem c71_0_0_0_0_0_1_1_0_0_0_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0_1 2905503 5308416=true := pair c71_0_0_0_0_0_1_1_0_0_0_1_0 c71_0_0_0_0_0_1_1_0_0_0_1_1
noncomputable def t71_0_0_0_0_0_1_1_0_0_0 : NCover := .two t71_0_0_0_0_0_1_1_0_0_0_0 t71_0_0_0_0_0_1_1_0_0_0_1
theorem c71_0_0_0_0_0_1_1_0_0_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_0 251295 2654208=true := pair c71_0_0_0_0_0_1_1_0_0_0_0 c71_0_0_0_0_0_1_1_0_0_0_1
noncomputable def t71_0_0_0_0_0_1_1_0_0_1 : NCover := tree 0x15418630017185f472bc72ad1b731b771867
theorem c71_0_0_0_0_0_1_1_0_0_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0_1 1578399 2654208=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0_0 : NCover := .two t71_0_0_0_0_0_1_1_0_0_0 t71_0_0_0_0_0_1_1_0_0_1
theorem c71_0_0_0_0_0_1_1_0_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_0 251295 1327104=true := pair c71_0_0_0_0_0_1_1_0_0_0 c71_0_0_0_0_0_1_1_0_0_1
noncomputable def t71_0_0_0_0_0_1_1_0_1 : NCover := tree 0x518af617579462dd4635d0630c000c62fd4632d18cf18d318c718bb4636d472dd41cbf000318bf1cc34732c731c72ee05bcc005c005c5bdc5bed518bb554633c634c632c631c18c3000318bf18d718b751cbb54732c731d1cc3072fc000c62fc72dc636e175b85d8c5d8e1763176317635472ed1cb71cb318db462dd4635d518cb4634c633c631c18c3000318bf18bb18b3
theorem c71_0_0_0_0_0_1_1_0_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0_1 914847 1327104=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1_0 : NCover := .two t71_0_0_0_0_0_1_1_0_0 t71_0_0_0_0_0_1_1_0_1
theorem c71_0_0_0_0_0_1_1_0 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_0 251295 663552=true := pair c71_0_0_0_0_0_1_1_0_0 c71_0_0_0_0_0_1_1_0_1
noncomputable def t71_0_0_0_0_0_1_1_1 : NCover := tree 0x118e3
theorem c71_0_0_0_0_0_1_1_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1_1 583071 663552=true := by decide +kernel
noncomputable def t71_0_0_0_0_0_1_1 : NCover := .two t71_0_0_0_0_0_1_1_0 t71_0_0_0_0_0_1_1_1
theorem c71_0_0_0_0_0_1_1 : gSafe mask 38 38 t71_0_0_0_0_0_1_1 251295 331776=true := pair c71_0_0_0_0_0_1_1_0 c71_0_0_0_0_0_1_1_1
noncomputable def t71_0_0_0_0_0_1 : NCover := .two t71_0_0_0_0_0_1_0 t71_0_0_0_0_0_1_1
theorem c71_0_0_0_0_0_1 : gSafe mask 38 38 t71_0_0_0_0_0_1 85407 165888=true := pair c71_0_0_0_0_0_1_0 c71_0_0_0_0_0_1_1
noncomputable def t71_0_0_0_0_0 : NCover := .two t71_0_0_0_0_0_0 t71_0_0_0_0_0_1
theorem c71_0_0_0_0_0 : gSafe mask 38 38 t71_0_0_0_0_0 2463 82944=true := pair c71_0_0_0_0_0_0 c71_0_0_0_0_0_1
noncomputable def t71_0_0_0_0_1 : NCover := tree 0x518f741ccf00171b9b18f3
theorem c71_0_0_0_0_1 : gSafe mask 38 38 t71_0_0_0_0_1 43935 82944=true := by decide +kernel
noncomputable def t71_0_0_0_0 : NCover := .two t71_0_0_0_0_0 t71_0_0_0_0_1
theorem c71_0_0_0_0 : gSafe mask 38 38 t71_0_0_0_0 2463 41472=true := pair c71_0_0_0_0_0 c71_0_0_0_0_1
noncomputable def t71_0_0_0_1 : NCover := tree 0x1183f
theorem c71_0_0_0_1 : gSafe mask 38 38 t71_0_0_0_1 23199 41472=true := by decide +kernel
noncomputable def t71_0_0_0 : NCover := .two t71_0_0_0_0 t71_0_0_0_1
theorem c71_0_0_0 : gSafe mask 38 38 t71_0_0_0 2463 20736=true := pair c71_0_0_0_0 c71_0_0_0_1
noncomputable def t71_0_0_1 : NCover := tree 0x1463ed519070646c005c645c644d54640c641c640d190b190f18ff
theorem c71_0_0_1 : gSafe mask 38 38 t71_0_0_1 12831 20736=true := by decide +kernel
noncomputable def t71_0_0 : NCover := .two t71_0_0_0 t71_0_0_1
theorem c71_0_0 : gSafe mask 38 38 t71_0_0 2463 10368=true := pair c71_0_0_0 c71_0_0_1
noncomputable def t71_0_1 : NCover := tree 0x1191f
theorem c71_0_1 : gSafe mask 38 38 t71_0_1 7647 10368=true := by decide +kernel
noncomputable def t71_0 : NCover := .two t71_0_0 t71_0_1
theorem c71_0 : gSafe mask 38 38 t71_0 2463 5184=true := pair c71_0_0 c71_0_1
noncomputable def t71_1_0 : NCover := tree 0x5196751cd351c031c071bff5465fc734e8734c734e8734c5bec734c734c734c734ea1cd31cd317631cd31cd31cd31cd31983
theorem c71_1_0 : gSafe mask 38 38 t71_1_0 5055 10368=true := by decide +kernel
noncomputable def t71_1_1_0 : NCover := tree 0x15466be1cd78734c734c735c734c652d193f464fd5193f5193f464fd193f1a13193f193f193f
theorem c71_1_1_0 : gSafe mask 38 38 t71_1_1_0 10239 20736=true := by decide +kernel
noncomputable def t71_1_1_1_0_0 : NCover := tree 0x68734e8734c734c5d8c734c734c734c734e8734e16fb1cd31cd31cd31cd31cd3
theorem c71_1_1_1_0_0 : gSafe mask 38 38 t71_1_1_1_0_0 20607 82944=true := by decide +kernel
noncomputable def t71_1_1_1_0_1 : NCover := tree 0x1551a974734c6a4c655d46a6d46f0d1bb746eec6efd6a1cd38734c5d8c734c734c734c734e1cd3a16fb1cd31cd31cd31cd31cd31cd346f4d1be346f5c1bdf00171bdb1be71cd368734c734e8734c5bec734c734c734e1cd3a17631cd31cd31cd31cd31cd31cd346fbea1cd361cd31cd31cdf8736c734c734c734c734c734c734e1cd31cd3a1cd31cd317631cd31cd3
theorem c71_1_1_1_0_1 : gSafe mask 38 38 t71_1_1_1_0_1 62079 82944=true := by decide +kernel
noncomputable def t71_1_1_1_0 : NCover := .two t71_1_1_1_0_0 t71_1_1_1_0_1
theorem c71_1_1_1_0 : gSafe mask 38 38 t71_1_1_1_0 20607 41472=true := pair c71_1_1_1_0_0 c71_1_1_1_0_1
noncomputable def t71_1_1_1_1 : NCover := tree 0x11963
theorem c71_1_1_1_1 : gSafe mask 38 38 t71_1_1_1_1 41343 41472=true := by decide +kernel
noncomputable def t71_1_1_1 : NCover := .two t71_1_1_1_0 t71_1_1_1_1
theorem c71_1_1_1 : gSafe mask 38 38 t71_1_1_1 20607 20736=true := pair c71_1_1_1_0 c71_1_1_1_1
noncomputable def t71_1_1 : NCover := .two t71_1_1_0 t71_1_1_1
theorem c71_1_1 : gSafe mask 38 38 t71_1_1 10239 10368=true := pair c71_1_1_0 c71_1_1_1
noncomputable def t71_1 : NCover := .two t71_1_0 t71_1_1
theorem c71_1 : gSafe mask 38 38 t71_1 5055 5184=true := pair c71_1_0 c71_1_1
noncomputable def t71 : NCover := .two t71_0 t71_1
theorem c71 : gSafe mask 38 38 t71 2463 2592=true := pair c71_0 c71_1
end CollatzConjecture.TriplingEightCommonIntervalData
