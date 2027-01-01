import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t63_0_0_0 : NCover := tree 0x5a327f193f327f193f327e5fbcc9f993f327eb193f4c9f9a17327eac64fcd09993faa2f665ece8bd9c5eccbd988c32f665eccbd999432f66650cbd99943a3286650cd09994332871a13327e64fe327e64fcd09d193fa327e64fcbf7993f327e64fcc9f993f
theorem c63_0_0_0 : gSafe mask 38 38 t63_0_0_0 1023 13824 = true := by decide +kernel
noncomputable def t63_0_0_1_0 : NCover := tree 0x14ca5aaaa9a0b341e682cd03c680cd01b1a03340619ff002e67eccfba19f3002e67bccf599e7533c6a676ccef99db633ae675d33a6673d8ce5c672cce5c672cce597ef3396c672e8ce599cb2fde672cce599cb60ce199bf33770670ccdf99bb0ce199bf33770670ccdf99bb2fde671c338666fccddb19b7a2fde66dccdb99b7336e66dccd999af
theorem c63_0_0_1_0 : gSafe mask 38 38 t63_0_0_1_0 7935 41472 = true := by decide +kernel
noncomputable def t63_0_0_1_1 : NCover := tree 0x1a250e4a1e250e4a1cca7a652cca3c4a1c943c4a1c9439287
theorem c63_0_0_1_1 : gSafe mask 38 38 t63_0_0_1_1 21759 41472 = true := by decide +kernel
noncomputable def t63_0_0_1_2 : NCover := tree 0x345eccbd997bf2f66994b4cd7d45eccbd9c5eccd5b97b32f665eccbd9c5eccd5197b3
theorem c63_0_0_1_2 : gSafe mask 38 38 t63_0_0_1_2 35583 41472 = true := by decide +kernel
noncomputable def t63_0_0_1 : NCover := .three t63_0_0_1_0 t63_0_0_1_1 t63_0_0_1_2
theorem c63_0_0_1 : gSafe mask 38 38 t63_0_0_1 7935 13824 = true := triple c63_0_0_1_0 c63_0_0_1_1 c63_0_0_1_2
noncomputable def t63_0_0 : NCover := .two t63_0_0_0 t63_0_0_1
theorem c63_0_0 : gSafe mask 38 38 t63_0_0 1023 6912 = true := pair c63_0_0_0 c63_0_0_1
noncomputable def t63_0_1_0 : NCover := tree 0xc658ccb19963
theorem c63_0_1_0 : gSafe mask 38 38 t63_0_1_0 4479 13824 = true := by decide +kernel
noncomputable def t63_0_1_1_0_0 : NCover := tree 0xd44a1c9439287250e4a1cca9c4a1c943c653c9439287
theorem c63_0_1_1_0_0 : gSafe mask 38 38 t63_0_1_1_0_0 11391 82944 = true := by decide +kernel
noncomputable def t63_0_1_1_0_1 : NCover := tree 0xac6a0e35066a0e2fde6a0cd419a835550d3f9a6334be69ee348705fec00b801705118017002e0a1f002e005e0c418017002f061fca99952f0c3d8017002e61dcbf79a77434e6698cd2fa69bd8d21c5fbe0c3f95332a5e61dc30f6005c00b8620c00b801782ff6005c00b8287c00b801705118017002ed0287c00b80170bfd8017002e0a23002e005e0c418017002f061ec00b801730ee187f2a6654bcbf79a4334d61a6734c6697c34b6695cd29a9a4f0d258017348f1a4355345e868fc0019a3b0d1b85ab346668bcd15aa689cd0fa9a23343e687cd0dc0a23002e005c2ff6005c00b8287c00b8017
theorem c63_0_1_1_0_1 : gSafe mask 38 38 t63_0_1_1_0_1 39039 82944 = true := by decide +kernel
noncomputable def t63_0_1_1_0_2 : NCover := tree 0xc5ece2f665efcbd9d51aab2f665eccbd997b32f665ece35465eccbd997b3
theorem c63_0_1_1_0_2 : gSafe mask 38 38 t63_0_1_1_0_2 66687 82944 = true := by decide +kernel
noncomputable def t63_0_1_1_0 : NCover := .three t63_0_1_1_0_0 t63_0_1_1_0_1 t63_0_1_1_0_2
theorem c63_0_1_1_0 : gSafe mask 38 38 t63_0_1_1_0 11391 27648 = true := triple c63_0_1_1_0_0 c63_0_1_1_0_1 c63_0_1_1_0_2
noncomputable def t63_0_1_1_1_0 : NCover := tree 0xc657e8caf995f32be657ccafac5ece8bd997b33546657cbd9995f632be97b32f665ecd4bd99aa78caf97b362f66657e35465eccbd9b4657cd51995f32be657cbd9d17b332bf17b32f666a8cbd9995f
theorem c63_0_1_1_1_0 : gSafe mask 38 38 t63_0_1_1_1_0 25215 55296 = true := by decide +kernel
noncomputable def t63_0_1_1_1_1_0 : NCover := tree 0x58cab995732af31a978d4b9a978d4b97ef352e6a5d35271a435350e6a2cd47c9a8f4d459a878bf797ef0c558017002e1883002e005e2f6717b30d598017355f17b32f6745eccd5597b32f665ece2f665efcbd9d12878943994f250e4a1cca9d1287250e4a1c9439287
theorem c63_0_1_1_1_1_0 : gSafe mask 38 38 t63_0_1_1_1_1_0 52863 110592 = true := by decide +kernel
noncomputable def t63_0_1_1_1_1_1 : NCover := tree 0x2c6a7cbd99287a32b6656e250e656c943a6a6e32b7195b32b6656e32b6690ccadd195b2f6717b335465ecccad97b3
theorem c63_0_1_1_1_1_1 : gSafe mask 38 38 t63_0_1_1_1_1_1 108159 110592 = true := by decide +kernel
noncomputable def t63_0_1_1_1_1 : NCover := .two t63_0_1_1_1_1_0 t63_0_1_1_1_1_1
theorem c63_0_1_1_1_1 : gSafe mask 38 38 t63_0_1_1_1_1 52863 55296 = true := pair c63_0_1_1_1_1_0 c63_0_1_1_1_1_1
noncomputable def t63_0_1_1_1 : NCover := .two t63_0_1_1_1_0 t63_0_1_1_1_1
theorem c63_0_1_1_1 : gSafe mask 38 38 t63_0_1_1_1 25215 27648 = true := pair c63_0_1_1_1_0 c63_0_1_1_1_1
noncomputable def t63_0_1_1 : NCover := .two t63_0_1_1_0 t63_0_1_1_1
theorem c63_0_1_1 : gSafe mask 38 38 t63_0_1_1 11391 13824 = true := pair c63_0_1_1_0 c63_0_1_1_1
noncomputable def t63_0_1 : NCover := .two t63_0_1_0 t63_0_1_1
theorem c63_0_1 : gSafe mask 38 38 t63_0_1 4479 6912 = true := pair c63_0_1_0 c63_0_1_1
noncomputable def t63_0 : NCover := .two t63_0_0 t63_0_1
theorem c63_0 : gSafe mask 38 38 t63_0 1023 3456 = true := pair c63_0_0 c63_0_1
noncomputable def t63_1_0 : NCover := tree 0x2b19833306660d64cd599a7250e5ece32fe65fccbfd196ba250e4a1c9439287250f12878ca79287250e4a1da0ccf80173336199f002e666c333e005cccdc668ccd199a30ccf8017333699974cc9a998f3316661e2f67517b38bd997b335765eccbd997b32f6717b335465ece2f7e5eccbd9d21973002e65bcbd9c5eccbd997bf2f674997b0cbb801732de4a1c943a1973002e65bcca7996b432e6005ccb7997b
theorem c63_1_0 : gSafe mask 38 38 t63_1_0 2751 6912 = true := by decide +kernel
noncomputable def t63_1_1 : NCover := tree 0xc659ccb39967
theorem c63_1_1 : gSafe mask 38 38 t63_1_1 6207 6912 = true := by decide +kernel
noncomputable def t63_1 : NCover := .two t63_1_0 t63_1_1
theorem c63_1 : gSafe mask 38 38 t63_1 2751 3456 = true := pair c63_1_0 c63_1_1
noncomputable def t63 : NCover := .two t63_0 t63_1
theorem c63 : gSafe mask 38 38 t63 1023 1728 = true := pair c63_0 c63_1
noncomputable def t58_0_0 : NCover := tree 0x96c7
theorem c58_0_0 : gSafe mask 38 38 t58_0_0 303 5184 = true := by decide +kernel
noncomputable def t58_0_1 : NCover := tree 0x1526b745b3cb6596cb0b6b8017002f16cb0b758017002e5b2d6271e4e3c9c7c938362d9e5b2cb65c5b2cb6796cb58b6996cb2d9716cb2da65b2c9c1c5b9cb6596cb9552b4e16d7002e005cb7185b5c00b801762d965b2e2d9716cb2d9716cb2dbe5b2cb6593df52db693bb276e16d7002e005e2d965b2cb69c5b3cb6596cb
theorem c58_0_1 : gSafe mask 38 38 t58_0_1 2031 5184 = true := by decide +kernel
noncomputable def t58_0_2_0 : NCover := tree 0x554b5ba96c34b5f96ef2d7695fb4af9a57ccafba580cb03935b
theorem c58_0_2_0 : gSafe mask 38 38 t58_0_2_0 3759 10368 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0_0 : NCover := tree 0x589f593eb27d6ac578caf195e392ea65d3c2bbe005caf58577c00b95eb8af395e72bceca572c2ba6005cae79757660b8b8017002ea56acad785c4c001970f0b8597072e06571e2df716fb2df65bdc2de6005c00b96ff62b96572cae5c15d3002e573c2ba6005cae78574c00b95cfa2ec65d9cbb3976752b9615d3002e573cbadc575caeb95d7
theorem c58_0_2_1_0_0_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_0_0 8943 165888 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0_1 : NCover := tree 0x64b71b4a959f2b36568cb8da5c6d4acd959f2b47295a34acd959f2e36971b4ad1a567cacdc5d7cbaf975f8bb1c5d8cbb197632ec716a72eb65d6cad3a95a762e3e5c6cb8da959b2b3e568cb71d173f2e7f173f2e865cfcb9fd173f2e7f173f2e7f173f2e7f173f2e7e5d2cb9f973f
theorem c58_0_2_1_0_0_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_0_1 91887 165888 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_0 : NCover := .two t58_0_2_1_0_0_0_0 t58_0_2_1_0_0_0_1
theorem c58_0_2_1_0_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_0 8943 82944 = true := pair c58_0_2_1_0_0_0_0 c58_0_2_1_0_0_0_1
noncomputable def t58_0_2_1_0_0_1_0 : NCover := tree 0xc4f7c9ef93df
theorem c58_0_2_1_0_0_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_0 50415 165888 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_0 : NCover := tree 0xb41723002e4fbc2e46005c9f7975b94a7bc1723002e4fbcb9385c8c00b93ef60b91801727de1723002e4fbcb93c5c9c2e46005c9f785c8c00b93ef0b91801727de1723002e4fbc2e46005c9f7c4fdc9fb93f7
theorem c58_0_2_1_0_0_1_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_0 133359 331776 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0_0 : NCover := tree 0x32510d287650fe5a287f143f287e50fca1f943f287f143b8a1d943b8a1d943b287650ee28874510ca2194432886510ca21a510d287e50ee8b7dc5bed4a1d943f28865becb7d96fba2df65bed4a1d943f28865becb7dd17632ec717632ec65d8e5287e50eca21a510d287e50ee8baf975f2ebe94434a1d943f5287e50eca21c5d6cb53975b
theorem c58_0_2_1_0_0_1_1_1_0_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0_0 299247 1327104 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0_1 : NCover := tree 0xc50dca1b9437
theorem c58_0_2_1_0_0_1_1_1_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0_1 962799 1327104 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1_0 : NCover := .two t58_0_2_1_0_0_1_1_1_0_0 t58_0_2_1_0_0_1_1_1_0_1
theorem c58_0_2_1_0_0_1_1_1_0 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_0 299247 663552 = true := pair c58_0_2_1_0_0_1_1_1_0_0 c58_0_2_1_0_0_1_1_1_0_1
noncomputable def t58_0_2_1_0_0_1_1_1_1 : NCover := tree 0x162a7e54fca9fc54eca9d953b
theorem c58_0_2_1_0_0_1_1_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1_1 631023 663552 = true := by decide +kernel
noncomputable def t58_0_2_1_0_0_1_1_1 : NCover := .two t58_0_2_1_0_0_1_1_1_0 t58_0_2_1_0_0_1_1_1_1
theorem c58_0_2_1_0_0_1_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1_1 299247 331776 = true := pair c58_0_2_1_0_0_1_1_1_0 c58_0_2_1_0_0_1_1_1_1
noncomputable def t58_0_2_1_0_0_1_1 : NCover := .two t58_0_2_1_0_0_1_1_0 t58_0_2_1_0_0_1_1_1
theorem c58_0_2_1_0_0_1_1 : gSafe mask 38 38 t58_0_2_1_0_0_1_1 133359 165888 = true := pair c58_0_2_1_0_0_1_1_0 c58_0_2_1_0_0_1_1_1
noncomputable def t58_0_2_1_0_0_1 : NCover := .two t58_0_2_1_0_0_1_0 t58_0_2_1_0_0_1_1
theorem c58_0_2_1_0_0_1 : gSafe mask 38 38 t58_0_2_1_0_0_1 50415 82944 = true := pair c58_0_2_1_0_0_1_0 c58_0_2_1_0_0_1_1
noncomputable def t58_0_2_1_0_0 : NCover := .two t58_0_2_1_0_0_0 t58_0_2_1_0_0_1
theorem c58_0_2_1_0_0 : gSafe mask 38 38 t58_0_2_1_0_0 8943 41472 = true := pair c58_0_2_1_0_0_0 c58_0_2_1_0_0_1
noncomputable def t58_0_2_1_0_1 : NCover := tree 0x5942e5e4ebcb9593b34274e005c9d1939fa2e7f173f2e7e5d1cb9f973fa2e7e5d0cb9f973f2e7ea4ecc2e5e4ebcb95a4e7c274e005c9d1ca4edc9dda94e329be973b4b9b973360bb9800b2edf16a72ed60143002e500cbb5a4edc9ddd173f2e7f173f2e7e5d0e2e7e5cfe00a1801728065cfcb9f973f
theorem c58_0_2_1_0_1 : gSafe mask 38 38 t58_0_2_1_0_1 29679 41472 = true := by decide +kernel
noncomputable def t58_0_2_1_0 : NCover := .two t58_0_2_1_0_0 t58_0_2_1_0_1
theorem c58_0_2_1_0 : gSafe mask 38 38 t58_0_2_1_0 8943 20736 = true := pair c58_0_2_1_0_0 c58_0_2_1_0_1
noncomputable def t58_0_2_1_1_0 : NCover := tree 0x555542f465e7cbcd947328df17978bcb97972ec745e5e2ebe5e5cbcb97972f2e5e5cbc9b178f2f1e178b2f0e5e0c2efe005cb51a85dec00b97772c56a518d28be945b28ae506c9c1938f
theorem c58_0_2_1_1_0 : gSafe mask 38 38 t58_0_2_1_1_0 19311 62208 = true := by decide +kernel
noncomputable def t58_0_2_1_1_1 : NCover := tree 0x5271e9383542d4e005cb51c5e3cbc785e2cbc39783554a419487290685eac00b97a72cf6a51cc2f465e7cbcd946f2f26a506d528b6515ca2f946342ef6005cbbb962b
theorem c58_0_2_1_1_1 : gSafe mask 38 38 t58_0_2_1_1_1 40047 62208 = true := by decide +kernel
noncomputable def t58_0_2_1_1_2 : NCover := tree 0x32938362e7e5cfe2e7e178b2f5e5e0cb9fd45cfe2e7e5cfe2e7e5cfe2e7f173f2eae5cfcb9f973f2e7e5cfcb9f973f271e5cfd58b9f973f8b9f973f2e8745cfcba1973f2e7e5cfc9c1938f
theorem c58_0_2_1_1_2 : gSafe mask 38 38 t58_0_2_1_1_2 60783 62208 = true := by decide +kernel
noncomputable def t58_0_2_1_1 : NCover := .three t58_0_2_1_1_0 t58_0_2_1_1_1 t58_0_2_1_1_2
theorem c58_0_2_1_1 : gSafe mask 38 38 t58_0_2_1_1 19311 20736 = true := triple c58_0_2_1_1_0 c58_0_2_1_1_1 c58_0_2_1_1_2
noncomputable def t58_0_2_1 : NCover := .two t58_0_2_1_0 t58_0_2_1_1
theorem c58_0_2_1 : gSafe mask 38 38 t58_0_2_1 8943 10368 = true := pair c58_0_2_1_0 c58_0_2_1_1
noncomputable def t58_0_2 : NCover := .two t58_0_2_0 t58_0_2_1
theorem c58_0_2 : gSafe mask 38 38 t58_0_2 3759 5184 = true := pair c58_0_2_0 c58_0_2_1
noncomputable def t58_0 : NCover := .three t58_0_0 t58_0_1 t58_0_2
theorem c58_0 : gSafe mask 38 38 t58_0 303 1728 = true := triple c58_0_0 c58_0_1 c58_0_2
noncomputable def t58_1 : NCover := tree 0x934f
theorem c58_1 : gSafe mask 38 38 t58_1 1167 1728 = true := by decide +kernel
noncomputable def t58 : NCover := .two t58_0 t58_1
theorem c58 : gSafe mask 38 38 t58 303 864 = true := pair c58_0 c58_1
noncomputable def t43_0_0 : NCover := tree 0x561ff6a3e3d1f163e1d1f068f7f1ef63a3e1d263a4c749c3a2c7458e8b
theorem c43_0_0 : gSafe mask 38 38 t43_0_0 7 1728 = true := by decide +kernel
noncomputable def t43_0_1_0_0 : NCover := tree 0x564767a0fbf1f763edd1dae3b4ea1a3e347c76f8d1f868f8edf1a3e8ecf51da63b5c76dc3aae1d563aae1d563aad1d9e8edb476b8ed38755c3aac755c3aae1d563aad476da3b5c7698ecf1d563aad51fc63f7c7eda8fd71daf0edb1db63b6e1d963b2c765c3b8c7718ee3
theorem c43_0_1_0_0 : gSafe mask 38 38 t43_0_1_0_0 871 6912 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_0 : NCover := tree 0x8f07
theorem c43_0_1_0_1_0_0_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_0 4327 165888 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_0 : NCover := tree 0x2a0f1b00063c5c78980adc00b8f0f
theorem c43_0_1_0_1_0_0_0_1_0_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_0 87271 1327104 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_0 : NCover := tree 0x8f23
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_0 750823 5308416 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_0 : NCover := tree 0x147958f27
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_0 3405031 10616832 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_0 : NCover := tree 0x8f2f
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_0 8713447 21233664 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_0 : NCover := tree 0x8cfb
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_0 19330279 191102976 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_0 : NCover := tree 0x551ebf23d8d1ede8f671ed60f97002e005d1ec6a3dac7b38f6f1eb72a8f3b479b8f33479f8f4347a58f4747aba3d3d1ea63d3c1f2e005c00baa3d1c7a5b28f331e6e3ced1e768f331e6e3e4d1e863cfd51ea63d3c7a78f57
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_0 83031271 573308928 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_1 : NCover := tree 0xcaa3d1c7a5a8f3b47998f37479f8f43547a78f531e9e3d5d47afa3d8d1ede8f6b1ece3d6c7cdaa3d5d1e9e8f4f1ea6a3d2c7a3a8f431e7e8f3b479b8f3347ada3d7d51ed63d9c7b78f63
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_1 274134247 573308928 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_2 : NCover := tree 0x8f9f
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_2 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_2 465237223 573308928 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1 : NCover := .three t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_1 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_2
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1 83031271 191102976 = true := triple c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_1 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1_2
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_2 : NCover := tree 0xcaaa3cdc7998f3b479f8f4347a38f4b51e9e8f4f1ea63d5d1eb6a3d8d1ede8f671ed63d7c7d1832dc00b8017
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_2 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_2 146732263 191102976 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0 : NCover := .three t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_2
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0 19330279 63700992 = true := triple c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_1 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0_2
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_1 : NCover := tree 0xca3d6d47b1a8f671ed63dbc7afaa8f431e7e8f3b47998f3747a38f4b47aba8f531e9e3d3c64daa3d7d47b7a3dac7b38f631eb6aa3d3c7a98f4f1eaeaa3ccc79b8f3b47a18f3f47a58f47
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_1 40563943 63700992 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_2 : NCover := tree 0x83e9c00b8017
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_2 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_2 61797607 63700992 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1 : NCover := .three t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_1 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_2
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1 19330279 21233664 = true := triple c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_1 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1_2
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1 8713447 10616832 = true := pair c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1_1
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0_1 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0_1_0_1_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1_1
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0_1 3405031 5308416 = true := pair c43_0_1_0_1_0_0_0_1_0_0_1_0_1_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1_1
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_0 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0_1_0_0 t43_0_1_0_1_0_0_0_1_0_0_1_0_1
theorem c43_0_1_0_1_0_0_0_1_0_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_0 750823 2654208 = true := pair c43_0_1_0_1_0_0_0_1_0_0_1_0_0 c43_0_1_0_1_0_0_0_1_0_0_1_0_1
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1_1 : NCover := tree 0x8f1f
theorem c43_0_1_0_1_0_0_0_1_0_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1_1 2077927 2654208 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0_0_1 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0_1_0 t43_0_1_0_1_0_0_0_1_0_0_1_1
theorem c43_0_1_0_1_0_0_0_1_0_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0_1 750823 1327104 = true := pair c43_0_1_0_1_0_0_0_1_0_0_1_0 c43_0_1_0_1_0_0_0_1_0_0_1_1
noncomputable def t43_0_1_0_1_0_0_0_1_0_0 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0_0 t43_0_1_0_1_0_0_0_1_0_0_1
theorem c43_0_1_0_1_0_0_0_1_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_0 87271 663552 = true := pair c43_0_1_0_1_0_0_0_1_0_0_0 c43_0_1_0_1_0_0_0_1_0_0_1
noncomputable def t43_0_1_0_1_0_0_0_1_0_1 : NCover := tree 0x8f0b
theorem c43_0_1_0_1_0_0_0_1_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0_1 419047 663552 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1_0 : NCover := .two t43_0_1_0_1_0_0_0_1_0_0 t43_0_1_0_1_0_0_0_1_0_1
theorem c43_0_1_0_1_0_0_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_0 87271 331776 = true := pair c43_0_1_0_1_0_0_0_1_0_0 c43_0_1_0_1_0_0_0_1_0_1
noncomputable def t43_0_1_0_1_0_0_0_1_1 : NCover := tree 0x8f0b
theorem c43_0_1_0_1_0_0_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1_1 253159 331776 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0_0_1 : NCover := .two t43_0_1_0_1_0_0_0_1_0 t43_0_1_0_1_0_0_0_1_1
theorem c43_0_1_0_1_0_0_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_0_1 87271 165888 = true := pair c43_0_1_0_1_0_0_0_1_0 c43_0_1_0_1_0_0_0_1_1
noncomputable def t43_0_1_0_1_0_0_0 : NCover := .two t43_0_1_0_1_0_0_0_0 t43_0_1_0_1_0_0_0_1
theorem c43_0_1_0_1_0_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0_0 4327 82944 = true := pair c43_0_1_0_1_0_0_0_0 c43_0_1_0_1_0_0_0_1
noncomputable def t43_0_1_0_1_0_0_1 : NCover := tree 0x15477f8f0341f66000c7d7a3c2c7d5c3bde1def0ef719c63bdc77b8ef7
theorem c43_0_1_0_1_0_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_0_1 45799 82944 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_0 : NCover := .two t43_0_1_0_1_0_0_0 t43_0_1_0_1_0_0_1
theorem c43_0_1_0_1_0_0 : gSafe mask 38 38 t43_0_1_0_1_0_0 4327 41472 = true := pair c43_0_1_0_1_0_0_0 c43_0_1_0_1_0_0_1
noncomputable def t43_0_1_0_1_0_1_0 : NCover := tree 0xc3aae1d570eab1dd63aac755c3aac7558ee7
theorem c43_0_1_0_1_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_1_0 18151 124416 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_1 : NCover := tree 0xd0d1f1de6347c68fc347e1a3e347e1a3e347e1dde347c68f8d1f
theorem c43_0_1_0_1_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_1_1 59623 124416 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_0 : NCover := tree 0x551e063bfc77d8ef7
theorem c43_0_1_0_1_0_1_2_0 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_0 101095 248832 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_1_0 : NCover := tree 0x8f07
theorem c43_0_1_0_1_0_1_2_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_0 225511 497664 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_1_1_0 : NCover := tree 0x8f0b
theorem c43_0_1_0_1_0_1_2_1_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_1_0 474343 995328 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_1_1_1_0 : NCover := tree 0x2c345d1e3e8f2351e5ea3d6d91ec6a3d9c7b58f6f51ede8f6b1ece3d8c6898f5f95479f8f43479da3cdc799a3d2c7a3aa3d3c7a98f4f1eae344d51e8e3d2d47a18f3f51e663cdc79da3d5d47a98f4f1e9e8f271e56aaaa8f6f47b58f671ec63d7c7ada8f5747a7a3d4c7a7a8f4b1e8ea3d0c79fa3ced1e6e3ccc797a3cac7938f231e3ea0f1b00063c5c78980adc00b8f0f
theorem c43_0_1_0_1_0_1_2_1_1_1_0 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_1_1_0 972007 1990656 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_1_1_1_1 : NCover := tree 0x8f0b
theorem c43_0_1_0_1_0_1_2_1_1_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_1_1_1 1967335 1990656 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0_1_2_1_1_1 : NCover := .two t43_0_1_0_1_0_1_2_1_1_1_0 t43_0_1_0_1_0_1_2_1_1_1_1
theorem c43_0_1_0_1_0_1_2_1_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_1_1 972007 995328 = true := pair c43_0_1_0_1_0_1_2_1_1_1_0 c43_0_1_0_1_0_1_2_1_1_1_1
noncomputable def t43_0_1_0_1_0_1_2_1_1 : NCover := .two t43_0_1_0_1_0_1_2_1_1_0 t43_0_1_0_1_0_1_2_1_1_1
theorem c43_0_1_0_1_0_1_2_1_1 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1_1 474343 497664 = true := pair c43_0_1_0_1_0_1_2_1_1_0 c43_0_1_0_1_0_1_2_1_1_1
noncomputable def t43_0_1_0_1_0_1_2_1 : NCover := .two t43_0_1_0_1_0_1_2_1_0 t43_0_1_0_1_0_1_2_1_1
theorem c43_0_1_0_1_0_1_2_1 : gSafe mask 38 38 t43_0_1_0_1_0_1_2_1 225511 248832 = true := pair c43_0_1_0_1_0_1_2_1_0 c43_0_1_0_1_0_1_2_1_1
noncomputable def t43_0_1_0_1_0_1_2 : NCover := .two t43_0_1_0_1_0_1_2_0 t43_0_1_0_1_0_1_2_1
theorem c43_0_1_0_1_0_1_2 : gSafe mask 38 38 t43_0_1_0_1_0_1_2 101095 124416 = true := pair c43_0_1_0_1_0_1_2_0 c43_0_1_0_1_0_1_2_1
noncomputable def t43_0_1_0_1_0_1 : NCover := .three t43_0_1_0_1_0_1_0 t43_0_1_0_1_0_1_1 t43_0_1_0_1_0_1_2
theorem c43_0_1_0_1_0_1 : gSafe mask 38 38 t43_0_1_0_1_0_1 18151 41472 = true := triple c43_0_1_0_1_0_1_0 c43_0_1_0_1_0_1_1 c43_0_1_0_1_0_1_2
noncomputable def t43_0_1_0_1_0_2 : NCover := tree 0x55a1def0d2b1a563bdc6958ef71deec3bdc7f58feb1dee8fe7477f8f0347838fe7
theorem c43_0_1_0_1_0_2 : gSafe mask 38 38 t43_0_1_0_1_0_2 31975 41472 = true := by decide +kernel
noncomputable def t43_0_1_0_1_0 : NCover := .three t43_0_1_0_1_0_0 t43_0_1_0_1_0_1 t43_0_1_0_1_0_2
theorem c43_0_1_0_1_0 : gSafe mask 38 38 t43_0_1_0_1_0 4327 13824 = true := triple c43_0_1_0_1_0_0 c43_0_1_0_1_0_1 c43_0_1_0_1_0_2
noncomputable def t43_0_1_0_1_1 : NCover := tree 0xc3dcc7b98f73
theorem c43_0_1_0_1_1 : gSafe mask 38 38 t43_0_1_0_1_1 11239 13824 = true := by decide +kernel
noncomputable def t43_0_1_0_1 : NCover := .two t43_0_1_0_1_0 t43_0_1_0_1_1
theorem c43_0_1_0_1 : gSafe mask 38 38 t43_0_1_0_1 4327 6912 = true := pair c43_0_1_0_1_0 c43_0_1_0_1_1
noncomputable def t43_0_1_0 : NCover := .two t43_0_1_0_0 t43_0_1_0_1
theorem c43_0_1_0 : gSafe mask 38 38 t43_0_1_0 871 3456 = true := pair c43_0_1_0_0 c43_0_1_0_1
noncomputable def t43_0_1_1 : NCover := tree 0x2ca8eb71d76aa3f4d07e780171f9683f1c00b80171f863abe874dc3a6c74d8ce31d363a6c74d8eb341d86005c75f8ec751d8e0ec3002e3afd475d8eb74759a8eaf868f8eab868b83a9c7518e9f07538ea31d3e3a6e1fdf43fbc7f7c3fbc7f7c3fbe07fb80171fe63fbc7f78fef1fde3fbe1fdf0fef1a5634ac695d0e971d2e3a5c74b8e97
theorem c43_0_1_1 : gSafe mask 38 38 t43_0_1_1 2599 3456 = true := by decide +kernel
noncomputable def t43_0_1 : NCover := .two t43_0_1_0 t43_0_1_1
theorem c43_0_1 : gSafe mask 38 38 t43_0_1 871 1728 = true := pair c43_0_1_0 c43_0_1_1
noncomputable def t43_0 : NCover := .two t43_0_0 t43_0_1
theorem c43_0 : gSafe mask 38 38 t43_0 7 864 = true := pair c43_0_0 c43_0_1
noncomputable def t43_1 : NCover := tree 0xc3ddc7bb8f77
theorem c43_1 : gSafe mask 38 38 t43_1 439 864 = true := by decide +kernel
noncomputable def t43 : NCover := .two t43_0 t43_1
theorem c43 : gSafe mask 38 38 t43 7 432 = true := pair c43_0 c43_1
noncomputable def t149_0 : NCover := tree 0x838ec00b8017
theorem c149_0 : gSafe mask 38 38 t149_0 114175 248832 = true := by decide +kernel
noncomputable def t149_1_0 : NCover := tree 0x838ec00b8017
theorem c149_1_0 : gSafe mask 38 38 t149_1_0 238591 497664 = true := by decide +kernel
noncomputable def t149_1_1_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_0 487423 1990656 = true := by decide +kernel
noncomputable def t149_1_1_0_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_0 1482751 3981312 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_0 3473407 31850496 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_0 19398655 254803968 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_0 146800639 2038431744 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_0 1166016511 4076863488 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_0 3204448255 8153726976 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_0 7281311743 16307453952 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_0 15435038719 65229815808 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_0 48049946623 130459631616 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_0 113279762431 260919263232 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_0 243739394047 521838526464 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_0 504658657279 1043677052928 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_0 1026497183743 2087354105856 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_0 2070174236671 4174708211712 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_0 4157528342527 16698832846848 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_0 12506944765951 66795331387392 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_0 45904610459647 133590662774784 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_0 112699941847039 267181325549568 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_0 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_0 246290604621823 17099604835172352 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_0 8796093022207999 34199209670344704 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_0 25895697857380351 547187354725515264 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_0 299489375220137983 1094374709451030528 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_0 846676729945653247 8754997675608244224 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_0 5224175567749775359 17509995351216488448 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_0 13979173243358019583 70039981404865953792 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_0 48999163945790996479 280159925619463815168 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_0 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_0 189079126755522904063 2241279404955710521344 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_0 : NCover := tree 0xd428eb002e005e4c7d263e4c9c98fa4c5c98714758017002f1260c00b801792fe28eb002e005ea24b98017002f497b92ee4973002e005e24b98017002e4973002e005c92e6005c00bd496792cf5259e92cf25be4b3c96792cf259e92cf259e4b5c967a92b7256c92c6005c00bd257e4adc95b92b71253c00b8017892ae005c00b9253c00b8017892ae005c00b9253c00b801792a71253c00b801724a58017002f251ea49fc93f928724fc9276005c00bd249e924f249e49bd24de493c927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_0 1309718829233378164735 13447676429734263128064 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_1 : NCover := tree 0xd49bba4dbc9b7937726de936749aba4d5c9aba4d5c9aba4d5c9ab24d78017002f26ae4d5d4927a493c927924f249ea934f267e4cfc99f933f267e933f5267e4d1c99f933f267e4cfd249e9337266e4cdd5249e924e4997002e005e493c927924f249e493c927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_1 5792277639144799207423 13447676429734263128064 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_0 : NCover := tree 0xd271e4dfd26fe4e1c9bf
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_0 10274836449056220250111 40343029289202789384192 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_0 : NCover := tree 0xd527fe93f727ee4ffc9fb893ee005c00bc9efa4f7c9f393df527ae4f3c9e324ef8017002f276e893ae005c00bc927924f249e924f274e493d273e939f272e4e5c9cb
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_0 23722512878790483378175 121029087867608368152576 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_1 : NCover := tree 0xd44a33002e005e25198017002f249e51b928cc00b801725198017002f128cc00b801794574a2b945f28aea50fd287e50fd289e50fca1fa50fd288e50fca1f943f54927a493c927924f249e493c92789436005c00bc927924f249e941f4a0f941f5283e507ca17941f283e941f5249e509c927941f283e507d282e5039280c00b8017
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_1 64065542167993272762367 121029087867608368152576 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_0 : NCover := tree 0xc4a3b002e005e251d8017002e4a43002e005e251d8017002f128ec00b8017251d8017002f128ec00b8017251d8017002e4a3b002e005c9476005c00bd28fc9476005c00b928ec00b8017
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_0 104408571457196062146559 363087263602825104457728 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_1 : NCover := tree 0xd292e924f292e5259291c00b8017
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_1 225437659324804430299135 363087263602825104457728 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_0 : NCover := tree 0x3552a3e549ca8f951f4a93951f2a3ea54592a0c00b801725438017002e4a83002e005e25418017002e4a83002e005e89506005c00b92a0c00b8017924e4a83002e005c9506005c00bd129fc00b8017924f249e924f4a7b924f249e493c927aaa539ca73253b8017002f29ce539ca7394e7529ce493ca7394e729ce539d4a6794cec92b6495d299e533ca6fa533ca67a533ca6794d7299e94c7297e94bf298e52fd4a5b94ae4a53002e005c94a6005c00b9293c00b8017
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_0 346466747192412798451711 1089261790808475313373184 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_1 : NCover := tree 0xd4a97952e4a9b002e005e54bd2a5e54bd2a5e54bca97
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_1 709554010795237902909439 1089261790808475313373184 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_2 : NCover := tree 0xd54a9fa54fca9fa54fca9f954f2a7e54fca9f953f2a7e953f2a7e953f2a7ea54fca9fa551ca9f953f2a7e54fca9f
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_2 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_2 1072641274398063007367167 1089261790808475313373184 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2 : NCover := .three t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_1 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_2
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2 346466747192412798451711 363087263602825104457728 = true := triple c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_1 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2_2
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2 : NCover := .three t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_1 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2 104408571457196062146559 121029087867608368152576 = true := triple c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_1 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2_2
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1 : NCover := .three t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_1 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1 23722512878790483378175 40343029289202789384192 = true := triple c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_1 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1_2
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_2 : NCover := tree 0xd4aaf955f552abe557d52aee55dd2aee55dd2aee55d92adc00b8017955f2abe557caaf955f2abe557caaf955f2abe559d2abe557d2abe557caab
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_2 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_2 37170189308524746506239 40343029289202789384192 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2 : NCover := .three t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_2
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2 10274836449056220250111 13447676429734263128064 = true := triple c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_1 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2_2
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0 : NCover := .three t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_1 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0 1309718829233378164735 4482558809911421042688 = true := triple c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_1 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0_2
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_1 3550998234189088686079 4482558809911421042688 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1 1309718829233378164735 2241279404955710521344 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0 189079126755522904063 1120639702477855260672 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_1 749398977994450534399 1120639702477855260672 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0 189079126755522904063 560319851238927630336 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_1 469239052374986719231 560319851238927630336 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1 189079126755522904063 280159925619463815168 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0 48999163945790996479 140079962809731907584 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_1 119039145350656950271 140079962809731907584 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1 48999163945790996479 70039981404865953792 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0 13979173243358019583 35019990702432976896 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_1 31489168594574508031 35019990702432976896 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1 13979173243358019583 17509995351216488448 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1 5224175567749775359 8754997675608244224 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0 846676729945653247 4377498837804122112 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_1 3035426148847714303 4377498837804122112 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0 846676729945653247 2188749418902061056 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_1 1941051439396683775 2188749418902061056 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1 846676729945653247 1094374709451030528 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1 299489375220137983 547187354725515264 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0 25895697857380351 273593677362757632 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_1 162692536538759167 273593677362757632 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0 25895697857380351 136796838681378816 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_1 94294117198069759 136796838681378816 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0 25895697857380351 68398419340689408 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_1 : NCover := tree 0xc92b
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_1 60094907527725055 68398419340689408 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1 25895697857380351 34199209670344704 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1 8796093022207999 17099604835172352 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0 246290604621823 8549802417586176 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_1 4521191813414911 8549802417586176 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0 246290604621823 4274901208793088 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_1 2383741209018367 4274901208793088 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0 246290604621823 2137450604396544 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_1 1315015906820095 2137450604396544 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0 246290604621823 1068725302198272 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_1 780653255720959 1068725302198272 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0 246290604621823 534362651099136 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_1 513471930171391 534362651099136 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1 246290604621823 267181325549568 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1 112699941847039 133590662774784 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1 45904610459647 66795331387392 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0 12506944765951 33397665693696 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_1 29205777612799 33397665693696 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1 12506944765951 16698832846848 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0 4157528342527 8349416423424 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_1 8332236554239 8349416423424 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1 4157528342527 4174708211712 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1 2070174236671 2087354105856 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1 1026497183743 1043677052928 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1 504658657279 521838526464 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1 243739394047 260919263232 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1 113279762431 130459631616 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1 48049946623 65229815808 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0 15435038719 32614907904 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_1 31742492671 32614907904 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1 15435038719 16307453952 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1 7281311743 8153726976 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1 3204448255 4076863488 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1 1166016511 2038431744 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_0 146800639 1019215872 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0_1 656408575 1019215872 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_0_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_0 146800639 509607936 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_0_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1_1 401604607 509607936 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_1_0 t149_1_1_0_1_1_0_0_1_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0_1 146800639 254803968 = true := pair c149_1_1_0_1_1_0_0_1_0_0_1_0 c149_1_1_0_1_1_0_0_1_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0_0 t149_1_1_0_1_1_0_0_1_0_0_1
theorem c149_1_1_0_1_1_0_0_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_0 19398655 127401984 = true := pair c149_1_1_0_1_1_0_0_1_0_0_0 c149_1_1_0_1_1_0_0_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0_1 83099647 127401984 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1_0 : NCover := .two t149_1_1_0_1_1_0_0_1_0_0 t149_1_1_0_1_1_0_0_1_0_1
theorem c149_1_1_0_1_1_0_0_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_0 19398655 63700992 = true := pair c149_1_1_0_1_1_0_0_1_0_0 c149_1_1_0_1_1_0_0_1_0_1
noncomputable def t149_1_1_0_1_1_0_0_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1_1 51249151 63700992 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0_0_1 : NCover := .two t149_1_1_0_1_1_0_0_1_0 t149_1_1_0_1_1_0_0_1_1
theorem c149_1_1_0_1_1_0_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_0_1 19398655 31850496 = true := pair c149_1_1_0_1_1_0_0_1_0 c149_1_1_0_1_1_0_0_1_1
noncomputable def t149_1_1_0_1_1_0_0 : NCover := .two t149_1_1_0_1_1_0_0_0 t149_1_1_0_1_1_0_0_1
theorem c149_1_1_0_1_1_0_0 : gSafe mask 38 38 t149_1_1_0_1_1_0_0 3473407 15925248 = true := pair c149_1_1_0_1_1_0_0_0 c149_1_1_0_1_1_0_0_1
noncomputable def t149_1_1_0_1_1_0_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1_1_0_1 11436031 15925248 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1_0 : NCover := .two t149_1_1_0_1_1_0_0 t149_1_1_0_1_1_0_1
theorem c149_1_1_0_1_1_0 : gSafe mask 38 38 t149_1_1_0_1_1_0 3473407 7962624 = true := pair c149_1_1_0_1_1_0_0 c149_1_1_0_1_1_0_1
noncomputable def t149_1_1_0_1_1_1 : NCover := tree 0xc927
theorem c149_1_1_0_1_1_1 : gSafe mask 38 38 t149_1_1_0_1_1_1 7454719 7962624 = true := by decide +kernel
noncomputable def t149_1_1_0_1_1 : NCover := .two t149_1_1_0_1_1_0 t149_1_1_0_1_1_1
theorem c149_1_1_0_1_1 : gSafe mask 38 38 t149_1_1_0_1_1 3473407 3981312 = true := pair c149_1_1_0_1_1_0 c149_1_1_0_1_1_1
noncomputable def t149_1_1_0_1 : NCover := .two t149_1_1_0_1_0 t149_1_1_0_1_1
theorem c149_1_1_0_1 : gSafe mask 38 38 t149_1_1_0_1 1482751 1990656 = true := pair c149_1_1_0_1_0 c149_1_1_0_1_1
noncomputable def t149_1_1_0 : NCover := .two t149_1_1_0_0 t149_1_1_0_1
theorem c149_1_1_0 : gSafe mask 38 38 t149_1_1_0 487423 995328 = true := pair c149_1_1_0_0 c149_1_1_0_1
noncomputable def t149_1_1_1 : NCover := tree 0x838ec00b8017
theorem c149_1_1_1 : gSafe mask 38 38 t149_1_1_1 985087 995328 = true := by decide +kernel
noncomputable def t149_1_1 : NCover := .two t149_1_1_0 t149_1_1_1
theorem c149_1_1 : gSafe mask 38 38 t149_1_1 487423 497664 = true := pair c149_1_1_0 c149_1_1_1
noncomputable def t149_1 : NCover := .two t149_1_0 t149_1_1
theorem c149_1 : gSafe mask 38 38 t149_1 238591 248832 = true := pair c149_1_0 c149_1_1
noncomputable def t149 : NCover := .two t149_0 t149_1
theorem c149 : gSafe mask 38 38 t149 114175 124416 = true := pair c149_0 c149_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
