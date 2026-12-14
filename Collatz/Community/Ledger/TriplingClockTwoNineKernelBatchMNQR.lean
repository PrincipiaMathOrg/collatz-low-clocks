import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t104_0_0 : NCover := tree 0xaade9e21b6de8dbd1b379f21b6de7dbcd9963
theorem c104_0_0 : gSafe mask 38 38 t104_0_0 3967 20736 = true := by decide +kernel
noncomputable def t104_0_1 : NCover := tree 0x5566f5edefdbd7b37af6f7edebe6f5edebdbdfb37bf6f5edebd9bd7b7af6f7ecdefdbd7b7af9bd7b7bf6f5e652d5329acdebdbddb7af9bd7b7af6f76cdeedbd7b7af9bd7b7bb6f5ecdebdbd7a995dbdbab37b36f5edebd333cdebe6f5f37af9bd7b7af9bd7cdebdbd7c317dbd7b7af6f5edebdbd7b7af66f5edebdbd59a17
theorem c104_0_1 : gSafe mask 38 38 t104_0_1 14335 20736 = true := by decide +kernel
noncomputable def t104_0 : NCover := .two t104_0_0 t104_0_1
theorem c104_0 : gSafe mask 38 38 t104_0 3967 10368 = true := pair c104_0_0 c104_0_1
noncomputable def t104_1_0_0_0 : NCover := tree 0x2cadf4d6fae991d4c8637cf002edf2ea8317b7c70c5e18bc317862f0c5e18be0c5e18be21b618bc317aa991dbebb7d346f9e005dbe5a643656fcea64b6fc6b7df6fb6436d56fc6992dbf3adf6dbefd37c39be1b7c39be1b7c39be1cdf0dbe1cdf0c62fb7c36f86df0dbe1b7c3
theorem c104_1_0_0_0 : gSafe mask 38 38 t104_1_0_0_0 9151 82944 = true := by decide +kernel
noncomputable def t104_1_0_0_1_0 : NCover := tree 0x166fd737eb6fd737eb6fd74dfadbf5d37eb6fd6317dbf5b7eb6fd6dfadbf5cdfadbf5d37eb9bf5b7eba6fd6dfae18bedfadbf5b7eb6fd6dfadbf5b7eb
theorem c104_1_0_0_1_0 : gSafe mask 38 38 t104_1_0_0_1_0 50623 165888 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_0 : NCover := tree 0xd4436c317862f0c5e18bc317c18be0c5e18be6f8e18bc317862f
theorem c104_1_0_0_1_1_0_0 : gSafe mask 38 38 t104_1_0_0_1_1_0_0 133567 995328 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_1 : NCover := tree 0x2aa3813002ee03dc05ae01d7006dffc6ff6dfddbf9b7ef
theorem c104_1_0_0_1_1_0_1 : gSafe mask 38 38 t104_1_0_0_1_1_0_1 465343 995328 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_2_0 : NCover := tree 0x2b7ef46ff6dfddbf9a8e04c00bb80f7016ae00dbffb807
theorem c104_1_0_0_1_1_0_2_0 : gSafe mask 38 38 t104_1_0_0_1_1_0_2_0 797119 2985984 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_2_1 : NCover := tree 0xcae06d5c058e04c00bb80f57006dffdc03b7ef5bf7a37fb6feedfcd5c03adffdc01ae02c7026005dc07d2aadffdc01b80747026005dc07b80b1bfdb7f76fe6dfbd6fdeab80b1c098017701eae00dbffb8071bfdb7f76fe6a37fb6feedfcd5c03adffdc01ae02c7026005dc07b7ef8702e005c00b8e05c00b80171c0b8017002ea37fb6feedfcd5c03adffdc01a3813002ee03dc05b7ef
theorem c104_1_0_0_1_1_0_2_1 : gSafe mask 38 38 t104_1_0_0_1_1_0_2_1 1792447 2985984 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_2_2 : NCover := tree 0xcb7ef46ff6dfddbf9a8e04c00bb80f7016b8075bffb80351a638017002e37fb6feedfcdbf7cb7ef5c0daae00dbffb8075c058e04c00bb80fa9c0fb827703ee07dc0fce07e703e317dc0fb81f9c0fb81f9c0fce07dc0fb823703eb7ef59f9b81b
theorem c104_1_0_0_1_1_0_2_2 : gSafe mask 38 38 t104_1_0_0_1_1_0_2_2 2787775 2985984 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1_0_2 : NCover := .three t104_1_0_0_1_1_0_2_0 t104_1_0_0_1_1_0_2_1 t104_1_0_0_1_1_0_2_2
theorem c104_1_0_0_1_1_0_2 : gSafe mask 38 38 t104_1_0_0_1_1_0_2 797119 995328 = true := triple c104_1_0_0_1_1_0_2_0 c104_1_0_0_1_1_0_2_1 c104_1_0_0_1_1_0_2_2
noncomputable def t104_1_0_0_1_1_0 : NCover := .three t104_1_0_0_1_1_0_0 t104_1_0_0_1_1_0_1 t104_1_0_0_1_1_0_2
theorem c104_1_0_0_1_1_0 : gSafe mask 38 38 t104_1_0_0_1_1_0 133567 331776 = true := triple c104_1_0_0_1_1_0_0 c104_1_0_0_1_1_0_1 c104_1_0_0_1_1_0_2
noncomputable def t104_1_0_0_1_1_1 : NCover := tree 0xcab84b5c23b843707eb82b5c1dae13c705e005c00b90db95c1fab843708ee12d7056a382f002e005dc27b83b9c29ab83f57086e11dc25ab83b5c278e0bc00b8017705634c7002e005d57096b8477086e0fd5c1da38370006e0cc705e005c00bb82b
theorem c104_1_0_0_1_1_1 : gSafe mask 38 38 t104_1_0_0_1_1_1 299455 331776 = true := by decide +kernel
noncomputable def t104_1_0_0_1_1 : NCover := .two t104_1_0_0_1_1_0 t104_1_0_0_1_1_1
theorem c104_1_0_0_1_1 : gSafe mask 38 38 t104_1_0_0_1_1 133567 165888 = true := pair c104_1_0_0_1_1_0 c104_1_0_0_1_1_1
noncomputable def t104_1_0_0_1 : NCover := .two t104_1_0_0_1_0 t104_1_0_0_1_1
theorem c104_1_0_0_1 : gSafe mask 38 38 t104_1_0_0_1 50623 82944 = true := pair c104_1_0_0_1_0 c104_1_0_0_1_1
noncomputable def t104_1_0_0 : NCover := .two t104_1_0_0_0 t104_1_0_0_1
theorem c104_1_0_0 : gSafe mask 38 38 t104_1_0_0 9151 41472 = true := pair c104_1_0_0_0 c104_1_0_0_1
noncomputable def t104_1_0_1 : NCover := tree 0xaae16e70b7385b9c2dce16e70b6e16e70b6e16e18bee16dc2db85b70b6e16dc2dace16e9c2dd4e16e70b6e16c62fb85b70b6e16dc2db85b70b6e16dc2db85b9c2db85b9c2dce16dc2dce16e70b7385b70b70c5f70b6e16dc2db85b70b69f339c2dce16dc2dce16e70b6e16ea18bee16dc2db85b70b6e16dc2db85b70b6a700ce03b857
theorem c104_1_0_1 : gSafe mask 38 38 t104_1_0_1 29887 41472 = true := by decide +kernel
noncomputable def t104_1_0 : NCover := .two t104_1_0_0 t104_1_0_1
theorem c104_1_0 : gSafe mask 38 38 t104_1_0 9151 20736 = true := pair c104_1_0_0 c104_1_0_1
noncomputable def t104_1_1 : NCover := tree 0x9967
theorem c104_1_1 : gSafe mask 38 38 t104_1_1 19519 20736 = true := by decide +kernel
noncomputable def t104_1 : NCover := .two t104_1_0 t104_1_1
theorem c104_1 : gSafe mask 38 38 t104_1 9151 10368 = true := pair c104_1_0 c104_1_1
noncomputable def t104 : NCover := .two t104_0 t104_1
theorem c104 : gSafe mask 38 38 t104 3967 5184 = true := pair c104_0 c104_1
noncomputable def t24_0_0 : NCover := tree 0x1600de01bc037b4081f002e206e040f80171036081f002e206c103e005c40d8207c00b881b501058017040e028d83c3c1e1c3c3c1e0c3c387830f0f077f0eff41dfc3c187830efe1dfe84238847040f80171037084f810a6005c113884f109e084b002e206e81096005c40d8207c00b881b042580171036084b002e206c1096005c40dd009b0136026c04d809b
theorem c24_0_0 : gSafe mask 38 38 t24_0_0 123 1728 = true := by decide +kernel
noncomputable def t24_0_1_0_0 : NCover := tree 0xc01ac035806b
theorem c24_0_1_0_0 : gSafe mask 38 38 t24_0_1_0_0 987 6912 = true := by decide +kernel
noncomputable def t24_0_1_0_1_0 : NCover := tree 0xca07ef0fd603ec41b80634031a07ef0fd603ec0fce1f8c07d81f9c3f180fb
theorem c24_0_1_0_1_0 : gSafe mask 38 38 t24_0_1_0_1_0 4443 13824 = true := by decide +kernel
noncomputable def t24_0_1_0_1_1_0_0 : NCover := tree 0x15009e883700a6a011c021804b
theorem c24_0_1_0_1_1_0_0 : gSafe mask 38 38 t24_0_1_0_1_1_0_0 11355 82944 = true := by decide +kernel
noncomputable def t24_0_1_0_1_1_0_1 : NCover := tree 0x34204e0f061e0c409c1e0c4098783a903fb8017076e804b040180170ffea0803002e1ffc02581fdc00b83b7101e080b002e0ede40fee005c1dba0803002e1ffc025c201d03fb8017076e804b040180170ffea0803002e1ffc02581fdc00b83b703e18017002ea80470086012c0fee005c1dbd207f7002e0edd40218047009707fb0ff707fb0ff61fed03fb8017076e804b40218047540218047009607f7002e0ede0f5e1ebe0f5e1ebc3d7c1fce0fe61fce0fe61fcc3f987f3
theorem c24_0_1_0_1_1_0_1 : gSafe mask 38 38 t24_0_1_0_1_1_0_1 39003 82944 = true := by decide +kernel
noncomputable def t24_0_1_0_1_1_0_2 : NCover := tree 0x68413c209c413820ac00b8017104ea012d008e010d4029a07bd503e681f703f601ff002e005d026d84d709a604cf002e005c027c208c411c208c4118823
theorem c24_0_1_0_1_1_0_2 : gSafe mask 38 38 t24_0_1_0_1_1_0_2 66651 82944 = true := by decide +kernel
noncomputable def t24_0_1_0_1_1_0 : NCover := .three t24_0_1_0_1_1_0_0 t24_0_1_0_1_1_0_1 t24_0_1_0_1_1_0_2
theorem c24_0_1_0_1_1_0 : gSafe mask 38 38 t24_0_1_0_1_1_0 11355 27648 = true := triple c24_0_1_0_1_1_0_0 c24_0_1_0_1_1_0_1 c24_0_1_0_1_1_0_2
noncomputable def t24_0_1_0_1_1_1 : NCover := tree 0x1900af4205c40b8817102ea038d01b6037c073b420dc41b8817041f800b107620dc02b8817
theorem c24_0_1_0_1_1_1 : gSafe mask 38 38 t24_0_1_0_1_1_1 25179 27648 = true := by decide +kernel
noncomputable def t24_0_1_0_1_1 : NCover := .two t24_0_1_0_1_1_0 t24_0_1_0_1_1_1
theorem c24_0_1_0_1_1 : gSafe mask 38 38 t24_0_1_0_1_1 11355 13824 = true := pair c24_0_1_0_1_1_0 c24_0_1_0_1_1_1
noncomputable def t24_0_1_0_1 : NCover := .two t24_0_1_0_1_0 t24_0_1_0_1_1
theorem c24_0_1_0_1 : gSafe mask 38 38 t24_0_1_0_1 4443 6912 = true := pair c24_0_1_0_1_0 c24_0_1_0_1_1
noncomputable def t24_0_1_0 : NCover := .two t24_0_1_0_0 t24_0_1_0_1
theorem c24_0_1_0 : gSafe mask 38 38 t24_0_1_0 987 3456 = true := pair c24_0_1_0_0 c24_0_1_0_1
noncomputable def t24_0_1_1_0_0_0_0 : NCover := tree 0xd07830f061e2e0f161e0c3c1878b
theorem c24_0_1_1_0_0_0_0 : gSafe mask 38 38 t24_0_1_1_0_0_0_0 2715 124416 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_0_1_0 : NCover := tree 0xd01e4c00b878f03c980170f1f079f0f3f07a30f3e1e7e03c980170f1e0793002e1e3e03c980170f1e1e6c0f2e005c3c781e4c00b878f
theorem c24_0_1_1_0_0_0_1_0 : gSafe mask 38 38 t24_0_1_1_0_0_0_1_0 44187 373248 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_0_1_1 : NCover := tree 0xd01e9c00b878f03d380170f1e07a7002e1e3e0f5e1ebc0f56005c3c781e9c00b878f
theorem c24_0_1_1_0_0_0_1_1 : gSafe mask 38 38 t24_0_1_1_0_0_0_1_1 168603 373248 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_0_1_2 : NCover := tree 0xd4a81efc00b87bb0d061edd005680370f6741f2c3e787cb0f8ea00ad006e1ecd40f7e005c3dd86830f6ea1edd03df80170f761a0d43d980370056a00ad0f6600dd434181efc00b87bb0f6e07c3002e005d5006e1ecc015a868303df80170f761ede50f6e868303df80170f76802b43d98037543d98037005687b740f7e005c3dd8683540f7e005c3dd86830f6ea00dc3d9802b
theorem c24_0_1_1_0_0_0_1_2 : gSafe mask 38 38 t24_0_1_1_0_0_0_1_2 293019 373248 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_0_1 : NCover := .three t24_0_1_1_0_0_0_1_0 t24_0_1_1_0_0_0_1_1 t24_0_1_1_0_0_0_1_2
theorem c24_0_1_1_0_0_0_1 : gSafe mask 38 38 t24_0_1_1_0_0_0_1 44187 124416 = true := triple c24_0_1_1_0_0_0_1_0 c24_0_1_1_0_0_0_1_1 c24_0_1_1_0_0_0_1_2
noncomputable def t24_0_1_1_0_0_0_2 : NCover := tree 0x34a00ad0f6600dd0f6e81efc00b87bb0d07407db002e005e03eb80170f1e07d7002e1e3c0fae005c3c7a87b740f7e005c3dd868350f6600dc015a802b43d9803750d0607bf002e1eec3dba87b740f7e005c3dd86834015a00dc3d9aa00dc3d9802b50d0607bf002e1eec3dbc1f4c3e987d3543d98037005687b740f7e005c3dd8683
theorem c24_0_1_1_0_0_0_2 : gSafe mask 38 38 t24_0_1_1_0_0_0_2 85659 124416 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_0 : NCover := .three t24_0_1_1_0_0_0_0 t24_0_1_1_0_0_0_1 t24_0_1_1_0_0_0_2
theorem c24_0_1_1_0_0_0 : gSafe mask 38 38 t24_0_1_1_0_0_0 2715 41472 = true := triple c24_0_1_1_0_0_0_0 c24_0_1_1_0_0_0_1 c24_0_1_1_0_0_0_2
noncomputable def t24_0_1_1_0_0_1 : NCover := tree 0xad420dc4238847106e211c41bc20dc41b8843a106e1edc41b87b7106ea1ecc01b802b
theorem c24_0_1_1_0_0_1 : gSafe mask 38 38 t24_0_1_1_0_0_1 16539 41472 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0_2 : NCover := tree 0x3420cc419c20cc419883350f6ea19fc33d868350f6600dc015c082f002e1e3c105e005c3c7820bc00b878f
theorem c24_0_1_1_0_0_2 : gSafe mask 38 38 t24_0_1_1_0_0_2 30363 41472 = true := by decide +kernel
noncomputable def t24_0_1_1_0_0 : NCover := .three t24_0_1_1_0_0_0 t24_0_1_1_0_0_1 t24_0_1_1_0_0_2
theorem c24_0_1_1_0_0 : gSafe mask 38 38 t24_0_1_1_0_0 2715 13824 = true := triple c24_0_1_1_0_0_0 c24_0_1_1_0_0_1 c24_0_1_1_0_0_2
noncomputable def t24_0_1_1_0_1 : NCover := tree 0xc00fc01f803f
theorem c24_0_1_1_0_1 : gSafe mask 38 38 t24_0_1_1_0_1 9627 13824 = true := by decide +kernel
noncomputable def t24_0_1_1_0 : NCover := .two t24_0_1_1_0_0 t24_0_1_1_0_1
theorem c24_0_1_1_0 : gSafe mask 38 38 t24_0_1_1_0 2715 6912 = true := pair c24_0_1_1_0_0 c24_0_1_1_0_1
noncomputable def t24_0_1_1_1 : NCover := tree 0xc1f7d400fc1f7c3efd07830fbe1f7c3ef87df5004707df83efc1e0c3ef87df0fbe1f7e0fbf07df83ef87df0f061f7c3efad07df106e1f7c3ef87df60fbe1f7e0fbe1f7c41b8023400fd08370fbe1f7c3ef87df
theorem c24_0_1_1_1 : gSafe mask 38 38 t24_0_1_1_1 6171 6912 = true := by decide +kernel
noncomputable def t24_0_1_1 : NCover := .two t24_0_1_1_0 t24_0_1_1_1
theorem c24_0_1_1 : gSafe mask 38 38 t24_0_1_1 2715 3456 = true := pair c24_0_1_1_0 c24_0_1_1_1
noncomputable def t24_0_1 : NCover := .two t24_0_1_0 t24_0_1_1
theorem c24_0_1 : gSafe mask 38 38 t24_0_1 987 1728 = true := pair c24_0_1_0 c24_0_1_1
noncomputable def t24_0 : NCover := .two t24_0_0 t24_0_1
theorem c24_0 : gSafe mask 38 38 t24_0 123 864 = true := pair c24_0_0 c24_0_1
noncomputable def t24_1 : NCover := tree 0xc118c2318463
theorem c24_1 : gSafe mask 38 38 t24_1 555 864 = true := by decide +kernel
noncomputable def t24 : NCover := .two t24_0 t24_1
theorem c24 : gSafe mask 38 38 t24 123 432 = true := pair c24_0 c24_1
noncomputable def t81_0 : NCover := tree 0xc647cc8f991f
theorem c81_0 : gSafe mask 38 38 t81_0 1503 3456 = true := by decide +kernel
noncomputable def t81_1_0_0 : NCover := tree 0xc60fcc1f983f
theorem c81_1_0_0 : gSafe mask 38 38 t81_1_0_0 3231 13824 = true := by decide +kernel
noncomputable def t81_1_0_1_0 : NCover := tree 0xcc956d0e858017373663cd2ad98f74c7ba63cc3a16005cdcda55b
theorem c81_1_0_1_0 : gSafe mask 38 38 t81_1_0_1_0 10143 27648 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0_0 : NCover := tree 0x55005a803d4a8694fd53f9e9fcf4fe99fcf4fe5a7eed0fe380033f867efd4400e005c00b8800c00b80174febb4253b002e005d1ffa9ffb50ff984ff3fde7fdcffda7f6d43fd6000cc5f87f9c2179fe33fbe0293002e005d29b87ffc00b8017
theorem c81_1_0_1_1_0_0_0 : gSafe mask 38 38 t81_1_0_1_1_0_0_0 23967 331776 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0_1 : NCover := tree 0x2aaa986b4aa6808d54a9e941d5287a513528da54b310e98a75382ea708c383e005ce0d8709c00b9c1b554e2fa71bc38d6719ce31aa0375019aa02b404e80bd38eea80ec394680fce4da0430e17801738368728ce4f9c9b394e70ad500fa806cdb998674c57b4951d2a384c3c00b80174a8f25474a8f254747ff23ff4a8e8ffcc5998e3
theorem c81_1_0_1_1_0_0_1 : gSafe mask 38 38 t81_1_0_1_1_0_0_1 189855 331776 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0_0 : NCover := .two t81_1_0_1_1_0_0_0 t81_1_0_1_1_0_0_1
theorem c81_1_0_1_1_0_0 : gSafe mask 38 38 t81_1_0_1_1_0_0 23967 165888 = true := pair c81_1_0_1_1_0_0_0 c81_1_0_1_1_0_0_1
noncomputable def t81_1_0_1_1_0_1_0 : NCover := tree 0x14c71aa619d4db9a01b54a3e72ad00faa621d54a36945d4a26943d4a16941d4c37986ba4046808d281a0234046aa8728ce4f9c9b394e870bc00b9c1b5438d6719ce319c6f38beaa1ca3407e726d01da04338eea0375405ea027405680cce15a8709c00b9c1b4383e005ce0d9c23382e629d4c59aa4ff408e98db5408e72dd02398af
theorem c81_1_0_1_1_0_1_0 : gSafe mask 38 38 t81_1_0_1_1_0_1_0 79263 331776 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0_1_1 : NCover := tree 0x1550078805c00ba0134016a8800c00b801710038017002eaa9fdf43fce10bcff187fac00198bf3fb69ffb50ff984ff3fde7fdcffd87ffc00b80173faea9fbb4fdf87f1c0019fc33f969fcf44a56949d2919fcf
theorem c81_1_0_1_1_0_1_1 : gSafe mask 38 38 t81_1_0_1_1_0_1_1 245151 331776 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0_1 : NCover := .two t81_1_0_1_1_0_1_0 t81_1_0_1_1_0_1_1
theorem c81_1_0_1_1_0_1 : gSafe mask 38 38 t81_1_0_1_1_0_1 79263 165888 = true := pair c81_1_0_1_1_0_1_0 c81_1_0_1_1_0_1_1
noncomputable def t81_1_0_1_1_0_2 : NCover := tree 0xc4c4e26264c4e26262cec59dc4c4c989c4c4c9899313
theorem c81_1_0_1_1_0_2 : gSafe mask 38 38 t81_1_0_1_1_0_2 134559 165888 = true := by decide +kernel
noncomputable def t81_1_0_1_1_0 : NCover := .three t81_1_0_1_1_0_0 t81_1_0_1_1_0_1 t81_1_0_1_1_0_2
theorem c81_1_0_1_1_0 : gSafe mask 38 38 t81_1_0_1_1_0 23967 55296 = true := triple c81_1_0_1_1_0_0 c81_1_0_1_1_0_1 c81_1_0_1_1_0_2
noncomputable def t81_1_0_1_1_1 : NCover := tree 0xcaa984b308e613d53ef6a7dfd297c94be4a5e94cd297a52f3eee9f8b0fdb80173f66985330ae9923324ea649cc91aa9f8b0fdb80173f669f774fbda5575308e612cc27a615cc29d13138989931326264c4c989d0b3b16764c4c9899313
theorem c81_1_0_1_1_1 : gSafe mask 38 38 t81_1_0_1_1_1 51615 55296 = true := by decide +kernel
noncomputable def t81_1_0_1_1 : NCover := .two t81_1_0_1_1_0 t81_1_0_1_1_1
theorem c81_1_0_1_1 : gSafe mask 38 38 t81_1_0_1_1 23967 27648 = true := pair c81_1_0_1_1_0 c81_1_0_1_1_1
noncomputable def t81_1_0_1 : NCover := .two t81_1_0_1_0 t81_1_0_1_1
theorem c81_1_0_1 : gSafe mask 38 38 t81_1_0_1 10143 13824 = true := pair c81_1_0_1_0 c81_1_0_1_1
noncomputable def t81_1_0 : NCover := .two t81_1_0_0 t81_1_0_1
theorem c81_1_0 : gSafe mask 38 38 t81_1_0 3231 6912 = true := pair c81_1_0_0 c81_1_0_1
noncomputable def t81_1_1_0_0 : NCover := tree 0x16a2627131326264c4c9899313a26262cec59d93132626a643cc85aa752d3a96751cc8199035320699034ea5a751cea5a643cc85c63fcc7f98ff
theorem c81_1_1_0_0 : gSafe mask 38 38 t81_1_1_0_0 6687 27648 = true := by decide +kernel
noncomputable def t81_1_1_0_1_0 : NCover := tree 0x2b192f8c97992f325e64be326664ce326664ccc99d1937326e64dcc9b9937
theorem c81_1_1_0_1_0 : gSafe mask 38 38 t81_1_1_0_1_0 20511 55296 = true := by decide +kernel
noncomputable def t81_1_1_0_1_1 : NCover := tree 0x6554fada7d0d4fa9a1f473a5662fd0fa78017002e1f4b002e005cfaba4eb0e979d2b317ed24ef49df24ef91ffa3ff47fe8ffd277a4ef527d893dc00ba4f35049580173a36747d4fb787dac00b9f673ee713138989c2cec59d9313262713138989931326264c4d5527d893dc00ba4f39277a4ef9277a9d3f3a869d373a7693bd5275a7d6d4fabaa1f4f002e005c3e96005c00b87d1ce9598bf3ea67d0c3a5e74acc5fa9f7343ed6005cfb39f6f41256005ce8d9d1f
theorem c81_1_1_0_1_1 : gSafe mask 38 38 t81_1_1_0_1_1 48159 55296 = true := by decide +kernel
noncomputable def t81_1_1_0_1 : NCover := .two t81_1_1_0_1_0 t81_1_1_0_1_1
theorem c81_1_1_0_1 : gSafe mask 38 38 t81_1_1_0_1 20511 27648 = true := pair c81_1_1_0_1_0 c81_1_1_0_1_1
noncomputable def t81_1_1_0 : NCover := .two t81_1_1_0_0 t81_1_1_0_1
theorem c81_1_1_0 : gSafe mask 38 38 t81_1_1_0 6687 13824 = true := pair c81_1_1_0_0 c81_1_1_0_1
noncomputable def t81_1_1_1 : NCover := tree 0xc63ecc7d98fb
theorem c81_1_1_1 : gSafe mask 38 38 t81_1_1_1 13599 13824 = true := by decide +kernel
noncomputable def t81_1_1 : NCover := .two t81_1_1_0 t81_1_1_1
theorem c81_1_1 : gSafe mask 38 38 t81_1_1 6687 6912 = true := pair c81_1_1_0 c81_1_1_1
noncomputable def t81_1 : NCover := .two t81_1_0 t81_1_1
theorem c81_1 : gSafe mask 38 38 t81_1 3231 3456 = true := pair c81_1_0 c81_1_1
noncomputable def t81 : NCover := .two t81_0 t81_1
theorem c81 : gSafe mask 38 38 t81 1503 1728 = true := pair c81_0 c81_1
noncomputable def t36_0 : NCover := tree 0x8463
theorem c36_0 : gSafe mask 38 38 t36_0 331 864 = true := by decide +kernel
noncomputable def t36_1_0 : NCover := tree 0xb006f00de01be404dc026b002e089c695809ac00b8227601358017044f4349c68f8d1f01358017044e347e01358017044e026b002e089c04d6005c113809b804d6005c113c026b002e089e01358017044e026b002e089d01360bb3192e2eac04d6005c113809ac00b8227
theorem c36_1_0 : gSafe mask 38 38 t36_1_0 763 1728 = true := by decide +kernel
noncomputable def t36_1_1_0 : NCover := tree 0xd4347c68f8d23868f8d231a3e347e01d7801700274345c68d8d1701d780170026345e8075e005c00980ebc00b801301d78017002603af002e004e1a2603af002e004c075e005c009aa00fe0681801700270341c00b801381a0e005c0098341c00b80131a1e0d07002e004c685c342e0683801700270341c00b80130683801700260d07002e004c1a0e005c0098340c00b80134035833fc00b83b7
theorem c36_1_1_0 : gSafe mask 38 38 t36_1_1_0 1627 5184 = true := by decide +kernel
noncomputable def t36_1_1_1_0 : NCover := tree 0x32b2a336c0278cdb466b80578663c331c663c331c663aa013c66d8cdb402b8cd7198f0cc7198e331c663806b4663a00fea198e334c6638cc7198e333e1996331c663c0cc3002e004e8195e005c009832bc00b80138197e005c0098cbb4196e005c6598328c00b80130651801700260caf002e004e0651801700270328c00b801319560ca7002e004c1946005c009c326e193e326c64dc327c64d8c9b
theorem c36_1_1_1_0 : gSafe mask 38 38 t36_1_1_1_0 3355 15552 = true := by decide +kernel
noncomputable def t36_1_1_1_1 : NCover := tree 0xc037f002e004e8673833ac00b801386778ce7819d6005c0098ce719ce037f002e004c671c037f002e004e01bf801700270cdf01bf80170026037f002e004c06fe005c00980dfc00b8013
theorem c36_1_1_1_1 : gSafe mask 38 38 t36_1_1_1_1 8539 15552 = true := by decide +kernel
noncomputable def t36_1_1_1_2 : NCover := tree 0xc0cf7002e004e067b801700260cf7002e004c67dc0cf7002e004c19ee005c0098cf3
theorem c36_1_1_1_2 : gSafe mask 38 38 t36_1_1_1_2 13723 15552 = true := by decide +kernel
noncomputable def t36_1_1_1 : NCover := .three t36_1_1_1_0 t36_1_1_1_1 t36_1_1_1_2
theorem c36_1_1_1 : gSafe mask 38 38 t36_1_1_1 3355 5184 = true := triple c36_1_1_1_0 c36_1_1_1_1 c36_1_1_1_2
noncomputable def t36_1_1_2_0 : NCover := tree 0x2aa812300958017024f0d2b869d8d371a6634bc031ad0d2b86958cd71a56335c66b8cd700aea013d00a6319ea1a5634ac66d8cdb1a56336c66d806b
theorem c36_1_1_2_0 : gSafe mask 38 38 t36_1_1_2_0 5083 10368 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_0 : NCover := tree 0x5546bdaa0d77002e35ce1ade35ac6958d67049580171ac68d5f06ad80171aae8d5361a9e34ac6a7a352c6a38350c00b8d3f
theorem c36_1_1_2_1_0_0_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_0 10267 165888 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_1_0_0_0 : NCover := tree 0x32aa36cc6d9a362d41b8e10bc6e1a8db31b668d931b2e363d1b7e36ed5869b8db71b670d9b1b3636bd1b3e368c1a18d7f91afea0d0d46d18d9f86958d2b1a568d8351a5634ada1b5634ac6958d2b1a56362e1a5634ae8695d0d2b1a56369c6958d2b1a5634ac6958d2b541a1a8da31b3e8d6f1b36aaa35bd1b2e364c6b78d8f1b16361c6c18d7f
theorem c36_1_1_2_1_0_0_0_1_0_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_0_0_0 93211 1327104 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_1_0_0_1 : NCover := tree 0xc34ac6b78db3
theorem c36_1_1_2_1_0_0_0_1_0_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_0_0_1 756763 1327104 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_1_0_0 : NCover := .two t36_1_1_2_1_0_0_0_1_0_0_0 t36_1_1_2_1_0_0_0_1_0_0_1
theorem c36_1_1_2_1_0_0_0_1_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_0_0 93211 663552 = true := pair c36_1_1_2_1_0_0_0_1_0_0_0 c36_1_1_2_1_0_0_0_1_0_0_1
noncomputable def t36_1_1_2_1_0_0_0_1_0_1 : NCover := tree 0x28376c0058dd741ba6005c6e78dcb
theorem c36_1_1_2_1_0_0_0_1_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_0_1 424987 663552 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_1_0 : NCover := .two t36_1_1_2_1_0_0_0_1_0_0 t36_1_1_2_1_0_0_0_1_0_1
theorem c36_1_1_2_1_0_0_0_1_0 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_0 93211 331776 = true := pair c36_1_1_2_1_0_0_0_1_0_0 c36_1_1_2_1_0_0_0_1_0_1
noncomputable def t36_1_1_2_1_0_0_0_1_1 : NCover := tree 0x2a382e1b6634ae1ade381e1c0e380c6ffaa8dfb1bee8df3586b78d2b1b668def86f38deb86958deb1bce378e1b6635bc6958ddf
theorem c36_1_1_2_1_0_0_0_1_1 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1_1 259099 331776 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0_0_1 : NCover := .two t36_1_1_2_1_0_0_0_1_0 t36_1_1_2_1_0_0_0_1_1
theorem c36_1_1_2_1_0_0_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_0_0_1 93211 165888 = true := pair c36_1_1_2_1_0_0_0_1_0 c36_1_1_2_1_0_0_0_1_1
noncomputable def t36_1_1_2_1_0_0_0 : NCover := .two t36_1_1_2_1_0_0_0_0 t36_1_1_2_1_0_0_0_1
theorem c36_1_1_2_1_0_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0_0 10267 82944 = true := pair c36_1_1_2_1_0_0_0_0 c36_1_1_2_1_0_0_0_1
noncomputable def t36_1_1_2_1_0_0_1 : NCover := tree 0x801f
theorem c36_1_1_2_1_0_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_0_1 51739 82944 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0_0 : NCover := .two t36_1_1_2_1_0_0_0 t36_1_1_2_1_0_0_1
theorem c36_1_1_2_1_0_0 : gSafe mask 38 38 t36_1_1_2_1_0_0 10267 41472 = true := pair c36_1_1_2_1_0_0_0 c36_1_1_2_1_0_0_1
noncomputable def t36_1_1_2_1_0_1 : NCover := tree 0x15547258e475547218e3f41c76005c009838dc7198e2f47158e2747118e1f470d8e174045808f40498e0f687078e0f87098e0f1c1e383e86958e0f1a56383c6958023
theorem c36_1_1_2_1_0_1 : gSafe mask 38 38 t36_1_1_2_1_0_1 31003 41472 = true := by decide +kernel
noncomputable def t36_1_1_2_1_0 : NCover := .two t36_1_1_2_1_0_0 t36_1_1_2_1_0_1
theorem c36_1_1_2_1_0 : gSafe mask 38 38 t36_1_1_2_1_0 10267 20736 = true := pair c36_1_1_2_1_0_0 c36_1_1_2_1_0_1
noncomputable def t36_1_1_2_1_1 : NCover := tree 0xa00fd50d070e731ce634ad1cde8e6f1cd6aa8e671cc60e5f1cb6395c019a394c727802b
theorem c36_1_1_2_1_1 : gSafe mask 38 38 t36_1_1_2_1_1 20635 20736 = true := by decide +kernel
noncomputable def t36_1_1_2_1 : NCover := .two t36_1_1_2_1_0 t36_1_1_2_1_1
theorem c36_1_1_2_1 : gSafe mask 38 38 t36_1_1_2_1 10267 10368 = true := pair c36_1_1_2_1_0 c36_1_1_2_1_1
noncomputable def t36_1_1_2 : NCover := .two t36_1_1_2_0 t36_1_1_2_1
theorem c36_1_1_2 : gSafe mask 38 38 t36_1_1_2 5083 5184 = true := pair c36_1_1_2_0 c36_1_1_2_1
noncomputable def t36_1_1 : NCover := .three t36_1_1_0 t36_1_1_1 t36_1_1_2
theorem c36_1_1 : gSafe mask 38 38 t36_1_1 1627 1728 = true := triple c36_1_1_0 c36_1_1_1 c36_1_1_2
noncomputable def t36_1 : NCover := .two t36_1_0 t36_1_1
theorem c36_1 : gSafe mask 38 38 t36_1 763 864 = true := pair c36_1_0 c36_1_1
noncomputable def t36 : NCover := .two t36_0 t36_1
theorem c36 : gSafe mask 38 38 t36 331 432 = true := pair c36_0 c36_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t59_0 : NCover := tree 0xc4d3c9a7934f
theorem c59_0 : gSafe mask 38 38 t59_0 591 1728 = true := by decide +kernel
noncomputable def t59_1_0 : NCover := tree 0x16a2f665eccbdfc5f9cbd9c5f9cbd997b32f66a580cb03a95fb8bf597eb8bf597eb2fd6a5aed2d8696bf2dde5ade0c15801726cf1827250e4a1cc11c4d6c9ad935b
theorem c59_1_0 : gSafe mask 38 38 t59_1_0 1455 3456 = true := by decide +kernel
noncomputable def t59_1_1_0_0_0_0 : NCover := tree 0x5630472a516ca2b945f28c705fec00b801705118017002e0a1f002e005d4a2fa516ca2b94638bd9c5eccbdb97b32f67141b2836506d8a0b962b2c5717ff62ffe5ffcbff94134a0997b3
theorem c59_1_1_0_0_0_0 : gSafe mask 38 38 t59_1_1_0_0_0_0 3183 55296 = true := by decide +kernel
noncomputable def t59_1_1_0_0_0_1 : NCover := tree 0x65a303f181f303e0a4b002e005cc0fc607cc0f981f303e16a7002e606d528de94736302e604c301e000cc05a51eca3fc601cc03c601cc03980754a4f94a32936600e8bdf97b32f665ece2f665ede8bd997b38bd997bb2f665eccbd9c608e250e4a1cc17c60bc9439287
theorem c59_1_1_0_0_0_1 : gSafe mask 38 38 t59_1_1_0_0_0_1 30831 55296 = true := by decide +kernel
noncomputable def t59_1_1_0_0_0 : NCover := .two t59_1_1_0_0_0_0 t59_1_1_0_0_0_1
theorem c59_1_1_0_0_0 : gSafe mask 38 38 t59_1_1_0_0_0 3183 27648 = true := pair c59_1_1_0_0_0_0 c59_1_1_0_0_0_1
noncomputable def t59_1_1_0_0_1 : NCover := tree 0xc4e0c9c1c4e0c9c1d17ef27064e0c9c19383
theorem c59_1_1_0_0_1 : gSafe mask 38 38 t59_1_1_0_0_1 17007 27648 = true := by decide +kernel
noncomputable def t59_1_1_0_0 : NCover := .two t59_1_1_0_0_0 t59_1_1_0_0_1
theorem c59_1_1_0_0 : gSafe mask 38 38 t59_1_1_0_0 3183 13824 = true := pair c59_1_1_0_0_0 c59_1_1_0_0_1
noncomputable def t59_1_1_0_1 : NCover := tree 0xc4e3c9c7938f
theorem c59_1_1_0_1 : gSafe mask 38 38 t59_1_1_0_1 10095 13824 = true := by decide +kernel
noncomputable def t59_1_1_0 : NCover := .two t59_1_1_0_0 t59_1_1_0_1
theorem c59_1_1_0 : gSafe mask 38 38 t59_1_1_0 3183 6912 = true := pair c59_1_1_0_0 c59_1_1_0_1
noncomputable def t59_1_1_1_0 : NCover := tree 0xb40143002e500cbd9a5f8d276e4eec0286005ca01a5f8d27764edea250e60cc94398238c199287250f45eccbd997bf8bd9c5ece8bdd97b32f665eccbd997b32fbe5ecd4274e005c9d1c4e7e273e4e7e273e5fbc9cf939f4275e005c9d593b3
theorem c59_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_0 6639 13824 = true := by decide +kernel
noncomputable def t59_1_1_1_1_0 : NCover := tree 0x658be1c5f0cbe197c32f86a54fca9da50dd4a1f943b28864f7d27be97c3630471287250f12878943983b250e4a1e250e4a1e8c1b9287250e4a1c943c953f2a76608e4a9f953b250e4a1e82f965f1cb8197b3a2f6717b32f665eecbd997b32f665ecd4be1aa510d287e50eca1ba54eca9f93df
theorem c59_1_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_1_0 13551 27648 = true := by decide +kernel
noncomputable def t59_1_1_1_1_1_0 : NCover := tree 0x5552b16a95932b1e563cacba568d2b36567cad3a552e8bfb97f78bfb97f705258017002f17f72fee5fdcbfbac5fccbf9c5fccbf997f350aef80172bd6578caf393eb
theorem c59_1_1_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_1_1_0 27375 82944 = true := by decide +kernel
noncomputable def t59_1_1_1_1_1_1 : NCover := tree 0xc5ecd554bed97d72aff17b32f665efcaa5a569e2f665eccbdfc5efcbd997b3a2f665ece2f665ece2f765eccbd9a5f4cbe797b3
theorem c59_1_1_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1_1_1 55023 82944 = true := by decide +kernel
noncomputable def t59_1_1_1_1_1_2 : NCover := tree 0xaa552e8943c4a1c943c4a1cc1d9287250f12878943c60dc9439287250e4a1cc11a569e89439287a250e60dc9439287250e608e250f12878943928730764a1c943d44a1c943c4a1c943983b250e4a1e250f12878c1b9287250e4a1c9439823
theorem c59_1_1_1_1_1_2 : gSafe mask 38 38 t59_1_1_1_1_1_2 82671 82944 = true := by decide +kernel
noncomputable def t59_1_1_1_1_1 : NCover := .three t59_1_1_1_1_1_0 t59_1_1_1_1_1_1 t59_1_1_1_1_1_2
theorem c59_1_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1_1 27375 27648 = true := triple c59_1_1_1_1_1_0 c59_1_1_1_1_1_1 c59_1_1_1_1_1_2
noncomputable def t59_1_1_1_1 : NCover := .two t59_1_1_1_1_0 t59_1_1_1_1_1
theorem c59_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1 13551 13824 = true := pair c59_1_1_1_1_0 c59_1_1_1_1_1
noncomputable def t59_1_1_1 : NCover := .two t59_1_1_1_0 t59_1_1_1_1
theorem c59_1_1_1 : gSafe mask 38 38 t59_1_1_1 6639 6912 = true := pair c59_1_1_1_0 c59_1_1_1_1
noncomputable def t59_1_1 : NCover := .two t59_1_1_0 t59_1_1_1
theorem c59_1_1 : gSafe mask 38 38 t59_1_1 3183 3456 = true := pair c59_1_1_0 c59_1_1_1
noncomputable def t59_1 : NCover := .two t59_1_0 t59_1_1
theorem c59_1 : gSafe mask 38 38 t59_1 1455 1728 = true := pair c59_1_0 c59_1_1
noncomputable def t59 : NCover := .two t59_0 t59_1
theorem c59 : gSafe mask 38 38 t59 591 864 = true := pair c59_0 c59_1
noncomputable def t112_0_0 : NCover := tree 0x9967
theorem c112_0_0 : gSafe mask 38 38 t112_0_0 1087 20736 = true := by decide +kernel
noncomputable def t112_0_1_0_0 : NCover := tree 0x2a701ce01bcbf
theorem c112_0_1_0_0 : gSafe mask 38 38 t112_0_1_0_0 11455 82944 = true := by decide +kernel
noncomputable def t112_0_1_0_1_0 : NCover := tree 0x54f99aaf56d1eab842f7a9e8f54c217bd4f7a96aaf51dea1af4fde9daa3d37002ef4cde97af4ac7a4e005de91bd1f5e8daa8f45c217bcf31e89842f79e6a3d0f085ef3cd47a16f41de81bcff79f63cf7085ef3cde77bceb4084e005de4dbc9759e73d3ce379c6338de718f37de6dbc9f1e6fbcdb793ef2ad3e36a7cac3e4e005cf919f1f
theorem c112_0_1_0_1_0 : gSafe mask 38 38 t112_0_1_0_1_0 52927 165888 = true := by decide +kernel
noncomputable def t112_0_1_0_1_1 : NCover := tree 0x1a9e73af0dd5e1d8f58c005bd5f1ebf80177acef39de73d3ce779cef39de73bce75e1babc3b1eb1800b7abf4f5ec7ae6005deb38f5cc00bbd67a193e326c64d8f5dc00bbd6719373d6f1eb980177acf3d6f7ade3d6b002ef59d679c73ce379c6338e79c6f38e79c6f38de71a3d630016f57de1dbc37
theorem c112_0_1_0_1_1 : gSafe mask 38 38 t112_0_1_0_1_1 135871 165888 = true := by decide +kernel
noncomputable def t112_0_1_0_1 : NCover := .two t112_0_1_0_1_0 t112_0_1_0_1_1
theorem c112_0_1_0_1 : gSafe mask 38 38 t112_0_1_0_1 52927 82944 = true := pair c112_0_1_0_1_0 c112_0_1_0_1_1
noncomputable def t112_0_1_0 : NCover := .two t112_0_1_0_0 t112_0_1_0_1
theorem c112_0_1_0 : gSafe mask 38 38 t112_0_1_0 11455 41472 = true := pair c112_0_1_0_0 c112_0_1_0_1
noncomputable def t112_0_1_1_0_0 : NCover := tree 0xd50c9b1936327c64dc326c64d8c9f9ec3cf61dec3bd8b9ec3cf61dec3cf61dec3bd877b0f3d7b9ec1bd7b7af73d837af6f5ee8671bce379c73ce39e71bce379c6f38de71d4f39de73bce779cef39e9e73bce779cef39de73bce7
theorem c112_0_1_1_0_0 : gSafe mask 38 38 t112_0_1_1_0_0 32191 165888 = true := by decide +kernel
noncomputable def t112_0_1_1_0_1 : NCover := tree 0x65d8dcf38e79c73ce379c6f38de71c338de71bce3a79cef39d9e73bce779ceec6de73cf39e79cef39de73bce75d8dd4326c64d8c9f19370c9b193e326e9ebdbd837af73d7b7af6f60debdcf63e7b1f4f61dec7bd8f7b1ef63dec7cf63dec5bd8f
theorem c112_0_1_1_0_1 : gSafe mask 38 38 t112_0_1_1_0_1 115135 165888 = true := by decide +kernel
noncomputable def t112_0_1_1_0 : NCover := .two t112_0_1_1_0_0 t112_0_1_1_0_1
theorem c112_0_1_1_0 : gSafe mask 38 38 t112_0_1_1_0 32191 82944 = true := pair c112_0_1_1_0_0 c112_0_1_1_0_1
noncomputable def t112_0_1_1_1 : NCover := tree 0x655d89adf7dbedbb1755323cf5edecb8c9b780e8df3c00bb7cb4c874f39de73cf39de73bce779ceaf39d1ec980176f96990d5d89adf6dbefbb17679c73ce379c6338e9e71bce379c6f38de71d3ce379c73ce379c6f38de71c338de71bce3
theorem c112_0_1_1_1 : gSafe mask 38 38 t112_0_1_1_1 73663 82944 = true := by decide +kernel
noncomputable def t112_0_1_1 : NCover := .two t112_0_1_1_0 t112_0_1_1_1
theorem c112_0_1_1 : gSafe mask 38 38 t112_0_1_1 32191 41472 = true := pair c112_0_1_1_0 c112_0_1_1_1
noncomputable def t112_0_1 : NCover := .two t112_0_1_0 t112_0_1_1
theorem c112_0_1 : gSafe mask 38 38 t112_0_1 11455 20736 = true := pair c112_0_1_0 c112_0_1_1
noncomputable def t112_0 : NCover := .two t112_0_0 t112_0_1
theorem c112_0 : gSafe mask 38 38 t112_0 1087 10368 = true := pair c112_0_0 c112_0_1
noncomputable def t112_1_0 : NCover := tree 0x532c703e9c00b80177b7f4cf6ededbcf6aded9bdafa7b66f6bded5bda77b46bd9f7b36f62debd8c9b
theorem c112_1_0 : gSafe mask 38 38 t112_1_0 6271 20736 = true := by decide +kernel
noncomputable def t112_1_1_0 : NCover := tree 0x15bdf994b
theorem c112_1_1_0 : gSafe mask 38 38 t112_1_1_0 16639 41472 = true := by decide +kernel
noncomputable def t112_1_1_1_0 : NCover := tree 0x15329b7bb
theorem c112_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_0 37375 82944 = true := by decide +kernel
noncomputable def t112_1_1_1_1_0 : NCover := tree 0x15bdba657
theorem c112_1_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_1_0 78847 165888 = true := by decide +kernel
noncomputable def t112_1_1_1_1_1_0 : NCover := tree 0x15bd59a17
theorem c112_1_1_1_1_1_0 : gSafe mask 38 38 t112_1_1_1_1_1_0 161791 331776 = true := by decide +kernel
noncomputable def t112_1_1_1_1_1_1 : NCover := tree 0x32b7b34cceae39d676170ce37616ec2dd85b8e771cea65f71c72a997dc71ae39d71ceb8e77616a6676f66cf70dee1cf70dee1bdc369ee1bdc37b86f70dee1cab8e77616e39dc73cb8e75c73aec2dc73aaec2dc73b8e771cf3dc77b870f72c00b80177b8ef71e7b173d8b7b16f70dee1c326e193e326c64dc327c64d8c9b5ee1af70d71ceb8e75d85b8e7
theorem c112_1_1_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1_1_1 327679 331776 = true := by decide +kernel
noncomputable def t112_1_1_1_1_1 : NCover := .two t112_1_1_1_1_1_0 t112_1_1_1_1_1_1
theorem c112_1_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1_1 161791 165888 = true := pair c112_1_1_1_1_1_0 c112_1_1_1_1_1_1
noncomputable def t112_1_1_1_1 : NCover := .two t112_1_1_1_1_0 t112_1_1_1_1_1
theorem c112_1_1_1_1 : gSafe mask 38 38 t112_1_1_1_1 78847 82944 = true := pair c112_1_1_1_1_0 c112_1_1_1_1_1
noncomputable def t112_1_1_1 : NCover := .two t112_1_1_1_0 t112_1_1_1_1
theorem c112_1_1_1 : gSafe mask 38 38 t112_1_1_1 37375 41472 = true := pair c112_1_1_1_0 c112_1_1_1_1
noncomputable def t112_1_1 : NCover := .two t112_1_1_0 t112_1_1_1
theorem c112_1_1 : gSafe mask 38 38 t112_1_1 16639 20736 = true := pair c112_1_1_0 c112_1_1_1
noncomputable def t112_1 : NCover := .two t112_1_0 t112_1_1
theorem c112_1 : gSafe mask 38 38 t112_1 6271 10368 = true := pair c112_1_0 c112_1_1
noncomputable def t112 : NCover := .two t112_0 t112_1
theorem c112 : gSafe mask 38 38 t112 1087 5184 = true := pair c112_0 c112_1
noncomputable def t30_0 : NCover := tree 0xa01bd6144f0288c00b8017050f8017002f0286c00b8017050b8017002e0a13002e005c505b4020b002e081c505c283c5058a0b01058017040e020b002e081c051809b
theorem c30_0 : gSafe mask 38 38 t30_0 2427 5184 = true := by decide +kernel
noncomputable def t30_1_0_0 : NCover := tree 0x6685138a4f144f0a2705258017002e289c513803f9007f0a0b141e282e14170a0b14170a471416282c5058a0b54015a00dc3d9d428fc51f8a43147e28ed146f0a33050f8017002e28bc515803f
theorem c30_1_0_0 : gSafe mask 38 38 t30_1_0_0 5019 20736 = true := by decide +kernel
noncomputable def t30_1_0_1_0 : NCover := tree 0x2801f40add30287c00b801714d60a1f002e005d14ae0a1f002e005e14cf0a4314ce299c51d8a2b914c6a297c5058a0b14170a0b8505c282c5058a471416282e545298a27144e8a27585138a2714b70a5b144e289d85138a5b144f0a27144e296d452b8a27641496005c00b8a53144e289c5138a27
theorem c30_1_0_1_0 : gSafe mask 38 38 t30_1_0_1_0 15387 41472 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_0 : NCover := tree 0x58513c0a23002e005c143e005c00bc0a17002e005c1426005c00b8286c00b80171416a0443087e10ec2238437
theorem c30_1_0_1_1_0_0_0 : gSafe mask 38 38 t30_1_0_1_1_0_0_0 36123 331776 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_0_0 : NCover := tree 0x2a8a9b152ec289e05118017002e0a1f002e005e05098017002e0a1b002e005c142e005c00b8a0b6141740a1b002e005c1426005c00b8285c00b8017050f8017002e0a23002e005c51382a4c00b80174547aaa0a8b000629fd0077801714ef0a0b81446005c00bc0a13002e005c142e005c00b8286c00b8017050f8017002e289c150e005c00bad0288c00b8017050f8017002f0284c00b8017050d8017002e0a17002e005c5058a270077801714ee0a83000629fd50077801714ee0a7b002e29dc01de005c53b8a73414de005c00bc282e81426005c00b8285c00b8017050d8017002e0a1f002e005c1446005c00b8a27
theorem c30_1_0_1_1_0_0_1_0_0 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_0_0 202011 1327104 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_0_1 : NCover := tree 0x556a050b8017002e0a1b002e005c1426005c00b8287c00b801705118017002e289c50582b6c56b8ad35159e2b2d45638ac3157eac282c513c0a1f002e005e050b8017002e0a13002e005c1436005c00b8288c00b8017055d8017002e2ade851582acc5578aab05598aaf15560ab3155e2aac15662abc555c0aa715462a7e05538aa3153e0aa715462a7c51582a9c5518a9f
theorem c30_1_0_1_1_0_0_1_0_1 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_0_1 865563 1327104 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_0 : NCover := .two t30_1_0_1_1_0_0_1_0_0 t30_1_0_1_1_0_0_1_0_1
theorem c30_1_0_1_1_0_0_1_0 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_0 202011 663552 = true := pair c30_1_0_1_1_0_0_1_0_0 c30_1_0_1_1_0_0_1_0_1
noncomputable def t30_1_0_1_1_0_0_1_1_0_0 : NCover := tree 0xa0aeb002e2b9d58513c0a23002e005c143e005c00bc0a13002e005c1436005c00b8285c00b8017141682b8c00b801385138a0b81446005c00bc0a17002e005c1436005c00b8284c00b8017050f8017002f50284c00b8017050b8017002e0a1b002e005c143e005c00b8288c00b8017144e282d561416289e8142e005c00b8284c00b8017050d8017002e0a23002e005c143e005c00b82b8c00b8013057180170026b40a1f002e005e050d8017002e0a17002e005c1426005c00b8288c00b80171416289c15c6005c00982b8c00b80135415c6005c009c282c513d0284c00b8017050d8017002e0a17002e005c1446005c00b8287c00b801750571801700270a0b81446005c00bc0a13002e005c142e005c00b8286c00b8017050f8017002e289c15c6005c00982b7c00b8017
theorem c30_1_0_1_1_0_0_1_1_0_0 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_1_0_0 533787 2654208 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_1_0_1 : NCover := tree 0xaa8b0716062bfd15f62bdd0d16a0af3002e005e1416289e050f8017002f0285c00b801705098017002e0a1b002e005c1446005c00b82bbc00b8017
theorem c30_1_0_1_1_0_0_1_1_0_1 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_1_0_1 1860891 2654208 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_1_0 : NCover := .two t30_1_0_1_1_0_0_1_1_0_0 t30_1_0_1_1_0_0_1_1_0_1
theorem c30_1_0_1_1_0_0_1_1_0 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_1_0 533787 1327104 = true := pair c30_1_0_1_1_0_0_1_1_0_0 c30_1_0_1_1_0_0_1_1_0_1
noncomputable def t30_1_0_1_1_0_0_1_1_1 : NCover := tree 0x82c4c5878b0b
theorem c30_1_0_1_1_0_0_1_1_1 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_1_1 1197339 1327104 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0_0_1_1 : NCover := .two t30_1_0_1_1_0_0_1_1_0 t30_1_0_1_1_0_0_1_1_1
theorem c30_1_0_1_1_0_0_1_1 : gSafe mask 38 38 t30_1_0_1_1_0_0_1_1 533787 663552 = true := pair c30_1_0_1_1_0_0_1_1_0 c30_1_0_1_1_0_0_1_1_1
noncomputable def t30_1_0_1_1_0_0_1 : NCover := .two t30_1_0_1_1_0_0_1_0 t30_1_0_1_1_0_0_1_1
theorem c30_1_0_1_1_0_0_1 : gSafe mask 38 38 t30_1_0_1_1_0_0_1 202011 331776 = true := pair c30_1_0_1_1_0_0_1_0 c30_1_0_1_1_0_0_1_1
noncomputable def t30_1_0_1_1_0_0 : NCover := .two t30_1_0_1_1_0_0_0 t30_1_0_1_1_0_0_1
theorem c30_1_0_1_1_0_0 : gSafe mask 38 38 t30_1_0_1_1_0_0 36123 165888 = true := pair c30_1_0_1_1_0_0_0 c30_1_0_1_1_0_0_1
noncomputable def t30_1_0_1_1_0_1 : NCover := tree 0x8023
theorem c30_1_0_1_1_0_1 : gSafe mask 38 38 t30_1_0_1_1_0_1 119067 165888 = true := by decide +kernel
noncomputable def t30_1_0_1_1_0 : NCover := .two t30_1_0_1_1_0_0 t30_1_0_1_1_0_1
theorem c30_1_0_1_1_0 : gSafe mask 38 38 t30_1_0_1_1_0 36123 82944 = true := pair c30_1_0_1_1_0_0 c30_1_0_1_1_0_1
noncomputable def t30_1_0_1_1_1 : NCover := tree 0x158505c0a1f002e005c1446005c00bc0a1b002e005c1426005c00b8285c00b8017144e024d506c6036f110e0d9c1b18363
theorem c30_1_0_1_1_1 : gSafe mask 38 38 t30_1_0_1_1_1 77595 82944 = true := by decide +kernel
noncomputable def t30_1_0_1_1 : NCover := .two t30_1_0_1_1_0 t30_1_0_1_1_1
theorem c30_1_0_1_1 : gSafe mask 38 38 t30_1_0_1_1 36123 41472 = true := pair c30_1_0_1_1_0 c30_1_0_1_1_1
noncomputable def t30_1_0_1 : NCover := .two t30_1_0_1_0 t30_1_0_1_1
theorem c30_1_0_1 : gSafe mask 38 38 t30_1_0_1 15387 20736 = true := pair c30_1_0_1_0 c30_1_0_1_1
noncomputable def t30_1_0 : NCover := .two t30_1_0_0 t30_1_0_1
theorem c30_1_0 : gSafe mask 38 38 t30_1_0 5019 10368 = true := pair c30_1_0_0 c30_1_0_1
noncomputable def t30_1_1 : NCover := tree 0x1555408b8047c00b811b5020e8040c07f80fb0077801701d6810b4089810f407ba803bc00b80eb01e600ef002e03ac0fde1fac07d8063500ae2c5e162f0b1714162c5c58b806b
theorem c30_1_1 : gSafe mask 38 38 t30_1_1 10203 10368 = true := by decide +kernel
noncomputable def t30_1 : NCover := .two t30_1_0 t30_1_1
theorem c30_1 : gSafe mask 38 38 t30_1 5019 5184 = true := pair c30_1_0 c30_1_1
noncomputable def t30 : NCover := .two t30_0 t30_1
theorem c30 : gSafe mask 38 38 t30 2427 2592 = true := pair c30_0 c30_1
noncomputable def t86_0_0_0 : NCover := tree 0x2b12ef25deb12ef25de98dd8f9b92ef25dec4bbc9779f378f9b92ef25df12ef25de98dda25de4bbd31b92ef25dec7cbc977c4bbd31b92ef3e66a700ce03c6ffc977c4bbcdff92ef
theorem c86_0_0_0 : gSafe mask 38 38 t86_0_0_0 1215 41472 = true := by decide +kernel
noncomputable def t86_0_0_1_0 : NCover := tree 0xd44bbc977a63725de4bbc977c4bbe25df12ef897792efa25de98ec97792ef25de4bbc97792ef
theorem c86_0_0_1_0 : gSafe mask 38 38 t86_0_0_1_0 21951 82944 = true := by decide +kernel
noncomputable def t86_0_0_1_1_0 : NCover := tree 0x553306991d55a33064bbc97792ef330719838977998325de4bbe25df12ef33064bbccc1c660e25de660c97792ef330719838977998325de4bbd4c86c660e33064bbc97792ef531fc660c977c660c97792ef
theorem c86_0_0_1_1_0 : gSafe mask 38 38 t86_0_0_1_1_0 63423 165888 = true := by decide +kernel
noncomputable def t86_0_0_1_1_1 : NCover := tree 0x158977c4bbccc192ef3306ac660e33064bbc97792ef897799838977998325ded12ef33064bbc97799838cc1c4bbc977998325df12ef330712ef25de660da25de4bbccc1998325dec4bbccc1c4bbccc192ef68cc192ef25de660c977a64b
theorem c86_0_0_1_1_1 : gSafe mask 38 38 t86_0_0_1_1_1 146367 165888 = true := by decide +kernel
noncomputable def t86_0_0_1_1 : NCover := .two t86_0_0_1_1_0 t86_0_0_1_1_1
theorem c86_0_0_1_1 : gSafe mask 38 38 t86_0_0_1_1 63423 82944 = true := pair c86_0_0_1_1_0 c86_0_0_1_1_1
noncomputable def t86_0_0_1 : NCover := .two t86_0_0_1_0 t86_0_0_1_1
theorem c86_0_0_1 : gSafe mask 38 38 t86_0_0_1 21951 41472 = true := pair c86_0_0_1_0 c86_0_0_1_1
noncomputable def t86_0_0 : NCover := .two t86_0_0_0 t86_0_0_1
theorem c86_0_0 : gSafe mask 38 38 t86_0_0 1215 20736 = true := pair c86_0_0_0 c86_0_0_1
noncomputable def t86_0_1 : NCover := tree 0x9967
theorem c86_0_1 : gSafe mask 38 38 t86_0_1 11583 20736 = true := by decide +kernel
noncomputable def t86_0 : NCover := .two t86_0_0 t86_0_1
theorem c86_0 : gSafe mask 38 38 t86_0 1215 10368 = true := pair c86_0_0 c86_0_1
noncomputable def t86_1_0_0 : NCover := tree 0x155625de969d2d3c969c977a5a764b4e969c977c4bbd2d3a5a7592d392ef4b4f25a74b4e4bbd8977a5a74b4f25a725de969e4b4e4bbd2d3994b
theorem c86_1_0_0 : gSafe mask 38 38 t86_1_0_0 6399 41472 = true := by decide +kernel
noncomputable def t86_1_0_1_0 : NCover := tree 0xa994d59327993f327f193f4c9e64fd58c9f993f4c9eb264f327e64fe327e993cc9fb193f327e993c977b193f4c9e64fe327e64fd327b264f327e64fd6327e993cc9fc64fcc9fa64f9327993f327ec64fcc9fa64f564c9e64fcc9fb193f327e993e4c9e64fcc9fb193f327e993e4c9e64fcc9fc64fd327993f
theorem c86_1_0_1_0 : gSafe mask 38 38 t86_1_0_1_0 27135 82944 = true := by decide +kernel
noncomputable def t86_1_0_1_1 : NCover := tree 0xb2c64fcc9f92ef342eb193f327e4bbd333a998d8c9f92ef327e997d32d92ef532bd12ef327e64fcc9f993f
theorem c86_1_0_1_1 : gSafe mask 38 38 t86_1_0_1_1 68607 82944 = true := by decide +kernel
noncomputable def t86_1_0_1 : NCover := .two t86_1_0_1_0 t86_1_0_1_1
theorem c86_1_0_1 : gSafe mask 38 38 t86_1_0_1 27135 41472 = true := pair c86_1_0_1_0 c86_1_0_1_1
noncomputable def t86_1_0 : NCover := .two t86_1_0_0 t86_1_0_1
theorem c86_1_0 : gSafe mask 38 38 t86_1_0 6399 20736 = true := pair c86_1_0_0 c86_1_0_1
noncomputable def t86_1_1 : NCover := tree 0xaaa693e4b2e4bbd2cbb25974b2e4bbe25de965d2cbac965c977a59792cba59725dec4bbd2cba59792cb92ef4b2eac965d2cb92ef8977a5974b2ec965c977a59792cba59725deb12ef4b2e965e4b2e4bbd2cbb25974b2e4bbe25de965d2cb9963
theorem c86_1_1 : gSafe mask 38 38 t86_1_1 16767 20736 = true := by decide +kernel
noncomputable def t86_1 : NCover := .two t86_1_0 t86_1_1
theorem c86_1 : gSafe mask 38 38 t86_1 6399 10368 = true := pair c86_1_0 c86_1_1
noncomputable def t86 : NCover := .two t86_0 t86_1
theorem c86 : gSafe mask 38 38 t86 1215 5184 = true := pair c86_0 c86_1
noncomputable def t150_0_0 : NCover := tree 0x2caffa95f74af795e72bbe575c0703002e005e497d24be497c92fa937f2abd4e019c07595cf2b1e57192b7c00b996f53806701d5595872b6e561cad75495a6002de5bc28eb002e005e24a78017002f24fe92cf256c92e6005c00bc93725678017002eacac3008f8007796f2b0d25658017002f2b0d958ec28eb002e005e927f125cc00b801792cf256c929e005c00bc9376561cabf
theorem c150_0_0 : gSafe mask 38 38 t150_0_0 5311 41472 = true := by decide +kernel
noncomputable def t150_0_1_0_0 : NCover := tree 0x16581d24be497c0703002e005c0e06005c00bc92f
theorem c150_0_1_0_0 : gSafe mask 38 38 t150_0_1_0_0 26047 248832 = true := by decide +kernel
noncomputable def t150_0_1_0_1 : NCover := tree 0x2b52bbe57bcaf395d72bee585cb07
theorem c150_0_1_0_1 : gSafe mask 38 38 t150_0_1_0_1 108991 248832 = true := by decide +kernel
noncomputable def t150_0_1_0_2_0 : NCover := tree 0xb2c0da49b8a3ac00b80179616b2cfd4cc5cb3b966eb2cce597ab2cad6593cb23658fcb1b658bcb1363dfcb0f
theorem c150_0_1_0_2_0 : gSafe mask 38 38 t150_0_1_0_2_0 191935 746496 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_0 : NCover := tree 0xcb07
theorem c150_0_1_0_2_1_0 : gSafe mask 38 38 t150_0_1_0_2_1_0 440767 1492992 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_1_0_0 : NCover := tree 0x3499f95659d998b966f2cfd6597cb335658bcb136595acb1f9636cb279646c7bf961eaacb2b5964f2c8d96372c7d96272c5d961f1efd96672cbd659bb2ceccc5cb3f9336acb2f9666b2c3e3dfaacb279646cb1f96372cad96272c5d659bb2ceccc5cb3f
theorem c150_0_1_0_2_1_1_0_0 : gSafe mask 38 38 t150_0_1_0_2_1_1_0_0 1187263 8957952 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_1_0_1 : NCover := tree 0xd2d0d596672cbd5962f2c4d5963f2c6d96472c9e595b2c3e3dfaa662e59dcb37967eb2cfd966e998b9676b2cbe599ac7bf961eb2c4e58bb2cad658dcb1f6593cb23
theorem c150_0_1_0_2_1_1_0_1 : gSafe mask 38 38 t150_0_1_0_2_1_1_0_1 4173247 8957952 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_1_0_2 : NCover := tree 0xc9b7
theorem c150_0_1_0_2_1_1_0_2 : gSafe mask 38 38 t150_0_1_0_2_1_1_0_2 7159231 8957952 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_1_0 : NCover := .three t150_0_1_0_2_1_1_0_0 t150_0_1_0_2_1_1_0_1 t150_0_1_0_2_1_1_0_2
theorem c150_0_1_0_2_1_1_0 : gSafe mask 38 38 t150_0_1_0_2_1_1_0 1187263 2985984 = true := triple c150_0_1_0_2_1_1_0_0 c150_0_1_0_2_1_1_0_1 c150_0_1_0_2_1_1_0_2
noncomputable def t150_0_1_0_2_1_1_1 : NCover := tree 0xcb0b
theorem c150_0_1_0_2_1_1_1 : gSafe mask 38 38 t150_0_1_0_2_1_1_1 2680255 2985984 = true := by decide +kernel
noncomputable def t150_0_1_0_2_1_1 : NCover := .two t150_0_1_0_2_1_1_0 t150_0_1_0_2_1_1_1
theorem c150_0_1_0_2_1_1 : gSafe mask 38 38 t150_0_1_0_2_1_1 1187263 1492992 = true := pair c150_0_1_0_2_1_1_0 c150_0_1_0_2_1_1_1
noncomputable def t150_0_1_0_2_1 : NCover := .two t150_0_1_0_2_1_0 t150_0_1_0_2_1_1
theorem c150_0_1_0_2_1 : gSafe mask 38 38 t150_0_1_0_2_1 440767 746496 = true := pair c150_0_1_0_2_1_0 c150_0_1_0_2_1_1
noncomputable def t150_0_1_0_2_2_0 : NCover := tree 0xcaaf
theorem c150_0_1_0_2_2_0 : gSafe mask 38 38 t150_0_1_0_2_2_0 689599 2239488 = true := by decide +kernel
noncomputable def t150_0_1_0_2_2_1 : NCover := tree 0xc9bf
theorem c150_0_1_0_2_2_1 : gSafe mask 38 38 t150_0_1_0_2_2_1 1436095 2239488 = true := by decide +kernel
noncomputable def t150_0_1_0_2_2_2_0 : NCover := tree 0xb2d1d96171291c00b8017251d8017002f4a97a55961f1efd6595acb23964ecb1b963ecb179626cb33965ecb3f59676662e59bca8f25418017002f4a7394cf297c949e005c00bca9f
theorem c150_0_1_0_2_2_2_0 : gSafe mask 38 38 t150_0_1_0_2_2_2_0 2182591 6718464 = true := by decide +kernel
noncomputable def t150_0_1_0_2_2_2_1 : NCover := tree 0x32cb0b893be005c00bc9ff24fb8017002f2d1e65a3aacb33965eacb2b596372c7d964f2c8d962f2c4d8f7f2c3d533172cee59bcb3f96172d2e4e9c9cb
theorem c150_0_1_0_2_2_2_1 : gSafe mask 38 38 t150_0_1_0_2_2_2_1 4422079 6718464 = true := by decide +kernel
noncomputable def t150_0_1_0_2_2_2_2 : NCover := tree 0xb2d1da943eab1efe587acb179626acb279646cb1f96372cad96672cbd967eb2ceccc5cb37969f282c9466005c00bcb0b
theorem c150_0_1_0_2_2_2_2 : gSafe mask 38 38 t150_0_1_0_2_2_2_2 6661567 6718464 = true := by decide +kernel
noncomputable def t150_0_1_0_2_2_2 : NCover := .three t150_0_1_0_2_2_2_0 t150_0_1_0_2_2_2_1 t150_0_1_0_2_2_2_2
theorem c150_0_1_0_2_2_2 : gSafe mask 38 38 t150_0_1_0_2_2_2 2182591 2239488 = true := triple c150_0_1_0_2_2_2_0 c150_0_1_0_2_2_2_1 c150_0_1_0_2_2_2_2
noncomputable def t150_0_1_0_2_2 : NCover := .three t150_0_1_0_2_2_0 t150_0_1_0_2_2_1 t150_0_1_0_2_2_2
theorem c150_0_1_0_2_2 : gSafe mask 38 38 t150_0_1_0_2_2 689599 746496 = true := triple c150_0_1_0_2_2_0 c150_0_1_0_2_2_1 c150_0_1_0_2_2_2
noncomputable def t150_0_1_0_2 : NCover := .three t150_0_1_0_2_0 t150_0_1_0_2_1 t150_0_1_0_2_2
theorem c150_0_1_0_2 : gSafe mask 38 38 t150_0_1_0_2 191935 248832 = true := triple c150_0_1_0_2_0 c150_0_1_0_2_1 c150_0_1_0_2_2
noncomputable def t150_0_1_0 : NCover := .three t150_0_1_0_0 t150_0_1_0_1 t150_0_1_0_2
theorem c150_0_1_0 : gSafe mask 38 38 t150_0_1_0 26047 82944 = true := triple c150_0_1_0_0 c150_0_1_0_1 c150_0_1_0_2
noncomputable def t150_0_1_1 : NCover := tree 0xacb73696d6d2dac0e06005c00bcb6ba5b5cb6b03818017002f2dae96df54b6f96ced2d9e5b3d2d9e5b3928cc00b8017a96ce4a33002e005e5b3cb6796cf2dbe5b7d52d9e4c3cb6796cf2d9e5b3cb6796df52d9e497cb6796cf2d9e596af2d6d4c8637cf002edf2e5a9d4b5396a72cb6396bf2d4e5a9d2d4e5a9d2d4e5a9cb5365a9b2d6e5abcb53
theorem c150_0_1_1 : gSafe mask 38 38 t150_0_1_1 67519 82944 = true := by decide +kernel
noncomputable def t150_0_1 : NCover := .two t150_0_1_0 t150_0_1_1
theorem c150_0_1 : gSafe mask 38 38 t150_0_1 26047 41472 = true := pair c150_0_1_0 c150_0_1_1
noncomputable def t150_0 : NCover := .two t150_0_0 t150_0_1
theorem c150_0 : gSafe mask 38 38 t150_0 5311 20736 = true := pair c150_0_0 c150_0_1
noncomputable def t150_1 : NCover := tree 0x9967
theorem c150_1 : gSafe mask 38 38 t150_1 15679 20736 = true := by decide +kernel
noncomputable def t150 : NCover := .two t150_0 t150_1
theorem c150 : gSafe mask 38 38 t150 5311 10368 = true := pair c150_0 c150_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t17_0_0 : NCover := tree 0x58035806b00d72c0f4c1e9c0f4c1e9c0f4c1eb83d300c6a015c0776005c1dbaa010c023804b500a603bb002e0edc027aa804b402380434027a03bb002e0edc029b045b08b70109c00b801308b6116c02bb03d307a70109c00b801307a60f4c031d03bf077e03bb002e0edc1df80eec00b83b7
theorem c17_0_0 : gSafe mask 38 38 t17_0_0 603 3456 = true := by decide +kernel
noncomputable def t17_0_1_0 : NCover := tree 0xca007e077f03bf81dfc0efc1df83c3077e0efc1dfb03bf077f40efc1dfb03bf077e0f0c01183bf077f40efc1dfd03c3077e0efc1df83bf077e0efe07f703f701f98017002f00fbc00b801307d60f9e07c60f7c1edac114c20fc0427002e004c084e005c009c0427002e004c2118109c00b8013003ec107e0227801700260427002e004c084e005c0098113c00b801364089610bc215aa111c088610fc21d84370219842f08570109c00b80130213801700270109c00b8013021380170026108c20f8023
theorem c17_0_1_0 : gSafe mask 38 38 t17_0_1_0 2331 6912 = true := by decide +kernel
noncomputable def t17_0_1_1_0_0 : NCover := tree 0xd03bf077f40efc1e183bf077e0efc1df83bf
theorem c17_0_1_1_0_0 : gSafe mask 38 38 t17_0_1_1_0_0 5787 41472 = true := by decide +kernel
noncomputable def t17_0_1_1_0_1 : NCover := tree 0x2ac8050c00b813f02760fed00a18017027e04ee4026e005c099812f4097804dc00b813307f600ed005680374019ca100c056e005c1ffa84074205840f420d8105c00b84135420d8105c00b841394207840b080e03f3002e005c1fba100c056e005c1ff83fb
theorem c17_0_1_1_0_1 : gSafe mask 38 38 t17_0_1_1_0_1 19611 41472 = true := by decide +kernel
noncomputable def t17_0_1_1_0_2 : NCover := tree 0x54015a803395020b80170826106d080e840f08168403015b801707ff0109c00b8013021380170026c108c084e005c0098109c00b80138084e005c00984230213801700270457083e107c01bb003b0077041f007600ee083ea04bc026e005c099a04ec0286005c09fc0427002e004e0213801700260427002e004c2118109c00b8013
theorem c17_0_1_1_0_2 : gSafe mask 38 38 t17_0_1_1_0_2 33435 41472 = true := by decide +kernel
noncomputable def t17_0_1_1_0 : NCover := .three t17_0_1_1_0_0 t17_0_1_1_0_1 t17_0_1_1_0_2
theorem c17_0_1_1_0 : gSafe mask 38 38 t17_0_1_1_0 5787 13824 = true := triple c17_0_1_1_0_0 c17_0_1_1_0_1 c17_0_1_1_0_2
noncomputable def t17_0_1_1_1 : NCover := tree 0xc00fc01f803f
theorem c17_0_1_1_1 : gSafe mask 38 38 t17_0_1_1_1 12699 13824 = true := by decide +kernel
noncomputable def t17_0_1_1 : NCover := .two t17_0_1_1_0 t17_0_1_1_1
theorem c17_0_1_1 : gSafe mask 38 38 t17_0_1_1 5787 6912 = true := pair c17_0_1_1_0 c17_0_1_1_1
noncomputable def t17_0_1 : NCover := .two t17_0_1_0 t17_0_1_1
theorem c17_0_1 : gSafe mask 38 38 t17_0_1 2331 3456 = true := pair c17_0_1_0 c17_0_1_1
noncomputable def t17_0 : NCover := .two t17_0_0 t17_0_1
theorem c17_0 : gSafe mask 38 38 t17_0 603 1728 = true := pair c17_0_0 c17_0_1
noncomputable def t17_1 : NCover := tree 0x1655017f4117c1e583cb07960f2e5079e02dc05d841f8084e005c0098109c00b80138084e005c0098109c00b8013084680a3804fd009f013e108c04f809f013e026d0136a80bb405b83cf405fa0f2c067a027c051d03bf077f03bf404d83bf077e0efe81df83bf01e38017044e0efc1dfc01bc037806f
theorem c17_1 : gSafe mask 38 38 t17_1 1467 1728 = true := by decide +kernel
noncomputable def t17 : NCover := .two t17_0 t17_1
theorem c17 : gSafe mask 38 38 t17 603 864 = true := pair c17_0 c17_1
noncomputable def t74_0_0_0 : NCover := tree 0x55330713378e719ce38e719ce339c64cee26774738ce719ce339c6738c99b9967
theorem c74_0_0_0 : gSafe mask 38 38 t74_0_0_0 63 10368 = true := by decide +kernel
noncomputable def t74_0_0_1_0 : NCover := tree 0xa658d6266e4cee39c71ce339c6738ce71ad1ce339c6738c99b933b32aec4cdc99dd1ce339c6738ce719ce354e818739c00b8017439ce005c00ba1cff09fe73ec39ce005c00ba9cf739e69cef539d7133b266e738c39ce005c00bc4cec99bc738e39c6738ce719ce3
theorem c74_0_0_1_0 : gSafe mask 38 38 t74_0_0_1_0 5247 20736 = true := by decide +kernel
noncomputable def t74_0_0_1_1 : NCover := tree 0xaa64fd327ea64fe3a0f13373a0f1d07266e4cde82119d073a0e741ce83993f327eb51ce339c6738ce719ce3266e4ceccd7994b
theorem c74_0_0_1_1 : gSafe mask 38 38 t74_0_0_1_1 15615 20736 = true := by decide +kernel
noncomputable def t74_0_0_1 : NCover := .two t74_0_0_1_0 t74_0_0_1_1
theorem c74_0_0_1 : gSafe mask 38 38 t74_0_0_1 5247 10368 = true := pair c74_0_0_1_0 c74_0_0_1_1
noncomputable def t74_0_0 : NCover := .two t74_0_0_0 t74_0_0_1
theorem c74_0_0 : gSafe mask 38 38 t74_0_0 63 5184 = true := pair c74_0_0_0 c74_0_0_1
noncomputable def t74_0_1 : NCover := tree 0x5555321e642d4c81a752d3a96751cc8198ff5553a8674fd3a7674dce99a1d2f3a5662fe266e738c99db41d27002e748c00d933b39c61d27002e748d3a3e092b002e746e3a2ea64ccc9799373a2e63ed653a26743ce87d1ce339c7133339c6738e82139ce353a1e744ce879ce339c6738e2676006e0037133b0036006c00da98f30e858017373663dcc1f991f
theorem c74_0_1 : gSafe mask 38 38 t74_0_1 2655 5184 = true := by decide +kernel
noncomputable def t74_0 : NCover := .two t74_0_0 t74_0_1
theorem c74_0 : gSafe mask 38 38 t74_0 63 2592 = true := pair c74_0_0 c74_0_1
noncomputable def t74_1_0 : NCover := tree 0x934f
theorem c74_1_0 : gSafe mask 38 38 t74_1_0 1359 5184 = true := by decide +kernel
noncomputable def t74_1_1_0_0 : NCover := tree 0xa9383652c56756c99dc9d634ead962b52c56756ceb19d5f53ab658ad266e506ea266e755c99bc4cdc22b9337266f133b899dc4cec99d933b26764cee3a9f1d4f3aa6108e3aa6753cea7938f
theorem c74_1_1_0_0 : gSafe mask 38 38 t74_1_1_0_0 3951 20736 = true := by decide +kernel
noncomputable def t74_1_1_0_1 : NCover := tree 0x1593ac69d634eb7aa5d3cba995e32bcf001ba00364cec00d801b00364cee84959337266f1337266f1337266f13373ad64cdc99bd1337266e115ceb1933b4eb3c0143002e500c0286005ca01c0143002e500c99b8457
theorem c74_1_1_0_1 : gSafe mask 38 38 t74_1_1_0_1 14319 20736 = true := by decide +kernel
noncomputable def t74_1_1_0 : NCover := .two t74_1_1_0_0 t74_1_1_0_1
theorem c74_1_1_0 : gSafe mask 38 38 t74_1_1_0 3951 10368 = true := pair c74_1_1_0_0 c74_1_1_0_1
noncomputable def t74_1_1_1 : NCover := tree 0x552c0e580d52d76c5b0cb6196c362d7e5afcb5fc4cdcb77933b2d6ea95f72be657ccafd935b
theorem c74_1_1_1 : gSafe mask 38 38 t74_1_1_1 9135 10368 = true := by decide +kernel
noncomputable def t74_1_1 : NCover := .two t74_1_1_0 t74_1_1_1
theorem c74_1_1 : gSafe mask 38 38 t74_1_1 3951 5184 = true := pair c74_1_1_0 c74_1_1_1
noncomputable def t74_1 : NCover := .two t74_1_0 t74_1_1
theorem c74_1 : gSafe mask 38 38 t74_1 1359 2592 = true := pair c74_1_0 c74_1_1
noncomputable def t74 : NCover := .two t74_0 t74_1
theorem c74 : gSafe mask 38 38 t74 63 1296 = true := pair c74_0 c74_1
noncomputable def t84_0_0 : NCover := tree 0x991f
theorem c84_0_0 : gSafe mask 38 38 t84_0_0 351 10368 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0_0_0 : NCover := tree 0x14c71aa62cd52b398db527fa047315eaa808d4aa661ad310eaa5134ac6a5174a36a55f4a9e98a7550e1780173836a717d0e359c6738c671bd54066a809d015a02f406eaa03b0e51a03f3936810ce3ba729c3946727ce4d9c2b54383e005ce0d9c230e1380173836705d500fa6dcd00d9867
theorem c84_0_1_0_0_0_0_0 : gSafe mask 38 38 t84_0_1_0_0_0_0_0 5535 331776 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0_0_1 : NCover := tree 0xb095bc00ba56b84ade005d2b5895bc00ba56ba4ae695dd2b9895bc00ba56b4ae6256f002e95ad550fe380033f867efcfdd9fcb4fe7a7f3d3f9e7f4d50fff8017002eaa1fe7085e7f8c3fd6000cc5f9fdf3fb69ffb4ffda7fdc3fe613fcff79fd74400e005c00b8800c00b8017
theorem c84_0_1_0_0_0_0_1 : gSafe mask 38 38 t84_0_1_0_0_0_0_1 171423 331776 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0_0 : NCover := .two t84_0_1_0_0_0_0_0 t84_0_1_0_0_0_0_1
theorem c84_0_1_0_0_0_0 : gSafe mask 38 38 t84_0_1_0_0_0_0 5535 165888 = true := pair c84_0_1_0_0_0_0_0 c84_0_1_0_0_0_0_1
noncomputable def t84_0_1_0_0_0_1 : NCover := tree 0x155564afe95fe4afe95fd2bfa7dfd2bd9f7b3eee9f8b0fdb80173f66984f4c23984b4c2b98534c919927
theorem c84_0_1_0_0_0_1 : gSafe mask 38 38 t84_0_1_0_0_0_1 88479 165888 = true := by decide +kernel
noncomputable def t84_0_1_0_0_0 : NCover := .two t84_0_1_0_0_0_0 t84_0_1_0_0_0_1
theorem c84_0_1_0_0_0 : gSafe mask 38 38 t84_0_1_0_0_0 5535 82944 = true := pair c84_0_1_0_0_0_0 c84_0_1_0_0_0_1
noncomputable def t84_0_1_0_0_1 : NCover := tree 0x2a2583002e6e6cc7998f7
theorem c84_0_1_0_0_1 : gSafe mask 38 38 t84_0_1_0_0_1 47007 82944 = true := by decide +kernel
noncomputable def t84_0_1_0_0 : NCover := .two t84_0_1_0_0_0 t84_0_1_0_0_1
theorem c84_0_1_0_0 : gSafe mask 38 38 t84_0_1_0_0 5535 41472 = true := pair c84_0_1_0_0_0 c84_0_1_0_0_1
noncomputable def t84_0_1_0_1 : NCover := tree 0x983f
theorem c84_0_1_0_1 : gSafe mask 38 38 t84_0_1_0_1 26271 41472 = true := by decide +kernel
noncomputable def t84_0_1_0 : NCover := .two t84_0_1_0_0 t84_0_1_0_1
theorem c84_0_1_0 : gSafe mask 38 38 t84_0_1_0 5535 20736 = true := pair c84_0_1_0_0 c84_0_1_0_1
noncomputable def t84_0_1_1 : NCover := tree 0x14c7daaa092b002e746ce8fa87dac00b9f673ede7dcd54e9d9d374e9f9d43449ee005d279a4fb43a5e74acc5fa9f5b4fa1a7d5d43e8e74acc5fa1f4b002e005c3e9e005c00b9f5354b26258f002e005d2c5a992f326664dd31fea643cc85c961d2c3d258792b9a5734b0e95cd2c3a587
theorem c84_0_1_1 : gSafe mask 38 38 t84_0_1_1 15903 20736 = true := by decide +kernel
noncomputable def t84_0_1 : NCover := .two t84_0_1_0 t84_0_1_1
theorem c84_0_1 : gSafe mask 38 38 t84_0_1 5535 10368 = true := pair c84_0_1_0 c84_0_1_1
noncomputable def t84_0 : NCover := .two t84_0_0 t84_0_1
theorem c84_0 : gSafe mask 38 38 t84_0 351 5184 = true := pair c84_0_0 c84_0_1
noncomputable def t84_1_0 : NCover := tree 0x2aa5a73296993f54c9fa64fd327f4968d2cfa59f12cd8017002e259b002e005cc9f993f52cb9963
theorem c84_1_0 : gSafe mask 38 38 t84_1_0 2943 10368 = true := by decide +kernel
noncomputable def t84_1_1_0_0_0 : NCover := tree 0x9983
theorem c84_1_1_0_0_0 : gSafe mask 38 38 t84_1_1_0_0_0 8127 82944 = true := by decide +kernel
noncomputable def t84_1_1_0_0_1_0 : NCover := tree 0x15550e7803bc00ba1d343ae872ccd3997f
theorem c84_1_1_0_0_1_0 : gSafe mask 38 38 t84_1_1_0_0_1_0 49599 165888 = true := by decide +kernel
noncomputable def t84_1_1_0_0_1_1_0 : NCover := tree 0x155a4c5ec2627002e005d311a62b93158989c00b80174c47261f4c37261713098017002e983e4bd6979d2f1d4976d2eba5d34b9e972d2e3a57392efa5df4bbec970d2e1a5c392dfa5bf4b7f1b17362e6c5d9526f9b234d93a60b49be937e4d97aa5b352d5a5af52dba5bb92f5d26071301a5ff4bf69b2f54b66a5ab4beea5bb4b6e97cc4bde005c00ba5e34d97aa5bb4b6ea5b352d7a5ab
theorem c84_1_1_0_0_1_1_0 : gSafe mask 38 38 t84_1_1_0_0_1_1_0 132543 331776 = true := by decide +kernel
noncomputable def t84_1_1_0_0_1_1_1 : NCover := tree 0xaa661d3316663ccc99997
theorem c84_1_1_0_0_1_1_1 : gSafe mask 38 38 t84_1_1_0_0_1_1_1 298431 331776 = true := by decide +kernel
noncomputable def t84_1_1_0_0_1_1 : NCover := .two t84_1_1_0_0_1_1_0 t84_1_1_0_0_1_1_1
theorem c84_1_1_0_0_1_1 : gSafe mask 38 38 t84_1_1_0_0_1_1 132543 165888 = true := pair c84_1_1_0_0_1_1_0 c84_1_1_0_0_1_1_1
noncomputable def t84_1_1_0_0_1 : NCover := .two t84_1_1_0_0_1_0 t84_1_1_0_0_1_1
theorem c84_1_1_0_0_1 : gSafe mask 38 38 t84_1_1_0_0_1 49599 82944 = true := pair c84_1_1_0_0_1_0 c84_1_1_0_0_1_1
noncomputable def t84_1_1_0_0 : NCover := .two t84_1_1_0_0_0 t84_1_1_0_0_1
theorem c84_1_1_0_0 : gSafe mask 38 38 t84_1_1_0_0 8127 41472 = true := pair c84_1_1_0_0_0 c84_1_1_0_0_1
noncomputable def t84_1_1_0_1 : NCover := tree 0x55319a9f374f9d9f373e7e9bff4e039c03
theorem c84_1_1_0_1 : gSafe mask 38 38 t84_1_1_0_1 28863 41472 = true := by decide +kernel
noncomputable def t84_1_1_0 : NCover := .two t84_1_1_0_0 t84_1_1_0_1
theorem c84_1_1_0 : gSafe mask 38 38 t84_1_1_0 8127 20736 = true := pair c84_1_1_0_0 c84_1_1_0_1
noncomputable def t84_1_1_1 : NCover := tree 0x9967
theorem c84_1_1_1 : gSafe mask 38 38 t84_1_1_1 18495 20736 = true := by decide +kernel
noncomputable def t84_1_1 : NCover := .two t84_1_1_0 t84_1_1_1
theorem c84_1_1 : gSafe mask 38 38 t84_1_1 8127 10368 = true := pair c84_1_1_0 c84_1_1_1
noncomputable def t84_1 : NCover := .two t84_1_0 t84_1_1
theorem c84_1 : gSafe mask 38 38 t84_1 2943 5184 = true := pair c84_1_0 c84_1_1
noncomputable def t84 : NCover := .two t84_0 t84_1
theorem c84 : gSafe mask 38 38 t84 351 2592 = true := pair c84_0 c84_1
noncomputable def t101_0 : NCover := tree 0x934f
theorem c101_0 : gSafe mask 38 38 t101_0 79 5184 = true := by decide +kernel
noncomputable def t101_1_0_0 : NCover := tree 0xb347
theorem c101_1_0_0 : gSafe mask 38 38 t101_1_0_0 2671 20736 = true := by decide +kernel
noncomputable def t101_1_0_1_0_0 : NCover := tree 0xd062f8317c18bc317b34f0c5e18bc317b34b
theorem c101_1_0_1_0_0 : gSafe mask 38 38 t101_1_0_1_0_0 13039 124416 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0_0 : NCover := tree 0xaaacf4d9e7aacf2d678ecf0d9dfaa33b7000ececd9dd8cedc003b3b3675eab3ab4399e005d9d3b3a36673f4ce7e99cfcce7d9cf8c5f673ece7d9cfb39f673ece7d9cface6d672eb39359c7b38b559c3b38366fecded9bbaab373566deb36b66ce8110c001b36366bf4cd6e66b7335b66b7335b66b7335b66b6317d9adb35b66b6cd6d9abb353
theorem c101_1_0_1_0_1_0_0 : gSafe mask 38 38 t101_1_0_1_0_1_0_0 54511 497664 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0_1 : NCover := tree 0x159f3cb3d74a9d953f52a7e54ed9ebcb3d74a9d953f52a7e54ed9ebd0cf7c00bb3db52a7654fd9ebacf5d2a7654fea67c6cf8e67c6cf8d4a9f953b67aecf8d9f1b3e319ef801767b6d33d799ebb3d718becf5d9ebb3d74a9f953b
theorem c101_1_0_1_0_1_0_1 : gSafe mask 38 38 t101_1_0_1_0_1_0_1 303343 497664 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1_0 : NCover := .two t101_1_0_1_0_1_0_0 t101_1_0_1_0_1_0_1
theorem c101_1_0_1_0_1_0 : gSafe mask 38 38 t101_1_0_1_0_1_0 54511 248832 = true := pair c101_1_0_1_0_1_0_0 c101_1_0_1_0_1_0_1
noncomputable def t101_1_0_1_0_1_1 : NCover := tree 0x5a567de552d9f7acfbd67de552e94aa5b3ef67df2cfbd67de552d4aa5b3ef67df0c5f18be317d59f7954b67deb3ef4aa5b3ef67e6b3ef59f7954b94aa5b3ef67deb3ef4aa5b3ef567de552d9f7b3eb
theorem c101_1_0_1_0_1_1 : gSafe mask 38 38 t101_1_0_1_0_1_1 178927 248832 = true := by decide +kernel
noncomputable def t101_1_0_1_0_1 : NCover := .two t101_1_0_1_0_1_0 t101_1_0_1_0_1_1
theorem c101_1_0_1_0_1 : gSafe mask 38 38 t101_1_0_1_0_1 54511 124416 = true := pair c101_1_0_1_0_1_0 c101_1_0_1_0_1_1
noncomputable def t101_1_0_1_0_2 : NCover := tree 0x15667ef33f718c6cfde67ef33fb67eecfdd9fbb3e7699fbb3f718c733f767ef33f767eecfed9fbacddd59fbacf4d9ffab37b670f4cfdd9fb8c6367ef33f799fbb3fb67eecfdd67d6a552d9f7b3ef
theorem c101_1_0_1_0_2 : gSafe mask 38 38 t101_1_0_1_0_2 95983 124416 = true := by decide +kernel
noncomputable def t101_1_0_1_0 : NCover := .three t101_1_0_1_0_0 t101_1_0_1_0_1 t101_1_0_1_0_2
theorem c101_1_0_1_0 : gSafe mask 38 38 t101_1_0_1_0 13039 41472 = true := triple c101_1_0_1_0_0 c101_1_0_1_0_1 c101_1_0_1_0_2
noncomputable def t101_1_0_1_1 : NCover := tree 0xcb4035a52e665cdda038050c00b940300a1801728060143002e500e00a1801728060143002e500e80286005ca018050c00b940380286005ca01c0143002e500c62f8050c00b940300a180172806cfcc0286005ca01a538ca6fa4edc9ddc18bd9a5c18bc317c18bc317ccd3c317862f5a01a93bb276e8050c00b94034a6f94e3
theorem c101_1_0_1_1 : gSafe mask 38 38 t101_1_0_1_1 33775 41472 = true := by decide +kernel
noncomputable def t101_1_0_1 : NCover := .two t101_1_0_1_0 t101_1_0_1_1
theorem c101_1_0_1 : gSafe mask 38 38 t101_1_0_1 13039 20736 = true := pair c101_1_0_1_0 c101_1_0_1_1
noncomputable def t101_1_0 : NCover := .two t101_1_0_0 t101_1_0_1
theorem c101_1_0 : gSafe mask 38 38 t101_1_0 2671 10368 = true := pair c101_1_0_0 c101_1_0_1
noncomputable def t101_1_1 : NCover := tree 0x55a05a580cb03935b
theorem c101_1_1 : gSafe mask 38 38 t101_1_1 7855 10368 = true := by decide +kernel
noncomputable def t101_1 : NCover := .two t101_1_0 t101_1_1
theorem c101_1 : gSafe mask 38 38 t101_1 2671 5184 = true := pair c101_1_0 c101_1_1
noncomputable def t101 : NCover := .two t101_0 t101_1
theorem c101 : gSafe mask 38 38 t101 79 2592 = true := pair c101_0 c101_1
noncomputable def t87_0 : NCover := tree 0x991f
theorem c87_0 : gSafe mask 38 38 t87_0 3807 10368 = true := by decide +kernel
noncomputable def t87_1_0 : NCover := tree 0x5531ff44bbe897792ef4cd64bbc97792ef25df12ef931b92ef25de4bbd6897792ef326e4bbcc9bc9933325f264bcc9992ef25de4bbe25df12ef25df12ef25de98de25df12ef25df12ef25de99ac97798fb
theorem c87_1_0 : gSafe mask 38 38 t87_1_0 8991 20736 = true := by decide +kernel
noncomputable def t87_1_1_0 : NCover := tree 0xaa9923324ea614cc2bd12ef8977a63725de4bbe25de4bbe25de4bbe4d064bbc97792ef625df12efa25de9a0c97792ef25de4bbe25df263725de4bbc977d44bbc977a63725de4bbc977c4bbc977c4bbe25de4bbd34192ef5631ee4bbe31ee4bbc977a67f54cf699dd5339a66f897798f7897792ef31eea1d0b002e6e6cc7598f3
theorem c87_1_1_0 : gSafe mask 38 38 t87_1_1_0 19359 41472 = true := by decide +kernel
noncomputable def t87_1_1_1_0 : NCover := tree 0x2ac4bbe25de60fc977983f8c1f92ef897792ef307eb44bbcc1f92ef25de60fe307f12ef25de60fc977c4bbe307e4bbc977983f58c1f92ef8977983f25df460fc97792ef307e4bbd58977c4bbcc1f92ef307f183f25df12ef25de60fe8977983f25de4bbcc1fc60fc977c60fc97792ef
theorem c87_1_1_1_0 : gSafe mask 38 38 t87_1_1_1_0 40095 82944 = true := by decide +kernel
noncomputable def t87_1_1_1_1 : NCover := tree 0x554d269a3d8977c60fc97792ef307f183f25df12ef307e4bbd5a307e4bbc97792ef307f183f8977983f25de4bbd8977983f8c1f92ef25df44bbc977983f25de60fd5345a9a1e307e4bbe307e4bbc977d12ef25de60fcc1f92ef
theorem c87_1_1_1_1 : gSafe mask 38 38 t87_1_1_1_1 81567 82944 = true := by decide +kernel
noncomputable def t87_1_1_1 : NCover := .two t87_1_1_1_0 t87_1_1_1_1
theorem c87_1_1_1 : gSafe mask 38 38 t87_1_1_1 40095 41472 = true := pair c87_1_1_1_0 c87_1_1_1_1
noncomputable def t87_1_1 : NCover := .two t87_1_1_0 t87_1_1_1
theorem c87_1_1 : gSafe mask 38 38 t87_1_1 19359 20736 = true := pair c87_1_1_0 c87_1_1_1
noncomputable def t87_1 : NCover := .two t87_1_0 t87_1_1
theorem c87_1 : gSafe mask 38 38 t87_1 8991 10368 = true := pair c87_1_0 c87_1_1
noncomputable def t87 : NCover := .two t87_0 t87_1
theorem c87 : gSafe mask 38 38 t87 3807 5184 = true := pair c87_0 c87_1
noncomputable def t55_0 : NCover := tree 0x934f
theorem c55_0 : gSafe mask 38 38 t55_0 15 5184 = true := by decide +kernel
noncomputable def t55_1_0 : NCover := tree 0x1626b64d6c9add135f89b19277893b927726c64d7ea09b5801726ce136b002e4d9ea09b5801726ce4dde09b5801726ce4ddc9bb84dac00b936709b5801726ce4dcc26d6005c9b384dac00b936724f7136f09b5801726ce136b002e4d9c26d6005c9b3d135326a64d4c9a9c4d4e26a64d4e26a64d5c9a99353
theorem c55_1_0 : gSafe mask 38 38 t55_1_0 2607 10368 = true := by decide +kernel
noncomputable def t55_1_1_0 : NCover := tree 0x649c7a4e0d5283e506d282e941326a713534a07a502e26a64d4c9a9c4d4c9a9d135726a64d4c9a993539689b1936326c64d8c9b19383271e938f284e9423271e938fa26f7137b89c5937b270e4dec9bda4e0e89bf936f26de4dbc9bfc4dec9bd927b
theorem c55_1_1_0 : gSafe mask 38 38 t55_1_1_0 7791 20736 = true := by decide +kernel
noncomputable def t55_1_1_1_0 : NCover := tree 0xac501e26a60143002e500c9a9935389a9c4d4c9a993ff27fead135326a64d4c9a993fb49fb84fcc00b93ef27bea4fae26a7135327ce4d4c9f3d135326a64d4c9f19353
theorem c55_1_1_1_0 : gSafe mask 38 38 t55_1_1_1_0 18159 62208 = true := by decide +kernel
noncomputable def t55_1_1_1_1 : NCover := tree 0x16279f13cf26df136f26de4f3e24f64f3e527be93db27ae4f4c9e793cfa6279713c727964f1c9e3939749e1a93b309d780172756939f09d38017274649ed49dfc4e5c9cba4eec9dba93b309d78017275684e9c00b93a3273f3136f26df136f26de4e6c9cba4e5e26df136f26df44dbc9c9936f26de4dbc9b7936f
theorem c55_1_1_1_1 : gSafe mask 38 38 t55_1_1_1_1 38895 62208 = true := by decide +kernel
noncomputable def t55_1_1_1_2 : NCover := tree 0x19928570514c00b801700a1801728061453002e005c28a6005c00b8514c00b8017828a6005c00b8514c00b80170a298017002ea144f2896511d552886943f287650dc2866000ca1793d727be942b00a180172806c49dc9b1b127724ee0143002e500c9b1c4d8c93b9363
theorem c55_1_1_1_2 : gSafe mask 38 38 t55_1_1_1_2 59631 62208 = true := by decide +kernel
noncomputable def t55_1_1_1 : NCover := .three t55_1_1_1_0 t55_1_1_1_1 t55_1_1_1_2
theorem c55_1_1_1 : gSafe mask 38 38 t55_1_1_1 18159 20736 = true := triple c55_1_1_1_0 c55_1_1_1_1 c55_1_1_1_2
noncomputable def t55_1_1 : NCover := .two t55_1_1_0 t55_1_1_1
theorem c55_1_1 : gSafe mask 38 38 t55_1_1 7791 10368 = true := pair c55_1_1_0 c55_1_1_1
noncomputable def t55_1 : NCover := .two t55_1_0 t55_1_1
theorem c55_1 : gSafe mask 38 38 t55_1 2607 5184 = true := pair c55_1_0 c55_1_1
noncomputable def t55 : NCover := .two t55_0 t55_1
theorem c55 : gSafe mask 38 38 t55 15 2592 = true := pair c55_0 c55_1
noncomputable def t89_0 : NCover := tree 0xc4d3c9a7934f
theorem c89_0 : gSafe mask 38 38 t89_0 783 1728 = true := by decide +kernel
noncomputable def t89_1_0_0_0_0 : NCover := tree 0x65a27064bbc97792ef2706c4e0c977c4e0c97792ef4f169e1c9c19383
theorem c89_1_0_0_0_0 : gSafe mask 38 38 t89_1_0_0_0_0 1647 27648 = true := by decide +kernel
noncomputable def t89_1_0_0_0_1 : NCover := tree 0x5a84d3e005c00ba75f84d46005c00ba75f93afa6a793afaa75f4ec69d7d3afa75b93aba757138d8017002eac4bbe25de4bbc97792ef44ede005d3b5946f4c01a526d2946527c977ad277f4bd6978d3bdc9ddd2b9a7730b5380172d46a946f13b780174ed6a17ab002e5e9cb3da9483290e520d52946527ca4d980394a0daa515ca2d945f28c6962b3ab6a9d5b282658ad28369463528b6515ca2fc9e0d3c192ef
theorem c89_1_0_0_0_1 : gSafe mask 38 38 t89_1_0_0_0_1 15471 27648 = true := by decide +kernel
noncomputable def t89_1_0_0_0 : NCover := .two t89_1_0_0_0_0 t89_1_0_0_0_1
theorem c89_1_0_0_0 : gSafe mask 38 38 t89_1_0_0_0 1647 13824 = true := pair c89_1_0_0_0_0 c89_1_0_0_0_1
noncomputable def t89_1_0_0_1 : NCover := tree 0xc4e3c9c7938f
theorem c89_1_0_0_1 : gSafe mask 38 38 t89_1_0_0_1 8559 13824 = true := by decide +kernel
noncomputable def t89_1_0_0 : NCover := .two t89_1_0_0_0 t89_1_0_0_1
theorem c89_1_0_0 : gSafe mask 38 38 t89_1_0_0 1647 6912 = true := pair c89_1_0_0_0 c89_1_0_0_1
noncomputable def t89_1_0_1 : NCover := tree 0x5a4ecf27674ece269f002e005d3b3ac4bbd3b3a767625de9d9c977a569e25de4bbd3b3ac9d9c97792ef8ed7a76725df12ef4ece76ad3b3b1d673acea961f2c464e7d4b09c13af002e4eac275e005c9d5c271b002e005c275e005c9d584ebc00b93ab27670050c00b940300a180172806a4edc9ddc0143002e500c977c0143002e500c97792ef
theorem c89_1_0_1 : gSafe mask 38 38 t89_1_0_1 5103 6912 = true := by decide +kernel
noncomputable def t89_1_0 : NCover := .two t89_1_0_0 t89_1_0_1
theorem c89_1_0 : gSafe mask 38 38 t89_1_0 1647 3456 = true := pair c89_1_0_0 c89_1_0_1
noncomputable def t89_1_1 : NCover := tree 0xd12ef54b03960352bf69d4d2d6ec9e3c97792ef2d764d6d26b6a580cb03a9e3d2bf7275325de4bbd5552dde5afcb6196bb2d6ed275393a9a75393a9a75352be657dcaf9a7534ea69d4cafda580cb03935b49adaa57ed3a9a96bb58b5fc5afcb5f96bf2d7f16ef2ddf16ef134f8017002e5bbe8b6196c32d865b0cb6196b74b039603
theorem c89_1_1 : gSafe mask 38 38 t89_1_1 3375 3456 = true := by decide +kernel
noncomputable def t89_1 : NCover := .two t89_1_0 t89_1_1
theorem c89_1 : gSafe mask 38 38 t89_1 1647 1728 = true := pair c89_1_0 c89_1_1
noncomputable def t89 : NCover := .two t89_0 t89_1
theorem c89 : gSafe mask 38 38 t89 783 864 = true := pair c89_0 c89_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t62_0_0_0_0 : NCover := tree 0x983f
theorem c62_0_0_0_0 : gSafe mask 38 38 t62_0_0_0_0 159 41472 = true := by decide +kernel
noncomputable def t62_0_0_0_1_0 : NCover := tree 0x2a639d31c6ad0288c00b80170bfd8017002e0a1f002e005cc6fad061ec00b80170c3f95332a5e61dc3106005c00b97ef31b6a98d75531a6633cc6598c70c618003317e62ecc5b98b3315eb517ef0c558017002e5fbd8c3b861fca99952f0c3d8017002e629c3106005c00bb0288c00b8017050f8017002e17fb002e005cc5398a355313e626d4c4b98930c4780173116621e83106005c00bc187f2a6654bc30f6005c00b98772fde61cd81446005c00b85fec00b8017050f8017002ec0a1f002e005c2ff6005c00b986f30d698670c31801730be818bc00b985b530ae614d4c27a612cc239843
theorem c62_0_0_0_1_0 : gSafe mask 38 38 t62_0_0_0_1_0 20895 82944 = true := by decide +kernel
noncomputable def t62_0_0_0_1_1 : NCover := tree 0x531ee98f34c7798eb
theorem c62_0_0_0_1_1 : gSafe mask 38 38 t62_0_0_0_1_1 62367 82944 = true := by decide +kernel
noncomputable def t62_0_0_0_1 : NCover := .two t62_0_0_0_1_0 t62_0_0_0_1_1
theorem c62_0_0_0_1 : gSafe mask 38 38 t62_0_0_0_1 20895 41472 = true := pair c62_0_0_0_1_0 c62_0_0_0_1_1
noncomputable def t62_0_0_0 : NCover := .two t62_0_0_0_0 t62_0_0_0_1
theorem c62_0_0_0 : gSafe mask 38 38 t62_0_0_0 159 20736 = true := pair c62_0_0_0_0 c62_0_0_0_1
noncomputable def t62_0_0_1 : NCover := tree 0x1550c8d8017322e641cc89aa643cc85a9903320e640cc7f98fb
theorem c62_0_0_1 : gSafe mask 38 38 t62_0_0_1 10527 20736 = true := by decide +kernel
noncomputable def t62_0_0 : NCover := .two t62_0_0_0 t62_0_0_1
theorem c62_0_0 : gSafe mask 38 38 t62_0_0 159 10368 = true := pair c62_0_0_0 c62_0_0_1
noncomputable def t62_0_1_0 : NCover := tree 0x298fb6250f1287250ea64dd326664be89439287306e4a1c94392874c7fc4a1c943c4a1e250f1287306e4a1c9439287
theorem c62_0_1_0 : gSafe mask 38 38 t62_0_1_0 3615 20736 = true := by decide +kernel
noncomputable def t62_0_1_1 : NCover := tree 0x1554c71b5128789439837250e4a1c94392878943c4a1c9439287250e64ee327712878943928789439287306e4a1e250e4a1e250e4a1c94398e754c299857a89439287250e4a1c943d460dc9439287250e4a1c9439287327699273246a98ef31d663ccc7b983f
theorem c62_0_1_1 : gSafe mask 38 38 t62_0_1_1 13983 20736 = true := by decide +kernel
noncomputable def t62_0_1 : NCover := .two t62_0_1_0 t62_0_1_1
theorem c62_0_1 : gSafe mask 38 38 t62_0_1 3615 10368 = true := pair c62_0_1_0 c62_0_1_1
noncomputable def t62_0_2 : NCover := tree 0x345eccbd9c5eccbd9c5eccbd9c64acbd997b35307ea63de2f7e5eccbd9ab17b32f7e5ecd30ae614d324e648d4c71b17bf2f665ecd8bd997b32f7f17bf2f665eccc73a63ecbd997b3
theorem c62_0_2 : gSafe mask 38 38 t62_0_2 7071 10368 = true := by decide +kernel
noncomputable def t62_0 : NCover := .three t62_0_0 t62_0_1 t62_0_2
theorem c62_0 : gSafe mask 38 38 t62_0 159 3456 = true := triple c62_0_0 c62_0_1 c62_0_2
noncomputable def t62_1 : NCover := tree 0xc647cc8f991f
theorem c62_1 : gSafe mask 38 38 t62_1 1887 3456 = true := by decide +kernel
noncomputable def t62 : NCover := .two t62_0 t62_1
theorem c62 : gSafe mask 38 38 t62 159 1728 = true := pair c62_0 c62_1
noncomputable def t123_0 : NCover := tree 0x934f
theorem c123_0 : gSafe mask 38 38 t123_0 1231 5184 = true := by decide +kernel
noncomputable def t123_1_0_0_0 : NCover := tree 0x556897f12fd4b999737897694e329be93b72776d00d567ceab12dca1f94438966953b2a7f512be251c4a7a255c4a7894f129d67d6a569d47e1e005df8595a35a893f127e24fd127e8947128e24fc4a3893e565e24da552da892f125e24bc497892ea5f6cbeb957f
theorem c123_1_0_0_0 : gSafe mask 38 38 t123_1_0_0_0 3823 62208 = true := by decide +kernel
noncomputable def t123_1_0_0_1 : NCover := tree 0xd44ffa27fd13fe285c4ff89ff13fe89ff13fe89ff141e27fd13fe89ff13fe281c4ff
theorem c123_1_0_0_1 : gSafe mask 38 38 t123_1_0_0_1 24559 62208 = true := by decide +kernel
noncomputable def t123_1_0_0_2_0 : NCover := tree 0x3544d789af44df89af135e89af5135e26bc4db89af135e26bc4d76271aa94df29c712fd27764edda01d5132ea265d132e265d132e265c4d38997132e265c4cb8997132e265d5132e265c4cf8997132e265c4cb
theorem c123_1_0_0_2_0 : gSafe mask 38 38 t123_1_0_0_2_0 45295 186624 = true := by decide +kernel
noncomputable def t123_1_0_0_2_1 : NCover := tree 0xd130e8987130ea263c4c38987130e261d130e261d44c38987130e261c4c3
theorem c123_1_0_0_2_1 : gSafe mask 38 38 t123_1_0_0_2_1 107503 186624 = true := by decide +kernel
noncomputable def t123_1_0_0_2_2 : NCover := tree 0x55a01ad12fe25fd13ae275d13ae27dc4eb4a7194df49dd93b75a89d713ae89d713ae27bd13ae275d13ae275c4eba275d13ae279c4eb89d6a953f2a76d12cea277c4eb89d713ae275c4b34a21b139ca1fb3e759f5aaa5f5cbed957f892e552d52b463f0f002efc2e24f95a7
theorem c123_1_0_0_2_2 : gSafe mask 38 38 t123_1_0_0_2_2 169711 186624 = true := by decide +kernel
noncomputable def t123_1_0_0_2 : NCover := .three t123_1_0_0_2_0 t123_1_0_0_2_1 t123_1_0_0_2_2
theorem c123_1_0_0_2 : gSafe mask 38 38 t123_1_0_0_2 45295 62208 = true := triple c123_1_0_0_2_0 c123_1_0_0_2_1 c123_1_0_0_2_2
noncomputable def t123_1_0_0 : NCover := .three t123_1_0_0_0 t123_1_0_0_1 t123_1_0_0_2
theorem c123_1_0_0 : gSafe mask 38 38 t123_1_0_0 3823 20736 = true := triple c123_1_0_0_0 c123_1_0_0_1 c123_1_0_0_2
noncomputable def t123_1_0_1 : NCover := tree 0xccd1d9a3d3347668ecd1d9a3b347
theorem c123_1_0_1 : gSafe mask 38 38 t123_1_0_1 14191 20736 = true := by decide +kernel
noncomputable def t123_1_0 : NCover := .two t123_1_0_0 t123_1_0_1
theorem c123_1_0 : gSafe mask 38 38 t123_1_0 3823 10368 = true := pair c123_1_0_0 c123_1_0_1
noncomputable def t123_1_1 : NCover := tree 0x526b6b40b4b019607
theorem c123_1_1 : gSafe mask 38 38 t123_1_1 9007 10368 = true := by decide +kernel
noncomputable def t123_1 : NCover := .two t123_1_0 t123_1_1
theorem c123_1 : gSafe mask 38 38 t123_1 3823 5184 = true := pair c123_1_0 c123_1_1
noncomputable def t123 : NCover := .two t123_0 t123_1
theorem c123 : gSafe mask 38 38 t123 1231 2592 = true := pair c123_0 c123_1
noncomputable def t66_0_0_0 : NCover := tree 0xab2c641e320e641c93d9907320f449ecdb79b6f36de6dbcc8999134c9ba64ccc97a63fea36b649ec9e39b5b26de6d6c9a998fb
theorem c66_0_0_0 : gSafe mask 38 38 t66_0_0_0 1311 20736 = true := by decide +kernel
noncomputable def t66_0_0_1 : NCover := tree 0x2983f54c79a63bcc7598f754c919927530a6615d8c219843a3086610c93d98433086984f4c259847531c6aa9b7736e71b638db19b638db19b6324f66d8cc33c6d8e36c66d8e24f66d8cdb19b6358db3c6d9cdb3c49ecdb39b6736ce62ccc57c639cc73d18e731ce49ecc7398e7
theorem c66_0_0_1 : gSafe mask 38 38 t66_0_0_1 11679 20736 = true := by decide +kernel
noncomputable def t66_0_0 : NCover := .two t66_0_0_0 t66_0_0_1
theorem c66_0_0 : gSafe mask 38 38 t66_0_0 1311 10368 = true := pair c66_0_0_0 c66_0_0_1
noncomputable def t66_0_1 : NCover := tree 0x991f
theorem c66_0_1 : gSafe mask 38 38 t66_0_1 6495 10368 = true := by decide +kernel
noncomputable def t66_0 : NCover := .two t66_0_0 t66_0_1
theorem c66_0 : gSafe mask 38 38 t66_0 1311 5184 = true := pair c66_0_0 c66_0_1
noncomputable def t66_1_0 : NCover := tree 0x15932f61973002e65bc9a9c4dbe432e6005ccb7997b24f64f1d32f61973002e65bd6a24f64f1cdc19b7f26de6dec9a9a65fd334e66accc19967
theorem c66_1_0 : gSafe mask 38 38 t66_1_0 3903 10368 = true := by decide +kernel
noncomputable def t66_1_1 : NCover := tree 0xaac6d4e893d9b5336a66d4cda99b53335e652d327ea64fd54c9fa9a13327e64fcc9f993f327e64fd568dab9b8736ae6d5cdabac6d5e36ae6e1cdab9b575354e6d5e36ae6d5e36ae6d5cdc3d1b57370e6d5cdab9b5758dabc6d5cdab9b8736ae655da370e6d5cdab9b5736ae6d5e36af1b5736ae6e1cdab9963
theorem c66_1_1 : gSafe mask 38 38 t66_1_1 9087 10368 = true := by decide +kernel
noncomputable def t66_1 : NCover := .two t66_1_0 t66_1_1
theorem c66_1 : gSafe mask 38 38 t66_1 3903 5184 = true := pair c66_1_0 c66_1_1
noncomputable def t66 : NCover := .two t66_0 t66_1
theorem c66 : gSafe mask 38 38 t66 1311 2592 = true := pair c66_0 c66_1
noncomputable def t34_0 : NCover := tree 0x8463
theorem c34_0 : gSafe mask 38 38 t34_0 43 864 = true := by decide +kernel
noncomputable def t34_1_0 : NCover := tree 0xad40b3b002e004c5a18b4316862d0e85a1c2d0c5a1c2d0c5a18b9b16862d0c5a18b436007e00fc01fd0b47168e2e5c5a3c2e5c5a38b476a167e2cfe05cf8017076e2cfc59f8b3f167f0b3f167f0b3f167e0b3b002e004e17262cfc59fc01ac035806b
theorem c34_1_0 : gSafe mask 38 38 t34_1_0 475 1728 = true := by decide +kernel
noncomputable def t34_1_1_0 : NCover := tree 0xc01bc037806f
theorem c34_1_1_0 : gSafe mask 38 38 t34_1_1_0 1339 3456 = true := by decide +kernel
noncomputable def t34_1_1_1_0_0 : NCover := tree 0x2d50b87170e0b7b002e089c5c58b8785c18b7f05bd8017044e0b7b002e089e16ee2dde16ee2ddc5bbd42dbc5b7c2dbc5b7c2dbe16df0b6f16de2dcc5b78b6f85b78b6b16de2dad45ab82d9c5b18b5f405f8b5b516b602fd16ae80b745a98b4f40518b4b
theorem c34_1_1_1_0_0 : gSafe mask 38 38 t34_1_1_1_0_0 3067 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0_1 : NCover := tree 0xd02ecc5d78bab05d98baf175702ecc5d78bab45d1a2d2c0518bbba05d98baf17562edc5dbd0b9b176e2edc5db8bb705d98baf175702ecc5d78bab05d98baf17570ba705d98baf17570ba7174ea028c5a58ba3
theorem c34_1_1_1_0_1 : gSafe mask 38 38 t34_1_1_1_0_1 9979 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0_2 : NCover := tree 0xab0b5716ae2d5da45a98b4f45a78b5385c7a2d3c5a9a2d4c5a7a2d3c5a9a2d4c5a7c02dc05b80b76017e02fc05fc2d6c5adc2d6e171e2d6c5ad8b5b616962d2c5a5c028c05180a3
theorem c34_1_1_1_0_2 : gSafe mask 38 38 t34_1_1_1_0_2 16891 20736 = true := by decide +kernel
noncomputable def t34_1_1_1_0 : NCover := .three t34_1_1_1_0_0 t34_1_1_1_0_1 t34_1_1_1_0_2
theorem c34_1_1_1_0 : gSafe mask 38 38 t34_1_1_1_0 3067 6912 = true := triple c34_1_1_1_0_0 c34_1_1_1_0_1 c34_1_1_1_0_2
noncomputable def t34_1_1_1_1 : NCover := tree 0xc026c04dc026c04d809b
theorem c34_1_1_1_1 : gSafe mask 38 38 t34_1_1_1_1 6523 6912 = true := by decide +kernel
noncomputable def t34_1_1_1 : NCover := .two t34_1_1_1_0 t34_1_1_1_1
theorem c34_1_1_1 : gSafe mask 38 38 t34_1_1_1 3067 3456 = true := pair c34_1_1_1_0 c34_1_1_1_1
noncomputable def t34_1_1 : NCover := .two t34_1_1_0 t34_1_1_1
theorem c34_1_1 : gSafe mask 38 38 t34_1_1 1339 1728 = true := pair c34_1_1_0 c34_1_1_1
noncomputable def t34_1 : NCover := .two t34_1_0 t34_1_1
theorem c34_1 : gSafe mask 38 38 t34_1 475 864 = true := pair c34_1_0 c34_1_1
noncomputable def t34 : NCover := .two t34_0 t34_1
theorem c34 : gSafe mask 38 38 t34 43 432 = true := pair c34_0 c34_1
noncomputable def t91_0_0_0_0 : NCover := tree 0x80ef
theorem c91_0_0_0_0 : gSafe mask 38 38 t91_0_0_0_0 111 10368 = true := by decide +kernel
noncomputable def t91_0_0_0_1_0 : NCover := tree 0x80ef
theorem c91_0_0_0_1_0 : gSafe mask 38 38 t91_0_0_0_1_0 3567 31104 = true := by decide +kernel
noncomputable def t91_0_0_0_1_1 : NCover := tree 0x80ef
theorem c91_0_0_0_1_1 : gSafe mask 38 38 t91_0_0_0_1_1 13935 31104 = true := by decide +kernel
noncomputable def t91_0_0_0_1_2_0_0 : NCover := tree 0xab00ef01df403bd3c980ef01de03bd4a9d953f8077c03bc077c03bc077a79301df00ef01df00ef01df279301de03bda01de03be01de9e4c07780ef01deb00ef807780ef93c980ef01de03bcad3d49e4c07780ef01de03bc07780ef
theorem c91_0_0_0_1_2_0_0 : gSafe mask 38 38 t91_0_0_0_1_2_0_0 24303 124416 = true := by decide +kernel
noncomputable def t91_0_0_0_1_2_0_1 : NCover := tree 0x2b403be01de9e4c07780ef01de03bd276e4eed52c3e588c9cfa4ecd2c26a585cb0dc03be01de03be01de03bd3c980ef
theorem c91_0_0_0_1_2_0_1 : gSafe mask 38 38 t91_0_0_0_1_2_0_1 86511 124416 = true := by decide +kernel
noncomputable def t91_0_0_0_1_2_0 : NCover := .two t91_0_0_0_1_2_0_0 t91_0_0_0_1_2_0_1
theorem c91_0_0_0_1_2_0 : gSafe mask 38 38 t91_0_0_0_1_2_0 24303 62208 = true := pair c91_0_0_0_1_2_0_0 c91_0_0_0_1_2_0_1
noncomputable def t91_0_0_0_1_2_1 : NCover := tree 0xc03bc077d279301de03bc07780ef
theorem c91_0_0_0_1_2_1 : gSafe mask 38 38 t91_0_0_0_1_2_1 55407 62208 = true := by decide +kernel
noncomputable def t91_0_0_0_1_2 : NCover := .two t91_0_0_0_1_2_0 t91_0_0_0_1_2_1
theorem c91_0_0_0_1_2 : gSafe mask 38 38 t91_0_0_0_1_2 24303 31104 = true := pair c91_0_0_0_1_2_0 c91_0_0_0_1_2_1
noncomputable def t91_0_0_0_1 : NCover := .three t91_0_0_0_1_0 t91_0_0_0_1_1 t91_0_0_0_1_2
theorem c91_0_0_0_1 : gSafe mask 38 38 t91_0_0_0_1 3567 10368 = true := triple c91_0_0_0_1_0 c91_0_0_0_1_1 c91_0_0_0_1_2
noncomputable def t91_0_0_0_2 : NCover := tree 0x80ef
theorem c91_0_0_0_2 : gSafe mask 38 38 t91_0_0_0_2 7023 10368 = true := by decide +kernel
noncomputable def t91_0_0_0 : NCover := .three t91_0_0_0_0 t91_0_0_0_1 t91_0_0_0_2
theorem c91_0_0_0 : gSafe mask 38 38 t91_0_0_0 111 3456 = true := triple c91_0_0_0_0 c91_0_0_0_1 c91_0_0_0_2
noncomputable def t91_0_0_1 : NCover := tree 0x5a26b64d6c9ad935b26b700ef807780ef52c0e580d4afda57cd2be657de01de03be01de03be4f2603bc07780ef
theorem c91_0_0_1 : gSafe mask 38 38 t91_0_0_1 1839 3456 = true := by decide +kernel
noncomputable def t91_0_0 : NCover := .two t91_0_0_0 t91_0_0_1
theorem c91_0_0 : gSafe mask 38 38 t91_0_0 111 1728 = true := pair c91_0_0_0 c91_0_0_1
noncomputable def t91_0_1 : NCover := tree 0xc4d3c9a7934f
theorem c91_0_1 : gSafe mask 38 38 t91_0_1 975 1728 = true := by decide +kernel
noncomputable def t91_0 : NCover := .two t91_0_0 t91_0_1
theorem c91_0 : gSafe mask 38 38 t91_0 111 864 = true := pair c91_0_0 c91_0_1
noncomputable def t91_1 : NCover := tree 0x5501de4d6c077934f
theorem c91_1 : gSafe mask 38 38 t91_1 399 864 = true := by decide +kernel
noncomputable def t91_2 : NCover := tree 0x1a244712232446a03bd01de4d6c9a7c488c911d12272446488c91192235a01de9e6c07780ef01dec4d6c9ad935ba01df279701de03bc07780ef01de4d3d269e80ef4077935b
theorem c91_2 : gSafe mask 38 38 t91_2 687 864 = true := by decide +kernel
noncomputable def t91 : NCover := .three t91_0 t91_1 t91_2
theorem c91 : gSafe mask 38 38 t91 111 288 = true := triple c91_0 c91_1 c91_2
noncomputable def t105_0_0 : NCover := tree 0xaaadfad5a17e6e19dc33b867a70d6e19dc33b86770cee06dbf7b86759c33b8679c33b86f17e6df0ea70cee1adc33b86770cf4adf4d4c8ee19d4c8637cf002edf2dc33b86770cee19e17e6e19dc33b85b32cea658c70c6005dc2fb7af
theorem c105_0_0 : gSafe mask 38 38 t105_0_0 511 5184 = true := by decide +kernel
noncomputable def t105_0_1 : NCover := tree 0xa647d5555a37b473568eed1ed5a41b47f68fe63acc79a02f30016d16d4cfe8d18c00bb45f5a35b46769c39b88b7117388b7116e1cdc45ce22e7116e1cdc45ce1cdc45b88b5710eb87370e74e1cd70e6e1cdc39cb86b1c41b87f70f6e1cdc39ce1cc5f9b8734c7dce1de70e62fcdc39ce1cdc3bb873
theorem c105_0_1 : gSafe mask 38 38 t105_0_1 3103 5184 = true := by decide +kernel
noncomputable def t105_0 : NCover := .two t105_0_0 t105_0_1
theorem c105_0 : gSafe mask 38 38 t105_0 511 2592 = true := pair c105_0_0 c105_0_1
noncomputable def t105_1 : NCover := tree 0x2b34e23dc35b88f711ee23d9a3acd1e711ee23e711ee23dc49ce23c5f9b88fa17e6e23dc47b388f711f388f70d6e23c9ada4d6e711f4e23dc47b88f711ee23dc47934f
theorem c105_1 : gSafe mask 38 38 t105_1 1807 2592 = true := by decide +kernel
noncomputable def t105 : NCover := .two t105_0 t105_1
theorem c105 : gSafe mask 38 38 t105 511 1296 = true := pair c105_0 c105_1
noncomputable def t134_0 : NCover := tree 0xcb1a1e341aab8438cfee12d5633db19dd8ce7119bc00b80178cd7132d58ccf198e32fc65b8caec6538c9e464b002f191e898744c3a8987130e261c4c38987130e898744c3a261c4c38c87130e261d44ebaa275c4eba31fc4eb89d713ae275c4eb89d713aea275d13ae89d713ae275c4eb89d713ae275c63b
theorem c134_0 : gSafe mask 38 38 t134_0 41407 497664 = true := by decide +kernel
noncomputable def t134_1 : NCover := tree 0xd4637a347c6378c6f18dea31bc6378c0f18de31bd18dea345c6378c6f18de31bc637
theorem c134_1 : gSafe mask 38 38 t134_1 207295 497664 = true := by decide +kernel
noncomputable def t134_2 : NCover := tree 0x15a8d07128e89471a0e251b469f8d3f1a0e127c68362353800b8d47469f2353800b8d471a7e3438dfedbfbb7f355c25a469b002f1a5dc21aac65b6a8947197e32fc65f8cbf197e32fb198e333ac67782d4e005c00b9144c00b80178d27467b8cf7519ee33dc4a38cf719ee32bb193e8ca7194e8ca7194e8947194e3299192c00bc647
theorem c134_2 : gSafe mask 38 38 t134_2 373183 497664 = true := by decide +kernel
noncomputable def t134 : NCover := .three t134_0 t134_1 t134_2
theorem c134 : gSafe mask 38 38 t134 41407 165888 = true := triple c134_0 c134_1 c134_2
noncomputable def t78_0 : NCover := tree 0xc4d3c9a7934f
theorem c78_0 : gSafe mask 38 38 t78_0 207 1728 = true := by decide +kernel
noncomputable def t78_1_0 : NCover := tree 0x589ad935b26b723b754b5ba5aee476e8edd2d86a3b72d7e95fb91dba57cd2bee57cd1dba580cb03a96072c06c8edd1db9313626268edd1db95fb
theorem c78_1_0 : gSafe mask 38 38 t78_1_0 1071 3456 = true := by decide +kernel
noncomputable def t78_1_1_0_0 : NCover := tree 0xca76ad55287650fca2194370a198003285e76bd4736a39f474744c4c989aa39b26264c4c989aa39b16762ced94ed7aa510d287e50eca1b850cc001942f3b569dab4ed7a1433000650bd5287650fca219437950a198003285ea510d287e50eca1b9daf3b568e9d4ed7a1433000650bd286e94434a1d943f3b56a8e8d1cfd239b4737239b4737239b47368e6d1cda39b
theorem c78_1_1_0_0 : gSafe mask 38 38 t78_1_1_0_0 2799 13824 = true := by decide +kernel
noncomputable def t78_1_1_0_1 : NCover := tree 0xd13134eb38050c00b9403900a180172806759c989931364756759ceb38050c00b940340286005ca019d67
theorem c78_1_1_0_1 : gSafe mask 38 38 t78_1_1_0_1 9711 13824 = true := by decide +kernel
noncomputable def t78_1_1_0 : NCover := .two t78_1_1_0_0 t78_1_1_0_1
theorem c78_1_1_0 : gSafe mask 38 38 t78_1_1_0 2799 6912 = true := pair c78_1_1_0_0 c78_1_1_0_1
noncomputable def t78_1_1_1 : NCover := tree 0x589c7938f271f24e0d91d7a3af91d7a3b3475ea58ad2826756d1d7a3af49c1c8ebc989a3af
theorem c78_1_1_1 : gSafe mask 38 38 t78_1_1_1 6255 6912 = true := by decide +kernel
noncomputable def t78_1_1 : NCover := .two t78_1_1_0 t78_1_1_1
theorem c78_1_1 : gSafe mask 38 38 t78_1_1 2799 3456 = true := pair c78_1_1_0 c78_1_1_1
noncomputable def t78_1 : NCover := .two t78_1_0 t78_1_1
theorem c78_1 : gSafe mask 38 38 t78_1 1071 1728 = true := pair c78_1_0 c78_1_1
noncomputable def t78 : NCover := .two t78_0 t78_1
theorem c78 : gSafe mask 38 38 t78 207 864 = true := pair c78_0 c78_1
noncomputable def t12_0_0_0 : NCover := tree 0xab500270106009c01380278013c009c0036005c0098027004e009e0046008c011d0006c00b801380036005c0098006c00b8013000d80170026001b002e004d40498006c00b80135011e022e010f00870106020c0418006c00b80136003e007c00fd000f001f000f001e020c007c003e000d80170026003c007800f
theorem c12_0_0_0 : gSafe mask 38 38 t12_0_0_0 27 6912 = true := by decide +kernel
noncomputable def t12_0_0_1 : NCover := tree 0x58017c00bc017c00bc00fe005c03d802f50077002f005f0006c00b8013005e00bd401ba00ce6005e001b002e004c017c00bc0178006c00b8013005e00bc015c00fc01f803f
theorem c12_0_0_1 : gSafe mask 38 38 t12_0_0_1 3483 6912 = true := by decide +kernel
noncomputable def t12_0_0 : NCover := .two t12_0_0_0 t12_0_0_1
theorem c12_0_0 : gSafe mask 38 38 t12_0_0 27 3456 = true := pair c12_0_0_0 c12_0_0_1
noncomputable def t12_0_1 : NCover := tree 0x2d00678033c025c033806700ce019c033ac019c033c019c0338006c00b801300c6a005f0016016c02baa014c0036005c009804f4025a011c021c01ac035806b
theorem c12_0_1 : gSafe mask 38 38 t12_0_1 1755 3456 = true := by decide +kernel
noncomputable def t12_0 : NCover := .two t12_0_0 t12_0_1
theorem c12_0 : gSafe mask 38 38 t12_0 27 1728 = true := pair c12_0_0 c12_0_1
noncomputable def t12_1 : NCover := tree 0x1600de01bc037d4001b002e004c039807300e601cc039c01cc039c01ce00e601dc0398073
theorem c12_1 : gSafe mask 38 38 t12_1 891 1728 = true := by decide +kernel
noncomputable def t12 : NCover := .two t12_0 t12_1
theorem c12 : gSafe mask 38 38 t12 27 864 = true := pair c12_0 c12_1
noncomputable def t153_0_0 : NCover := tree 0x15657fd1302c00b996f2605801732de4c0b002e65bd2605801732de4c0f0016f2dc9816005ccb7aad300e5ffd2fee5fdcbfba5fdcc0397fed301e980f301e603cc07a601cbffa5fdcbfb97f72c0e97e6b2fcd96b72d5da5f9cbf3a5f9cbf397e72dce97e74bf397e74bf397e74bf797e72fce5f99967
theorem c153_0_0 : gSafe mask 38 38 t153_0_0 1855 10368 = true := by decide +kernel
noncomputable def t153_0_1 : NCover := tree 0x155bdf994b56f76994d55aa60bcc1f982f305e60bd4c17982f4c17a60bcc1b982f305e60bcc17982f249e493c9274d0bb7ab5bdba65766099963
theorem c153_0_1 : gSafe mask 38 38 t153_0_1 7039 10368 = true := by decide +kernel
noncomputable def t153_0 : NCover := .two t153_0_0 t153_0_1
theorem c153_0 : gSafe mask 38 38 t153_0 1855 5184 = true := pair c153_0_0 c153_0_1
noncomputable def t153_1 : NCover := tree 0x5531f72e2d9896aaaad20da3fb47f5a3db4775a37b47331d663cd0179800b68b680bcc005b45b1a31801768bea87e9c0019f9f6623a613d308f310c0c5e005cc2db30fd5661dcc37661bb30ce617acc2b694f309e611991f
theorem c153_1 : gSafe mask 38 38 t153_1 4447 5184 = true := by decide +kernel
noncomputable def t153 : NCover := .two t153_0 t153_1
theorem c153 : gSafe mask 38 38 t153 1855 2592 = true := pair c153_0 c153_1
noncomputable def t44_0 : NCover := tree 0x8f77
theorem c44_0 : gSafe mask 38 38 t44_0 151 864 = true := by decide +kernel
noncomputable def t44_1_0 : NCover := tree 0x28e8b61d263a4c749c3ffc7ff8fff
theorem c44_1_0 : gSafe mask 38 38 t44_1_0 583 1728 = true := by decide +kernel
noncomputable def t44_1_1_0 : NCover := tree 0x2c3a5e1d2e3a5c74b8e978801a90071d8ea3acc805c400e2006400c8139003951d6e3aed1d66402d1d8e401c8019003
theorem c44_1_1_0 : gSafe mask 38 38 t44_1_1_0 1447 3456 = true := by decide +kernel
noncomputable def t44_1_1_1 : NCover := tree 0x158807a8f07201ea403d1e063bfe201e403e51fd6403d47f5900f1fd6403c807aac3fac7f5c408c7f58feb201f100f201e901f2036a3bfc781900f4783900f87b98f731ee6c3b8c7718ee361d963b2c765c8ecf51dae3b4e1db6404c76d901351fb68fdf1fc6c3b6c76dc3b6c80b8edb476b8fd7
theorem c44_1_1_1 : gSafe mask 38 38 t44_1_1_1 3175 3456 = true := by decide +kernel
noncomputable def t44_1_1 : NCover := .two t44_1_1_0 t44_1_1_1
theorem c44_1_1 : gSafe mask 38 38 t44_1_1 1447 1728 = true := pair c44_1_1_0 c44_1_1_1
noncomputable def t44_1 : NCover := .two t44_1_0 t44_1_1
theorem c44_1 : gSafe mask 38 38 t44_1 583 864 = true := pair c44_1_0 c44_1_1
noncomputable def t44 : NCover := .two t44_0 t44_1
theorem c44 : gSafe mask 38 38 t44 151 432 = true := pair c44_0 c44_1
noncomputable def t46_0 : NCover := tree 0x2ac3a2c7458e8b91d26478c8f191e388ed91db623b68e9723be476d4771a475c765a474c7b98f77
theorem c46_0 : gSafe mask 38 38 t46_0 55 432 = true := by decide +kernel
noncomputable def t46_1 : NCover := tree 0x311eb523b691e71d163ddd1eee91db474591e7
theorem c46_1 : gSafe mask 38 38 t46_1 199 432 = true := by decide +kernel
noncomputable def t46_2 : NCover := tree 0x1588edab11db23b6476c7b9ab11db23b6476e23b711db23b6476c8ed8ecb1dc711db23b6d11db88edc476c8edc476c8ed91db23b6476c8ed91db1d2e476d9490dd12172426225c9078482c90392031d268e93823fe47ec8fb91f323de487e1d163a2c7458f77
theorem c46_2 : gSafe mask 38 38 t46_2 343 432 = true := by decide +kernel
noncomputable def t46 : NCover := .three t46_0 t46_1 t46_2
theorem c46 : gSafe mask 38 38 t46 55 144 = true := triple c46_0 c46_1 c46_2
end CollatzConjecture.TriplingClockTwoNineKernelInterval
