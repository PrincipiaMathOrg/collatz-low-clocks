import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t2 : NCover := tree 0x8007
theorem c2 : gSafe mask 38 38 t2 2 2 = true := by decide +kernel
noncomputable def t6 : NCover := tree 0x804f
theorem c6 : gSafe mask 38 38 t6 3 16 = true := by decide +kernel
noncomputable def t18 : NCover := tree 0x8077
theorem c18 : gSafe mask 38 38 t18 171 288 = true := by decide +kernel
noncomputable def t20 : NCover := tree 0x15a317e62fe317e62fe203e62fcc5fd18bfa26fe62fcc5f98bf317e62fcc5f98bfa317f18bf203662fcc5f98bf317ec036c06d80db894fac62fcc5fd18bf317e406cc5f98bf40ddc62fe317e62fc1326000c0b798bf02372046d604c9800302de62fcc5f81bb8c5fc33af0006028cc5f98bf317e62fcc5fc01dc03b8077
theorem c20 : gSafe mask 38 38 t20 75 432 = true := by decide +kernel
noncomputable def t26 : NCover := tree 0x8077
theorem c26 : gSafe mask 38 38 t26 267 864 = true := by decide +kernel
noncomputable def t28 : NCover := tree 0xac0a7c675b029f252e0a7d4295c4a5c14f829f6053e4a5c14fb029f252e0a7c3e3ab40a7c14f929719d60a7d814f8ceb2d1e0abd8675829f27e6070c08fb0ceb540dd8986c001816f065580030146046c14f80db
theorem c28 : gSafe mask 38 38 t28 699 2592 = true := by decide +kernel
noncomputable def t38 : NCover := tree 0x801f
theorem c38 : gSafe mask 38 38 t38 139 144 = true := by decide +kernel
noncomputable def t43_0_0 : NCover := tree 0x2b141b2836506e024e049c093c039c07380e7
theorem c43_0_0 : gSafe mask 38 38 t43_0_0 7 1728 = true := by decide +kernel
noncomputable def t43_0_1_0_0 : NCover := tree 0x5643b9a05ff493e139d231e202ea16c62d8dbcd8b6385b1b79b16c6877351016463d69fc508e2846508e2846508d0ee6ad3f48c7880b8a11c508ca11c508e2846508d569fa463c40587732846508d5072e6ced487ab773231f2d3f5a7eb4fe0a7614ec29dc637cc6f98df
theorem c43_0_1_0_0 : gSafe mask 38 38 t43_0_1_0_0 871 6912 = true := by decide +kernel
noncomputable def t43_0_1_0_1 : NCover := tree 0x2c077c0ef81df95a26c70d5f1abe4d8c6af936326c6c4d8c2e585cb41969ee74e49839341639c9b94e4d82c7541c99c933dce4d8e85b1a66716c62d8e16c70b6316c70b6316c712bb16c62d8c5b1c508e284714233266508ca11c508ca11aeaf5539260e4cf73c4d8e26c7136306864d8c9b193634e4d82c7
theorem c43_0_1_0_1 : gSafe mask 38 38 t43_0_1_0_1 4327 6912 = true := by decide +kernel
noncomputable def t43_0_1_0 : NCover := .two t43_0_1_0_0 t43_0_1_0_1
theorem c43_0_1_0 : gSafe mask 38 38 t43_0_1_0 871 3456 = true := pair c43_0_1_0_0 c43_0_1_0_1
noncomputable def t43_0_1_1 : NCover := tree 0x595674e6cfd57bd6e0de8a63c531ca638343298e531ca6382c3424ae000c0bd81d7503ae0d67000605ed4d9fb3a74161ab8379ef5bdeb9ef5bdeb103da25f03b6531e284f4509ca13c509ca13c509e08a3800301d6509ca139427284e509e284f14271abe357c6afd012b025604ac095812b
theorem c43_0_1_1 : gSafe mask 38 38 t43_0_1_1 2599 3456 = true := by decide +kernel
noncomputable def t43_0_1 : NCover := .two t43_0_1_0 t43_0_1_1
theorem c43_0_1 : gSafe mask 38 38 t43_0_1 871 1728 = true := pair c43_0_1_0 c43_0_1_1
noncomputable def t43_0 : NCover := .two t43_0_0 t43_0_1
theorem c43_0 : gSafe mask 38 38 t43_0 7 864 = true := pair c43_0_0 c43_0_1
noncomputable def t43_1 : NCover := tree 0xc01ec03d807b
theorem c43_1 : gSafe mask 38 38 t43_1 439 864 = true := by decide +kernel
noncomputable def t43 : NCover := .two t43_0 t43_1
theorem c43 : gSafe mask 38 38 t43 7 432 = true := pair c43_0 c43_1
noncomputable def t48 : NCover := tree 0x800b
theorem c48 : gSafe mask 38 38 t48 23 48 = true := by decide +kernel
noncomputable def t62_0_0 : NCover := tree 0x2aa8499c00183c71536917d539a60efd53458a9b4d160bac0f7aa13cd05de86330796a35ad0c6eac10f718e6447c21ee31cc88f83e6c5a5a84f135e217d6a507ea0fcebfa83f507ea0fd41faaafab72b6aac7dcf18567c0018f0322574042b0006000e0065802308ae170b0006000ce219d7f4b9ec66dc440e000c0018743c001800360e878003000622070006000ccdb9fa744d98760c00188634034e000c1eba857f43a6a8e6d137e1bbc8738353
theorem c62_0_0 : gSafe mask 38 38 t62_0_0 159 10368 = true := by decide +kernel
noncomputable def t62_0_1 : NCover := tree 0xaaa86376a19670cb3484e32cc6598cb319670cb38659a327196632cc47bc23de19670cb319670cb31966909c659c32cc659c32cc659a3271ad6aa1d30aff50cb3464e32cc6598cb3a92138cb3196632cc6598cb3196623dd07a6809d50c660f2c17784f306a681ef619670cb31966a21ad078618ee86598cb3484e32cc659a3274175c32cd193c32ce19670cb3484e32cc6598cb3
theorem c62_0_1 : gSafe mask 38 38 t62_0_1 3615 10368 = true := by decide +kernel
noncomputable def t62_0_2 : NCover := tree 0x349e8c0fee7d6c0b3c9e8d3d1c9e8c6836000cd79c50bc0fee4cbc0b38d06c0019af3506a6a13ce35ee9e8d3d1ab27a335ee9e8d0afe874d07a6809d431bb1af74f469e8d93d1a7a335ef1af74f469e8c6b5a07bd3d1a7a3
theorem c62_0_2 : gSafe mask 38 38 t62_0_2 7071 10368 = true := by decide +kernel
noncomputable def t62_0 : NCover := .three t62_0_0 t62_0_1 t62_0_2
theorem c62_0 : gSafe mask 38 38 t62_0 159 3456 = true := triple c62_0_0 c62_0_1 c62_0_2
noncomputable def t62_1 : NCover := tree 0xc0b9c17382e7
theorem c62_1 : gSafe mask 38 38 t62_1 1887 3456 = true := by decide +kernel
noncomputable def t62 : NCover := .two t62_0 t62_1
theorem c62 : gSafe mask 38 38 t62 159 1728 = true := pair c62_0 c62_1
noncomputable def t67 : NCover := tree 0xa82e75903fa07f8547a07f40fe07bd6903fa07f0c5e81fd507a6809d50e9857fa8ee9a07f40fe81fd03fa07f40fe8d6b54027207f903fa07f903fa07f3ba681fc31ba13cd05de83cb0c660d4d425da3ab5554b23a591d2c8e96474c3796472c8e591cb23964753659647439ba523
theorem c67 : gSafe mask 38 38 t67 2175 2592 = true := by decide +kernel
noncomputable def t78_0 : NCover := tree 0xc03bc07780ef
theorem c78_0 : gSafe mask 38 38 t78_0 207 1728 = true := by decide +kernel
noncomputable def t78_1_0 : NCover := tree 0x58097812f025f1eff558f3a1aae3dfe7bfd0fae87d70a8682d38f7fa14fd073614fcf7fa868c0f1a81e34346c7bfcf7f8f3f61e7e7bfcf7f82d3
theorem c78_1_0 : gSafe mask 38 38 t78_1_0 1071 3456 = true := by decide +kernel
noncomputable def t78_1_1_0_0 : NCover := tree 0x32b72f5544f986d34e6e226c2ec6001c1dd9ff351b7ad94decdd0f3f1e7ea8dbc79f8f3f1e7ea8dbc8899113653fe6aa737436989f311361763000e0eedb978319c001800f950bb180070776a9cdd0da627cc44d9ff36e5e2fbd4ff9a1763000e0eed1136a73744f986d36e5eaf66db29d236f46df236f46df1f9b46de8dbd1b7a36f
theorem c78_1_1_0_0 : gSafe mask 38 38 t78_1_1_0_0 2799 13824 = true := by decide +kernel
noncomputable def t78_1_1_0_1 : NCover := tree 0xd0f3f4c79813bc001824f902778003049e63cc79f8f3f6435e63cc18ce000c007813bc001824f409de000c12798f3
theorem c78_1_1_0_1 : gSafe mask 38 38 t78_1_1_0_1 9711 13824 = true := by decide +kernel
noncomputable def t78_1_1_0 : NCover := .two t78_1_1_0_0 t78_1_1_0_1
theorem c78_1_1_0 : gSafe mask 38 38 t78_1_1_0 2799 6912 = true := pair c78_1_1_0_0 c78_1_1_0_1
noncomputable def t78_1_1_1 : NCover := tree 0x580f381e703cf23bdd8fff9fff8fff9bc33ffea403d0a96963cfff9fff477bc7ffc79f9fff
theorem c78_1_1_1 : gSafe mask 38 38 t78_1_1_1 6255 6912 = true := by decide +kernel
noncomputable def t78_1_1 : NCover := .two t78_1_1_0 t78_1_1_1
theorem c78_1_1 : gSafe mask 38 38 t78_1_1 2799 3456 = true := pair c78_1_1_0 c78_1_1_1
noncomputable def t78_1 : NCover := .two t78_1_0 t78_1_1
theorem c78_1 : gSafe mask 38 38 t78_1 1071 1728 = true := pair c78_1_0 c78_1_1
noncomputable def t78 : NCover := .two t78_0 t78_1
theorem c78 : gSafe mask 38 38 t78 207 864 = true := pair c78_0 c78_1
noncomputable def t91_0_0_0 : NCover := tree 0xc00ce6006600ce86518033006600cc019ab400ce0066328c0198033006600cd2ade0b6d50ca60ebc88da141d0c9ea9e5c449c00ce006600ce006600cc651803356006600ce80198ca3006600cc019a85634b8700338019803380198033194600ce006600ce006600ce194600cc019b400cc019c00cc6518033006600cd60067003300670ca3006600cc01983b7a86518033006600cc0198033006600cc0198033
theorem c91_0_0_0 : gSafe mask 38 38 t91_0_0_0 111 3456 = true := by decide +kernel
noncomputable def t91_0_0_1 : NCover := tree 0x5a025e04bc097812f025f003380198033503c6868d4169a14fd0a7e0e6e006600ce006600ce194600cc0198033
theorem c91_0_0_1 : gSafe mask 38 38 t91_0_0_1 1839 3456 = true := by decide +kernel
noncomputable def t91_0_0 : NCover := .two t91_0_0_0 t91_0_0_1
theorem c91_0_0 : gSafe mask 38 38 t91_0_0 111 1728 = true := pair c91_0_0_0 c91_0_0_1
noncomputable def t91_0_1 : NCover := tree 0xc03bc07780ef
theorem c91_0_1 : gSafe mask 38 38 t91_0_1 975 1728 = true := by decide +kernel
noncomputable def t91_0 : NCover := .two t91_0_0 t91_0_1
theorem c91_0 : gSafe mask 38 38 t91_0 111 864 = true := pair c91_0_0 c91_0_1
noncomputable def t91_1 : NCover := tree 0x55006604bc01980ef
theorem c91_1 : gSafe mask 38 38 t91_1 399 864 = true := by decide +kernel
noncomputable def t91_2 : NCover := tree 0x1a0f37079b0f36a00cd006604bc077c1e6c3cdd150b0f361e6c3cd879b5a00667fec01980330066c04bc097812fa00670e07006600cc0198033006603bd01de80334019812f
theorem c91_2 : gSafe mask 38 38 t91_2 687 864 = true := by decide +kernel
noncomputable def t91 : NCover := .three t91_0 t91_1 t91_2
theorem c91 : gSafe mask 38 38 t91 111 288 = true := triple c91_0 c91_1 c91_2
noncomputable def t97 : NCover := tree 0x801f
theorem c97 : gSafe mask 38 38 t97 31 144 = true := by decide +kernel
noncomputable def t105_0_0 : NCover := tree 0xaaa3ddd5a046680bd017829dd2958cdfa02b680bd017a02f405ed60c845a2d359769aed39769aed30466b4dea405e056d017a02f405f4ab74d0b46861d07c6c0dd017a02f405e80be046680bd0178d270976a1cdd4598b27
theorem c105_0_0 : gSafe mask 38 38 t105_0_0 511 5184 = true := by decide +kernel
noncomputable def t105_0_1 : NCover := tree 0xa0b9d55542b9ada754eae1bad5761927f24fe0f2c177a0d43001607cd079e865cc00182f342bba92f68eeba933526729335266775d499ca4ce5266775d499c775d499a93352b2e8134c62b908f2b2f4775d3d6e040f1d0e34aceebc9eb70c1b8e871a56775ceebc775c1199dd740f7c871e3bae08cceebc775d0e39dd7
theorem c105_0_1 : gSafe mask 38 38 t105_0_1 3103 5184 = true := by decide +kernel
noncomputable def t105_0 : NCover := .two t105_0_0 t105_0_1
theorem c105_0 : gSafe mask 38 38 t105_0 511 2592 = true := pair c105_0_0 c105_0_1
noncomputable def t105_1 : NCover := tree 0x2b346d7c0ad9b5f36be6d7c709a384e36be6d7e36be6d7c7ffc6d7c1199b5fa04666d7cdafb1b5f36bf1b5f02b66d7c097a04be36bf46d7c239e002c64b9b5f36be6d7cdaf80ef
theorem c105_1 : gSafe mask 38 38 t105_1 1807 2592 = true := by decide +kernel
noncomputable def t105 : NCover := .two t105_0 t105_1
theorem c105 : gSafe mask 38 38 t105 511 1296 = true := pair c105_0 c105_1
noncomputable def t129 : NCover := tree 0x84bb
theorem c129 : gSafe mask 38 38 t129 10303 20736 = true := by decide +kernel
noncomputable def t148 : NCover := tree 0x65162eadbe57f72bfb47d58acbc001800357f6afed5fdcafed5fdcafed5fdcafec140e000c001abfb
theorem c148 : gSafe mask 38 38 t148 72703 124416 = true := by decide +kernel
noncomputable def t150_0_0 : NCover := tree 0x145bbccc3e661eafee57f6afed987d330f661ed08d987b30f
theorem c150_0_0 : gSafe mask 38 38 t150_0_0 5311 41472 = true := by decide +kernel
noncomputable def t150_0_1_0 : NCover := tree 0x354e12e7097384b4926e12dc25b84b7096e12d737ed8dd6a3ece6fdb1db9bf5969bab35cdfb6375a8fce6fdcdfce6fdcdfabfb
theorem c150_0_1_0 : gSafe mask 38 38 t150_0_1_0 26047 82944 = true := by decide +kernel
noncomputable def t150_0_1_1_0 : NCover := tree 0x656eaedc1d07c62d6700060bfe011d402380472ad0b7176e2de011d008e011d008e011a4935b17adc1dbabc023
theorem c150_0_1_1_0 : gSafe mask 38 38 t150_0_1_1_0 67519 165888 = true := by decide +kernel
noncomputable def t150_0_1_1_1_0_0 : NCover := tree 0x19e11d4f08dcbdb397b72f7397b72f626ff0006000e9cbd89bfc001800372f6e5edcbdbc2378475397b080ee5edcbdb97b72f6e5ede11d397b57f6e5edcbdb97b
theorem c150_0_1_1_1_0_0 : gSafe mask 38 38 t150_0_1_1_1_0_0 150463 663552 = true := by decide +kernel
noncomputable def t150_0_1_1_1_0_1 : NCover := tree 0x19723b2d0f5c8eb43e5a1eb43d723ad0f
theorem c150_0_1_1_1_0_1 : gSafe mask 38 38 t150_0_1_1_1_0_1 482239 663552 = true := by decide +kernel
noncomputable def t150_0_1_1_1_0 : NCover := .two t150_0_1_1_1_0_0 t150_0_1_1_1_0_1
theorem c150_0_1_1_1_0 : gSafe mask 38 38 t150_0_1_1_1_0 150463 331776 = true := pair c150_0_1_1_1_0_0 c150_0_1_1_1_0_1
noncomputable def t150_0_1_1_1_1 : NCover := tree 0xae4f
theorem c150_0_1_1_1_1 : gSafe mask 38 38 t150_0_1_1_1_1 316351 331776 = true := by decide +kernel
noncomputable def t150_0_1_1_1 : NCover := .two t150_0_1_1_1_0 t150_0_1_1_1_1
theorem c150_0_1_1_1 : gSafe mask 38 38 t150_0_1_1_1 150463 165888 = true := pair c150_0_1_1_1_0 c150_0_1_1_1_1
noncomputable def t150_0_1_1 : NCover := .two t150_0_1_1_0 t150_0_1_1_1
theorem c150_0_1_1 : gSafe mask 38 38 t150_0_1_1 67519 82944 = true := pair c150_0_1_1_0 c150_0_1_1_1
noncomputable def t150_0_1 : NCover := .two t150_0_1_0 t150_0_1_1
theorem c150_0_1 : gSafe mask 38 38 t150_0_1 26047 41472 = true := pair c150_0_1_0 c150_0_1_1
noncomputable def t150_0 : NCover := .two t150_0_0 t150_0_1
theorem c150_0 : gSafe mask 38 38 t150_0 5311 20736 = true := pair c150_0_0 c150_0_1
noncomputable def t150_1 : NCover := tree 0x84bb
theorem c150_1 : gSafe mask 38 38 t150_1 15679 20736 = true := by decide +kernel
noncomputable def t150 : NCover := .two t150_0 t150_1
theorem c150 : gSafe mask 38 38 t150 5311 10368 = true := pair c150_0 c150_1
end CollatzConjecture.TriplingDepthFourInterval
