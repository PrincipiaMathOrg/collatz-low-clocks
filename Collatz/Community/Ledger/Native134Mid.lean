import Collatz.Community.Ledger.Native113RiseCheck

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native134Mid
section

/-! Exact134/144 proof, finer kernel ranges only. GPT-6.1-Sol.
Original Lee Marshall checker/soundness and C4/C6 row work retain credit.
Every original parameter is fixed: N134,B144,E1=16,W512. Untrusted inverse
literals are checked by rangeOK3 itself. No checker or statement is weakened.
-/
namespace CollatzConjecture.Native134Mid
open Collatz.ThreeRise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
private def inv3 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private theorem c29 : rangeOK3 134 144 16 512 inv3 29 0xdcc833f278b92e1858ad352a42ff6a56b97da9ae51bf2401f3a0f3b11443526a5c958d690338f37db92ea100ce4fc8f33edebb3c2bf18786be23d51ebfc479d1 1=true := by decide +kernel
private theorem r29 : RangeCond3 134 144 29 30 := rangeOK3_sound c29
private theorem c30 : rangeOK3 134 144 16 512 inv3 30 0xf442bbfb7d930f5d72e4670e165523723dd48de4c5ea6155fbe0513b06c11b78c9872f230112fbd4930f8b0044c542fbbf9f93beb95082823f61470a3fec289b 1=true := by decide +kernel
private theorem r30 : RangeCond3 134 144 30 31 := rangeOK3_sound c30
private theorem c31 : rangeOK3 134 144 16 512 inv3 31 0xfc163ea929dbafc9d0f6cd04b21c6126149c2f4c41f8cb1ca94ac5be5795b3d2edd7ba61005ba946dbafd90016ec6ba93fdfdbea3dc580d615206d036aa40d89 1=true := by decide +kernel
private theorem r31 : RangeCond3 134 144 31 32 := rangeOK3_sound c31
private theorem c32 : rangeOK3 134 144 16 512 inv3 32 0xfeb214e30df3e54345a799ac3b5ecb0cb18965196b52ee5ee318ec94c7dc91464f47e8cb001e8dc2493a9daab24ece8dbff5494e14972af2070acf01238c0483 1=true := by decide +kernel
private theorem r32 : RangeCond3 134 144 32 33 := rangeOK3_sound c32
private theorem c33 : rangeOK3 134 144 16 512 inv3 33 0xff90b1a104a6a1c11737dde413ca43aee5d87708791ba4ca4bb2f986ed4985c21a6d4d99000a2f40c31389e390c4ef849551c31a06dd0e50ad039a55b6840181 1=true := by decide +kernel
private theorem r33 : RangeCond3 134 144 33 34 := rangeOK3_sound c33
private theorem c34 : rangeOK3 134 144 16 512 inv3 34 0xaa85908b018ce095b267f4a15bee168fa1f2d258285e8c436e90fdd7a46dd740b379c4885558ba6aebb12df68596fa81871b4108acf45a1ae45688c73cd6ab2b 1=true := by decide +kernel
private theorem r34 : RangeCond3 134 144 34 35 := rangeOK3_sound c34
private theorem c35 : rangeOK3 134 144 16 512 inv3 35 0xe381dad900844adc90cd518b1ea4b22fe0a6461d62ca2ec124daff47e179f26ae67dec2d71c83e23a3e5b9fcd7325380825e6b02e451735e4c1cd842699ce3b9 1=true := by decide +kernel
private theorem r35 : RangeCond3 134 144 35 36 := rangeOK3_sound c35
private theorem c36 : rangeOK3 134 144 16 512 inv3 36 0xa12b48f3002c18f430447083b4e190baa0376cb4764364eb0c48ffc2a07dfb78f77f4eb9d09814b68bf73dfef2661bd580ca23aba1707bca195ef2c0cddef693 1=true := by decide +kernel
private theorem r36 : RangeCond3 134 144 36 37 := rangeOK3_sound c36
private theorem c37 : rangeOK3 134 144 16 512 inv3 37 0x8b0e6da655640851656c25813c4b303e3567cee6d21676f904185540e029fe7da7d51a3df032b1922ea7bf54fb775e9c8043613935d029435dca50eaef4a5231 1=true := by decide +kernel
private theorem r37 : RangeCond3 134 144 37 38 := rangeOK3_sound c37
private theorem c38 : rangeOK3 134 144 16 512 inv3 38 0x2e5a248cc721581b21ceb72b14191014bc77efa246077cfdac081c6af56354d48d4708bf5010e5db64e2951c53d274ded56bcb1311f00dc11f43704e4fc370bb 1=true := by decide +kernel
private theorem r38 : RangeCond3 134 144 38 39 := rangeOK3_sound c38
private theorem c39 : rangeOK3 134 144 16 512 inv3 39 0xba1e0c2eed0b1d5e609a3d0e5c085ab19427fa8b6cad29a9e402b423a7211c46d9c2583fc55af74921a0dc5ec69b7c4a4723ee5bb0a559eb0a6bd01a1a967ae9 1=true := by decide +kernel
private theorem r39 : RangeCond3 134 144 39 40 := rangeOK3_sound c39
private theorem c40 : rangeOK3 134 144 16 512 inv3 40 0x3e0a040fa45909ca203369af7402c8e5dc0d5383cee46338a1563c0be2605ec248961d6a971e526db5e04974ecde7ec36d0bfa1e90371df90379455e08dcd3a3 1=true := by decide +kernel
private theorem r40 : RangeCond3 134 144 40 41 := rangeOK3_sound c40
private theorem c41 : rangeOK3 134 144 16 512 inv3 41 0xbf58ac0536c85898b566788fd15642f74959c68144f6cbbd8b1cbeaea0caca40c2dcb478dd0a1b79e74ac326f99f7f9679aea8b4dabd09fdabd3171f58499be1 1=true := by decide +kernel
private theorem r41 : RangeCond3 134 144 41 42 := rangeOK3_sound c41
private theorem c42 : rangeOK3 134 144 16 512 inv3 42 0x3fc839571242c832e722282ff07216526dc897806c5243e9d90994e4e04398c040f43c2849ae0928a26e410cfddfd532288f8d919e3f03548e9bb25fc818894b 1=true := by decide +kernel
private theorem r42 : RangeCond3 134 144 42 43 := rangeOK3_sound c42
private theorem c43 : rangeOK3 134 144 16 512 inv3 43 0xbfed68725b6b9810f7b60d6550260770cf42dd2acec616a3485886f6f56bdd956afc140d6de4adb83624c059a9f54710b82fd9db34bfabc6da33e61fed5d8319 1=true := by decide +kernel
private theorem r43 : RangeCond3 134 144 43 44 := rangeOK3_sound c43
private theorem c44 : rangeOK3 134 144 16 512 inv3 44 0xeaa478261e7932b0529204771ab757d0451649b8ef975ce1181d825251ce9f31ce5406af24a18f3d6761957338a717b03d65489e66ea8e979e114cb54f1f2bb3 1=true := by decide +kernel
private theorem r44 : RangeCond3 134 144 44 45 := rangeOK3_sound c44
private theorem c45 : rangeOK3 134 144 16 512 inv3 45 0x4e36d2b75f7dbb901b86017d08e7c7f017076de84fdd1ef5b2b480c61b44dfbb44c6ace50c35da69cd2087266837b29014771834ccf8da328a05c43c6fb50e91 1=true := by decide +kernel
private theorem r45 : RangeCond3 134 144 45 46 := rangeOK3_sound c45
private theorem c46 : rangeOK3 134 144 16 512 inv3 46 0x6f679b927529e930092cab29ada297fab257cf4d6ff45fa73b9180420916f53e6c4239a1aebc9e2344602d0ccd67e63006d25d66eefd9e10d8ac96becfe704db 1=true := by decide +kernel
private theorem r46 : RangeCond3 134 144 46 47 := rangeOK3_sound c46
private theorem c47 : rangeOK3 134 144 16 512 inv3 47 0x25228930d1b8a310030ee3b88f3632a8e61d4519cffc1fe2693080160307a714cec0bde08f9434b66c200f044477f765579b7477a4ff34b048398794eff7ac49 1=true := by decide +kernel
private theorem r47 : RangeCond3 134 144 47 48 := rangeOK3_sound c47
private theorem c48 : rangeOK3 134 144 16 512 inv3 48 0xb70b831045e8365aabafa13d851210e2f75f17089aa95ff623102ab201028d06ef9594a02fdc1192240aafac16d2a7cc728926d28c55119018132d31a5528ec3 1=true := by decide +kernel
private theorem r48 : RangeCond3 134 144 48 49 := rangeOK3_sound c48
private theorem c49 : rangeOK3 134 144 16 512 inv3 49 0x3d03d65ac1f8121e393a8b1481b0b04ba7ca5d02de3875520bb00e3b55ab8457a531dc3565495b30b6ae3a8eb24637eed0d862462ec705dab2b10f108c70da41 1=true := by decide +kernel
private theorem r49 : RangeCond3 134 144 49 50 := rangeOK3_sound c49
private theorem c50 : rangeOK3 134 144 16 512 inv3 50 0x69abf21e40a8060a131383b180903ac3e298c9ab9f68271b593aaf691c8e81728c65f411cc6dc9103ce4be2f90c212a4f04820c20f97ac9e3b905a5ad97af36b 1=true := by decide +kernel
private theorem r50 : RangeCond3 134 144 50 51 := rangeOK3_sound c50
private theorem c51 : rangeOK3 134 144 16 512 inv3 51 0x788ea60a158d5758b106813b2adabe414b8843393522b7b3c868e5230984d5d0d977515b4424985abef6ea0fdaeb5b8c50180aeb5a87e434be8573739dd3a679 1=true := by decide +kernel
private theorem r51 : RangeCond3 134 144 51 52 := rangeOK3_sound c51
private theorem c52 : rangeOK3 134 144 16 512 inv3 52 0x282f8cae072f1d1d905780690e48ea15c3d81668670b929142cda1b658819c9af327c5c916b6dd7394fcf8aff3a3c92ec55d58f91e2d4c1194d7267bdf468cd3 1=true := by decide +kernel
private theorem r52 : RangeCond3 134 144 52 53 := rangeOK3_sound c52
private theorem c53 : rangeOK3 134 144 16 512 inv3 53 0x62ba843a026509b48572802304c2f8b1ebf2b222cd03db85c0ef35e772d5dede510d41edb23cf47bdc5452e551369864ec7472fdb4b9c405dc47b77e9fc22ef1 1=true := by decide +kernel
private theorem r53 : RangeCond3 134 144 53 54 := rangeOK3_sound c53
private theorem c54 : rangeOK3 134 144 16 512 inv3 54 0x763e2c135621ade6d7262ab656eba83b4ea63b60ef01492c95a511f7d0f1f4f4c5af15f9e614517e9ec6c64c70678821a426d0ff3c3dec01f417e7d4dfeb64fb 1=true := by decide +kernel
private theorem r54 : RangeCond3 134 144 54 55 := rangeOK3_sound c54
private theorem c55 : rangeOK3 134 144 16 512 inv3 55 0xd214b95bc7608f4cf2620e3cc7a3e2be6f8cbe75a5006db9873705fd45a5fc51973a5ca8a206c5d4df97976ed02282b5e16245aa6969f955fc07f7f19ff921a9 1=true := by decide +kernel
private theorem r55 : RangeCond3 134 144 55 56 := rangeOK3_sound c55
private theorem c56 : rangeOK3 134 144 16 512 inv3 56 0xf0b1931e97cada6efb7604beed36a0ea252eea27370024932d1257546c8ca97087be1ee2e0acec9c4a87dd24f00b80e74b20c1e37878a871fead52a5dffdb5e3 1=true := by decide +kernel
private theorem r56 : RangeCond3 134 144 56 57 := rangeOK3_sound c56
private theorem c57 : rangeOK3 134 144 16 512 inv3 57 0x503b310a3298f37a53d20194f9bce04e0c64f8b7bd000c310f061d1c242ee3258294b4f64ae44edec3829f0c5003d5a26e6040a128283825ff8f1b8c9fff3ca1 1=true := by decide +kernel
private theorem r57 : RangeCond3 134 144 57 58 := rangeOK3_sound c57
private theorem c58 : rangeOK3 134 144 16 512 inv3 58 0x1abe65ae10dda67e1bf0ab31a8944ac4aecc52e7e9aaaebb050209b40c0fa10c80dc3c5218f6c4f4ebd635041aabf1e0cf756ae062b812b7552fb3d98aaa698b 1=true := by decide +kernel
private theorem r58 : RangeCond3 134 144 58 59 := rangeOK3_sound c58
private theorem c59 : rangeOK3 134 144 16 512 inv3 59 0x8ea21e4b049e22a095039108d86c396e4eec64d4de38f93ac56033c040535aed59ebec6085241a6f94767015e3950a0452723a020e8063d1c653bf32e38cdd9 1=true := by decide +kernel
private theorem r59 : RangeCond3 134 144 59 60 := rangeOK3_sound c59
private theorem c60 : rangeOK3 134 144 16 512 inv3 60 0x584e0b4c3ac34b6358701305848241324c4f976f19f6853139720114015711e4f1df94ecad70c08cfdc277ab1f6870356c626135604d5769b421bea664bd99f3 1=true := by decide +kernel
private theorem r60 : RangeCond3 134 144 60 61 := rangeOK3_sound c60
private theorem c61 : rangeOK3 134 144 16 512 inv3 61 0xc81a03c413966e7672d006572c2b6b10c41a87cfb3522c65bdd0ab06ab1d05f6fb4a86f98f259584549627e3b522d011cecb75bc756f1d233c0b3f8ccc3f3351 1=true := by decide +kernel
private theorem r61 : RangeCond3 134 144 61 62 := rangeOK3_sound c61
private theorem c62 : rangeOK3 134 144 16 512 inv3 62 0x42b35696b13224d226455772640e790596b3829a911b6421e9f039023909aca7a918d7a8850c872c1c320d4be70b9ab09a43d1e97c7a5f0bbeae6a844415111b 1=true := by decide +kernel
private theorem r62 : RangeCond3 134 144 62 63 := rangeOK3_sound c62
private theorem c63 : rangeOK3 134 144 16 512 inv3 63 0xc0e672323b10b6f0b76c727b76af7dac87912b88db092160a3501300bdade437e30847e2d7042d0eb410af194d03de3ade169b4dd428ca593f8f78d6c15c5b09 1=true := by decide +kernel
private theorem r63 : RangeCond3 134 144 63 64 := rangeOK3_sound c63
private theorem c64 : rangeOK3 134 144 16 512 inv3 64 0x404cd0bb690592503d242629278fd48ed7db0e82f3adb5cae11ab1003f39f6bd4bad6d4b9d01645a3c058fb319abf4be4a078919f162ee1dbfda7d9ceb1ec903 1=true := by decide +kernel
private theorem r64 : RangeCond3 134 144 64 65 := rangeOK3_sound c64
private theorem c65 : rangeOK3 134 144 16 512 inv3 65 0x6ac44593cdac861abf0c0cb8628546da47f3af80fbe491ee4b08e5aabfbdfce9c3e479c3df0076c8beac853bb3395194c357d85dfb20fa09ea9e29def90a4301 1=true := by decide +kernel
private theorem r65 : RangeCond3 134 144 65 66 := rangeOK3_sound c65
private theorem c66 : rangeOK3 134 144 16 512 inv3 66 0x2396c1dbef398208ea595992cb81c248c2a68fd5a94c30a4c3ada1e3953f544debf6d3414a557ced94e42c693bbdc5dc411d481f53b5a8adf8df634a53036bab 1=true := by decide +kernel
private theorem r66 : RangeCond3 134 144 66 67 := rangeOK3_sound c66
private theorem c67 : rangeOK3 134 144 16 512 inv3 67 0xbdceb494fbdd602f8c87330ee80961840e22ff1e319658c4139e0a131bfc6c4a3fcf115c371d44f31a1642313e9ec9ec05f180a713c8d8f52f52118c6567939 1=true := by decide +kernel
private theorem r67 : RangeCond3 134 144 67 68 := rangeOK3_sound c67
private theorem c68 : rangeOK3 134 144 16 512 inv3 68 0x3f44e6dc53f475652ed7bbafa2adcb2c04b6550a108772ec068a035bb3fecec36a9a5b1ebd09c1a65e076b65bf8a434eaca5d58d06984851ba70b08421cd313 1=true := by decide +kernel
private theorem r68 : RangeCond3 134 144 68 69 := rangeOK3_sound c68
private theorem c69 : rangeOK3 134 144 16 512 inv3 69 0xabfc1a24971517c770f9d3e8fe0e4990eac3cc7035ad7d0f957835673e6aa44ebce3373b4e9adeb3774ad23cc952e166f8ee1f1d9acdd6d70937ae5816099bb1 1=true := by decide +kernel
private theorem r69 : RangeCond3 134 144 69 70 := rangeOK3_sound c69
private theorem c70 : rangeOK3 134 144 16 512 inv3 70 0x8ea95e0c325c5d427afdf14daa04c3304e4144256739d45a872811cd14ce36c4e9a112691a339f9127c39b699870f5ccfda4b509de449cf25867e4c80758893b 1=true := by decide +kernel
private theorem r70 : RangeCond3 134 144 70 71 := rangeOK3_sound c70
private theorem c71 : rangeOK3 134 144 16 512 inv3 71 0x84e31f59661ec9c0d3a9fb19e356ebbac4c06c0c77bdf1738262b099b19a1241a335b0cdb3668a85b7ebde788825a744548c3c589f6c3450c822a1980272d869 1=true := by decide +kernel
private theorem r71 : RangeCond3 134 144 71 72 := rangeOK3_sound c71
private theorem c72 : rangeOK3 134 144 16 512 inv3 72 0x81a10a73220a4340468dfe5df6724e9396eaceaed294a5d12b763adde5de0615e111e599e6778381e7f94a282d61e26c1c2ebec83524117042b635dd56264823 1=true := by decide +kernel
private theorem r72 : RangeCond3 134 144 72 73 := rangeOK3_sound c72
theorem range : RangeCond3 134 144 29 73 := r29.trans (r30.trans (r31.trans (r32.trans (r33.trans (r34.trans (r35.trans (r36.trans (r37.trans (r38.trans (r39.trans (r40.trans (r41.trans (r42.trans (r43.trans (r44.trans (r45.trans (r46.trans (r47.trans (r48.trans (r49.trans (r50.trans (r51.trans (r52.trans (r53.trans (r54.trans (r55.trans (r56.trans (r57.trans (r58.trans (r59.trans (r60.trans (r61.trans (r62.trans (r63.trans (r64.trans (r65.trans (r66.trans (r67.trans (r68.trans (r69.trans (r70.trans (r71.trans (r72)))))))))))))))))))))))))))))))))))))))))))
#print axioms range
end CollatzConjecture.Native134Mid

end
-- END Collatz.Community.Ledger.Native134Mid
