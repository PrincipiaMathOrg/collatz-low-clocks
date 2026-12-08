import Collatz.Community.Ledger.TwoRiseSmallData


namespace CollatzConjecture.TwoRiseDataBlocks
open TwoRiseSmallData

/-- A four-source-rise block. The guard preserves the final partial block. -/
def band (N B : ℕ) (inverses : Array ℕ) (b : ℕ) : Prop :=
  ∀ k : Fin 4, b*4+k.val < N → ∀ e : Fin (2*N),
    cell N B (b*4+k.val+1) (e.val+1) (inverses[b*4+k.val]?.getD 0)

instance (N B : ℕ) (inverses : Array ℕ) (b : ℕ) :
    Decidable (band N B inverses b) := by
  unfold band
  infer_instance

/-- Combining separately kernel-checked blocks does not re-evaluate their
arithmetic and covers every source-rise and descent pair. -/
theorem certificate_of_bands {N B blocks : ℕ} {inverses : Array ℕ}
    (hsize : N ≤ 4*blocks) (h : ∀ b : Fin blocks, band N B inverses b.val) :
    certificate N B inverses := by
  intro k e
  have hdiv : k.val / 4 < blocks := by omega
  have hmod : k.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have heq : k.val / 4 * 4 + k.val % 4 = k.val := by omega
  have hb := h ⟨k.val/4, hdiv⟩ ⟨k.val%4, hmod⟩ (by simpa only [heq] using k.isLt) e
  simpa only [heq] using hb

end CollatzConjecture.TwoRiseDataBlocks


namespace CollatzConjecture.TwoRiseData166
open TwoRiseSmallData TwoRiseDataBlocks
set_option maxHeartbeats 30000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

private def seedModulus : ℕ := 2 ^ 507
private def seed0 : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def seed1 : ℕ := 0x4c60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183b
private def seed2 : ℕ := 0x26de6e5ec346385e5f631805b9032fbedd7ea40f3e42ab651f6f9469c417fbbbe65a14a0b43692e434b36ecca38366aefc15cc5d979cd7546c435f3126758cb
private def seed3 : ℕ := 0x543ba28c3b4cb8012a439800121629ad05e51e784975c2e7f6e817f4a9ed5547d9c1e6f880a504f955fbe4ec67278c545548f5e18ceef92d4a072719e407c5b
private def seed4 : ℕ := 0x4826a9834fbe93a785433471c7559b60f36e491149992855095e8509576e630735419a8e213171d6d4d08aba3a29931d7c4fe9c06a094572563f4c55a7292eb
private def seed5 : ℕ := 0x253c86d55fcc9fd8fb5300a5c0172e2a48894345be89cac5001d9c81b2112a4f19f101e8788230d015971e28399b60a18c98b0b6860cc1a5c1dadb0437cac7b
private def seed6 : ℕ := 0x11d7a92bb87dc915a449b7510f037259040e5629f28cc34b1f9b3ad2319b137c3c5ea135701ae4287eafb15c26a31a7a17dbf58a2794b360dc77a3e39b8d90b
private def seed7 : ℕ := 0x442bbfb7d930f5d72e4670e165523723dd48de4c5ea6155fbe0513b06c11b78c9872f230112fbd4930f8b0044c542fbbf9f93beb95082823f61470a3fec289b
private def seed8 : ℕ := 0x285908b018ce095b267f4a15bee168fa1f2d258285e8c436e90fdd7a46dd740b379c4885558ba6aebb12df68596fa81871b4108acf45a1ae45688c73cd6ab2b
private def seed9 : ℕ := 0x65a248cc721581b21ceb72b14191014bc77efa246077cfdac081c6af56354d48d4708bf5010e5db64e2951c53d274ded56bcb1311f00dc11f43704e4fc370bb
private def seed10 : ℕ := 0x7c839571242c832e722282ff07216526dc897806c5243e9d90994e4e04398c040f43c2849ae0928a26e410cfddfd532288f8d919e3f03548e9bb25fc818894b
private def seed11 : ℕ := 0x7679b927529e930092cab29ada297fab257cf4d6ff45fa73b9180420916f53e6c4239a1aebc9e2344602d0ccd67e63006d25d66eefd9e10d8ac96becfe704db
private def seed12 : ℕ := 0x1abf21e40a8060a131383b180903ac3e298c9ab9f68271b593aaf691c8e81728c65f411cc6dc9103ce4be2f90c212a4f04820c20f97ac9e3b905a5ad97af36b
private def seed13 : ℕ := 0x63e2c135621ade6d7262ab656eba83b4ea63b60ef01492c95a511f7d0f1f4f4c5af15f9e614517e9ec6c64c70678821a426d0ff3c3dec01f417e7d4dfeb64fb
private def seed14 : ℕ := 0x2be65ae10dda67e1bf0ab31a8944ac4aecc52e7e9aaaebb050209b40c0fa10c80dc3c5218f6c4f4ebd635041aabf1e0cf756ae062b812b7552fb3d98aaa698b
private def seed15 : ℕ := 0x2b35696b13224d226455772640e790596b3829a911b6421e9f039023909aca7a918d7a8850c872c1c320d4be70b9ab09a43d1e97c7a5f0bbeae6a844415111b
private def seed16 : ℕ := 0x396c1dbef398208ea595992cb81c248c2a68fd5a94c30a4c3ada1e3953f544debf6d3414a557ced94e42c693bbdc5dc411d481f53b5a8adf8df634a53036bab
private def seed17 : ℕ := 0x6a95e0c325c5d427afdf14daa04c3304e4144256739d45a872811cd14ce36c4e9a112691a339f9127c39b699870f5ccfda4b509de449cf25867e4c80758893b
private def seed18 : ℕ := 0x4a01d9b03c8405c799dffd18d29252cd7e13368c2108433af7eea18a7c356026e5752666ef0d5b919c65d92afb58aef915a86f9cd0401f007699435099279cb
private def seed19 : ℕ := 0x5a7876da1eeaabceeefcd65713788ec69da4faf8ea1498577ffc91afe5f79492beb52a59dd0c1ebac98f60a031a60f997f89914e6206584bf1803fdd5a4d5b
private def seed20 : ℕ := 0x33af507acaa73e2ba422b9f46edb8ffc218d1938cd295736cf031e3e3891475d774aed8f54e6dd9d2b93271e6c11da4443f1e559762601170f9f9ba71413eb
private def seed21 : ℕ := 0x1629d0750873e1d36446590849912835b9b4745d79d65a56c22291ffa7279e46fc56c61bf662f18dc03b2cdea408b4839bb4ed695a5cde6bac0fba6446edd7b
private def seed22 : ℕ := 0x14d11bdb84d8581f0de143783379e40d4e24fe46af54d1b53820081f99c4709242533e7ec3d4f9802b75ab387a1fb660708a228933aef943b31ca37c7f4ba0b
private def seed23 : ℕ := 0x572bab02b5c9c832f3878592dddebd48db09f02d1e9be94e16d0fcf096710adf0a4ce12aa6c36b6065ac1e8eeb625de7e81afd441070c70728231e7679ab99b
private def seed24 : ℕ := 0x32105771cfad2865c3cbf1d8ba0c3b39c9d0b71d0060bd5975384ef97d1dd70c3c2d322fef18893a1437da738acea58148657810a48c743c2342cdcee50ec2b
private def seed25 : ℕ := 0x3981c830cffefa2d80d6455b2b6220560bf9186255568714113fe7b0e842bd1fc188758ed06247399b1d224d473e99bf39c85d22f88ccbb4e3fdaa0c09261bb
private def seed26 : ℕ := 0xbc58d8880fcd3ae6390de173fbed750131c5bf4926faf7eaae12f1b77ce418b742ac566e620d178cf58da7f5fb1c2b0301eeb06c0b2b9d2d36844783f52a4b
private def seed27 : ℕ := 0x6547f8440e3c029d0463c3883031c372c42fc1ece55d087cd2b3c4883d8749802433188f7e19b069c9abc37cd4ef3b4addd42281a9e299ff713a2d179ba55db
private def seed28 : ℕ := 0x4075d3a858ab68541c7fa6c278b19a1ddc7f0264e6631fb5b06dad17ce3113ded10a1cbf66b14e07a083b366ad4ba513e32239509cf627d3bf070a09c5df46b
private def seed29 : ℕ := 0x10992889fac611172970317756d2c9038776819c1c20d425022d99d7351d0ce325589e612d83c4e9f8800bb241596d7eaa4f6f532b06330f4191783902715fb
private def seed30 : ℕ := 0x48e572473bfc1fd0e0e819e5076493dd473407ebcdc7843306590e8a8ee0c0f300760846bb07f2a0e9c8b121ce3d27471839de9be4163332c1997fe76b7ca8b
private def seed31 : ℕ := 0x39c9f19bbe5ec457e97e1fecb43d4a844fe432aa6ad6375c48c50cd24d9da39138e503433e5bc0a002e2df6bdfc7ddb82fb4dcd2846568eda9e5735b59d221b
private def seed32 : ℕ := 0x89d5b7a0582c00dba30f6e9a3690d8fdb0f7590537de766466de3b6be967d4752e00fd7be6644bf9ae65b408aa9f9417bd9257ddbb5666e6412a29bfdf2cab
private def seed33 : ℕ := 0x79c90dc575019d3c3806ececc2cebaa2f60ffe4a792128c85faf2f0ee5e892edeae6525e515ceab9ac943a03f511e6a1fe5e55cbd34e176356919cdf290fa3b
private def seed34 : ℕ := 0x14776ba07661fec7dac4093ef8ec6dc2cd4f35b5114c42dfb55455ea0f7af8551c2f1723ee0aa0ec2b378ef03f132f181f95b535159258c85666eef94609acb
private def seed35 : ℕ := 0x6edeb57a146caaa6d022066f650c667daa0a7599f0693cdfff14010f8817a44042b7e3d75b6ebf9dc7a50815edd0d455a1933b2042a2fdef82a59dd08271e5b
private def seed36 : ℕ := 0x4ecd0566a4990b969a45f36ffe1646cbd2b11de574beedc9e06238e6e8656d7c0d773561793a419354a338fd1c384e7927ebb1b7b4f887e03105348427894eb
private def seed37 : ℕ := 0x28d97c537c2adf860b82c17818e7f4b352b45e6636aa74805ee3fe99117602a9e30e10dd86903f85660d474e7107f63789773f8c95866d0332c4fa92340e7b
private def seed38 : ℕ := 0x38eb9fe5fd8724e9c84e20263753ee9bcaed923ee4c86d85a14226b7081cbba808462262256fe9ecf14390d85b58b28f73443d7b2b92795e398549acc139b0b
private def seed39 : ℕ := 0x70e676e98e31136b2eb845ed82436814e2e67d1094350ad567206bef4bf3b67703433c794f797afc9aaea94b5cc834c5b8bb4fc578a2fe567f21401e93c4a9b
private def seed40 : ℕ := 0x4a15cee6705f6bb24f96d174b5c19f4f452bee94bf7597d6633f9c325c978d507b4cae92e1605087dbfbd5d7d80f1d189080bb743737bd9bee9b46528ce2d2b
private def seed41 : ℕ := 0x27eb061a8e4bbcc7914d32db012315fcb2025b5fc0aeee95ce12e2cde60af92605647afa3f7b5247155482bc04c09d737832b6692107d99a0f86f7c47452bb

def inverses : Array ℕ := #[
  seed0,
  (seed0 + seedModulus * 0) / 3,
  (seed0 + seedModulus * 3) / 9,
  (seed0 + seedModulus * 21) / 27,
  seed1,
  (seed1 + seedModulus * 0) / 3,
  (seed1 + seedModulus * 6) / 9,
  (seed1 + seedModulus * 24) / 27,
  seed2,
  (seed2 + seedModulus * 2) / 3,
  (seed2 + seedModulus * 8) / 9,
  (seed2 + seedModulus * 26) / 27,
  seed3,
  (seed3 + seedModulus * 0) / 3,
  (seed3 + seedModulus * 0) / 9,
  (seed3 + seedModulus * 18) / 27,
  seed4,
  (seed4 + seedModulus * 2) / 3,
  (seed4 + seedModulus * 5) / 9,
  (seed4 + seedModulus * 23) / 27,
  seed5,
  (seed5 + seedModulus * 2) / 3,
  (seed5 + seedModulus * 2) / 9,
  (seed5 + seedModulus * 11) / 27,
  seed6,
  (seed6 + seedModulus * 1) / 3,
  (seed6 + seedModulus * 7) / 9,
  (seed6 + seedModulus * 16) / 27,
  seed7,
  (seed7 + seedModulus * 1) / 3,
  (seed7 + seedModulus * 7) / 9,
  (seed7 + seedModulus * 25) / 27,
  seed8,
  (seed8 + seedModulus * 1) / 3,
  (seed8 + seedModulus * 1) / 9,
  (seed8 + seedModulus * 10) / 27,
  seed9,
  (seed9 + seedModulus * 0) / 3,
  (seed9 + seedModulus * 6) / 9,
  (seed9 + seedModulus * 24) / 27,
  seed10,
  (seed10 + seedModulus * 2) / 3,
  (seed10 + seedModulus * 2) / 9,
  (seed10 + seedModulus * 20) / 27,
  seed11,
  (seed11 + seedModulus * 1) / 3,
  (seed11 + seedModulus * 7) / 9,
  (seed11 + seedModulus * 16) / 27,
  seed12,
  (seed12 + seedModulus * 0) / 3,
  (seed12 + seedModulus * 0) / 9,
  (seed12 + seedModulus * 9) / 27,
  seed13,
  (seed13 + seedModulus * 0) / 3,
  (seed13 + seedModulus * 0) / 9,
  (seed13 + seedModulus * 0) / 27,
  seed14,
  (seed14 + seedModulus * 0) / 3,
  (seed14 + seedModulus * 0) / 9,
  (seed14 + seedModulus * 0) / 27,
  seed15,
  (seed15 + seedModulus * 0) / 3,
  (seed15 + seedModulus * 0) / 9,
  (seed15 + seedModulus * 9) / 27,
  seed16,
  (seed16 + seedModulus * 1) / 3,
  (seed16 + seedModulus * 4) / 9,
  (seed16 + seedModulus * 13) / 27,
  seed17,
  (seed17 + seedModulus * 1) / 3,
  (seed17 + seedModulus * 1) / 9,
  (seed17 + seedModulus * 19) / 27,
  seed18,
  (seed18 + seedModulus * 0) / 3,
  (seed18 + seedModulus * 3) / 9,
  (seed18 + seedModulus * 3) / 27,
  seed19,
  (seed19 + seedModulus * 2) / 3,
  (seed19 + seedModulus * 2) / 9,
  (seed19 + seedModulus * 2) / 27,
  seed20,
  (seed20 + seedModulus * 2) / 3,
  (seed20 + seedModulus * 5) / 9,
  (seed20 + seedModulus * 14) / 27,
  seed21,
  (seed21 + seedModulus * 1) / 3,
  (seed21 + seedModulus * 4) / 9,
  (seed21 + seedModulus * 13) / 27,
  seed22,
  (seed22 + seedModulus * 1) / 3,
  (seed22 + seedModulus * 1) / 9,
  (seed22 + seedModulus * 1) / 27,
  seed23,
  (seed23 + seedModulus * 1) / 3,
  (seed23 + seedModulus * 4) / 9,
  (seed23 + seedModulus * 4) / 27,
  seed24,
  (seed24 + seedModulus * 0) / 3,
  (seed24 + seedModulus * 0) / 9,
  (seed24 + seedModulus * 9) / 27,
  seed25,
  (seed25 + seedModulus * 1) / 3,
  (seed25 + seedModulus * 7) / 9,
  (seed25 + seedModulus * 7) / 27,
  seed26,
  (seed26 + seedModulus * 1) / 3,
  (seed26 + seedModulus * 1) / 9,
  (seed26 + seedModulus * 10) / 27,
  seed27,
  (seed27 + seedModulus * 1) / 3,
  (seed27 + seedModulus * 4) / 9,
  (seed27 + seedModulus * 13) / 27,
  seed28,
  (seed28 + seedModulus * 1) / 3,
  (seed28 + seedModulus * 1) / 9,
  (seed28 + seedModulus * 10) / 27,
  seed29,
  (seed29 + seedModulus * 1) / 3,
  (seed29 + seedModulus * 1) / 9,
  (seed29 + seedModulus * 19) / 27,
  seed30,
  (seed30 + seedModulus * 0) / 3,
  (seed30 + seedModulus * 0) / 9,
  (seed30 + seedModulus * 9) / 27,
  seed31,
  (seed31 + seedModulus * 2) / 3,
  (seed31 + seedModulus * 5) / 9,
  (seed31 + seedModulus * 5) / 27,
  seed32,
  (seed32 + seedModulus * 2) / 3,
  (seed32 + seedModulus * 5) / 9,
  (seed32 + seedModulus * 23) / 27,
  seed33,
  (seed33 + seedModulus * 0) / 3,
  (seed33 + seedModulus * 3) / 9,
  (seed33 + seedModulus * 12) / 27,
  seed34,
  (seed34 + seedModulus * 1) / 3,
  (seed34 + seedModulus * 7) / 9,
  (seed34 + seedModulus * 16) / 27,
  seed35,
  (seed35 + seedModulus * 1) / 3,
  (seed35 + seedModulus * 4) / 9,
  (seed35 + seedModulus * 22) / 27,
  seed36,
  (seed36 + seedModulus * 1) / 3,
  (seed36 + seedModulus * 1) / 9,
  (seed36 + seedModulus * 1) / 27,
  seed37,
  (seed37 + seedModulus * 0) / 3,
  (seed37 + seedModulus * 0) / 9,
  (seed37 + seedModulus * 9) / 27,
  seed38,
  (seed38 + seedModulus * 2) / 3,
  (seed38 + seedModulus * 8) / 9,
  (seed38 + seedModulus * 17) / 27,
  seed39,
  (seed39 + seedModulus * 1) / 3,
  (seed39 + seedModulus * 1) / 9,
  (seed39 + seedModulus * 19) / 27,
  seed40,
  (seed40 + seedModulus * 1) / 3,
  (seed40 + seedModulus * 1) / 9,
  (seed40 + seedModulus * 1) / 27,
  seed41,
  (seed41 + seedModulus * 0) / 3
]

private theorem band0 : band 166 174 inverses 0 := by decide
private theorem band1 : band 166 174 inverses 1 := by decide
private theorem band2 : band 166 174 inverses 2 := by decide
private theorem band3 : band 166 174 inverses 3 := by decide
private theorem band4 : band 166 174 inverses 4 := by decide
private theorem band5 : band 166 174 inverses 5 := by decide
private theorem band6 : band 166 174 inverses 6 := by decide
private theorem band7 : band 166 174 inverses 7 := by decide
private theorem band8 : band 166 174 inverses 8 := by decide
private theorem band9 : band 166 174 inverses 9 := by decide
private theorem band10 : band 166 174 inverses 10 := by decide
private theorem band11 : band 166 174 inverses 11 := by decide
private theorem band12 : band 166 174 inverses 12 := by decide
private theorem band13 : band 166 174 inverses 13 := by decide
private theorem band14 : band 166 174 inverses 14 := by decide
private theorem band15 : band 166 174 inverses 15 := by decide
private theorem band16 : band 166 174 inverses 16 := by decide
private theorem band17 : band 166 174 inverses 17 := by decide
private theorem band18 : band 166 174 inverses 18 := by decide
private theorem band19 : band 166 174 inverses 19 := by decide
private theorem band20 : band 166 174 inverses 20 := by decide
private theorem band21 : band 166 174 inverses 21 := by decide
private theorem band22 : band 166 174 inverses 22 := by decide
private theorem band23 : band 166 174 inverses 23 := by decide
private theorem band24 : band 166 174 inverses 24 := by decide
private theorem band25 : band 166 174 inverses 25 := by decide
private theorem band26 : band 166 174 inverses 26 := by decide
private theorem band27 : band 166 174 inverses 27 := by decide
private theorem band28 : band 166 174 inverses 28 := by decide
private theorem band29 : band 166 174 inverses 29 := by decide
private theorem band30 : band 166 174 inverses 30 := by decide
private theorem band31 : band 166 174 inverses 31 := by decide
private theorem band32 : band 166 174 inverses 32 := by decide
private theorem band33 : band 166 174 inverses 33 := by decide
private theorem band34 : band 166 174 inverses 34 := by decide
private theorem band35 : band 166 174 inverses 35 := by decide
private theorem band36 : band 166 174 inverses 36 := by decide
private theorem band37 : band 166 174 inverses 37 := by decide
private theorem band38 : band 166 174 inverses 38 := by decide
private theorem band39 : band 166 174 inverses 39 := by decide
private theorem band40 : band 166 174 inverses 40 := by decide
private theorem band41 : band 166 174 inverses 41 := by decide

private theorem all_bands : ∀ b : Fin 42, band 166 174 inverses b.val := by
  intro b
  fin_cases b
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31
  · exact band32
  · exact band33
  · exact band34
  · exact band35
  · exact band36
  · exact band37
  · exact band38
  · exact band39
  · exact band40
  · exact band41

theorem checked : certificate 166 174 inverses :=
  certificate_of_bands (blocks := 42) (by decide) all_bands

example : ¬cell 166 173 123 4 (inverses[122]?.getD 0) := by decide

end CollatzConjecture.TwoRiseData166


namespace CollatzConjecture.TwoRiseData220
open TwoRiseSmallData TwoRiseDataBlocks
set_option maxHeartbeats 30000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

private def seedModulus : ℕ := 2 ^ 667
private def seed0 : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def seed1 : ℕ := 0x3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183b
private def seed2 : ℕ := 0x52c8bca423387c56b999046f627833eba88bf236a6de6e5ec346385e5f631805b9032fbedd7ea40f3e42ab651f6f9469c417fbbbe65a14a0b43692e434b36ecca38366aefc15cc5d979cd7546c435f3126758cb
private def seed3 : ℕ := 0x2bb04e2e45f7374370e89aeb406cf0d6a996455c543ba28c3b4cb8012a439800121629ad05e51e784975c2e7f6e817f4a9ed5547d9c1e6f880a504f955fbe4ec67278c545548f5e18ceef92d4a072719e407c5b
private def seed4 : ℕ := 0x1057828ba20c889560357087a5241c41dc2af10dc826a9834fbe93a785433471c7559b60f36e491149992855095e8509576e630735419a8e213171d6d4d08aba3a29931d7c4fe9c06a094572563f4c55a7292eb
private def seed5 : ℕ := 0x571d865a37ba9fb5fe06fb117a233613c6ab3262253c86d55fcc9fd8fb5300a5c0172e2a48894345be89cac5001d9c81b2112a4f19f101e8788230d015971e28399b60a18c98b0b6860cc1a5c1dadb0437cac7b
private def seed6 : ℕ := 0x50167ceafd870b74064bf022fb2fd794c99055f491d7a92bb87dc915a449b7510f037259040e5629f28cc34b1f9b3ad2319b137c3c5ea135701ae4287eafb15c26a31a7a17dbf58a2794b360dc77a3e39b8d90b
private def seed7 : ℕ := 0x7458c57e290e4f275bbb6819b73fcceedfb9172f442bbfb7d930f5d72e4670e165523723dd48de4c5ea6155fbe0513b06c11b78c9872f230112fbd4930f8b0044c542fbbf9f93beb95082823f61470a3fec289b
private def seed8 : ℕ := 0x3f10e5fe65a485b7cb6773101eb4ef912bd932daa85908b018ce095b267f4a15bee168fa1f2d258285e8c436e90fdd7a46dd740b379c4885558ba6aebb12df68596fa81871b4108acf45a1ae45688c73cd6ab2b
private def seed9 : ℕ := 0x8ae0929110eac51480ac235ed6a87b2c7a706f2e5a248cc721581b21ceb72b14191014bc77efa246077cfdac081c6af56354d48d4708bf5010e5db64e2951c53d274ded56bcb1311f00dc11f43704e4fc370bb
private def seed10 : ℕ := 0x4f1e97d1197e99d4c1adf5c174b5769d12446eb3fc839571242c832e722282ff07216526dc897806c5243e9d90994e4e04398c040f43c2849ae0928a26e410cfddfd532288f8d919e3f03548e9bb25fc818894b
private def seed11 : ℕ := 0x6f9814d655a5e89d7da67e4b1467604778530486f679b927529e930092cab29ada297fab257cf4d6ff45fa73b9180420916f53e6c4239a1aebc9e2344602d0ccd67e63006d25d66eefd9e10d8ac96becfe704db
private def seed12 : ℕ := 0x2290198a8c1e7e218c9ceb6f8b5049e147042f769abf21e40a8060a131383b180903ac3e298c9ab9f68271b593aaf691c8e81728c65f411cc6dc9103ce4be2f90c212a4f04820c20f97ac9e3b905a5ad97af36b
private def seed13 : ℕ := 0x491e39344742bf2fd2541c30c8d4be8aaeb4332763e2c135621ade6d7262ab656eba83b4ea63b60ef01492c95a511f7d0f1f4f4c5af15f9e614517e9ec6c64c70678821a426d0ff3c3dec01f417e7d4dfeb64fb
private def seed14 : ℕ := 0x1706b1b1a210a06290d1a18880e62e996a7400a1abe65ae10dda67e1bf0ab31a8944ac4aecc52e7e9aaaebb050209b40c0fa10c80dc3c5218f6c4f4ebd635041aabf1e0cf756ae062b812b7552fb3d98aaa698b
private def seed15 : ℕ := 0x624273f8b6262195c293f88343f63324a8d206542b35696b13224d226455772640e790596b3829a911b6421e9f039023909aca7a918d7a8850c872c1c320d4be70b9ab09a43d1e97c7a5f0bbeae6a844415111b
private def seed16 : ℕ := 0x1da8539ac63309e56789ba606f74d139576ae3a2396c1dbef398208ea595992cb81c248c2a68fd5a94c30a4c3ada1e3953f544debf6d3414a557ced94e42c693bbdc5dc411d481f53b5a8adf8df634a53036bab
private def seed17 : ℕ := 0x541e85c5dc855eefde8347d4f192d32cf46fefd8ea95e0c325c5d427afdf14daa04c3304e4144256739d45a872811cd14ce36c4e9a112691a339f9127c39b699870f5ccfda4b509de449cf25867e4c80758893b
private def seed18 : ℕ := 0x75fa0e4b2253d1c3c0606f810c76c03c9ab8b0c9ca01d9b03c8405c799dffd18d29252cd7e13368c2108433af7eea18a7c356026e5752666ef0d5b919c65d92afb58aef915a86f9cd0401f007699435099279cb
private def seed19 : ℕ := 0x359aca72b4926ae2cfce9f66ba9f7da1eef27a4805a7876da1eeaabceeefcd65713788ec69da4faf8ea1498577ffc91afe5f79492beb52a59dd0c1ebac98f60a031a60f997f89914e6206584bf1803fdd5a4d5b
private def seed20 : ℕ := 0x6db2e60e0edf0acd125e34892b63f1bfa0f98317033af507acaa73e2ba422b9f46edb8ffc218d1938cd295736cf031e3e3891475d774aed8f54e6dd9d2b93271e6c11da4443f1e559762601170f9f9ba71413eb
private def seed21 : ℕ := 0x5e96c07845b6e6d9720129bc299f4231c5f01e101629d0750873e1d36446590849912835b9b4745d79d65a56c22291ffa7279e46fc56c61bf662f18dc03b2cdea408b4839bb4ed695a5cde6bac0fba6446edd7b
private def seed22 : ℕ := 0x48476459fa8a28c6a297b7d2ea63f103c664f09194d11bdb84d8581f0de143783379e40d4e24fe46af54d1b53820081f99c4709242533e7ec3d4f9802b75ab387a1fb660708a228933aef943b31ca37c7f4ba0b
private def seed23 : ℕ := 0x75d4a26c9150b7cfe2670244f96987b75af17196572bab02b5c9c832f3878592dddebd48db09f02d1e9be94e16d0fcf096710adf0a4ce12aa6c36b6065ac1e8eeb625de7e81afd441070c70728231e7679ab99b
private def seed24 : ℕ := 0x359a542d965654712f0ac0d171b24a5deaffd1feb2105771cfad2865c3cbf1d8ba0c3b39c9d0b71d0060bd5975384ef97d1dd70c3c2d322fef18893a1437da738acea58148657810a48c743c2342cdcee50ec2b
private def seed25 : ℕ := 0x4aeef13c9cb85fdb78adf5bd0e0baebeca032884b981c830cffefa2d80d6455b2b6220560bf9186255568714113fe7b0e842bd1fc188758ed06247399b1d224d473e99bf39c85d22f88ccbb4e3fdaa0c09261bb
private def seed26 : ℕ := 0x480945593dfbf48a9c5aa4380ff9d2bffc2c49310bc58d8880fcd3ae6390de173fbed750131c5bf4926faf7eaae12f1b77ce418b742ac566e620d178cf58da7f5fb1c2b0301eeb06c0b2b9d2d36844783f52a4b
private def seed27 : ℕ := 0x4b29336c8efcca2150f1510a2c71b396e9d44cc16547f8440e3c029d0463c3883031c372c42fc1ece55d087cd2b3c4883d8749802433188f7e19b069c9abc37cd4ef3b4addd42281a9e299ff713a2d179ba55db
private def seed28 : ℕ := 0x6df706f4b2c0c0200428e7b76f2a7d79f63eab9d4075d3a858ab68541c7fa6c278b19a1ddc7f0264e6631fb5b06dad17ce3113ded10a1cbf66b14e07a083b366ad4ba513e32239509cf627d3bf070a09c5df46b
private def seed29 : ℕ := 0x77e048c6f8b9b032f691e34179789f92e36f641810992889fac611172970317756d2c9038776819c1c20d425022d99d7351d0ce325589e612d83c4e9f8800bb241596d7eaa4f6f532b06330f4191783902715fb
private def seed30 : ℕ := 0x147162dfb0e5d916c0ac77be701def01d03d6cb148e572473bfc1fd0e0e819e5076493dd473407ebcdc7843306590e8a8ee0c0f300760846bb07f2a0e9c8b121ce3d27471839de9be4163332c1997fe76b7ca8b
private def seed31 : ℕ := 0x5f1133c9df6b2248f8e5af4e33f3ba42648bd1ef39c9f19bbe5ec457e97e1fecb43d4a844fe432aa6ad6375c48c50cd24d9da39138e503433e5bc0a002e2df6bdfc7ddb82fb4dcd2846568eda9e5735b59d221b
private def seed32 : ℕ := 0x9132ce2e3273fa21609281716c3cc9233cf2884889d5b7a0582c00dba30f6e9a3690d8fdb0f7590537de766466de3b6be967d4752e00fd7be6644bf9ae65b408aa9f9417bd9257ddbb5666e6412a29bfdf2cab
private def seed33 : ℕ := 0x2609b7dce009f74dda589b5bf07a841b16c358fe79c90dc575019d3c3806ececc2cebaa2f60ffe4a792128c85faf2f0ee5e892edeae6525e515ceab9ac943a03f511e6a1fe5e55cbd34e176356919cdf290fa3b
private def seed34 : ℕ := 0x1697d2dccd099ac1c0534449d38fbc199e4e437814776ba07661fec7dac4093ef8ec6dc2cd4f35b5114c42dfb55455ea0f7af8551c2f1723ee0aa0ec2b378ef03f132f181f95b535159258c85666eef94609acb
private def seed35 : ℕ := 0x689341d028750e8d7426f4337ab5ec32e25975c56edeb57a146caaa6d022066f650c667daa0a7599f0693cdfff14010f8817a44042b7e3d75b6ebf9dc7a50815edd0d455a1933b2042a2fdef82a59dd08271e5b
private def seed36 : ℕ := 0x46d2691bda92d3eec88b8aea83185e9202cb6044cecd0566a4990b969a45f36ffe1646cbd2b11de574beedc9e06238e6e8656d7c0d773561793a419354a338fd1c384e7927ebb1b7b4f887e03105348427894eb
private def seed37 : ℕ := 0x646e0df08a9984325af83dc3af7214216854af04028d97c537c2adf860b82c17818e7f4b352b45e6636aa74805ee3fe99117602a9e30e10dd86903f85660d474e7107f63789773f8c95866d0332c4fa92340e7b
private def seed38 : ℕ := 0x7956b128e54444009f25d483ff01688b7963055238eb9fe5fd8724e9c84e20263753ee9bcaed923ee4c86d85a14226b7081cbba808462262256fe9ecf14390d85b58b28f73443d7b2b92795e398549acc139b0b
private def seed39 : ℕ := 0x78043b1377c4cb1c73be18bf425babf514762926f0e676e98e31136b2eb845ed82436814e2e67d1094350ad567206bef4bf3b67703433c794f797afc9aaea94b5cc834c5b8bb4fc578a2fe567f21401e93c4a9b
private def seed40 : ℕ := 0x73426c2fa5d305ab0496e3dc6f6fbfc0a7c23fb7ca15cee6705f6bb24f96d174b5c19f4f452bee94bf7597d6633f9c325c978d507b4cae92e1605087dbfbd5d7d80f1d189080bb743737bd9bee9b46528ce2d2b
private def seed41 : ℕ := 0x79858f8ecf7ab437d6f861a0bf01612ea0188587027eb061a8e4bbcc7914d32db012315fcb2025b5fc0aeee95ce12e2cde60af92605647afa3f7b5247155482bc04c09d737832b6692107d99a0f86f7c47452bb
private def seed42 : ℕ := 0x211aeecf31f8088bc04898e8b35882c7afcdbc1e1c79a9af0867f5ad30e6f9202b42985031ea45ff16131912aef94c6c02bed2c298e49ee8e26b5abaeb46956f284cca64a1deda9c21687ff86a4899147f4cb4b
private def seed43 : ℕ := 0x1b45dd05b7ecf04d93c1afb7055fe854a35b08a4b7a9021848cb8e1842f95ebaddc4c5d4be3ef10fca8b4c29512c2a07a78a41cfd5a401f63baf270bca04082a756f90b88d0f64ac981dbc0c8c5fb609bc0a6db
private def seed44 : ℕ := 0x5a6928a793a745564a83f8b01630976957599e21a373dd42ab90bc39303bf7b02257c33b83edd0687dc282854036460cbc899bad3b86c3f98ef5853908d0a4724d4d3aacf1f06337dbf3b9a15710fbed283f56b
private def seed45 : ℕ := 0x3d2a627a2ae8c7f79576914add822e1dbeb5412980700c368d2e08a50d3cca2b42cb5ae7736812601ad627898bdabe7e93b5d8d5e44a5ae9cc095a23783524cbaec81086e038b2366b03024aaee6ecfc9b5c6fb
private def seed46 : ℕ := 0x75b182cbc7a40f1c572db5f11f2ddaa4b680a84f86538e5f7d00917d4c03e9364331eaffb26994c52318c47050bd2b702e120c28910a664218a4760d14726f12512b8e6d1f366da82d916b7c2e67fc9ad282b8b
private def seed47 : ℕ := 0x7b21cbe2e92e45b7a8951b87b7b18dc2d2d8807f66cb4d9c0b0653f810bdad8bbb4c77d6e8eb2e156591b04098b352b588785252ac7511109e5434067b82fe35f45c312a6f00ac053c9ca8d54943a776d98331b
private def seed48 : ℕ := 0x5ec13515c3ab3ce8fbc2a1866a906a0be2ff832aa8c675e57b6536c3da47df608a36ac256b2bfd688f79e5bb44416c7a5704a55caccbb784f226f7292a9c7b3cb72a397ef1916419593dfbc36c5c7d53a3dedab
private def seed49 : ℕ := 0x5e678565678d2cffb7419cdbbbc8e4dd619e04c7a344d20c5089269a1f23a71a79ce1b68c21cfcceb91477c64336893d8f4be8c1ef2b99f828ea5b8b91e8a5ddfbf0b804ba4a7c7ebb9225dfa5aef810d5c6b3b
private def seed50 : ℕ := 0x502d86633a2ad44f02432e2ef5ad259746bc6b840b7f44f6aba9330b625c182fbbf910240f09d6dfc965637439b7fb5f9326dcf2977ef542460936dbcc12acb6e381643f44ab9614870e723ecf7a4245bd1bbcb
private def seed51 : ℕ := 0x1f03b8f7be5905c81626c15c3bec039fe46dc8703f5a10a76418365bcb7c656f34e3784c4c099a5b41b23d46f73b2907803c8777eee8488f0a589b8a9d6234b33edbabe77f447d1cb2a7af3cd3276f6f7a6ef5b
private def seed52 : ℕ := 0x787b4e22a9db2c517b886133b4e34f0e9daf2eb8b1c510021109c7c83e8fc20adaba1dedfa9e24abcb1529d7ca29d1196065e211487af76a0fee218673b88564302ef57af4ede1f08d4470c7dcae50635a015eb
private def seed53 : ℕ := 0x1930ee006d8dc47f6cfb5cdab6619f002e3191f5a3613f685262189703eecfd3e3186bd387d5b499d3198b940bfa31fd271db3c7531152111ca42004d20570439b75849c61d6b09dd57f43c341ef30665cc3f7b
private def seed54 : ℕ := 0x11b1977b43b90f1160290777a36fd28e39758cdd1b4d0d6cbea58e869ae9aa126b1995dfd8972e79ff7217d8bdc70a193fb15ab69be3c4f6bad29e6b842c5065f87011708c450557482aa857be7191faf157c0b

def inverses : Array ℕ := #[
  seed0,
  (seed0 + seedModulus * 1) / 3,
  (seed0 + seedModulus * 4) / 9,
  (seed0 + seedModulus * 4) / 27,
  seed1,
  (seed1 + seedModulus * 1) / 3,
  (seed1 + seedModulus * 7) / 9,
  (seed1 + seedModulus * 25) / 27,
  seed2,
  (seed2 + seedModulus * 0) / 3,
  (seed2 + seedModulus * 0) / 9,
  (seed2 + seedModulus * 0) / 27,
  seed3,
  (seed3 + seedModulus * 1) / 3,
  (seed3 + seedModulus * 1) / 9,
  (seed3 + seedModulus * 10) / 27,
  seed4,
  (seed4 + seedModulus * 1) / 3,
  (seed4 + seedModulus * 1) / 9,
  (seed4 + seedModulus * 1) / 27,
  seed5,
  (seed5 + seedModulus * 2) / 3,
  (seed5 + seedModulus * 5) / 9,
  (seed5 + seedModulus * 23) / 27,
  seed6,
  (seed6 + seedModulus * 1) / 3,
  (seed6 + seedModulus * 1) / 9,
  (seed6 + seedModulus * 19) / 27,
  seed7,
  (seed7 + seedModulus * 0) / 3,
  (seed7 + seedModulus * 3) / 9,
  (seed7 + seedModulus * 12) / 27,
  seed8,
  (seed8 + seedModulus * 2) / 3,
  (seed8 + seedModulus * 5) / 9,
  (seed8 + seedModulus * 5) / 27,
  seed9,
  (seed9 + seedModulus * 2) / 3,
  (seed9 + seedModulus * 5) / 9,
  (seed9 + seedModulus * 23) / 27,
  seed10,
  (seed10 + seedModulus * 1) / 3,
  (seed10 + seedModulus * 7) / 9,
  (seed10 + seedModulus * 16) / 27,
  seed11,
  (seed11 + seedModulus * 0) / 3,
  (seed11 + seedModulus * 3) / 9,
  (seed11 + seedModulus * 21) / 27,
  seed12,
  (seed12 + seedModulus * 1) / 3,
  (seed12 + seedModulus * 1) / 9,
  (seed12 + seedModulus * 19) / 27,
  seed13,
  (seed13 + seedModulus * 2) / 3,
  (seed13 + seedModulus * 5) / 9,
  (seed13 + seedModulus * 14) / 27,
  seed14,
  (seed14 + seedModulus * 2) / 3,
  (seed14 + seedModulus * 8) / 9,
  (seed14 + seedModulus * 8) / 27,
  seed15,
  (seed15 + seedModulus * 0) / 3,
  (seed15 + seedModulus * 0) / 9,
  (seed15 + seedModulus * 18) / 27,
  seed16,
  (seed16 + seedModulus * 2) / 3,
  (seed16 + seedModulus * 8) / 9,
  (seed16 + seedModulus * 26) / 27,
  seed17,
  (seed17 + seedModulus * 2) / 3,
  (seed17 + seedModulus * 2) / 9,
  (seed17 + seedModulus * 20) / 27,
  seed18,
  (seed18 + seedModulus * 0) / 3,
  (seed18 + seedModulus * 6) / 9,
  (seed18 + seedModulus * 6) / 27,
  seed19,
  (seed19 + seedModulus * 0) / 3,
  (seed19 + seedModulus * 6) / 9,
  (seed19 + seedModulus * 15) / 27,
  seed20,
  (seed20 + seedModulus * 2) / 3,
  (seed20 + seedModulus * 5) / 9,
  (seed20 + seedModulus * 5) / 27,
  seed21,
  (seed21 + seedModulus * 0) / 3,
  (seed21 + seedModulus * 0) / 9,
  (seed21 + seedModulus * 18) / 27,
  seed22,
  (seed22 + seedModulus * 2) / 3,
  (seed22 + seedModulus * 2) / 9,
  (seed22 + seedModulus * 20) / 27,
  seed23,
  (seed23 + seedModulus * 0) / 3,
  (seed23 + seedModulus * 6) / 9,
  (seed23 + seedModulus * 6) / 27,
  seed24,
  (seed24 + seedModulus * 2) / 3,
  (seed24 + seedModulus * 2) / 9,
  (seed24 + seedModulus * 20) / 27,
  seed25,
  (seed25 + seedModulus * 0) / 3,
  (seed25 + seedModulus * 0) / 9,
  (seed25 + seedModulus * 18) / 27,
  seed26,
  (seed26 + seedModulus * 2) / 3,
  (seed26 + seedModulus * 2) / 9,
  (seed26 + seedModulus * 20) / 27,
  seed27,
  (seed27 + seedModulus * 0) / 3,
  (seed27 + seedModulus * 6) / 9,
  (seed27 + seedModulus * 15) / 27,
  seed28,
  (seed28 + seedModulus * 0) / 3,
  (seed28 + seedModulus * 3) / 9,
  (seed28 + seedModulus * 21) / 27,
  seed29,
  (seed29 + seedModulus * 0) / 3,
  (seed29 + seedModulus * 3) / 9,
  (seed29 + seedModulus * 12) / 27,
  seed30,
  (seed30 + seedModulus * 0) / 3,
  (seed30 + seedModulus * 6) / 9,
  (seed30 + seedModulus * 6) / 27,
  seed31,
  (seed31 + seedModulus * 2) / 3,
  (seed31 + seedModulus * 5) / 9,
  (seed31 + seedModulus * 5) / 27,
  seed32,
  (seed32 + seedModulus * 0) / 3,
  (seed32 + seedModulus * 6) / 9,
  (seed32 + seedModulus * 24) / 27,
  seed33,
  (seed33 + seedModulus * 2) / 3,
  (seed33 + seedModulus * 5) / 9,
  (seed33 + seedModulus * 14) / 27,
  seed34,
  (seed34 + seedModulus * 0) / 3,
  (seed34 + seedModulus * 3) / 9,
  (seed34 + seedModulus * 12) / 27,
  seed35,
  (seed35 + seedModulus * 2) / 3,
  (seed35 + seedModulus * 8) / 9,
  (seed35 + seedModulus * 17) / 27,
  seed36,
  (seed36 + seedModulus * 0) / 3,
  (seed36 + seedModulus * 0) / 9,
  (seed36 + seedModulus * 9) / 27,
  seed37,
  (seed37 + seedModulus * 1) / 3,
  (seed37 + seedModulus * 4) / 9,
  (seed37 + seedModulus * 22) / 27,
  seed38,
  (seed38 + seedModulus * 0) / 3,
  (seed38 + seedModulus * 3) / 9,
  (seed38 + seedModulus * 21) / 27,
  seed39,
  (seed39 + seedModulus * 0) / 3,
  (seed39 + seedModulus * 0) / 9,
  (seed39 + seedModulus * 18) / 27,
  seed40,
  (seed40 + seedModulus * 1) / 3,
  (seed40 + seedModulus * 4) / 9,
  (seed40 + seedModulus * 22) / 27,
  seed41,
  (seed41 + seedModulus * 2) / 3,
  (seed41 + seedModulus * 2) / 9,
  (seed41 + seedModulus * 20) / 27,
  seed42,
  (seed42 + seedModulus * 2) / 3,
  (seed42 + seedModulus * 8) / 9,
  (seed42 + seedModulus * 17) / 27,
  seed43,
  (seed43 + seedModulus * 0) / 3,
  (seed43 + seedModulus * 3) / 9,
  (seed43 + seedModulus * 3) / 27,
  seed44,
  (seed44 + seedModulus * 2) / 3,
  (seed44 + seedModulus * 2) / 9,
  (seed44 + seedModulus * 11) / 27,
  seed45,
  (seed45 + seedModulus * 2) / 3,
  (seed45 + seedModulus * 2) / 9,
  (seed45 + seedModulus * 20) / 27,
  seed46,
  (seed46 + seedModulus * 2) / 3,
  (seed46 + seedModulus * 5) / 9,
  (seed46 + seedModulus * 23) / 27,
  seed47,
  (seed47 + seedModulus * 2) / 3,
  (seed47 + seedModulus * 5) / 9,
  (seed47 + seedModulus * 5) / 27,
  seed48,
  (seed48 + seedModulus * 2) / 3,
  (seed48 + seedModulus * 5) / 9,
  (seed48 + seedModulus * 5) / 27,
  seed49,
  (seed49 + seedModulus * 2) / 3,
  (seed49 + seedModulus * 5) / 9,
  (seed49 + seedModulus * 23) / 27,
  seed50,
  (seed50 + seedModulus * 1) / 3,
  (seed50 + seedModulus * 1) / 9,
  (seed50 + seedModulus * 19) / 27,
  seed51,
  (seed51 + seedModulus * 1) / 3,
  (seed51 + seedModulus * 4) / 9,
  (seed51 + seedModulus * 22) / 27,
  seed52,
  (seed52 + seedModulus * 0) / 3,
  (seed52 + seedModulus * 6) / 9,
  (seed52 + seedModulus * 15) / 27,
  seed53,
  (seed53 + seedModulus * 2) / 3,
  (seed53 + seedModulus * 2) / 9,
  (seed53 + seedModulus * 11) / 27,
  seed54,
  (seed54 + seedModulus * 2) / 3,
  (seed54 + seedModulus * 2) / 9,
  (seed54 + seedModulus * 20) / 27
]

private theorem band0 : band 220 226 inverses 0 := by decide
private theorem band1 : band 220 226 inverses 1 := by decide
private theorem band2 : band 220 226 inverses 2 := by decide
private theorem band3 : band 220 226 inverses 3 := by decide
private theorem band4 : band 220 226 inverses 4 := by decide
private theorem band5 : band 220 226 inverses 5 := by decide
private theorem band6 : band 220 226 inverses 6 := by decide
private theorem band7 : band 220 226 inverses 7 := by decide
private theorem band8 : band 220 226 inverses 8 := by decide
private theorem band9 : band 220 226 inverses 9 := by decide
private theorem band10 : band 220 226 inverses 10 := by decide
private theorem band11 : band 220 226 inverses 11 := by decide
private theorem band12 : band 220 226 inverses 12 := by decide
private theorem band13 : band 220 226 inverses 13 := by decide
private theorem band14 : band 220 226 inverses 14 := by decide
private theorem band15 : band 220 226 inverses 15 := by decide
private theorem band16 : band 220 226 inverses 16 := by decide
private theorem band17 : band 220 226 inverses 17 := by decide
private theorem band18 : band 220 226 inverses 18 := by decide
private theorem band19 : band 220 226 inverses 19 := by decide
private theorem band20 : band 220 226 inverses 20 := by decide
private theorem band21 : band 220 226 inverses 21 := by decide
private theorem band22 : band 220 226 inverses 22 := by decide
private theorem band23 : band 220 226 inverses 23 := by decide
private theorem band24 : band 220 226 inverses 24 := by decide
private theorem band25 : band 220 226 inverses 25 := by decide
private theorem band26 : band 220 226 inverses 26 := by decide
private theorem band27 : band 220 226 inverses 27 := by decide
private theorem band28 : band 220 226 inverses 28 := by decide
private theorem band29 : band 220 226 inverses 29 := by decide
private theorem band30 : band 220 226 inverses 30 := by decide
private theorem band31 : band 220 226 inverses 31 := by decide
private theorem band32 : band 220 226 inverses 32 := by decide
private theorem band33 : band 220 226 inverses 33 := by decide
private theorem band34 : band 220 226 inverses 34 := by decide
private theorem band35 : band 220 226 inverses 35 := by decide
private theorem band36 : band 220 226 inverses 36 := by decide
private theorem band37 : band 220 226 inverses 37 := by decide
private theorem band38 : band 220 226 inverses 38 := by decide
private theorem band39 : band 220 226 inverses 39 := by decide
private theorem band40 : band 220 226 inverses 40 := by decide
private theorem band41 : band 220 226 inverses 41 := by decide
private theorem band42 : band 220 226 inverses 42 := by decide
private theorem band43 : band 220 226 inverses 43 := by decide
private theorem band44 : band 220 226 inverses 44 := by decide
private theorem band45 : band 220 226 inverses 45 := by decide
private theorem band46 : band 220 226 inverses 46 := by decide
private theorem band47 : band 220 226 inverses 47 := by decide
private theorem band48 : band 220 226 inverses 48 := by decide
private theorem band49 : band 220 226 inverses 49 := by decide
private theorem band50 : band 220 226 inverses 50 := by decide
private theorem band51 : band 220 226 inverses 51 := by decide
private theorem band52 : band 220 226 inverses 52 := by decide
private theorem band53 : band 220 226 inverses 53 := by decide
private theorem band54 : band 220 226 inverses 54 := by decide

private theorem all_bands : ∀ b : Fin 55, band 220 226 inverses b.val := by
  intro b
  fin_cases b
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31
  · exact band32
  · exact band33
  · exact band34
  · exact band35
  · exact band36
  · exact band37
  · exact band38
  · exact band39
  · exact band40
  · exact band41
  · exact band42
  · exact band43
  · exact band44
  · exact band45
  · exact band46
  · exact band47
  · exact band48
  · exact band49
  · exact band50
  · exact band51
  · exact band52
  · exact band53
  · exact band54

theorem checked : certificate 220 226 inverses :=
  certificate_of_bands (blocks := 55) (by decide) all_bands

example : ¬cell 220 223 75 1 (inverses[74]?.getD 0) := by decide

end CollatzConjecture.TwoRiseData220


namespace CollatzConjecture.TwoRiseData354
open TwoRiseSmallData TwoRiseDataBlocks
set_option maxHeartbeats 30000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

private def seedModulus : ℕ := 2 ^ 1071
private def seed0 : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def seed1 : ℕ := 0x1cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183b
private def seed2 : ℕ := 0x45e376ea4af10100608ec166c2f64f77b21131b24d205f4f1dcc0daeb62a0285eff34e5605ccfd696a31f838ea36f6c7550c152c8bca423387c56b999046f627833eba88bf236a6de6e5ec346385e5f631805b9032fbedd7ea40f3e42ab651f6f9469c417fbbbe65a14a0b43692e434b36ecca38366aefc15cc5d979cd7546c435f3126758cb
private def seed3 : ℕ := 0x2077bf190415f035bba944c20f0c85b8c94f39809efa1423bdff5bd2bfe0e9e85e9dde33a141bd99014fa116d37bf0156c81babb04e2e45f7374370e89aeb406cf0d6a996455c543ba28c3b4cb8012a439800121629ad05e51e784975c2e7f6e817f4a9ed5547d9c1e6f880a504f955fbe4ec67278c545548f5e18ceef92d4a072719e407c5b
private def seed4 : ℕ := 0x671dec3c5bb46b4308a3466135ea07f8ccc1c4a918160ce3ff2f6644f8e32bf96324b6e43165f289ca49aca7c9b8d6b792b8e9057828ba20c889560357087a5241c41dc2af10dc826a9834fbe93a785433471c7559b60f36e491149992855095e8509576e630735419a8e213171d6d4d08aba3a29931d7c4fe9c06a094572563f4c55a7292eb
private def seed5 : ℕ := 0x49f6e34fc1ec1a9bb11823a262a4130fb6ad0f11e3da58a729138c53063bb187d1d10bbd494d1c473b62e286cfec2893a6283571d865a37ba9fb5fe06fb117a233613c6ab3262253c86d55fcc9fd8fb5300a5c0172e2a48894345be89cac5001d9c81b2112a4f19f101e8788230d015971e28399b60a18c98b0b6860cc1a5c1dadb0437cac7b
private def seed6 : ℕ := 0x518177be9d421feef58b5c1820d29e42907a3c3c452ef14ac14c17db195c642ac3616547de23b7a862b55e73712f29965db4a50167ceafd870b74064bf022fb2fd794c99055f491d7a92bb87dc915a449b7510f037259040e5629f28cc34b1f9b3ad2319b137c3c5ea135701ae4287eafb15c26a31a7a17dbf58a2794b360dc77a3e39b8d90b
private def seed7 : ℕ := 0x31fe70187a0a4c3effdef47eb7b6bf955d7020593ce74bab96edf9f93933b56280d4f49bc05f417a2d772d69b8b4bafb890edf458c57e290e4f275bbb6819b73fcceedfb9172f442bbfb7d930f5d72e4670e165523723dd48de4c5ea6155fbe0513b06c11b78c9872f230112fbd4930f8b0044c542fbbf9f93beb95082823f61470a3fec289b
private def seed8 : ℕ := 0x3caaa5bac57510be684b71a2bfe5cfcc1d991685d7aa5c96a95e97a119fd7a568ca6f989d2f7b1cbc7ac23537a610bca376ba3f10e5fe65a485b7cb6773101eb4ef912bd932daa85908b018ce095b267f4a15bee168fa1f2d258285e8c436e90fdd7a46dd740b379c4885558ba6aebb12df68596fa81871b4108acf45a1ae45688c73cd6ab2b
private def seed9 : ℕ := 0x2b6a672e8d7fdd70f7ce5d0ea6b6fc3e91bf8504d0183a082e56804aae25e510def89476a3ca2b480bf2529be5110025430df88ae0929110eac51480ac235ed6a87b2c7a706f2e5a248cc721581b21ceb72b14191014bc77efa246077cfdac081c6af56354d48d4708bf5010e5db64e2951c53d274ded56bcb1311f00dc11f43704e4fc370bb
private def seed10 : ℕ := 0x6a699c2357148aa294712a3c3af274e453f8e2098a7865da2cd1a9170ba1a72c7487cf43d5c6724fe6dd10d28468819500d3ecf1e97d1197e99d4c1adf5c174b5769d12446eb3fc839571242c832e722282ff07216526dc897806c5243e9d90994e4e04398c040f43c2849ae0928a26e410cfddfd532288f8d919e3f03548e9bb25fc818894b
private def seed11 : ℕ := 0x20eb2e2caee6f83ae5635f5613b0d20923cd581fb904a59a65b06a6242839372539c8a75c696fe403241f067bc1a92fb84c03ef9814d655a5e89d7da67e4b1467604778530486f679b927529e930092cab29ada297fab257cf4d6ff45fa73b9180420916f53e6c4239a1aebc9e2344602d0ccd67e63006d25d66eefd9e10d8ac96becfe704db
private def seed12 : ℕ := 0x55bd5f6286e668334b85f7b20ce293f9cab6aeea44a7904446c94a01368cafa5c1d286733b57328bdab1cd3d547ebf71b8f292290198a8c1e7e218c9ceb6f8b5049e147042f769abf21e40a8060a131383b180903ac3e298c9ab9f68271b593aaf691c8e81728c65f411cc6dc9103ce4be2f90c212a4f04820c20f97ac9e3b905a5ad97af36b
private def seed13 : ℕ := 0x159a0aa8b8f95cf0d4af7b281fc3965ebcf8c61c2d183130401572b100ac674de5f2cbee75abbe40efbcaa0a3d17b030cfb72491e39344742bf2fd2541c30c8d4be8aaeb4332763e2c135621ade6d7262ab656eba83b4ea63b60ef01492c95a511f7d0f1f4f4c5af15f9e614517e9ec6c64c70678821a426d0ff3c3dec01f417e7d4dfeb64fb
private def seed14 : ℕ := 0x572e260eb9979f2c0f44896bf3c00b5680c0b36ef71342fa465270088196abf128c3c9a0f7f8a388b3f286d70a3c57822ecfb1706b1b1a210a06290d1a18880e62e996a7400a1abe65ae10dda67e1bf0ab31a8944ac4aecc52e7e9aaaebb050209b40c0fa10c80dc3c5218f6c4f4ebd635041aabf1e0cf756ae062b812b7552fb3d98aaa698b
private def seed15 : ℕ := 0x307bd4391217fecdf9de14a8d6c32939f4f2939912da4fd6d7c820fcf1cc21ba4931d314f342478cbfd9e8617839a243fa41c624273f8b6262195c293f88343f63324a8d206542b35696b13224d226455772640e790596b3829a911b6421e9f039023909aca7a918d7a8850c872c1c320d4be70b9ab09a43d1e97c7a5f0bbeae6a844415111b
private def seed16 : ℕ := 0x7f04b0727b7b8e351c5e65640f4b19cafcb3fb804f3ebe9d843e8525e36155bfedf0d009bd78eac2871bf9632dbb2e400c9231da8539ac63309e56789ba606f74d139576ae3a2396c1dbef398208ea595992cb81c248c2a68fd5a94c30a4c3ada1e3953f544debf6d3414a557ced94e42c693bbdc5dc411d481f53b5a8adf8df634a53036bab
private def seed17 : ℕ := 0x78162e6cdec250c49b36e4ceaadb005184b335ac40302e99a5fa736becaf07612f2f384bf8db911ed894e37952bcc7ae9e2e0d41e85c5dc855eefde8347d4f192d32cf46fefd8ea95e0c325c5d427afdf14daa04c3304e4144256739d45a872811cd14ce36c4e9a112691a339f9127c39b699870f5ccfda4b509de449cf25867e4c80758893b
private def seed18 : ℕ := 0x5eb7951dc9dc79188cfa5b519054e066246759280d6f364dbfadc2370f9062110095204cca2ef5264e869430e7bcccbc9ffa3f5fa0e4b2253d1c3c0606f810c76c03c9ab8b0c9ca01d9b03c8405c799dffd18d29252cd7e13368c2108433af7eea18a7c356026e5752666ef0d5b919c65d92afb58aef915a86f9cd0401f007699435099279cb
private def seed19 : ℕ := 0x61907d19a6d6799801bd8f5980339da2723a2a2fe6e1c49efc0ba06c22f523f9e390103384138aed828cb9235e83e93e60ca3359aca72b4926ae2cfce9f66ba9f7da1eef27a4805a7876da1eeaabceeefcd65713788ec69da4faf8ea1498577ffc91afe5f79492beb52a59dd0c1ebac98f60a031a60f997f89914e6206584bf1803fdd5a4d5b
private def seed20 : ℕ := 0x406a1481e59d8314d6ef6095a5edac9cdea51052c3a3f8f22909a00155c3d10967f1f9e107f3996b3a8028362a40d6a1f48d8edb2e60e0edf0acd125e34892b63f1bfa0f98317033af507acaa73e2ba422b9f46edb8ffc218d1938cd295736cf031e3e3891475d774aed8f54e6dd9d2b93271e6c11da4443f1e559762601170f9f9ba71413eb
private def seed21 : ℕ := 0x6c4084fe7173b8ed4b5849e23e190ec5e324cda234fbb40fa1b11b426308bd0cc212ca322f816d59d15098333c922ee58e14b5e96c07845b6e6d9720129bc299f4231c5f01e101629d0750873e1d36446590849912835b9b4745d79d65a56c22291ffa7279e46fc56c61bf662f18dc03b2cdea408b4839bb4ed695a5cde6bac0fba6446edd7b
private def seed22 : ℕ := 0x15e1310c9f6ce2ad98a2467169101ca077be15806c1c6432c2c94c303a1c8d654b165afd758656aeef9f050a1d31364eaf94cc8476459fa8a28c6a297b7d2ea63f103c664f09194d11bdb84d8581f0de143783379e40d4e24fe46af54d1b53820081f99c4709242533e7ec3d4f9802b75ab387a1fb660708a228933aef943b31ca37c7f4ba0b
private def seed23 : ℕ := 0x502c7b776e80f70c2acab894d261ff556cfc76066787303c98410be399b3779596bbb97ac1e1a5aa74dd0a7a18bab564e04ff5d4a26c9150b7cfe2670244f96987b75af17196572bab02b5c9c832f3878592dddebd48db09f02d1e9be94e16d0fcf096710adf0a4ce12aa6c36b6065ac1e8eeb625de7e81afd441070c70728231e7679ab99b
private def seed24 : ℕ := 0x3435c34179911650678a08704ff6fd3beaf2c34066669f71d31497e910837f1ac8370ef53b03883a0210c35db94d937f7c38f359a542d965654712f0ac0d171b24a5deaffd1feb2105771cfad2865c3cbf1d8ba0c3b39c9d0b71d0060bd5975384ef97d1dd70c3c2d322fef18893a1437da738acea58148657810a48c743c2342cdcee50ec2b
private def seed25 : ℕ := 0x3cb1a6c199345bee0799686685ba5b9ec3b0d300cb892b0e0c1660b0b45a1e037dbb261c4fbdac5935c0ff405df127bf3419fcaeef13c9cb85fdb78adf5bd0e0baebeca032884b981c830cffefa2d80d6455b2b6220560bf9186255568714113fe7b0e842bd1fc188758ed06247399b1d224d473e99bf39c85d22f88ccbb4e3fdaa0c09261bb
private def seed26 : ℕ := 0x57d73d624a8270f94a3144079bfee2b0be5bd12f90803b1293c535dd5facaa463870d1ccb418d30823e6e9ba8aa7bbffd7b9480945593dfbf48a9c5aa4380ff9d2bffc2c49310bc58d8880fcd3ae6390de173fbed750131c5bf4926faf7eaae12f1b77ce418b742ac566e620d178cf58da7f5fb1c2b0301eeb06c0b2b9d2d36844783f52a4b
private def seed27 : ℕ := 0x2c508fa6fd4ac46ecf446239af548ad771ecb67b7e556ea9b17f2a1d9a586df563343c361578e875898259dbfeebfb34f02a9cb29336c8efcca2150f1510a2c71b396e9d44cc16547f8440e3c029d0463c3883031c372c42fc1ece55d087cd2b3c4883d8749802433188f7e19b069c9abc37cd4ef3b4addd42281a9e299ff713a2d179ba55db
private def seed28 : ℕ := 0x3b52489f67c2eac08e13d431520a60f4d4221db99436cd2b004bafd347930c3d1d13ccaf0766e539fb8eafc651f5b985b7576df706f4b2c0c0200428e7b76f2a7d79f63eab9d4075d3a858ab68541c7fa6c278b19a1ddc7f0264e6631fb5b06dad17ce3113ded10a1cbf66b14e07a083b366ad4ba513e32239509cf627d3bf070a09c5df46b
private def seed29 : ℕ := 0x375abaeb946cfd6a6b9100c19e49182c6f9232fc63de11255dd3cfbd9859fd7108e94c9a35895d043161190646c77f8cf1539f7e048c6f8b9b032f691e34179789f92e36f641810992889fac611172970317756d2c9038776819c1c20d425022d99d7351d0ce325589e612d83c4e9f8800bb241596d7eaa4f6f532b06330f4191783902715fb
private def seed30 : ℕ := 0x676641847d1778111dc5bda393563c590adbe10646c3881ce7dfd97a707f87dea14b9254139fb874fd72f9fceac017b2ba49b947162dfb0e5d916c0ac77be701def01d03d6cb148e572473bfc1fd0e0e819e5076493dd473407ebcdc7843306590e8a8ee0c0f300760846bb07f2a0e9c8b121ce3d27471839de9be4163332c1997fe76b7ca8b
private def seed31 : ℕ := 0x64d503f827786375264b21f2378c205997d677b762d953da6e51c6a2b26063a7181d609f100b740e16178afccd2b753b186c5df1133c9df6b2248f8e5af4e33f3ba42648bd1ef39c9f19bbe5ec457e97e1fecb43d4a844fe432aa6ad6375c48c50cd24d9da39138e503433e5bc0a002e2df6bdfc7ddb82fb4dcd2846568eda9e5735b59d221b
private def seed32 : ℕ := 0x1f45000c8b8c8c4a233cfa191d2155bb9341db8d5364a88a9910cfe2675685f894d746b945ba9c4c0697fe8e2ec7a5cb004d309132ce2e3273fa21609281716c3cc9233cf2884889d5b7a0582c00dba30f6e9a3690d8fdb0f7590537de766466de3b6be967d4752e00fd7be6644bf9ae65b408aa9f9417bd9257ddbb5666e6412a29bfdf2cab
private def seed33 : ℕ := 0x73be7b428676ac660d13b73c5c039270eedae31b0759bc8cc5d71f02cb8c2142475e4fe2aeb02188d6feb74a725af567a45972609b7dce009f74dda589b5bf07a841b16c358fe79c90dc575019d3c3806ececc2cebaa2f60ffe4a792128c85faf2f0ee5e892edeae6525e515ceab9ac943a03f511e6a1fe5e55cbd34e176356919cdf290fa3b
private def seed34 : ℕ := 0x5070f80a4d830b9c1fc431ab696ea9506815aa4f5895a6ac679409dd44e22003fa8f62f62815232defb0f8c807bb9792a98901697d2dccd099ac1c0534449d38fbc199e4e437814776ba07661fec7dac4093ef8ec6dc2cd4f35b5114c42dfb55455ea0f7af8551c2f1723ee0aa0ec2b378ef03f132f181f95b535159258c85666eef94609acb
private def seed35 : ℕ := 0x56539148d18cadf8722b8231860ad900fe1fdf56501b21a9a276c41288c06bda1f89abe36f1cb4951c3e3bf5d3d93ac299cbf689341d028750e8d7426f4337ab5ec32e25975c56edeb57a146caaa6d022066f650c667daa0a7599f0693cdfff14010f8817a44042b7e3d75b6ebf9dc7a50815edd0d455a1933b2042a2fdef82a59dd08271e5b
private def seed36 : ℕ := 0xf49b91a2ed57d6833fa3755f1da353f38dda0c82d3c626411cee5f9e86782e968af86dce1c44e14cdc7e122a3ccf4155d8d946d2691bda92d3eec88b8aea83185e9202cb6044cecd0566a4990b969a45f36ffe1646cbd2b11de574beedc9e06238e6e8656d7c0d773561793a419354a338fd1c384e7927ebb1b7b4f887e03105348427894eb
private def seed37 : ℕ := 0x6827d8b628db289300c9210dd0f55fd9eba0b7768dad1ceaae2f30968014725a5a35a28a7220748f2bcefd1052ec6f6c8441e46e0df08a9984325af83dc3af7214216854af04028d97c537c2adf860b82c17818e7f4b352b45e6636aa74805ee3fe99117602a9e30e10dd86903f85660d474e7107f63789773f8c95866d0332c4fa92340e7b
private def seed38 : ℕ := 0xb24605d60081201b194b2ca7ad3f142574afcfb27386e0c086e4235d832956bebebe4ab2b265895719d325e3c1d059de9303f956b128e54444009f25d483ff01688b7963055238eb9fe5fd8724e9c84e20263753ee9bcaed923ee4c86d85a14226b7081cbba808462262256fe9ecf14390d85b58b28f73443d7b2b92795e398549acc139b0b
private def seed39 : ℕ := 0x2c626ca57f9af6bda689bcad2a9a51fda895780fbe1d241fc0e4eab1a703c8f4b0bd61a34c6272df145d98535613523dffb7e78043b1377c4cb1c73be18bf425babf514762926f0e676e98e31136b2eb845ed82436814e2e67d1094350ad567206bef4bf3b67703433c794f797afc9aaea94b5cc834c5b8bb4fc578a2fe567f21401e93c4a9b
private def seed40 : ℕ := 0x757c7970a914e047df4a644dfd5d8f3c053de509ad03852fcca72bfbdf4be6095783eb14fa9f3d77b13d3472ce7ea8858193a73426c2fa5d305ab0496e3dc6f6fbfc0a7c23fb7ca15cee6705f6bb24f96d174b5c19f4f452bee94bf7597d6633f9c325c978d507b4cae92e1605087dbfbd5d7d80f1d189080bb743737bd9bee9b46528ce2d2b
private def seed41 : ℕ := 0x307db92c609bd3cefcb30a54efad5857b52efdd5aa13a887dc92cca387c323f5340d6a7c3e25c69c623856364864deeaf6d479858f8ecf7ab437d6f861a0bf01612ea0188587027eb061a8e4bbcc7914d32db012315fcb2025b5fc0aeee95ce12e2cde60af92605647afa3f7b5247155482bc04c09d737832b6692107d99a0f86f7c47452bb
private def seed42 : ℕ := 0x99417ef7b6126ada0888075e9d011734ce03223e262b2ac3836480704b19ba55f9d83a6c395af220d149c175d4ff9771aa211aeecf31f8088bc04898e8b35882c7afcdbc1e1c79a9af0867f5ad30e6f9202b42985031ea45ff16131912aef94c6c02bed2c298e49ee8e26b5abaeb46956f284cca64a1deda9c21687ff86a4899147f4cb4b
private def seed43 : ℕ := 0x194a955a0fb33c46d99af832a8ac9ae0ae7aa46265e72ff0b9b8ee471dd4ae2510dd28986ccafacd42c688cfd20c1c707ca99b45dd05b7ecf04d93c1afb7055fe854a35b08a4b7a9021848cb8e1842f95ebaddc4c5d4be3ef10fca8b4c29512c2a07a78a41cfd5a401f63baf270bca04082a756f90b88d0f64ac981dbc0c8c5fb609bc0a6db
private def seed44 : ℕ := 0x3101d5d7f88185613d67087ce0eb9708783bbfbb55ce991f97d8d584668aa21c13f6b06d279711f8a6f71117dd32f8e92c57d5a6928a793a745564a83f8b01630976957599e21a373dd42ab90bc39303bf7b02257c33b83edd0687dc282854036460cbc899bad3b86c3f98ef5853908d0a4724d4d3aacf1f06337dbf3b9a15710fbed283f56b
private def seed45 : ℕ := 0x65bda6fc5866bc1da51a8e53b6ecc8f9c89870fbfde61b2ca30f51a5faf1e8b7a7c0acd842dbf06b5db732c767dddd25a4e4a3d2a627a2ae8c7f79576914add822e1dbeb5412980700c368d2e08a50d3cca2b42cb5ae7736812601ad627898bdabe7e93b5d8d5e44a5ae9cc095a23783524cbaec81086e038b2366b03024aaee6ecfc9b5c6fb
private def seed46 : ℕ := 0x5696e274e4a59d2fc5fd2ad7f274b37805a3113284b6fd2ccc48e1672f5851e2a993c2ec8be31c40890ee757cb8dcd0076f9575b182cbc7a40f1c572db5f11f2ddaa4b680a84f86538e5f7d00917d4c03e9364331eaffb26994c52318c47050bd2b702e120c28910a664218a4760d14726f12512b8e6d1f366da82d916b7c2e67fc9ad282b8b
private def seed47 : ℕ := 0x57fb8ab26e479352c33c03b07e40a68fb437bdd7898a290d31edefd1ddd1aed68d27c0093dc6c1238fea0f7f80eec9a459f66fb21cbe2e92e45b7a8951b87b7b18dc2d2d8807f66cb4d9c0b0653f810bdad8bbb4c77d6e8eb2e156591b04098b352b588785252ac7511109e5434067b82fe35f45c312a6f00ac053c9ca8d54943a776d98331b
private def seed48 : ℕ := 0x760644152a72a95331d15560fe65ef17e5c7cc9d867052adfd74b71bdff91b71441cef68690f188204efed3a7687b0510a9795ec13515c3ab3ce8fbc2a1866a906a0be2ff832aa8c675e57b6536c3da47df608a36ac256b2bfd688f79e5bb44416c7a5704a55caccbb784f226f7292a9c7b3cb72a397ef1916419593dfbc36c5c7d53a3dedab
private def seed49 : ℕ := 0x4a2600d72cc55dbea81f07600324061cbd4e5189d892c4f8aaa2a049091609d1fdae2f33db5f004d74ffcd334a2799e165443de678565678d2cffb7419cdbbbc8e4dd619e04c7a344d20c5089269a1f23a71a79ce1b68c21cfcceb91477c64336893d8f4be8c1ef2b99f828ea5b8b91e8a5ddfbf0b804ba4a7c7ebb9225dfa5aef810d5c6b3b
private def seed50 : ℕ := 0x7c2cb751ab382a3e67361c89162987fa08a8791afc5a4e4899cf70989af9f37ab0f58229ba0455564a22c352ce58fb942a562d02d86633a2ad44f02432e2ef5ad259746bc6b840b7f44f6aba9330b625c182fbbf910240f09d6dfc965637439b7fb5f9326dcf2977ef542460936dbcc12acb6e381643f44ab9614870e723ecf7a4245bd1bbcb
private def seed51 : ℕ := 0x6516acee0b9865a846ce19a2e0ab2decf6a01ac771bb958279ff66869ff01f734ae043fa31b4339f1709e920a0927b3465a891f03b8f7be5905c81626c15c3bec039fe46dc8703f5a10a76418365bcb7c656f34e3784c4c099a5b41b23d46f73b2907803c8777eee8488f0a589b8a9d6234b33edbabe77f447d1cb2a7af3cd3276f6f7a6ef5b
private def seed52 : ℕ := 0x3a230b9dcd9343a01a28786a4ea02355192b10221134e23da903273111c6ea43cb322d160d416f412c880609e2609f8bb5673787b4e22a9db2c517b886133b4e34f0e9daf2eb8b1c510021109c7c83e8fc20adaba1dedfa9e24abcb1529d7ca29d1196065e211487af76a0fee218673b88564302ef57af4ede1f08d4470c7dcae50635a015eb
private def seed53 : ℕ := 0xa330024b6afa52e39363a6020935c172c8ec0fd42953233544268c7b787324cb055f3ea2616ee6919d56eb11c1427e547c539930ee006d8dc47f6cfb5cdab6619f002e3191f5a3613f685262189703eecfd3e3186bd387d5b499d3198b940bfa31fd271db3c7531152111ca42004d20570439b75849c61d6b09dd57f43c341ef30665cc3f7b
private def seed54 : ℕ := 0x99b7e6be8f8afddce236f56852495ae1cfe9a1616f20a19eaeab247ff1af3faa033a1093632d9db5f223d6a7b9b1cefde1ee11b1977b43b90f1160290777a36fd28e39758cdd1b4d0d6cbea58e869ae9aa126b1995dfd8972e79ff7217d8bdc70a193fb15ab69be3c4f6bad29e6b842c5065f87011708c450557482aa857be7191faf157c0b
private def seed55 : ℕ := 0x737a04b8a40fb651c02caf33a2d4346a7222bf882c87ba98060f8a1a2c3c61d3afce11ca62a4f93546b49224147d2c9aaa3f975281e5088bcc0f9e4be22db8d1457eecafb21581023b77970f88ffb573eef22fe2966fc714a8ecbc71ab14834e92c5f20642a34d28464682e8da97644008c0de69f6882f8400fde4fe73e20b02da625dd0db9b
private def seed56 : ℕ := 0x4a1df36a93687d8296ea6d9ea98433370ae3fc0b29a2dc60b10ffe8b62857c778d3b6ed6406d7e55fdb6609e785a0a083afd9fe492fc81af8d94bc6c64c483dca85d38a683c7606852e83145b8ffff1464ecddd363d522100eba3b3721b78fd7e23502fceab300f3daf1116b2bc8faeaaac654eb2f4a5f66c3f67e161ab6f0555e59b54e6e2b
private def seed57 : ℕ := 0x30528ae808240e3105060dfecc5d4952da3561ed2cc2ccfe0881c717d82140bf1b070e02a5241e010fc633c2bf1d8e58986e968466f3509d0811a382eb1ededccc59a50b898733c213fc8bab8706522956944e9727288ea48b3e593991cc89ad54f72c48a73e4261d34baae1b7d96512b318926e5c3cf7b241a1115bed5de9aee18f546943bb
private def seed58 : ℕ := 0x73f460879af6f6b197c4067e67a8a86951b4cea41cff3e9484d88409c69e6f6aa7d7002c4791d41f9e382ce2cca18cd1afb58370407b1a477832c92138a190f93e927d4bfe8992058e780e5dc59e1a4c5cb923bc55d117e26d2d044314c350b649bd8549969ba201352d2e5b47ccf49b1855a2fe33b4e69d109cda49d385e670c6bc3d176c4b
private def seed59 : ℕ := 0x25c6f7b5d28177fbdf1bb43a730eb963468a2227f3b74c9fdbb6d2390273bbd83af60329a2119a52902cf0c06dfbac67b97a56f4be6cfa00e1e105a4c17d40ffeaa627790976a2fce87994b87760c446793e55c646971fe659d77826c10be48d4fec375fb92b020003d1267f8bf2ba54166c8397ae772beef9e254de256077c880df8ef9f7db
private def seed60 : ℕ := 0x3fad1f80aa1ae1e058167729ceda417fa5376f09f98700f22bcc875609830251ae8e1952afd3f86c79e0f32b764bcc666a960db72b6ff671c9e655672b79a525ecc6007cc0e82e42550afb83db8c41a20e2388f5ce4db7b3d4dcbbf3d622e989a55516ce9d2674f684c9b176834ed936c43a3a8373ee821f650f6faa3fabdb8d897e04ecf66b
private def seed61 : ℕ := 0xa4481f81b624ea3f4720e1cf5e9691adc1d20f9cd5a29191cfc343d1c8fd6f134b9101d771be69f5d28b3fd6046777633e23f61137fcd506ac9f46991eb60da8ad3097ccca7364cabb771b8efbf5c76f05f40e69717153b1be970f00c200934446958c6805c210c86614e0af1d190e76465dacbe4fc9fa192a16031825dc6a940e8459777fb
private def seed62 : ℕ := 0x16400e3f1cc85324ca210355b0dcf4a7d67875586ad4ddbdf08e2ce44f5d6e1c430571fa0af3b3d5b87570d6e19569c568efd4891986518c0df5d9ee572282c6a60f3f53b6acbb23b644a296d38d6c992c0dd164d2753926a7d9cbaa783f9afa53047608c58909e3b5cea2260fa09ca733ceb0874209709689b623f3f820c33e239116fb8c8b
private def seed63 : ℕ := 0x26335bd48841aeda873c74fabca712d2aa2769beb8a0a7154ed2590c4cd4e8134fd6fb160cc6f594057011320f6d4d285cf3288cc11af1344c06321910e0d2350535eaa88a280ef3cc85968cec7d0157396ec9b23b7cb4da8d224b34ac26b60fbb7e798e549c8e5825028d1045b94aa016c3578340067001dbc63303031034fa72378506441b
private def seed64 : ℕ := 0x51106fc040e45dd0214646f99d317854c60d20e91214f242a22885d710c04213338db73f7b6ac0a9556684f3f9de957eeb06299647ea358bb516332fb7845b16c72ce99cf1e735e9b9d566fe944d652700b5841200bc023b96491d5f771047c74e2aa5d8abb614b86597bc35ede5d7d5bac00a8fd7b43a458dc665c3fce0985b95f40b1faeab
private def seed65 : ℕ := 0x745bdb7426ba20c35c10ab8afb9ea2abb697dda41006945fa32fe85e4f381a198560907c0b01516410db56f987d3572dd05568cf4994463121d7300a12116fbde92ccd27dd0f7f15d93533d6e562ee492c41736884bff362b600e714243c401895821b54d90891a3763147dabd67f92ee2b35bc8e30eddf4377a8c516e9427ce9012d0badc3b
private def seed66 : ℕ := 0x12d1ba04982e8b7759a16417d6dc08544af21289ed3c216fcc4948664cd472199959af9c65458c1109b088f999616c887782a27aa86a2078b490e0fcf6bdd84b09331efa2bd0c8ae18ce16c37172ffc803b4f4c866c65204610fd048f0a516ea2e17bace7ac73786c23fd17acc9c25d77e0edb350c48dff988960e5fd1f52fe61b1008e5dccb
private def seed67 : ℕ := 0x6887547827ce01b8c837b88b5b257b5cb1e9b46084825295ec660a6013e956bdf2173b0e92a20b35f05131193476241af7fe73c8a01a981ac62e09193f18779bca629b3f234e6def2fb6b144c882ffff4f0ee041af189265309b0f36a0fee0ad8eca90874a350701a9e78101841b3632115bd67597daf9489c8cea0dd32f461f490684d9c05b
private def seed68 : ℕ := 0x51e210d865a091676ac4a376a8a1a5de6102e29f375d4363d382d70aaae998c64bae1d2c6d445ef406209b7868f1a7f3b0e38954a652804c2eb18e55a51fe83154abe24fcab51dcd397a5aaead2461f9aba487826423119c1d0b6552d8e6b3c2eeccc5bc23ae7b5883ad86555a1ff0ddda49d33d804b650d89d57e2618bb0d81f76b898a96eb
private def seed69 : ℕ := 0x102ca7ac5348cdb59cfdc1796a005355035c396824385929d79b6cd90550e8730577b9e92bb502f42722e2a92ada66b4e09214ce59be1fa9e99e55011d74eb7eaebffa22b96c77aa1e510ec0875632f544ab8fb49ed7850f08e5ce7bd259d155e9a3b547edc3a696399d8926fbadd0c386c5e4321305694b5d98c9e7eb99e31030df837707b
private def seed70 : ℕ := 0x3f38ec60549b8351b86adcca9014f043074fad14d23366c8ebd218615a4694b8fa469c63eed939e0fa7fd452b2cc6a59d18e55be9437a722b2f218f458b6ce6768093c0b7bcc22115102d3f645a2a268e16f8a2f59681149b0cc0777cc9b541cb550ea9be8483fee56901f1e4096d9a47f1dc8465c10663467618027e1f5a64c74f9d9fa5d0b
private def seed71 : ℕ := 0x57b1b0bed1a31ae7b995dcccc5baba465bbe9d0041ce11124871360785daf2089acb24b238ad5935586d08f137ef8f8902964ce911a1df4c47bd753f10e5cffaf4a475adf80c006babaab39abe7d44601c112df3f14d22fa96b9d3d86480565f2b532bfb9a924651f46d3c6efda30c2b1e03873698d71db4cb8c43f3d9b40536ac1c5e586c9b
private def seed72 : ℕ := 0x256da68718b6296b2837941bcfdf8a336fbffb9e07222622fdbbdde6cf15aa7e86a6da86f0e5b216c833e9fca8325d6d25f536ad8b47877f5c8a3d7f32c6c9adc3cf76641f81ba796d937d7a025a0a535c00364bb3f77887d59d288a929f9bee364365adc5dbe14361d51a07b0f55ef70d03343cb932102b518678f00c2b4f13a34f5cd1af2b
private def seed73 : ℕ := 0x11d8446d1fe8f707a4d799883e9d9fbb1aa9e05748c7885f3f2e90f6351fdf56e537c9cf1918f58e80e4324bcf8233b8a7f98bbc9c956d212d63ae961d1241b32205b8c52fcbdf89667d14831627099be4b0fd8283cd53a92ee255d576bf99a0f7303d4dff483ed495c042b11525cb71aad3caeaa04fa1628296340f9b03b1f6c2ce697134bb
private def seed74 : ℕ := 0x27b9fa86168474d3d8f2dbf833574780bacc5e6c88ccbc271a10609abe4915b861a508cffd263beba2c6c4925192fd7a60e379d2ebcf46e0cdfe11f53616594e1038f5a39e9d6193143a6ededa58f9cc323b12eea5f90dacc15e72d66370fb935eb4be62f0304ca0a631c7ef3926647ca99d7a9a99aecf6cac47629e37a4642c22028c5d0d4b
private def seed75 : ℕ := 0x42dc5ebf48f8275e450c7ad07f0db830ff2549db69fc34e409cda260b9a868907fa00fe948a7fa6b3493d62e0da6290e271f40b6c08a75d0351c6badb1a7c836b1301c510847794daaea99128dc1e37a9ea513325a8af9d90bde668db56035ac7c6db02d77e74ff557629702f41046c57d5a7021837a41c54ad17950f73498f0be0cac6648db
private def seed76 : ℕ := 0x252bce9a10b40d20c4cd960f374c056f38e0dafc6348a4ffa7a0903a154149fb76838e6b2d24d6d83cb2d0138811da94b7caa84e1ba9372ed13f8f8d34c2dc8bbca819a22f82766f937e27d0d257ba1df5510ce104473f2248d67faf939f36641ad1f25f604b8c0c82a8b92c488b433e7cce8c723107d490a86e0afaadb7f53f0581bc98f76b
private def seed77 : ℕ := 0x1ce741c2b131a158e5fc3794bb26dd4d399751b7439899bda0181b108500ce587014964d2ccde30c26acdfcdac58b6d8bfe60eb845df52daa6edd25d65c9844d93b6393491f821112e115c2557ee1ebdffde3c35588bf0fa1a2ee521c5c5ea8c4c2ed6bece9ef5164724d9331d570d78dec6802755f04b50cc59da35a9a69de45566bccc28fb
private def seed78 : ℕ := 0x3846f6ddc42fbabc3a123739d2cba0a6f540a7d85934444b61fe70cd88e3b6fb58827c8105b091fc144812ec93d2505d61f48df82715fd673d6b06c9c1eeeab9fd929caebadbae09b6ed4e4043efd3812f61a06fac5ada445daa72ca9f2a414b1ed9d83ef9681720d853216c127002a94220e395fe0337f6ad1b3ae7d5a8d02d1a59d31ed8b
private def seed79 : ℕ := 0x5bb29f667dfa8186dc7d3fa5c5e41b94ac0a84dec8c29bb4ff16846ec69fc7d84aeeb7ccbdd4e081f8e78fd12b922338f60062dffe732d6e1ab6cc731e5f325a9cd66f221c318d5e6d602ee00cb1c3ea919de709915173ebe7941506df552b1cb32f2e3109476392ca7042fd1ed43c0d2aea4c070781300b0df5f26a73534a6ea6ef14e7551b
private def seed80 : ℕ := 0x66449359c2586d0e4e92edd2a3a0d7410b9afe7ad96460bcb4230b1dcfe25e1f1d5e99f90bd33880063bbf67b7d8b7be5535bbb097af3fc54f57971139438baef2224094f6ddd8a8ac045912918a188acc11c07b609bdeaa6b27c10cba10da9b37f0c7ae6ebb59b91ef1955ec77de122ed911d620fe52684e0914233e1d19ef190487b846fab
private def seed81 : ℕ := 0x18f75d7934f79c35e7afa41f0b8067cb131b328c94110aacff103c2fc6845ffa102a411c5bcce117b439a063417ac6381403d2e8e56d9ecfde36cf4c10826a0552006c410c877ac60871d4da4da60cf1e93c44bf271e5e673d5f4e3c34dd7150edba47fefe34e180b487b927189618e725b2c7794f35659c813133629da6eeffd25fb5ac4d3b
private def seed82 : ℕ := 0x2af9928965ca2b03d373f23945ac407dc42fbe40f206880874ed3ccadc865fffed3c922fc1ec67ea2b4fb949eaaf57c7cdaddfd6a0db6d6adcd144edf9e2014f13f9af29e3b5d21bba92c9bd2a0b880fa0e775c97894eb0ac18c3d03e75e635fd05df43f328bb6eea040e2ae4f50dd8ac1416ac249ab536d6391fd7950f56b3f352a449cfdcb
private def seed83 : ℕ := 0x52b4119c8f7a983c18bbe68bc4cf8f04b691f8de094f17cd8958431ef2eb89161f5f9006e91c33d9cdf780b50f8a10e2dc9d02c3709a69a5aa3b78f322b09e0a752f5455d9b98da7d9378a644f880b29478470124a2e15dd5e0b367b4eb5503d3b7619238baf8d51f556226749abaa3dc32d0df5c1b31a505ce232896622a2825c4f88bf915b
private def seed84 : ℕ := 0x54c62c76df018375ae21ecb908c0312c4e1b16090feada5e311a5fa4ba4ec27b8849df033eed629d8d9ac2610cd5752590f222ccaf37a27d4df4179ddda9afc73d7f010a8a96d5807df0e21a85b8fcfa304a538e72b18e7dfe00237023bcb52385798e88570ecf2d423d1cde827d60eaa398428aef6daafdd4e6591e2406bfa2cb69473817eb
private def seed85 : ℕ := 0x6c80ddc89422c8bbec06bd64427a78b4b1f3b1427b74ad5cd132e4bc80b847ee8fe7a0c726b3eb18118cf8eb131f1468c2945f3e938bbfa2bb6e7863ec9cf5873353bda479cf4b53c2584ea4ac514bd08556403dced91b0b0974f0a291d2ec1ce20afb704ced384940071351c266af060ea962cbfca28a03223bbb91c13c21f887408275a17b
private def seed86 : ℕ := 0x20f1c9d963cddc8d61ba8d665fa2b27a545ea9b1cef4cc697133323b3751499453f30ea07bbcb0bac42ad3aa688848f17da956825a50bcd5c31aa5d4fc99a43765c4fc0530e94675f8eaf77d4ad198a3c26fae9ec9aa2fbdc4113f052ae2ffc1258e5b991712bb29fda145c4f5c20ecd81c2e19d61ef0b2f72334e2ae2c7da7e53d7b5c23e0b
private def seed87 : ℕ := 0x232c124b600c05e223f8d25698e26756d7f486d5f2c0a6de894c7be12049b1e56303002e3a6aa034dfa808ef240e5312c8a998c58f5654810f0cf890da0837c1795aecfce751e46ce9ca030e3054c2acb03a4486b37a332844ca7c098b97587da4cf3089ca8e7416a45100dc81742c6dfe7105f223f9783ca298564c619d54decb4e83d2fd9b
private def seed88 : ℕ := 0x6268d723b22c65355c19320111b09f4cec8aeb8a8ae5ef18deedfb3558e477226fd6f35c399c2e398aa994a74c4c0758b9c93474377f7c4d71f6adbc41e6d147eb5feff67af45e797180e9ea0d3d1886df690401a9b8d13962d317a79fbf7f8321a3be3a970b3d7b89ee097dfb46f711291132a42cb0e83351050a8c013482a0c675e857f02b

def inverses : Array ℕ := #[
  seed0,
  (seed0 + seedModulus * 0) / 3,
  (seed0 + seedModulus * 0) / 9,
  (seed0 + seedModulus * 18) / 27,
  seed1,
  (seed1 + seedModulus * 2) / 3,
  (seed1 + seedModulus * 8) / 9,
  (seed1 + seedModulus * 17) / 27,
  seed2,
  (seed2 + seedModulus * 2) / 3,
  (seed2 + seedModulus * 2) / 9,
  (seed2 + seedModulus * 20) / 27,
  seed3,
  (seed3 + seedModulus * 2) / 3,
  (seed3 + seedModulus * 2) / 9,
  (seed3 + seedModulus * 11) / 27,
  seed4,
  (seed4 + seedModulus * 1) / 3,
  (seed4 + seedModulus * 1) / 9,
  (seed4 + seedModulus * 19) / 27,
  seed5,
  (seed5 + seedModulus * 0) / 3,
  (seed5 + seedModulus * 6) / 9,
  (seed5 + seedModulus * 24) / 27,
  seed6,
  (seed6 + seedModulus * 1) / 3,
  (seed6 + seedModulus * 4) / 9,
  (seed6 + seedModulus * 4) / 27,
  seed7,
  (seed7 + seedModulus * 2) / 3,
  (seed7 + seedModulus * 2) / 9,
  (seed7 + seedModulus * 11) / 27,
  seed8,
  (seed8 + seedModulus * 0) / 3,
  (seed8 + seedModulus * 0) / 9,
  (seed8 + seedModulus * 0) / 27,
  seed9,
  (seed9 + seedModulus * 1) / 3,
  (seed9 + seedModulus * 4) / 9,
  (seed9 + seedModulus * 13) / 27,
  seed10,
  (seed10 + seedModulus * 2) / 3,
  (seed10 + seedModulus * 2) / 9,
  (seed10 + seedModulus * 20) / 27,
  seed11,
  (seed11 + seedModulus * 0) / 3,
  (seed11 + seedModulus * 0) / 9,
  (seed11 + seedModulus * 0) / 27,
  seed12,
  (seed12 + seedModulus * 1) / 3,
  (seed12 + seedModulus * 4) / 9,
  (seed12 + seedModulus * 13) / 27,
  seed13,
  (seed13 + seedModulus * 1) / 3,
  (seed13 + seedModulus * 1) / 9,
  (seed13 + seedModulus * 1) / 27,
  seed14,
  (seed14 + seedModulus * 0) / 3,
  (seed14 + seedModulus * 3) / 9,
  (seed14 + seedModulus * 3) / 27,
  seed15,
  (seed15 + seedModulus * 2) / 3,
  (seed15 + seedModulus * 8) / 9,
  (seed15 + seedModulus * 26) / 27,
  seed16,
  (seed16 + seedModulus * 0) / 3,
  (seed16 + seedModulus * 3) / 9,
  (seed16 + seedModulus * 21) / 27,
  seed17,
  (seed17 + seedModulus * 2) / 3,
  (seed17 + seedModulus * 5) / 9,
  (seed17 + seedModulus * 5) / 27,
  seed18,
  (seed18 + seedModulus * 1) / 3,
  (seed18 + seedModulus * 7) / 9,
  (seed18 + seedModulus * 7) / 27,
  seed19,
  (seed19 + seedModulus * 1) / 3,
  (seed19 + seedModulus * 4) / 9,
  (seed19 + seedModulus * 13) / 27,
  seed20,
  (seed20 + seedModulus * 2) / 3,
  (seed20 + seedModulus * 5) / 9,
  (seed20 + seedModulus * 14) / 27,
  seed21,
  (seed21 + seedModulus * 1) / 3,
  (seed21 + seedModulus * 4) / 9,
  (seed21 + seedModulus * 13) / 27,
  seed22,
  (seed22 + seedModulus * 0) / 3,
  (seed22 + seedModulus * 3) / 9,
  (seed22 + seedModulus * 3) / 27,
  seed23,
  (seed23 + seedModulus * 0) / 3,
  (seed23 + seedModulus * 6) / 9,
  (seed23 + seedModulus * 6) / 27,
  seed24,
  (seed24 + seedModulus * 2) / 3,
  (seed24 + seedModulus * 2) / 9,
  (seed24 + seedModulus * 11) / 27,
  seed25,
  (seed25 + seedModulus * 0) / 3,
  (seed25 + seedModulus * 3) / 9,
  (seed25 + seedModulus * 3) / 27,
  seed26,
  (seed26 + seedModulus * 1) / 3,
  (seed26 + seedModulus * 1) / 9,
  (seed26 + seedModulus * 1) / 27,
  seed27,
  (seed27 + seedModulus * 2) / 3,
  (seed27 + seedModulus * 2) / 9,
  (seed27 + seedModulus * 2) / 27,
  seed28,
  (seed28 + seedModulus * 2) / 3,
  (seed28 + seedModulus * 8) / 9,
  (seed28 + seedModulus * 8) / 27,
  seed29,
  (seed29 + seedModulus * 2) / 3,
  (seed29 + seedModulus * 2) / 9,
  (seed29 + seedModulus * 11) / 27,
  seed30,
  (seed30 + seedModulus * 0) / 3,
  (seed30 + seedModulus * 0) / 9,
  (seed30 + seedModulus * 9) / 27,
  seed31,
  (seed31 + seedModulus * 1) / 3,
  (seed31 + seedModulus * 1) / 9,
  (seed31 + seedModulus * 19) / 27,
  seed32,
  (seed32 + seedModulus * 1) / 3,
  (seed32 + seedModulus * 1) / 9,
  (seed32 + seedModulus * 19) / 27,
  seed33,
  (seed33 + seedModulus * 2) / 3,
  (seed33 + seedModulus * 5) / 9,
  (seed33 + seedModulus * 23) / 27,
  seed34,
  (seed34 + seedModulus * 0) / 3,
  (seed34 + seedModulus * 0) / 9,
  (seed34 + seedModulus * 0) / 27,
  seed35,
  (seed35 + seedModulus * 0) / 3,
  (seed35 + seedModulus * 0) / 9,
  (seed35 + seedModulus * 9) / 27,
  seed36,
  (seed36 + seedModulus * 1) / 3,
  (seed36 + seedModulus * 4) / 9,
  (seed36 + seedModulus * 4) / 27,
  seed37,
  (seed37 + seedModulus * 1) / 3,
  (seed37 + seedModulus * 7) / 9,
  (seed37 + seedModulus * 7) / 27,
  seed38,
  (seed38 + seedModulus * 1) / 3,
  (seed38 + seedModulus * 1) / 9,
  (seed38 + seedModulus * 1) / 27,
  seed39,
  (seed39 + seedModulus * 2) / 3,
  (seed39 + seedModulus * 2) / 9,
  (seed39 + seedModulus * 20) / 27,
  seed40,
  (seed40 + seedModulus * 1) / 3,
  (seed40 + seedModulus * 1) / 9,
  (seed40 + seedModulus * 1) / 27,
  seed41,
  (seed41 + seedModulus * 0) / 3,
  (seed41 + seedModulus * 0) / 9,
  (seed41 + seedModulus * 0) / 27,
  seed42,
  (seed42 + seedModulus * 1) / 3,
  (seed42 + seedModulus * 1) / 9,
  (seed42 + seedModulus * 1) / 27,
  seed43,
  (seed43 + seedModulus * 1) / 3,
  (seed43 + seedModulus * 4) / 9,
  (seed43 + seedModulus * 4) / 27,
  seed44,
  (seed44 + seedModulus * 1) / 3,
  (seed44 + seedModulus * 1) / 9,
  (seed44 + seedModulus * 10) / 27,
  seed45,
  (seed45 + seedModulus * 0) / 3,
  (seed45 + seedModulus * 0) / 9,
  (seed45 + seedModulus * 0) / 27,
  seed46,
  (seed46 + seedModulus * 1) / 3,
  (seed46 + seedModulus * 1) / 9,
  (seed46 + seedModulus * 1) / 27,
  seed47,
  (seed47 + seedModulus * 2) / 3,
  (seed47 + seedModulus * 2) / 9,
  (seed47 + seedModulus * 20) / 27,
  seed48,
  (seed48 + seedModulus * 1) / 3,
  (seed48 + seedModulus * 1) / 9,
  (seed48 + seedModulus * 19) / 27,
  seed49,
  (seed49 + seedModulus * 0) / 3,
  (seed49 + seedModulus * 6) / 9,
  (seed49 + seedModulus * 24) / 27,
  seed50,
  (seed50 + seedModulus * 0) / 3,
  (seed50 + seedModulus * 0) / 9,
  (seed50 + seedModulus * 9) / 27,
  seed51,
  (seed51 + seedModulus * 0) / 3,
  (seed51 + seedModulus * 0) / 9,
  (seed51 + seedModulus * 9) / 27,
  seed52,
  (seed52 + seedModulus * 0) / 3,
  (seed52 + seedModulus * 6) / 9,
  (seed52 + seedModulus * 6) / 27,
  seed53,
  (seed53 + seedModulus * 0) / 3,
  (seed53 + seedModulus * 6) / 9,
  (seed53 + seedModulus * 6) / 27,
  seed54,
  (seed54 + seedModulus * 1) / 3,
  (seed54 + seedModulus * 1) / 9,
  (seed54 + seedModulus * 19) / 27,
  seed55,
  (seed55 + seedModulus * 1) / 3,
  (seed55 + seedModulus * 1) / 9,
  (seed55 + seedModulus * 19) / 27,
  seed56,
  (seed56 + seedModulus * 0) / 3,
  (seed56 + seedModulus * 3) / 9,
  (seed56 + seedModulus * 3) / 27,
  seed57,
  (seed57 + seedModulus * 1) / 3,
  (seed57 + seedModulus * 1) / 9,
  (seed57 + seedModulus * 19) / 27,
  seed58,
  (seed58 + seedModulus * 2) / 3,
  (seed58 + seedModulus * 5) / 9,
  (seed58 + seedModulus * 23) / 27,
  seed59,
  (seed59 + seedModulus * 1) / 3,
  (seed59 + seedModulus * 4) / 9,
  (seed59 + seedModulus * 13) / 27,
  seed60,
  (seed60 + seedModulus * 0) / 3,
  (seed60 + seedModulus * 6) / 9,
  (seed60 + seedModulus * 6) / 27,
  seed61,
  (seed61 + seedModulus * 2) / 3,
  (seed61 + seedModulus * 5) / 9,
  (seed61 + seedModulus * 14) / 27,
  seed62,
  (seed62 + seedModulus * 0) / 3,
  (seed62 + seedModulus * 6) / 9,
  (seed62 + seedModulus * 24) / 27,
  seed63,
  (seed63 + seedModulus * 0) / 3,
  (seed63 + seedModulus * 6) / 9,
  (seed63 + seedModulus * 24) / 27,
  seed64,
  (seed64 + seedModulus * 1) / 3,
  (seed64 + seedModulus * 1) / 9,
  (seed64 + seedModulus * 19) / 27,
  seed65,
  (seed65 + seedModulus * 2) / 3,
  (seed65 + seedModulus * 2) / 9,
  (seed65 + seedModulus * 11) / 27,
  seed66,
  (seed66 + seedModulus * 0) / 3,
  (seed66 + seedModulus * 3) / 9,
  (seed66 + seedModulus * 12) / 27,
  seed67,
  (seed67 + seedModulus * 0) / 3,
  (seed67 + seedModulus * 6) / 9,
  (seed67 + seedModulus * 24) / 27,
  seed68,
  (seed68 + seedModulus * 0) / 3,
  (seed68 + seedModulus * 0) / 9,
  (seed68 + seedModulus * 0) / 27,
  seed69,
  (seed69 + seedModulus * 1) / 3,
  (seed69 + seedModulus * 4) / 9,
  (seed69 + seedModulus * 13) / 27,
  seed70,
  (seed70 + seedModulus * 1) / 3,
  (seed70 + seedModulus * 1) / 9,
  (seed70 + seedModulus * 1) / 27,
  seed71,
  (seed71 + seedModulus * 2) / 3,
  (seed71 + seedModulus * 5) / 9,
  (seed71 + seedModulus * 23) / 27,
  seed72,
  (seed72 + seedModulus * 2) / 3,
  (seed72 + seedModulus * 2) / 9,
  (seed72 + seedModulus * 11) / 27,
  seed73,
  (seed73 + seedModulus * 1) / 3,
  (seed73 + seedModulus * 7) / 9,
  (seed73 + seedModulus * 25) / 27,
  seed74,
  (seed74 + seedModulus * 0) / 3,
  (seed74 + seedModulus * 6) / 9,
  (seed74 + seedModulus * 15) / 27,
  seed75,
  (seed75 + seedModulus * 2) / 3,
  (seed75 + seedModulus * 5) / 9,
  (seed75 + seedModulus * 23) / 27,
  seed76,
  (seed76 + seedModulus * 0) / 3,
  (seed76 + seedModulus * 0) / 9,
  (seed76 + seedModulus * 18) / 27,
  seed77,
  (seed77 + seedModulus * 2) / 3,
  (seed77 + seedModulus * 2) / 9,
  (seed77 + seedModulus * 2) / 27,
  seed78,
  (seed78 + seedModulus * 1) / 3,
  (seed78 + seedModulus * 4) / 9,
  (seed78 + seedModulus * 4) / 27,
  seed79,
  (seed79 + seedModulus * 1) / 3,
  (seed79 + seedModulus * 1) / 9,
  (seed79 + seedModulus * 10) / 27,
  seed80,
  (seed80 + seedModulus * 0) / 3,
  (seed80 + seedModulus * 6) / 9,
  (seed80 + seedModulus * 15) / 27,
  seed81,
  (seed81 + seedModulus * 0) / 3,
  (seed81 + seedModulus * 0) / 9,
  (seed81 + seedModulus * 0) / 27,
  seed82,
  (seed82 + seedModulus * 1) / 3,
  (seed82 + seedModulus * 7) / 9,
  (seed82 + seedModulus * 25) / 27,
  seed83,
  (seed83 + seedModulus * 2) / 3,
  (seed83 + seedModulus * 8) / 9,
  (seed83 + seedModulus * 26) / 27,
  seed84,
  (seed84 + seedModulus * 2) / 3,
  (seed84 + seedModulus * 5) / 9,
  (seed84 + seedModulus * 14) / 27,
  seed85,
  (seed85 + seedModulus * 2) / 3,
  (seed85 + seedModulus * 2) / 9,
  (seed85 + seedModulus * 20) / 27,
  seed86,
  (seed86 + seedModulus * 1) / 3,
  (seed86 + seedModulus * 4) / 9,
  (seed86 + seedModulus * 22) / 27,
  seed87,
  (seed87 + seedModulus * 2) / 3,
  (seed87 + seedModulus * 8) / 9,
  (seed87 + seedModulus * 8) / 27,
  seed88,
  (seed88 + seedModulus * 1) / 3
]

private theorem band0 : band 354 362 inverses 0 := by decide
private theorem band1 : band 354 362 inverses 1 := by decide
private theorem band2 : band 354 362 inverses 2 := by decide
private theorem band3 : band 354 362 inverses 3 := by decide
private theorem band4 : band 354 362 inverses 4 := by decide
private theorem band5 : band 354 362 inverses 5 := by decide
private theorem band6 : band 354 362 inverses 6 := by decide
private theorem band7 : band 354 362 inverses 7 := by decide
private theorem band8 : band 354 362 inverses 8 := by decide
private theorem band9 : band 354 362 inverses 9 := by decide
private theorem band10 : band 354 362 inverses 10 := by decide
private theorem band11 : band 354 362 inverses 11 := by decide
private theorem band12 : band 354 362 inverses 12 := by decide
private theorem band13 : band 354 362 inverses 13 := by decide
private theorem band14 : band 354 362 inverses 14 := by decide
private theorem band15 : band 354 362 inverses 15 := by decide
private theorem band16 : band 354 362 inverses 16 := by decide
private theorem band17 : band 354 362 inverses 17 := by decide
private theorem band18 : band 354 362 inverses 18 := by decide
private theorem band19 : band 354 362 inverses 19 := by decide
private theorem band20 : band 354 362 inverses 20 := by decide
private theorem band21 : band 354 362 inverses 21 := by decide
private theorem band22 : band 354 362 inverses 22 := by decide
private theorem band23 : band 354 362 inverses 23 := by decide
private theorem band24 : band 354 362 inverses 24 := by decide
private theorem band25 : band 354 362 inverses 25 := by decide
private theorem band26 : band 354 362 inverses 26 := by decide
private theorem band27 : band 354 362 inverses 27 := by decide
private theorem band28 : band 354 362 inverses 28 := by decide
private theorem band29 : band 354 362 inverses 29 := by decide
private theorem band30 : band 354 362 inverses 30 := by decide
private theorem band31 : band 354 362 inverses 31 := by decide
private theorem band32 : band 354 362 inverses 32 := by decide
private theorem band33 : band 354 362 inverses 33 := by decide
private theorem band34 : band 354 362 inverses 34 := by decide
private theorem band35 : band 354 362 inverses 35 := by decide
private theorem band36 : band 354 362 inverses 36 := by decide
private theorem band37 : band 354 362 inverses 37 := by decide
private theorem band38 : band 354 362 inverses 38 := by decide
private theorem band39 : band 354 362 inverses 39 := by decide
private theorem band40 : band 354 362 inverses 40 := by decide
private theorem band41 : band 354 362 inverses 41 := by decide
private theorem band42 : band 354 362 inverses 42 := by decide
private theorem band43 : band 354 362 inverses 43 := by decide
private theorem band44 : band 354 362 inverses 44 := by decide
private theorem band45 : band 354 362 inverses 45 := by decide
private theorem band46 : band 354 362 inverses 46 := by decide
private theorem band47 : band 354 362 inverses 47 := by decide
private theorem band48 : band 354 362 inverses 48 := by decide
private theorem band49 : band 354 362 inverses 49 := by decide
private theorem band50 : band 354 362 inverses 50 := by decide
private theorem band51 : band 354 362 inverses 51 := by decide
private theorem band52 : band 354 362 inverses 52 := by decide
private theorem band53 : band 354 362 inverses 53 := by decide
private theorem band54 : band 354 362 inverses 54 := by decide
private theorem band55 : band 354 362 inverses 55 := by decide
private theorem band56 : band 354 362 inverses 56 := by decide
private theorem band57 : band 354 362 inverses 57 := by decide
private theorem band58 : band 354 362 inverses 58 := by decide
private theorem band59 : band 354 362 inverses 59 := by decide
private theorem band60 : band 354 362 inverses 60 := by decide
private theorem band61 : band 354 362 inverses 61 := by decide
private theorem band62 : band 354 362 inverses 62 := by decide
private theorem band63 : band 354 362 inverses 63 := by decide
private theorem band64 : band 354 362 inverses 64 := by decide
private theorem band65 : band 354 362 inverses 65 := by decide
private theorem band66 : band 354 362 inverses 66 := by decide
private theorem band67 : band 354 362 inverses 67 := by decide
private theorem band68 : band 354 362 inverses 68 := by decide
private theorem band69 : band 354 362 inverses 69 := by decide
private theorem band70 : band 354 362 inverses 70 := by decide
private theorem band71 : band 354 362 inverses 71 := by decide
private theorem band72 : band 354 362 inverses 72 := by decide
private theorem band73 : band 354 362 inverses 73 := by decide
private theorem band74 : band 354 362 inverses 74 := by decide
private theorem band75 : band 354 362 inverses 75 := by decide
private theorem band76 : band 354 362 inverses 76 := by decide
private theorem band77 : band 354 362 inverses 77 := by decide
private theorem band78 : band 354 362 inverses 78 := by decide
private theorem band79 : band 354 362 inverses 79 := by decide
private theorem band80 : band 354 362 inverses 80 := by decide
private theorem band81 : band 354 362 inverses 81 := by decide
private theorem band82 : band 354 362 inverses 82 := by decide
private theorem band83 : band 354 362 inverses 83 := by decide
private theorem band84 : band 354 362 inverses 84 := by decide
private theorem band85 : band 354 362 inverses 85 := by decide
private theorem band86 : band 354 362 inverses 86 := by decide
private theorem band87 : band 354 362 inverses 87 := by decide
private theorem band88 : band 354 362 inverses 88 := by decide

private theorem all_bands : ∀ b : Fin 89, band 354 362 inverses b.val := by
  intro b
  fin_cases b
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31
  · exact band32
  · exact band33
  · exact band34
  · exact band35
  · exact band36
  · exact band37
  · exact band38
  · exact band39
  · exact band40
  · exact band41
  · exact band42
  · exact band43
  · exact band44
  · exact band45
  · exact band46
  · exact band47
  · exact band48
  · exact band49
  · exact band50
  · exact band51
  · exact band52
  · exact band53
  · exact band54
  · exact band55
  · exact band56
  · exact band57
  · exact band58
  · exact band59
  · exact band60
  · exact band61
  · exact band62
  · exact band63
  · exact band64
  · exact band65
  · exact band66
  · exact band67
  · exact band68
  · exact band69
  · exact band70
  · exact band71
  · exact band72
  · exact band73
  · exact band74
  · exact band75
  · exact band76
  · exact band77
  · exact band78
  · exact band79
  · exact band80
  · exact band81
  · exact band82
  · exact band83
  · exact band84
  · exact band85
  · exact band86
  · exact band87
  · exact band88

theorem checked : certificate 354 362 inverses :=
  certificate_of_bands (blocks := 89) (by decide) all_bands

example : ¬cell 354 361 79 1 (inverses[78]?.getD 0) := by decide

end CollatzConjecture.TwoRiseData354
