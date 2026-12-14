import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t76_0_0_0_0_0_0 : NCover := tree 0x509e682ef41e58633
theorem c76_0_0_0_0_0_0 : gSafe mask 38 38 t76_0_0_0_0_0_0 927 82944 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_0_0 : NCover := tree 0x2d2870d5dbb89af10bea217d135eeddd0e1ca1c3576ee26bc42fa885f44d7bb77438628ae9576ee26bc42fa1c394386885f44d7bb77544d7bb7710be870e94386aeddc4d7885f510be89af76ee870ceabaaeddc4d7885f4386a1c35135eeddc42fa885f5dbb89af4386a1c35135eeddc42fa885f5dbb89af4386a1c35135eeddc42f8637
theorem c76_0_0_0_0_0_1_0_0 : gSafe mask 38 38 t76_0_0_0_0_0_1_0_0 42399 331776 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_0_1 : NCover := tree 0xcd044f7d06113e7d06113c227844f8227c113c227be7b8227be7b089f28867994dc17782eed05ed9edc17b549704aea8eabb96372c6e58dcb1c0a38146aa92e82f705ed9efb329f82ef05dc433c0a3a702f2ec79763aec782e6e05d9c99b18b7266b9f710cea219dcfbabb7382dea92e1456a219dcfbaa92d82deedcd85158a2b85158a2b219e886744c3e000c2558583
theorem c76_0_0_0_0_0_1_0_1 : gSafe mask 38 38 t76_0_0_0_0_0_1_0_1 208287 331776 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_0 : NCover := .two t76_0_0_0_0_0_1_0_0 t76_0_0_0_0_0_1_0_1
theorem c76_0_0_0_0_0_1_0 : gSafe mask 38 38 t76_0_0_0_0_0_1_0 42399 165888 = true := pair c76_0_0_0_0_0_1_0_0 c76_0_0_0_0_0_1_0_1
noncomputable def t76_0_0_0_0_0_1_1_0 : NCover := tree 0x141e9a027
theorem c76_0_0_0_0_0_1_1_0 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_0 125343 331776 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_1_1_0_0 : NCover := tree 0x34aacc74a1693af534bb4ff51cdb29757aae8e6d5285acc756b3e9a5c9d7ccee9d99bcccdddd3b33751cdb2975652e8e6d9e4fbe1b6a0eacc74a173a4f9d27ba4f3aaee93d51cdb29754a16b31d275ea69769ff4c2de75eec2dd85bb0b754736ca5e640ef5fd903b0b7
theorem c76_0_0_0_0_0_1_1_1_0_0 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1_0_0 291231 1990656 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_1_1_0_1 : NCover := tree 0xcbe53a7746a4ebe2706f60dec1c16ba77473d1b7746ee8ddd1bba377473d7ba7af73d7b7a2ef5edebdbd7b7af7071d82d6cfd3e67aecf5dfa7b3d7275eaa9a5e6a06f69e6a06d40ded393af5285acc751cda1bbc4dfc28ada219e28ac5158a2b1456a26fc377a39b5d4dc28ae82be28ac5158a2b
theorem c76_0_0_0_0_0_1_1_1_0_1 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1_0_1 954783 1990656 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_1_1_0_2 : NCover := tree 0xc113e089f4113e8227bdef089e113c227844f089e113c227aa942d447fb2037a2693afa089e113de8f844f089ea1bbc4dfa39b
theorem c76_0_0_0_0_0_1_1_1_0_2 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1_0_2 1618335 1990656 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_1_1_0 : NCover := .three t76_0_0_0_0_0_1_1_1_0_0 t76_0_0_0_0_0_1_1_1_0_1 t76_0_0_0_0_0_1_1_1_0_2
theorem c76_0_0_0_0_0_1_1_1_0 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1_0 291231 663552 = true := triple c76_0_0_0_0_0_1_1_1_0_0 c76_0_0_0_0_0_1_1_1_0_1 c76_0_0_0_0_0_1_1_1_0_2
noncomputable def t76_0_0_0_0_0_1_1_1_1 : NCover := tree 0x150e9857f
theorem c76_0_0_0_0_0_1_1_1_1 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1_1 623007 663552 = true := by decide +kernel
noncomputable def t76_0_0_0_0_0_1_1_1 : NCover := .two t76_0_0_0_0_0_1_1_1_0 t76_0_0_0_0_0_1_1_1_1
theorem c76_0_0_0_0_0_1_1_1 : gSafe mask 38 38 t76_0_0_0_0_0_1_1_1 291231 331776 = true := pair c76_0_0_0_0_0_1_1_1_0 c76_0_0_0_0_0_1_1_1_1
noncomputable def t76_0_0_0_0_0_1_1 : NCover := .two t76_0_0_0_0_0_1_1_0 t76_0_0_0_0_0_1_1_1
theorem c76_0_0_0_0_0_1_1 : gSafe mask 38 38 t76_0_0_0_0_0_1_1 125343 165888 = true := pair c76_0_0_0_0_0_1_1_0 c76_0_0_0_0_0_1_1_1
noncomputable def t76_0_0_0_0_0_1 : NCover := .two t76_0_0_0_0_0_1_0 t76_0_0_0_0_0_1_1
theorem c76_0_0_0_0_0_1 : gSafe mask 38 38 t76_0_0_0_0_0_1 42399 82944 = true := pair c76_0_0_0_0_0_1_0 c76_0_0_0_0_0_1_1
noncomputable def t76_0_0_0_0_0 : NCover := .two t76_0_0_0_0_0_0 t76_0_0_0_0_0_1
theorem c76_0_0_0_0_0 : gSafe mask 38 38 t76_0_0_0_0_0 927 41472 = true := pair c76_0_0_0_0_0_0 c76_0_0_0_0_0_1
noncomputable def t76_0_0_0_0_1 : NCover := tree 0x8353
theorem c76_0_0_0_0_1 : gSafe mask 38 38 t76_0_0_0_0_1 21663 41472 = true := by decide +kernel
noncomputable def t76_0_0_0_0 : NCover := .two t76_0_0_0_0_0 t76_0_0_0_0_1
theorem c76_0_0_0_0 : gSafe mask 38 38 t76_0_0_0_0 927 20736 = true := pair c76_0_0_0_0_0 c76_0_0_0_0_1
noncomputable def t76_0_0_0_1 : NCover := tree 0x503dea0bad41df9cd35345a9a2d436f8a431486ca63d4c7a126700060f1c435d5413bc27797eb09de13bc27784ef09df04ef09df30ab09de13be81506000c001af9326970a2b219f0a2b145750a2b3f3e28ac5158a2b145628ad51bb8089c00184a35527aac4cd347a872c373b5e795562669a3d43961b9daf3aa4f54523807ec00186e3148e02270006128d601138003094602270006128e01138003094602270006128c044e000c251d237746ee8ddd1bb80b2c0b5866760165816b0ccf3e4f7c9ef93df27ca93d527ca93d527aa4fa9893b1279893b12798938997624ec49d4104e000c001aa4f4104e000c0018089c00184a3501138003094688fd549e88fd550dce872d4d1ec4cdaf3aa4f4044e000c251a377
theorem c76_0_0_0_1 : gSafe mask 38 38 t76_0_0_0_1 11295 20736 = true := by decide +kernel
noncomputable def t76_0_0_0 : NCover := .two t76_0_0_0_0 t76_0_0_0_1
theorem c76_0_0_0 : gSafe mask 38 38 t76_0_0_0 927 10368 = true := pair c76_0_0_0_0 c76_0_0_0_1
noncomputable def t76_0_0_1 : NCover := tree 0x82e7
theorem c76_0_0_1 : gSafe mask 38 38 t76_0_0_1 6111 10368 = true := by decide +kernel
noncomputable def t76_0_0 : NCover := .two t76_0_0_0 t76_0_0_1
theorem c76_0_0 : gSafe mask 38 38 t76_0_0 927 5184 = true := pair c76_0_0_0 c76_0_0_1
noncomputable def t76_0_1_0 : NCover := tree 0x50976d251345158797c00182674a26944d289a0d5e9289ac28ad289a513592eae7709ee944d289a513
theorem c76_0_1_0 : gSafe mask 38 38 t76_0_1_0 3519 10368 = true := by decide +kernel
noncomputable def t76_0_1_1_0_0 : NCover := tree 0xd04ef09df04efa09de13be09de13be09de13be09df04ef562613bc27784ef09de13bc277c13be827784ef04178003000613bc27784ef
theorem c76_0_1_1_0_0 : gSafe mask 38 38 t76_0_1_1_0_0 8703 62208 = true := by decide +kernel
noncomputable def t76_0_1_1_0_1 : NCover := tree 0x55566756cead9d5c591cb2396478b2396472c8f16472c8e591e2c8e591cb23c591cb23964762c8e591cb23ca00e1456a00d401a803
theorem c76_0_1_1_0_1 : gSafe mask 38 38 t76_0_1_1_0_1 29439 62208 = true := by decide +kernel
noncomputable def t76_0_1_1_0_2 : NCover := tree 0xca591d401aa591d2c8e96476756591cb23a96474b23a591d59d596472c8e96475007541cfb0006000e6e3f4dc7db8fc0b530006000db8fb71f6e3edc7db8fcdc7db8f873ec00180033ab71bc74ab71bc78de3c6f1da739bc7378e6f1e5cf74b9ed73dae7b5cf6b9ee5cf6b9ee78beb9ed73dca591d401a591d2c8ea96476756591cb23d412383c5878b0f17048e8247048e8247048c5b5c1c3109380030006a591d2c8ea591d2c8eceacb23aa00cb23c3aae1d572ff71d563aac755d40d630006000c7558eab1d563aac7558eab
theorem c76_0_1_1_0_2 : gSafe mask 38 38 t76_0_1_1_0_2 50175 62208 = true := by decide +kernel
noncomputable def t76_0_1_1_0 : NCover := .three t76_0_1_1_0_0 t76_0_1_1_0_1 t76_0_1_1_0_2
theorem c76_0_1_1_0 : gSafe mask 38 38 t76_0_1_1_0 8703 20736 = true := triple c76_0_1_1_0_0 c76_0_1_1_0_1 c76_0_1_1_0_2
noncomputable def t76_0_1_1_1 : NCover := tree 0x2873764d6e9ade8515a6b74d6e9add35bab49ade4d6e28ad35ba6b74d6e9adcd69a192ea4d6e9adc515a6b74d6e9add35bc9ade4d6e9ade14569add35ba6b7
theorem c76_0_1_1_1 : gSafe mask 38 38 t76_0_1_1_1 19071 20736 = true := by decide +kernel
noncomputable def t76_0_1_1 : NCover := .two t76_0_1_1_0 t76_0_1_1_1
theorem c76_0_1_1 : gSafe mask 38 38 t76_0_1_1 8703 10368 = true := pair c76_0_1_1_0 c76_0_1_1_1
noncomputable def t76_0_1 : NCover := .two t76_0_1_0 t76_0_1_1
theorem c76_0_1 : gSafe mask 38 38 t76_0_1 3519 5184 = true := pair c76_0_1_0 c76_0_1_1
noncomputable def t76_0 : NCover := .two t76_0_0 t76_0_1
theorem c76_0 : gSafe mask 38 38 t76_0 927 2592 = true := pair c76_0_0 c76_0_1
noncomputable def t76_1_0_0 : NCover := tree 0x5550a7e853f07360b4d63ce86ab50fae150c3eba078d0d1812f
theorem c76_1_0_0 : gSafe mask 38 38 t76_1_0_0 2223 10368 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_0 : NCover := tree 0x153fe6a226d4e6e14af00061b5c2ec6001c1ddb72f
theorem c76_1_0_1_0_0_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_0 7407 746496 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0_0 : NCover := tree 0x9c17
theorem c76_1_0_1_0_0_0_0_1_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_0 380655 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0_1_0 : NCover := tree 0x8136c0018003
theorem c76_1_0_1_0_0_0_0_1_0_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_1_0 2620143 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0_1_1 : NCover := tree 0x55444fa7a1c1916000ceaf9b57550877800300060d7b0006000d41af6000c00184dcc001800306bd80030006a1b3d4047e008c09b835ec001800306bd80030006867d3b6e8208c001849f0abeaaae4d8f9a156d0d7e915c1dbaa04ef00061b2d2dfaaaa20d159e8bf75506fa837d496997df2fbea55cd2ae6466c7a9a385d259e3d3c471a91f0d7180030006a99ed4cf68a6d42e56001c473a375d5275a386d5399a467d2d6e96b725aef84d1e0e2fecee5a45b
theorem c76_1_0_1_0_0_0_0_1_0_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_1_1 9338607 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0_1_2 : NCover := tree 0x55076ea86bf48ae156d5726c7cd48b6aaa67b453699ed3b96aa8e1b5f09aa5add25ae5adc8cfa73349d68bfb1e0e375c2e56001c473a1ae30006000d4471aa20d5552ae6466cab98f53552fbe4b4cbefa0df41bea4b3c7a78e1717ee2b3d48fa04ef00061b2d2dfaa76dd0abe08230006127d50cfa835ec001800341af6000c001808fc01181370d9ea0d7b0006000c21de000c001a0d7b0006000d06bd8003000613730006000d5064580033abe7a1c44f9b57
theorem c76_1_0_1_0_0_0_0_1_0_1_2 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_1_2 16057071 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0_1 : NCover := .three t76_1_0_1_0_0_0_0_1_0_1_0 t76_1_0_1_0_0_0_0_1_0_1_1 t76_1_0_1_0_0_0_0_1_0_1_2
theorem c76_1_0_1_0_0_0_0_1_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_1 2620143 6718464 = true := triple c76_1_0_1_0_0_0_0_1_0_1_0 c76_1_0_1_0_0_0_0_1_0_1_1 c76_1_0_1_0_0_0_0_1_0_1_2
noncomputable def t76_1_0_1_0_0_0_0_1_0_2 : NCover := tree 0x5536aea7a1c1916000ceaf889f5506bd8003000684dcc001800306bd80030006835ec0018003087780030006a1b3d4047e008c09b835ec001800306bd80030006867d42af8208c001849f3b6ea916d52df813bc00186cb5548fa238d51068acf45fbaa4b3c7a78e1751ea6a466cab99573541be97df4bef92d341be1ae30006000d4ee5a172b000e239d1baea2fec783aaf84d4e66919f525ae5adcb5b8e1b49d6a8a6d33da67b41dba855b522b86bf55c9b1f3
theorem c76_1_0_1_0_0_0_0_1_0_2 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0_2 4859631 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_0 : NCover := .three t76_1_0_1_0_0_0_0_1_0_0 t76_1_0_1_0_0_0_0_1_0_1 t76_1_0_1_0_0_0_0_1_0_2
theorem c76_1_0_1_0_0_0_0_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_0 380655 2239488 = true := triple c76_1_0_1_0_0_0_0_1_0_0 c76_1_0_1_0_0_0_0_1_0_1 c76_1_0_1_0_0_0_0_1_0_2
noncomputable def t76_1_0_1_0_0_0_0_1_1 : NCover := tree 0x80b2c0b58667
theorem c76_1_0_1_0_0_0_0_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_1 1127151 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2_0_0 : NCover := tree 0x5550abe08230006127cedbaa10ef0006000c1af6000c001a84dcc001800306bd800300060d7b0006000d4367a0d7b0006000d011f8023026e0d7b0006000d0cfa889f4f438322c0019d5f36aea916d409de000c365a5bf5548faa2b3d5506fa837d2fbe97df25a6a55cd233655cc7a9a385d259e3d3c5fba88311c61ae30006000d5453699ed33da772d0b95800711ceaa386d5399a467d4b5b92d72d6ef84d275a2fec7838dd7555c9b1f342ada1afd22b83b7
theorem c76_1_0_1_0_0_0_0_1_2_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_0_0 1873647 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2_0_1 : NCover := tree 0x5554b7e04ef00061b2d54cf6a67b4536a172b000e239d1baea3c1c5fdaaf84d5496b96b72d6e467d3998e1b49d6772d0d7180030006a91f4471aa2fdd5259e3d3c70baa97df496997df41be837d1ea695734ab9919b159ea20d22da0edd50d7e915c2adaae4d8f9a9b575064580033abe7a1c44fa9db742af8208c001849f5433ea808fc011813706bd800300060d7b0006000c367a835ec0018003087780030006835ec0018003426e6000c001835ec0018003
theorem c76_1_0_1_0_0_0_0_1_2_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_0_1 8592111 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2_0_2 : NCover := tree 0x8041c0118627
theorem c76_1_0_1_0_0_0_0_1_2_0_2 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_0_2 15310575 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2_0 : NCover := .three t76_1_0_1_0_0_0_0_1_2_0_0 t76_1_0_1_0_0_0_0_1_2_0_1 t76_1_0_1_0_0_0_0_1_2_0_2
theorem c76_1_0_1_0_0_0_0_1_2_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_0 1873647 6718464 = true := triple c76_1_0_1_0_0_0_0_1_2_0_0 c76_1_0_1_0_0_0_0_1_2_0_1 c76_1_0_1_0_0_0_0_1_2_0_2
noncomputable def t76_1_0_1_0_0_0_0_1_2_1 : NCover := tree 0x806bc00387d3
theorem c76_1_0_1_0_0_0_0_1_2_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_1 4113135 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2_2 : NCover := tree 0x6553b6e855f04118003093ea867d0d9ea023f004604dc1af6000c001835ec001800350877800300060d7b0006000d41af6000c00184dcc001800306bd80030006a8322c0019d5f3d0e227cdabaa45b553b9685cac00388e7547838bfb51c36be135233e96b74b5b92d74e6693ac6eba99ed4cf68a6d5545fbaa95734ab9919b1ea6a837d496997df2fbe837d49678f4f1c2e2b3d44188e3523e1ae30006000d027780030d9696fd5522b86bf0ab6ab9363e60edc04fe008c31380c2c0b58667
theorem c76_1_0_1_0_0_0_0_1_2_2 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2_2 6352623 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0_0_1_2 : NCover := .three t76_1_0_1_0_0_0_0_1_2_0 t76_1_0_1_0_0_0_0_1_2_1 t76_1_0_1_0_0_0_0_1_2_2
theorem c76_1_0_1_0_0_0_0_1_2 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1_2 1873647 2239488 = true := triple c76_1_0_1_0_0_0_0_1_2_0 c76_1_0_1_0_0_0_0_1_2_1 c76_1_0_1_0_0_0_0_1_2_2
noncomputable def t76_1_0_1_0_0_0_0_1 : NCover := .three t76_1_0_1_0_0_0_0_1_0 t76_1_0_1_0_0_0_0_1_1 t76_1_0_1_0_0_0_0_1_2
theorem c76_1_0_1_0_0_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_0_1 380655 746496 = true := triple c76_1_0_1_0_0_0_0_1_0 c76_1_0_1_0_0_0_0_1_1 c76_1_0_1_0_0_0_0_1_2
noncomputable def t76_1_0_1_0_0_0_0 : NCover := .two t76_1_0_1_0_0_0_0_0 t76_1_0_1_0_0_0_0_1
theorem c76_1_0_1_0_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_0_0 7407 373248 = true := pair c76_1_0_1_0_0_0_0_0 c76_1_0_1_0_0_0_0_1
noncomputable def t76_1_0_1_0_0_0_1 : NCover := tree 0x1409de000c12798f3
theorem c76_1_0_1_0_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_0_1 194031 373248 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_0 : NCover := .two t76_1_0_1_0_0_0_0 t76_1_0_1_0_0_0_1
theorem c76_1_0_1_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_0 7407 186624 = true := pair c76_1_0_1_0_0_0_0 c76_1_0_1_0_0_0_1
noncomputable def t76_1_0_1_0_0_1_0 : NCover := tree 0xa23f
theorem c76_1_0_1_0_0_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_1_0 69615 559872 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_0 : NCover := tree 0x15b97aa852bc00186d74e6e226c2ec6001c1dd9ff3
theorem c76_1_0_1_0_0_1_1_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_0 256239 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1_0 : NCover := tree 0x5554367a808fc011813706bd800300060d7b0006000d0cfa835ec0018003087780030006a13730006000c1af6000c001835ec00180034edba08230006127c2afa889f41916000ceaf9e8736aea0edd55c9b1f3548ae1afc2adaaaa47d11c6a2b3d552ae6919b2ae63d4d41bea0df4befa5f7c969a385d259e3d3c5fba8830d7180030006a772d0b95800711cea8f0717f6a4eb554b5ba4b5cb5b919f4e66f84c70d8dd75453699ed33da04ef00061b2d2dfa45b
theorem c76_1_0_1_0_0_1_1_0_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_0 1375983 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1_1_0 : NCover := tree 0x5548b6a86b8c001800355441a2b3d17eea385d259e3d3d52ae6919b2ae63d4d506fa5f7d25a65f7d06f88e3523ea772d0b95800711ce8dd7549d6aa73348cfa92d72d6e5addf098e1b47838bfb533da99ed14da96fc09de000c365aa156d48ae1afd63e6ae4c1dbaa9e87064580033abe227cdabaaa0d7b0006000d011f8023026e0d7b0006000c367a19f506bd80030006835ec001800309b980030006843bc001800306bd80030006a08230006127c2af9db7
theorem c76_1_0_1_0_0_1_1_0_1_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_1_0 3615471 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1_1_1 : NCover := tree 0x5536ae889f4f438322c0019d5f542af8208c001849f3b6ea843bc001800306bd80030006a13730006000c1af6000c001835ec001800350d9e835ec001800341af6000c001808fc0118137433ea0edd55c9b1f342ada1afd22ba916d409de000c365a5bf5548fa238d5106aa92cf1e9e385d54befa5f7c969a0df41be8f534ab9a55cc8cd8bf7159e1ae30006000d54cf68a6d33da772d555f09aa96b725ae5adc8cfa7331c3693ad17f63c1c6eb85cac00388e7
theorem c76_1_0_1_0_0_1_1_0_1_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_1_1 10333935 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1_1_2 : NCover := tree 0x8c87
theorem c76_1_0_1_0_0_1_1_0_1_1_2 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_1_2 17052399 20155392 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1_1 : NCover := .three t76_1_0_1_0_0_1_1_0_1_1_0 t76_1_0_1_0_0_1_1_0_1_1_1 t76_1_0_1_0_0_1_1_0_1_1_2
theorem c76_1_0_1_0_0_1_1_0_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_1 3615471 6718464 = true := triple c76_1_0_1_0_0_1_1_0_1_1_0 c76_1_0_1_0_0_1_1_0_1_1_1 c76_1_0_1_0_0_1_1_0_1_1_2
noncomputable def t76_1_0_1_0_0_1_1_0_1_2 : NCover := tree 0x90fb
theorem c76_1_0_1_0_0_1_1_0_1_2 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1_2 5854959 6718464 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1_0_1 : NCover := .three t76_1_0_1_0_0_1_1_0_1_0 t76_1_0_1_0_0_1_1_0_1_1 t76_1_0_1_0_0_1_1_0_1_2
theorem c76_1_0_1_0_0_1_1_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0_1 1375983 2239488 = true := triple c76_1_0_1_0_0_1_1_0_1_0 c76_1_0_1_0_0_1_1_0_1_1 c76_1_0_1_0_0_1_1_0_1_2
noncomputable def t76_1_0_1_0_0_1_1_0 : NCover := .two t76_1_0_1_0_0_1_1_0_0 t76_1_0_1_0_0_1_1_0_1
theorem c76_1_0_1_0_0_1_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_0 256239 1119744 = true := pair c76_1_0_1_0_0_1_1_0_0 c76_1_0_1_0_0_1_1_0_1
noncomputable def t76_1_0_1_0_0_1_1_1 : NCover := tree 0x14c79813bc001824f
theorem c76_1_0_1_0_0_1_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_1_1_1 816111 1119744 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1_1 : NCover := .two t76_1_0_1_0_0_1_1_0 t76_1_0_1_0_0_1_1_1
theorem c76_1_0_1_0_0_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_1_1 256239 559872 = true := pair c76_1_0_1_0_0_1_1_0 c76_1_0_1_0_0_1_1_1
noncomputable def t76_1_0_1_0_0_1_2 : NCover := tree 0x8209c0018003
theorem c76_1_0_1_0_0_1_2 : gSafe mask 38 38 t76_1_0_1_0_0_1_2 442863 559872 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_1 : NCover := .three t76_1_0_1_0_0_1_0 t76_1_0_1_0_0_1_1 t76_1_0_1_0_0_1_2
theorem c76_1_0_1_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_1 69615 186624 = true := triple c76_1_0_1_0_0_1_0 c76_1_0_1_0_0_1_1 c76_1_0_1_0_0_1_2
noncomputable def t76_1_0_1_0_0_2_0_0_0_0 : NCover := tree 0x849ac055807f
theorem c76_1_0_1_0_0_2_0_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_0 131823 4478976 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0_0_0 : NCover := tree 0x1555441a2b3d549678f4f1c2ea3d4d4ab9919b2ae6a837d4bef92d32fbe837c5fb88e3523e1ae30006000d546eba8f0717f6a4eb470daa73348cfa5add2d6e4b5df0985cac00388e73b96a67b514da67b
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0_0_0 2371311 107495424 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0_0_1 : NCover := tree 0x18061e000c001a86b8c0018003548fa238d5106aaaa4b4cbef97df41be837d1ea6957348cd9573470ba3d3c9678bf7159f2a172b000e239d1baea93ad1c36a9ccd52d6e4b5cb5b919f7c268bfb1e0e772d4cf6a67b45360c9b000e1f4d4ee5a172b000e239d517f63c1d554b5ba4b5cb5b919f4e66f84c70da4eb1baea8a6d33da67b55453699ed33da772d0b95800711ce8dd7549d68e1b5f09a919f4b5ba4b5cb5ba73347838bfb435c6000c001aaa20d159e8bf7552ae6957323363d4d506fa97df25a65f7d06fa92cf1e9e385c471a91f
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0_0_1 38203119 107495424 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0_0_2 : NCover := tree 0x8087c00387d3
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0_0_2 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0_0_2 74034927 107495424 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0_0 : NCover := .three t76_1_0_1_0_0_2_0_0_0_1_0_0_0_0 t76_1_0_1_0_0_2_0_0_0_1_0_0_0_1 t76_1_0_1_0_0_2_0_0_0_1_0_0_0_2
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0_0 2371311 35831808 = true := triple c76_1_0_1_0_0_2_0_0_0_1_0_0_0_0 c76_1_0_1_0_0_2_0_0_0_1_0_0_0_1 c76_1_0_1_0_0_2_0_0_0_1_0_0_0_2
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0_1 : NCover := tree 0x1409de000c365a5bf
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0_1 20287215 35831808 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_0 : NCover := .two t76_1_0_1_0_0_2_0_0_0_1_0_0_0 t76_1_0_1_0_0_2_0_0_0_1_0_0_1
theorem c76_1_0_1_0_0_2_0_0_0_1_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_0 2371311 17915904 = true := pair c76_1_0_1_0_0_2_0_0_0_1_0_0_0 c76_1_0_1_0_0_2_0_0_0_1_0_0_1
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0_1 : NCover := tree 0xa45b
theorem c76_1_0_1_0_0_2_0_0_0_1_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0_1 11329263 17915904 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_0 : NCover := .two t76_1_0_1_0_0_2_0_0_0_1_0_0 t76_1_0_1_0_0_2_0_0_0_1_0_1
theorem c76_1_0_1_0_0_2_0_0_0_1_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_0 2371311 8957952 = true := pair c76_1_0_1_0_0_2_0_0_0_1_0_0 c76_1_0_1_0_0_2_0_0_0_1_0_1
noncomputable def t76_1_0_1_0_0_2_0_0_0_1_1 : NCover := tree 0x141dbab1f35726a915c35f855b
theorem c76_1_0_1_0_0_2_0_0_0_1_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1_1 6850287 8957952 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0_0_1 : NCover := .two t76_1_0_1_0_0_2_0_0_0_1_0 t76_1_0_1_0_0_2_0_0_0_1_1
theorem c76_1_0_1_0_0_2_0_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0_1 2371311 4478976 = true := pair c76_1_0_1_0_0_2_0_0_0_1_0 c76_1_0_1_0_0_2_0_0_0_1_1
noncomputable def t76_1_0_1_0_0_2_0_0_0 : NCover := .two t76_1_0_1_0_0_2_0_0_0_0 t76_1_0_1_0_0_2_0_0_0_1
theorem c76_1_0_1_0_0_2_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_0 131823 2239488 = true := pair c76_1_0_1_0_0_2_0_0_0_0 c76_1_0_1_0_0_2_0_0_0_1
noncomputable def t76_1_0_1_0_0_2_0_0_1 : NCover := tree 0x15b97a85d8c00383bb50a5780030dae9cdc44d9ff3
theorem c76_1_0_1_0_0_2_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0_1 1251567 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0_0 : NCover := .two t76_1_0_1_0_0_2_0_0_0 t76_1_0_1_0_0_2_0_0_1
theorem c76_1_0_1_0_0_2_0_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_0 131823 1119744 = true := pair c76_1_0_1_0_0_2_0_0_0 c76_1_0_1_0_0_2_0_0_1
noncomputable def t76_1_0_1_0_0_2_0_1 : NCover := tree 0x1409de000c12798f3
theorem c76_1_0_1_0_0_2_0_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_0_1 691695 1119744 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_0 : NCover := .two t76_1_0_1_0_0_2_0_0 t76_1_0_1_0_0_2_0_1
theorem c76_1_0_1_0_0_2_0 : gSafe mask 38 38 t76_1_0_1_0_0_2_0 131823 559872 = true := pair c76_1_0_1_0_0_2_0_0 c76_1_0_1_0_0_2_0_1
noncomputable def t76_1_0_1_0_0_2_1 : NCover := tree 0x1a5efe6f1c39f6000c001a98f302778003049eadcbd42ec6001c1dda852bc00186d74e6e226cff9a126b015601fd522da813bc00186cb4b7eaa8a6d33da67b50b95800711cea8bfb1e0eabe135233e96b7496b96b74e66386d2758dd73b96a88e35159e8bf7547a792cf1c2eaa55cc8cd95731ea6a0df5496997df2fbe837d441a91f0d718003000683b75435fa4570ab6b1f35726a849ac055807f5076eaa8f42ada1afd22baaaaa8e1b54e66a92d72d6e5adc8cfbe1349d68f0717f6375c2e56001c4739dcb533da8a6d33da1ae30006000d523e88e35441a2b3d547a9a55cd2ae6466d52fbe97df25a6837d06fa385d1e9e4b3c5fba96fc09de000c365a45b53fe6a226d4e6e14af00061b5c2ec6001c1ddb72f4c79813bc001824f
theorem c76_1_0_1_0_0_2_1 : gSafe mask 38 38 t76_1_0_1_0_0_2_1 318447 559872 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2_2 : NCover := tree 0x8eab
theorem c76_1_0_1_0_0_2_2 : gSafe mask 38 38 t76_1_0_1_0_0_2_2 505071 559872 = true := by decide +kernel
noncomputable def t76_1_0_1_0_0_2 : NCover := .three t76_1_0_1_0_0_2_0 t76_1_0_1_0_0_2_1 t76_1_0_1_0_0_2_2
theorem c76_1_0_1_0_0_2 : gSafe mask 38 38 t76_1_0_1_0_0_2 131823 186624 = true := triple c76_1_0_1_0_0_2_0 c76_1_0_1_0_0_2_1 c76_1_0_1_0_0_2_2
noncomputable def t76_1_0_1_0_0 : NCover := .three t76_1_0_1_0_0_0 t76_1_0_1_0_0_1 t76_1_0_1_0_0_2
theorem c76_1_0_1_0_0 : gSafe mask 38 38 t76_1_0_1_0_0 7407 62208 = true := triple c76_1_0_1_0_0_0 c76_1_0_1_0_0_1 c76_1_0_1_0_0_2
noncomputable def t76_1_0_1_0_1 : NCover := tree 0x844f
theorem c76_1_0_1_0_1 : gSafe mask 38 38 t76_1_0_1_0_1 28143 62208 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0_0_0_0 : NCover := tree 0x69553d0e0c8b0006757c44f9b57550d9ea023f004604dc1af6000c001835ec0018003433ea835ec001800309b9800300060d7b0006000d06bd8003000610ef0006000d41046000c24f855f3b6eaa156d0d7e915d63e6ae4c1dbaaaaa20d159e8bf751c2e8f4f259ea3d4d4ab9919b2ae6a0df5496997df2fbe837c471a91f0d7180030006a99ed4cf68a6d42e56001c473a375d5275aa919f4b5ba5adc96ba7337c26386d1e0e2fecee5a96fc09de000c365a45b242617030006000ca158fb7
theorem c76_1_0_1_0_2_0_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_2_0_0_0_0 48879 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0_0_0_1 : NCover := tree 0x6150e4e0d548b6a96fc09de000c365a86b8c0018003548fa238d5106a2fdd54ab9a466cab98f53506fa837d2fbe92d32fbe8e1749678f4f159ea99ed453699ed3b9685cac00388e746ebaa386d54b5ba5adc96b919f4e66f84d275a3c1c5fda0edd42ada1afd22baae4d8f9aaa835ec001800309b9800300060d7b0006000d0877800300060d7b0006000d506bd80030006808fc011813706bd800300061b3d0cfa855f04118003093e76dd53d0e0c8b0006757c44f9b57
theorem c76_1_0_1_0_2_0_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_2_0_0_0_1 795375 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0_0_0_2 : NCover := tree 0x8123c231866b
theorem c76_1_0_1_0_2_0_0_0_2 : gSafe mask 38 38 t76_1_0_1_0_2_0_0_0_2 1541871 2239488 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0_0_0 : NCover := .three t76_1_0_1_0_2_0_0_0_0 t76_1_0_1_0_2_0_0_0_1 t76_1_0_1_0_2_0_0_0_2
theorem c76_1_0_1_0_2_0_0_0 : gSafe mask 38 38 t76_1_0_1_0_2_0_0_0 48879 746496 = true := triple c76_1_0_1_0_2_0_0_0_0 c76_1_0_1_0_2_0_0_0_1 c76_1_0_1_0_2_0_0_0_2
noncomputable def t76_1_0_1_0_2_0_0_1 : NCover := tree 0x15b97a7fcd0bb180070776a9cdc295e000c36b889b
theorem c76_1_0_1_0_2_0_0_1 : gSafe mask 38 38 t76_1_0_1_0_2_0_0_1 422127 746496 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0_0 : NCover := .two t76_1_0_1_0_2_0_0_0 t76_1_0_1_0_2_0_0_1
theorem c76_1_0_1_0_2_0_0 : gSafe mask 38 38 t76_1_0_1_0_2_0_0 48879 373248 = true := pair c76_1_0_1_0_2_0_0_0 c76_1_0_1_0_2_0_0_1
noncomputable def t76_1_0_1_0_2_0_1 : NCover := tree 0x14c79813bc001824f
theorem c76_1_0_1_0_2_0_1 : gSafe mask 38 38 t76_1_0_1_0_2_0_1 235503 373248 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_0 : NCover := .two t76_1_0_1_0_2_0_0 t76_1_0_1_0_2_0_1
theorem c76_1_0_1_0_2_0 : gSafe mask 38 38 t76_1_0_1_0_2_0 48879 186624 = true := pair c76_1_0_1_0_2_0_0 c76_1_0_1_0_2_0_1
noncomputable def t76_1_0_1_0_2_1 : NCover := tree 0xc0a830006000c9a58bc7
theorem c76_1_0_1_0_2_1 : gSafe mask 38 38 t76_1_0_1_0_2_1 111087 186624 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2_2 : NCover := tree 0xc28ac51590cf
theorem c76_1_0_1_0_2_2 : gSafe mask 38 38 t76_1_0_1_0_2_2 173295 186624 = true := by decide +kernel
noncomputable def t76_1_0_1_0_2 : NCover := .three t76_1_0_1_0_2_0 t76_1_0_1_0_2_1 t76_1_0_1_0_2_2
theorem c76_1_0_1_0_2 : gSafe mask 38 38 t76_1_0_1_0_2 48879 62208 = true := triple c76_1_0_1_0_2_0 c76_1_0_1_0_2_1 c76_1_0_1_0_2_2
noncomputable def t76_1_0_1_0 : NCover := .three t76_1_0_1_0_0 t76_1_0_1_0_1 t76_1_0_1_0_2
theorem c76_1_0_1_0 : gSafe mask 38 38 t76_1_0_1_0 7407 20736 = true := triple c76_1_0_1_0_0 c76_1_0_1_0_1 c76_1_0_1_0_2
noncomputable def t76_1_0_1_1 : NCover := tree 0x2aa96ab074696ab201f29b3089f29b353670a2b219e28ac77b81e7
theorem c76_1_0_1_1 : gSafe mask 38 38 t76_1_0_1_1 17775 20736 = true := by decide +kernel
noncomputable def t76_1_0_1 : NCover := .two t76_1_0_1_0 t76_1_0_1_1
theorem c76_1_0_1 : gSafe mask 38 38 t76_1_0_1 7407 10368 = true := pair c76_1_0_1_0 c76_1_0_1_1
noncomputable def t76_1_0 : NCover := .two t76_1_0_0 t76_1_0_1
theorem c76_1_0 : gSafe mask 38 38 t76_1_0 2223 5184 = true := pair c76_1_0_0 c76_1_0_1
noncomputable def t76_1_1 : NCover := tree 0x80ef
theorem c76_1_1 : gSafe mask 38 38 t76_1_1 4815 5184 = true := by decide +kernel
noncomputable def t76_1 : NCover := .two t76_1_0 t76_1_1
theorem c76_1 : gSafe mask 38 38 t76_1 2223 2592 = true := pair c76_1_0 c76_1_1
noncomputable def t76 : NCover := .two t76_0 t76_1
theorem c76 : gSafe mask 38 38 t76 927 1296 = true := pair c76_0 c76_1
noncomputable def t95_0_0 : NCover := tree 0x15962bdf025e901baae14d092d80030f4621bc31fab0e78186887356a4e271d7e5e0fe30036190c74fd16d38c2fa863f5092d80030f4621bdc29a8873507f1801b0c86fcbd6a4e271d8186c39c084e008c22b95db468e2a4d91fa13dd73b835741abaab85344378496c00187a30c7ea21cd41fc6006c321bf2f44e3b5275873c0c3573b84f75573b84f76561cf030d10e6ad49c4e3afcbc1fc6006c321c18f8326a8496c00187a310dee14c31f8357a9bc3d37876f0f3787541daa5ef05ee13edbc3b7876f0ede1dbc3b787509f6a5ef05eea0edbc3c12ec25d84bb
theorem c95_0_0 : gSafe mask 38 38 t95_0_0 831 3456 = true := by decide +kernel
noncomputable def t95_0_1_0_0 : NCover := tree 0x2b4591e96366345cb2396472c8e591cb2396472c8ec591cb23c591cb23d16472c8eb3031ee6591cb23b246dd71b96472c8ec591cb23a511d7e5d4707ce0fc707e365e707ce0f9c1f383e707ea383e707e383e707e383f1c1f2a36707ce0f9c1f383e707ce0f9c1f8b23d16472c8f1647458bb0cb2c8e591cb239647
theorem c95_0_1_0_0 : gSafe mask 38 38 t95_0_1_0_0 2559 13824 = true := by decide +kernel
noncomputable def t95_0_1_0_1_0 : NCover := tree 0x32aa93bb3cfea63b604bb9b973f460977372e7e8e04bb9b973f46187f0006544c12ee6e5cfd1a63b443fa32dd196e274d0c8ea205300061d3c43da89cf51296132c265a20570006543d25784ff2c8e9647689a7c5d3c9a7934f269f134f269f134f89a7c4d3c9a7c9b1c9a7934f269e4d3c9a784ff95f8e591d2c8f2fc75f8f22ff5f8ebf1e57e3964744a3afc78d979b2f57e39647
theorem c95_0_1_0_1_0 : gSafe mask 38 38 t95_0_1_0_1_0 9471 41472 = true := by decide +kernel
noncomputable def t95_0_1_0_1_1 : NCover := tree 0xa591d09fea887f513a632dc65baaa1dc4eb93bb531da097752c67e8d31da191d440a6000c3a7887b5495e20570006543d4265a132c4a589cf
theorem c95_0_1_0_1_1 : gSafe mask 38 38 t95_0_1_0_1_1 23295 41472 = true := by decide +kernel
noncomputable def t95_0_1_0_1_2 : NCover := tree 0xb213fd41068647a57deafbe57df4afbd5f7d163b57deafbd5f7abef57deafbd5f7cafbd5f7cafbd5f7cafbd5f7d2befa57deafbe57deafbea57deafbe969d6887b110f80030e9e8b2d165a2cb4596afbd5f7abef57deafbd5f7abef57deafbc1a3e1dfd5b5ca57e52bea57e52bf295f94afa95f94af963752bea57d4afd4a57d4afd295f3e86a57d4afa95f52bea57d4afa95f427faaa20570006543d257aa252c26584cb139e8814c001874f10f6191e41072083410720839041a0833716820d041c591cb23c591cb239647
theorem c95_0_1_0_1_2 : gSafe mask 38 38 t95_0_1_0_1_2 37119 41472 = true := by decide +kernel
noncomputable def t95_0_1_0_1 : NCover := .three t95_0_1_0_1_0 t95_0_1_0_1_1 t95_0_1_0_1_2
theorem c95_0_1_0_1 : gSafe mask 38 38 t95_0_1_0_1 9471 13824 = true := triple c95_0_1_0_1_0 c95_0_1_0_1_1 c95_0_1_0_1_2
noncomputable def t95_0_1_0 : NCover := .two t95_0_1_0_0 t95_0_1_0_1
theorem c95_0_1_0 : gSafe mask 38 38 t95_0_1_0 2559 6912 = true := pair c95_0_1_0_0 c95_0_1_0_1
noncomputable def t95_0_1_1_0 : NCover := tree 0xc1cdc39b8737
theorem c95_0_1_1_0 : gSafe mask 38 38 t95_0_1_1_0 6015 13824 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_0 : NCover := tree 0x2d2dcb5b972dcb96e5cb72d6e5d09bd6e5adcb5b96b72d54441a6372496192e9831cc18e60c6c18dd1fb06360c6c18d831adcb94ffd529ff94ffa9ff839ea7fd4ffa9ff53fea7fd4ffa9ff653ff4a7fd4ffca7fdb21a9ff53fea7fd4ffca7fd4ffca7fe9b23a9ff53fea7fd4ffa9ff
theorem c95_0_1_1_1_0_0_0 : gSafe mask 38 38 t95_0_1_1_1_0_0_0 12927 248832 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_1 : NCover := tree 0xaaaa1676356adc5d472da8c2f7b6e396e07bb5734fd7a27ac3a3cce32e085ce32dc65bef70b77042e8217410ba085a9578217042e085aa89df578fabc6db63888b66b6aa754d6e3a1636d96abc8f79c68bbb73a6d5ed4325a492d110698dd5a127bb1f9e01bb1f85674ec5e157bbff848eec5c4439ad3
theorem c95_0_1_1_1_0_0_1 : gSafe mask 38 38 t95_0_1_1_1_0_0_1 95871 248832 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_2_0 : NCover := tree 0x69c13ce09e704f3827704f340b704ee09dc13b82754325c0ffa80fee40dc81b9037206ceafe757eeafe03bbabf9d65bacba03dbacb7596b5314f629f012d8a7b14f629ebc8e5e1f3053a023b05360a6c14d829b2f43cd69af2ba5e57013d795af2b5e56c0ff0c96ac0ff0c969ad39eb7c3a7c74fb2fb1d3eb0e9f874f8e9f65d732eb1d3e3a7d66b6888b474f89df699718e9f1d3f0e9f65c63a7c74fc3a7e1d3ecb7c74fc3a7c74fb2df
theorem c95_0_1_1_1_0_0_2_0 : gSafe mask 38 38 t95_0_1_1_1_0_0_2_0 178815 746496 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_2_1 : NCover := tree 0x2acd0a3e1478a938549c2938527099e84cf34db739f099dfe9aaabc6db63af1f13be222d9adb425f9fe7c25f9ce3c25f673685bb8549c21f843ea7ebd13d61d1d50b3b1ab5ab9adc5d81ee8e5b472da30bdedba864b81fe9ad3a84d739db84d6f70e029b0a93852f0a5c443c26b
theorem c95_0_1_1_1_0_0_2_1 : gSafe mask 38 38 t95_0_1_1_1_0_0_2_1 427647 746496 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_2_2 : NCover := tree 0x2cb03fc325a6b4e65ff32ff65fe179dcebad006dd91cec8dabfbb2335a6a88834c6e492c325cdfce6fe6dfce6fe6dfce7856dfcdbf9abd970c974e41c21d843b720e10eea6ad7356b9ab5b56b6c0ed5adab5b410edab5843b6ad610ee0877043b0876d5adab5b56b59ce5b4df82f3b4df69bea89df0eb580030006222d9adb32e7997385e765ceee1e70aec15e60aec15c2f3ad38c7718e9ffde43b8c79dfdcd5bddfdbbfb802ecfe8dd35ce9add35b3a359adaab6c75e36bc7c4ef888b
theorem c95_0_1_1_1_0_0_2_2 : gSafe mask 38 38 t95_0_1_1_1_0_0_2_2 676479 746496 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_0_2 : NCover := .three t95_0_1_1_1_0_0_2_0 t95_0_1_1_1_0_0_2_1 t95_0_1_1_1_0_0_2_2
theorem c95_0_1_1_1_0_0_2 : gSafe mask 38 38 t95_0_1_1_1_0_0_2 178815 248832 = true := triple c95_0_1_1_1_0_0_2_0 c95_0_1_1_1_0_0_2_1 c95_0_1_1_1_0_0_2_2
noncomputable def t95_0_1_1_1_0_0 : NCover := .three t95_0_1_1_1_0_0_0 t95_0_1_1_1_0_0_1 t95_0_1_1_1_0_0_2
theorem c95_0_1_1_1_0_0 : gSafe mask 38 38 t95_0_1_1_1_0_0 12927 82944 = true := triple c95_0_1_1_1_0_0_0 c95_0_1_1_1_0_0_1 c95_0_1_1_1_0_0_2
noncomputable def t95_0_1_1_1_0_1_0 : NCover := tree 0x55aebcb4e9be09bba6f74df04de618f3b1b618ec31dd8da95b9110f4207c40fb2ef85b6207e9f03c44fcc8b913f889fbe0b227f3d0b9e85bd0b813ef42de85a221d44edc29b84a6b424b89a7c1f3269e4d3e269ec29f13b7134f269f0bac443aafe9e1106220e1106220e731e220c441b71b5a97b413
theorem c95_0_1_1_1_0_1_0 : gSafe mask 38 38 t95_0_1_1_1_0_1_0 40575 165888 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_1_1 : NCover := tree 0xac85bb570461d0d60b708dd5982fb05b60b7098d0e86e08c2ddc85bb571ee1d0df4fab08dd82da1d0d9ff85bba42ddc0c7648f113f322e44fd9eefbfef7bbe16edeefab40343a3aeb1d126e27ad58d5b7935607ba8e5b5edb8c2f1cb6dc5dab9aa874b673eabc7d6d8ebc6d1276d5dd9adab57b579c6f23d5e4eee3d6d96bacf5cc5adc7
theorem c95_0_1_1_1_0_1_1 : gSafe mask 38 38 t95_0_1_1_1_0_1_1 123519 165888 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0_1 : NCover := .two t95_0_1_1_1_0_1_0 t95_0_1_1_1_0_1_1
theorem c95_0_1_1_1_0_1 : gSafe mask 38 38 t95_0_1_1_1_0_1 40575 82944 = true := pair c95_0_1_1_1_0_1_0 c95_0_1_1_1_0_1_1
noncomputable def t95_0_1_1_1_0_2 : NCover := tree 0xaaaaaacbdc6198dcf312e8b13516eab026da07c1a351876ab5d925afa8d797aba73202e2ebd51756ac6d46e5b2f3607dbad313b6221cd69a192d2496a6371106aaaac0af226e44dddebc0e35ce98bbb561589e7542c6adc73aa6aa11d197a250d57a86f37c587af80dd89aa8bb7449fa2c75520f6907b7b76fcec899bbd344f1ae3fd5ec9ab35b7f3e493d6143ae54ceff8dd34445a277d5e3eb0c31766aae3dc3a1b09ed5c7dcb0eb1ed68f6b61d6162f000632ed5d87ba677df616ed55bf7a8e5b5185ef6dc72dc0f76ae6a16763569faf44f58747
theorem c95_0_1_1_1_0_2 : gSafe mask 38 38 t95_0_1_1_1_0_2 68223 82944 = true := by decide +kernel
noncomputable def t95_0_1_1_1_0 : NCover := .three t95_0_1_1_1_0_0 t95_0_1_1_1_0_1 t95_0_1_1_1_0_2
theorem c95_0_1_1_1_0 : gSafe mask 38 38 t95_0_1_1_1_0 12927 27648 = true := triple c95_0_1_1_1_0_0 c95_0_1_1_1_0_1 c95_0_1_1_1_0_2
noncomputable def t95_0_1_1_1_1 : NCover := tree 0x2cdc4db39cd9cdb39cd9cdb39cd9cdb39c8d1db39b67366c96d92e41f3831bc001830355f583e76c972fc397e1afc343ebe8f8c139b3bb59dd87d7d1f18273
theorem c95_0_1_1_1_1 : gSafe mask 38 38 t95_0_1_1_1_1 26751 27648 = true := by decide +kernel
noncomputable def t95_0_1_1_1 : NCover := .two t95_0_1_1_1_0 t95_0_1_1_1_1
theorem c95_0_1_1_1 : gSafe mask 38 38 t95_0_1_1_1 12927 13824 = true := pair c95_0_1_1_1_0 c95_0_1_1_1_1
noncomputable def t95_0_1_1 : NCover := .two t95_0_1_1_0 t95_0_1_1_1
theorem c95_0_1_1 : gSafe mask 38 38 t95_0_1_1 6015 6912 = true := pair c95_0_1_1_0 c95_0_1_1_1
noncomputable def t95_0_1 : NCover := .two t95_0_1_0 t95_0_1_1
theorem c95_0_1 : gSafe mask 38 38 t95_0_1 2559 3456 = true := pair c95_0_1_0 c95_0_1_1
noncomputable def t95_0 : NCover := .two t95_0_0 t95_0_1
theorem c95_0 : gSafe mask 38 38 t95_0 831 1728 = true := pair c95_0_0 c95_0_1
noncomputable def t95_1_0 : NCover := tree 0x5603de07bc0f7b2a9a2d4521a1b7c521a68b4e6983bf05d682eb55345a8a430dbe290d345a0efce6998936496692cd09338003078ea15ac3f187e358044e000c2518089c00184a3011380030946cb0bd617a01fb00061b8c523c291c5238a476549ea93d56df74a93d527ca93d07baa4f549ea93e549ea93e549ea93e549f1b2f549ea93d527b4a93d527ca93d527ca93d5279b2f549ea93e549f4a93e549e6cbd527aa4f549ea93d527ad4491e248e491e365e6cbc9239247248e491c923924784936000c891c249b0006448e124d80032246249b0006448e8d978926c0019123365e249b0006448c4936000c8918926c0019123124d80032246b21cb4396872e0dce1b9c373b31336266c4ce4d1e9a3d347c00cc0198033
theorem c95_1_0 : gSafe mask 38 38 t95_1_0 1695 3456 = true := by decide +kernel
noncomputable def t95_1_1 : NCover := tree 0xc0b9c17382e7
theorem c95_1_1 : gSafe mask 38 38 t95_1_1 3423 3456 = true := by decide +kernel
noncomputable def t95_1 : NCover := .two t95_1_0 t95_1_1
theorem c95_1 : gSafe mask 38 38 t95_1 1695 1728 = true := pair c95_1_0 c95_1_1
noncomputable def t95 : NCover := .two t95_0 t95_1
theorem c95 : gSafe mask 38 38 t95 831 864 = true := pair c95_0 c95_1
end CollatzConjecture.TriplingDepthFourInterval
