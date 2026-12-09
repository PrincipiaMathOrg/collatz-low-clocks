import Collatz.Community.Ledger.Paper206TwoRiseDischarge

/-!
Literal data for the selected universal two-rise row(570,577).
Original bound: paper206/247 tables, source tag marshall_m133.
The cell/certificate/four-source-band predicates are imported unchanged.
Seed compression is only a representation: every cell checks the actual
inverse congruence and strict residue inequality in Lean's kernel.
-/
namespace CollatzConjecture.TwoRiseData570
open TwoRiseSmallData TwoRiseDataBlocks
set_option maxHeartbeats 30000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

private def modulus0 : ℕ := 2 ^ 1717
private def seed0 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def modulus1 : ℕ := 2 ^ 1701
private def seed1 : ℕ := 0x3cb4f8b055a18d5d3d0f7f46f625d2e37e12bda04124c974bc488bae6a097e596be59926255d1cdebe272f67c47b0be0f4932da4ab3b55fe327a0aacc43cdfe394f36dd106b9bc1610ed994bf0609671dec3c5bb46b4308a3466135ea07f8ccc1c4a918160ce3ff2f6644f8e32bf96324b6e43165f289ca49aca7c9b8d6b792b8e9057828ba20c889560357087a5241c41dc2af10dc826a9834fbe93a785433471c7559b60f36e491149992855095e8509576e630735419a8e213171d6d4d08aba3a29931d7c4fe9c06a094572563f4c55a7292eb
private def modulus2 : ℕ := 2 ^ 1685
private def seed2 : ℕ := 0x16ed89d9ef37119a9036cfbbee6221b9bb93f9787e3c46e0afd7d1ceb8fb3b900863f39eab6c20f810159dbda841197b3e78ca7e7c59d0aa45d0e4794445208d4ef07143642dba0e65179c3c3e3caaa5bac57510be684b71a2bfe5cfcc1d991685d7aa5c96a95e97a119fd7a568ca6f989d2f7b1cbc7ac23537a610bca376ba3f10e5fe65a485b7cb6773101eb4ef912bd932daa85908b018ce095b267f4a15bee168fa1f2d258285e8c436e90fdd7a46dd740b379c4885558ba6aebb12df68596fa81871b4108acf45a1ae45688c73cd6ab2b
private def modulus3 : ℕ := 2 ^ 1669
private def seed3 : ℕ := 0xa26f24b1c9e176d2f93b874ce0c5ca81aefb75744efae3c5df35c52eb2d6e30f82abed86287b32dabca3a990bcd74e5e86188ed29f75efce8e0c9bf3478d725ec6c0046df2434f0efd86255bd5f6286e668334b85f7b20ce293f9cab6aeea44a7904446c94a01368cafa5c1d286733b57328bdab1cd3d547ebf71b8f292290198a8c1e7e218c9ceb6f8b5049e147042f769abf21e40a8060a131383b180903ac3e298c9ab9f68271b593aaf691c8e81728c65f411cc6dc9103ce4be2f90c212a4f04820c20f97ac9e3b905a5ad97af36b
private def modulus4 : ℕ := 2 ^ 1653
private def seed4 : ℕ := 0x17068e86377e69b100459f4a257f81137704b28e8337a10824eec6cf1d1268d094c0e38117e238d63ef2efb1cc6f34be311630f3315cc8f10ab68242585b17608a803afb636c0656517f04b0727b7b8e351c5e65640f4b19cafcb3fb804f3ebe9d843e8525e36155bfedf0d009bd78eac2871bf9632dbb2e400c9231da8539ac63309e56789ba606f74d139576ae3a2396c1dbef398208ea595992cb81c248c2a68fd5a94c30a4c3ada1e3953f544debf6d3414a557ced94e42c693bbdc5dc411d481f53b5a8adf8df634a53036bab
private def modulus5 : ℕ := 2 ^ 1637
private def seed5 : ℕ := 0x16d9f1fa144b115477adcfd764f2257dc14a2881f94583467b3b864ce4bcb12bd60c28d7ae0b01ff300af166ddb1cfdf481a97302f4f27711bf71a58b1b1ed3bf2c2b28c9d2f3c06a1481e59d8314d6ef6095a5edac9cdea51052c3a3f8f22909a00155c3d10967f1f9e107f3996b3a8028362a40d6a1f48d8edb2e60e0edf0acd125e34892b63f1bfa0f98317033af507acaa73e2ba422b9f46edb8ffc218d1938cd295736cf031e3e3891475d774aed8f54e6dd9d2b93271e6c11da4443f1e559762601170f9f9ba71413eb
private def modulus6 : ℕ := 2 ^ 1621
private def seed6 : ℕ := 0x16c64ed8694f8fa9747b8fcf8bf519a8cde21288ce40a238cd13ebad0939febab2d5c49cefe7a0e01441fcecd84fa14b0c7a22b33cbfc6d04fdc03aa081f436f519d054c093435c34179911650678a08704ff6fd3beaf2c34066669f71d31497e910837f1ac8370ef53b03883a0210c35db94d937f7c38f359a542d965654712f0ac0d171b24a5deaffd1feb2105771cfad2865c3cbf1d8ba0c3b39c9d0b71d0060bd5975384ef97d1dd70c3c2d322fef18893a1437da738acea58148657810a48c743c2342cdcee50ec2b
private def modulus7 : ℕ := 2 ^ 1605
private def seed7 : ℕ := 0xe7923852c4fb855b362c1fadb8e636c19aae13002763deee6cde280118c79f99bbeb1fa6d6f6149b66d65c5ba1feb25bcbdcec0ba7d57ddbc02fd2d603fe8a5010add83b52489f67c2eac08e13d431520a60f4d4221db99436cd2b004bafd347930c3d1d13ccaf0766e539fb8eafc651f5b985b7576df706f4b2c0c0200428e7b76f2a7d79f63eab9d4075d3a858ab68541c7fa6c278b19a1ddc7f0264e6631fb5b06dad17ce3113ded10a1cbf66b14e07a083b366ad4ba513e32239509cf627d3bf070a09c5df46b
private def modulus8 : ℕ := 2 ^ 1589
private def seed8 : ℕ := 0x113c6f1ff0d50cbd16e459d22beb0c08718afdc87dbbb10c535acc475e8a8c2454e20aa7a9b8b64e288038c09b250b16cd2de7ddcd1a812c5a064cd0ce3f39eda29f45000c8b8c8c4a233cfa191d2155bb9341db8d5364a88a9910cfe2675685f894d746b945ba9c4c0697fe8e2ec7a5cb004d309132ce2e3273fa21609281716c3cc9233cf2884889d5b7a0582c00dba30f6e9a3690d8fdb0f7590537de766466de3b6be967d4752e00fd7be6644bf9ae65b408aa9f9417bd9257ddbb5666e6412a29bfdf2cab
private def modulus9 : ℕ := 2 ^ 1573
private def seed9 : ℕ := 0x19022242a84bed7bb633b10b51d6c1863bee194a921fa3e8b977386bf34564e0b3e75009a3ff6e4373b651d7b29aaf22a019569fe0358b8dcdfaf019274dfd8f49b91a2ed57d6833fa3755f1da353f38dda0c82d3c626411cee5f9e86782e968af86dce1c44e14cdc7e122a3ccf4155d8d946d2691bda92d3eec88b8aea83185e9202cb6044cecd0566a4990b969a45f36ffe1646cbd2b11de574beedc9e06238e6e8656d7c0d773561793a419354a338fd1c384e7927ebb1b7b4f887e03105348427894eb
private def modulus10 : ℕ := 2 ^ 1557
private def seed10 : ℕ := 0x102cfb0640430533292428ed75a87b13a928ecca8c9eabf8a910223de14855a2f64812d4435a5b19aebb7d75cd9f387d5f37243c2c26f7431f1565e1fd757c7970a914e047df4a644dfd5d8f3c053de509ad03852fcca72bfbdf4be6095783eb14fa9f3d77b13d3472ce7ea8858193a73426c2fa5d305ab0496e3dc6f6fbfc0a7c23fb7ca15cee6705f6bb24f96d174b5c19f4f452bee94bf7597d6633f9c325c978d507b4cae92e1605087dbfbd5d7d80f1d189080bb743737bd9bee9b46528ce2d2b
private def modulus11 : ℕ := 2 ^ 1541
private def seed11 : ℕ := 0xa4390966a3adeacf8b91b23f47017e992e5a6edc5422da94ba992edf74e1cdac24ea74a49855d2513dc58bcdf78f826632bc719b833df13696f74b101d5d7f88185613d67087ce0eb9708783bbfbb55ce991f97d8d584668aa21c13f6b06d279711f8a6f71117dd32f8e92c57d5a6928a793a745564a83f8b01630976957599e21a373dd42ab90bc39303bf7b02257c33b83edd0687dc282854036460cbc899bad3b86c3f98ef5853908d0a4724d4d3aacf1f06337dbf3b9a15710fbed283f56b
private def modulus12 : ℕ := 2 ^ 1525
private def seed12 : ℕ := 0x157510053bb04d219cf08a3da51af9915a32d325bbe3daf828b222faa99655c61b297126ec0bdcaba1861940f7c3dc51b62ca76c28575c32e9760644152a72a95331d15560fe65ef17e5c7cc9d867052adfd74b71bdff91b71441cef68690f188204efed3a7687b0510a9795ec13515c3ab3ce8fbc2a1866a906a0be2ff832aa8c675e57b6536c3da47df608a36ac256b2bfd688f79e5bb44416c7a5704a55caccbb784f226f7292a9c7b3cb72a397ef1916419593dfbc36c5c7d53a3dedab
private def modulus13 : ℕ := 2 ^ 1509
private def seed13 : ℕ := 0x15f0157516cf24811f923368f413b2218c13eabe6a9e7047fa3978b76a86759adfada6f31027b6672dead58c35122edfbd9edfa4010759ba230b9dcd9343a01a28786a4ea02355192b10221134e23da903273111c6ea43cb322d160d416f412c880609e2609f8bb5673787b4e22a9db2c517b886133b4e34f0e9daf2eb8b1c510021109c7c83e8fc20adaba1dedfa9e24abcb1529d7ca29d1196065e211487af76a0fee218673b88564302ef57af4ede1f08d4470c7dcae50635a015eb
private def modulus14 : ℕ := 2 ^ 1493
private def seed14 : ℕ := 0x133b768a75bd2dcd451ca5b1f1577ecdd2889625730f67ea92f5f293557f57569a85d1f67df242d68a285b436090ba31133833d2484a1df36a93687d8296ea6d9ea98433370ae3fc0b29a2dc60b10ffe8b62857c778d3b6ed6406d7e55fdb6609e785a0a083afd9fe492fc81af8d94bc6c64c483dca85d38a683c7606852e83145b8ffff1464ecddd363d522100eba3b3721b78fd7e23502fceab300f3daf1116b2bc8faeaaac654eb2f4a5f66c3f67e161ab6f0555e59b54e6e2b
private def modulus15 : ℕ := 2 ^ 1477
private def seed15 : ℕ := 0x1b6fa19b8052ebb0b44d32be9ffc52b784f402b124ae2820c75bc9d9a84e6497c9344b3ea17a5035a0717b0c87a733d90d1edd3fad1f80aa1ae1e058167729ceda417fa5376f09f98700f22bcc875609830251ae8e1952afd3f86c79e0f32b764bcc666a960db72b6ff671c9e655672b79a525ecc6007cc0e82e42550afb83db8c41a20e2388f5ce4db7b3d4dcbbf3d622e989a55516ce9d2674f684c9b176834ed936c43a3a8373ee821f650f6faa3fabdb8d897e04ecf66b
private def modulus16 : ℕ := 2 ^ 1461
private def seed16 : ℕ := 0x1ef163942b9edb1854eebfa842348d069bc53fec116ceb6ad52ee784e0e364ce83ce13ce8cedebfc55c534b6e8cacf84b5d1106fc040e45dd0214646f99d317854c60d20e91214f242a22885d710c04213338db73f7b6ac0a9556684f3f9de957eeb06299647ea358bb516332fb7845b16c72ce99cf1e735e9b9d566fe944d652700b5841200bc023b96491d5f771047c74e2aa5d8abb614b86597bc35ede5d7d5bac00a8fd7b43a458dc665c3fce0985b95f40b1faeab
private def modulus17 : ℕ := 2 ^ 1445
private def seed17 : ℕ := 0xdb1e5456874661437f948a78c867ecbdbc987e1074014014e4e153f2925940da0f779e615fed7ecda607ad25e115151e210d865a091676ac4a376a8a1a5de6102e29f375d4363d382d70aaae998c64bae1d2c6d445ef406209b7868f1a7f3b0e38954a652804c2eb18e55a51fe83154abe24fcab51dcd397a5aaead2461f9aba487826423119c1d0b6552d8e6b3c2eeccc5bc23ae7b5883ad86555a1ff0ddda49d33d804b650d89d57e2618bb0d81f76b898a96eb
private def modulus18 : ℕ := 2 ^ 1429
private def seed18 : ℕ := 0x1d21f95a3c382eccafc72bdb066d1464485fd2376a30c7790321ee5b7df8a1dda6c80bc1430a638cc0ec563f5e256da68718b6296b2837941bcfdf8a336fbffb9e07222622fdbbdde6cf15aa7e86a6da86f0e5b216c833e9fca8325d6d25f536ad8b47877f5c8a3d7f32c6c9adc3cf76641f81ba796d937d7a025a0a535c00364bb3f77887d59d288a929f9bee364365adc5dbe14361d51a07b0f55ef70d03343cb932102b518678f00c2b4f13a34f5cd1af2b
private def modulus19 : ℕ := 2 ^ 1413
private def seed19 : ℕ := 0xf5ea89d2795e1a910284e22578c8ec0b525f9571702a29fb2935c080ef7f1677b1a317ac03ca7461d087ba52bce9a10b40d20c4cd960f374c056f38e0dafc6348a4ffa7a0903a154149fb76838e6b2d24d6d83cb2d0138811da94b7caa84e1ba9372ed13f8f8d34c2dc8bbca819a22f82766f937e27d0d257ba1df5510ce104473f2248d67faf939f36641ad1f25f604b8c0c82a8b92c488b433e7cce8c723107d490a86e0afaadb7f53f0581bc98f76b
private def modulus20 : ℕ := 2 ^ 1397
private def seed20 : ℕ := 0x1665e6fb386605ce6464130818152d864ca0a934770cc364038c2d29f46e738ef327a586662f557224e6449359c2586d0e4e92edd2a3a0d7410b9afe7ad96460bcb4230b1dcfe25e1f1d5e99f90bd33880063bbf67b7d8b7be5535bbb097af3fc54f57971139438baef2224094f6ddd8a8ac045912918a188acc11c07b609bdeaa6b27c10cba10da9b37f0c7ae6ebb59b91ef1955ec77de122ed911d620fe52684e0914233e1d19ef190487b846fab
private def modulus21 : ℕ := 2 ^ 1381
private def seed21 : ℕ := 0x12b73ddb1fcc826aac5ddf037930f1adb517956a0ab83e2b15175faf2b23cb7cb6110200fc1f4b54c62c76df018375ae21ecb908c0312c4e1b16090feada5e311a5fa4ba4ec27b8849df033eed629d8d9ac2610cd5752590f222ccaf37a27d4df4179ddda9afc73d7f010a8a96d5807df0e21a85b8fcfa304a538e72b18e7dfe00237023bcb52385798e88570ecf2d423d1cde827d60eaa398428aef6daafdd4e6591e2406bfa2cb69473817eb
private def modulus22 : ℕ := 2 ^ 1365
private def seed22 : ℕ := 0x19c498ab2543863c67661f93cfc5ddb9e9b5d978e6fd96bc5ff005de77f2bca4f7c7723a56268d723b22c65355c19320111b09f4cec8aeb8a8ae5ef18deedfb3558e477226fd6f35c399c2e398aa994a74c4c0758b9c93474377f7c4d71f6adbc41e6d147eb5feff67af45e797180e9ea0d3d1886df690401a9b8d13962d317a79fbf7f8321a3be3a970b3d7b89ee097dfb46f711291132a42cb0e83351050a8c013482a0c675e857f02b
private def modulus23 : ℕ := 2 ^ 1349
private def seed23 : ℕ := 0x51e290987857fe135236075d87f502f4b2350a2b1bc0ad8ce69fcb6b7ea65b43cec5098c2b009073e58c75477abddcdc43e7155b0ff6bbde29e70e507d64c1555d7bd9f638fbf27c53d107c6beb7098ad987bc4d35cf899aeee8c62bcc62de3d4f8cc705ed431985ab2f99b0ae1ed44671c858110df316f8ad6ec15d7c7a7f1b2bdb6a5d3d9cc125cdff8b9f1a027d56e7d444ccc937403a38ff4651cf789aac26982d2488287f86b
private def modulus24 : ℕ := 2 ^ 1333
private def seed24 : ℕ := 0x17a62929dd3c85a84c11c39171f75b9093c14d7226b270876d7648238cb3676a4368b6bbeb2350a726c8b72a5b1411844a9ed2c63d88f81a6111539b6cfba592c897d8b1fb4660540d8cb09286736ef7d729bdf80c97baabd31d44d32e66b4bce2d9f2cb007b45490476cb5874574daf29fa4b9287bb945e20b5a57cdecf96ec495715722800e2b0f5ed09275b89a917c0fe95a3e58652182e3d1baa65d8a686f265afd46c30ab
private def modulus25 : ℕ := 2 ^ 1317
private def seed25 : ℕ := 0xdaba253024d2e0784962f62cb5d1ae2a8feac8167004f1255377b08e646762c4b51f797cd66b233663f76513c4384b7ac5fd05daf522894f554c4f8e240fb71c19f37ac76ead2f85eb525cbdf0edfecbdf50f273da6ec6b3d4edf6993b5ae851d4bcaf575999b1bd28c4e35f06f27979976bce46fdf20f73c804c93de8ddc674696ffd82a88c28a848b0e19e08ca987913be8a61ad682679ebbc8dd602c5114b77a898eb
private def modulus26 : ℕ := 2 ^ 1301
private def seed26 : ℕ := 0x59e24df3aac2bd5fd1ef9680d72baf229e185ce7eb54de289055bc6bb7419182138d9bbc6d45c53630518686e1df580964d9de8779e9f6e94aab13f43493289a2382999161b50d40bac985a600fbbd58f82c76e895bdfc3b739db3ee2632cb7177de5de4eef753fc6672819c35669ab3c087770ea316b4efb4491073fbd169629fe0e3549d0717638cde088358be4f561457eb47b2ca552546e7b206d669820e1312b
private def modulus27 : ℕ := 2 ^ 1285
private def seed27 : ℕ := 0x477ea36ea6569f1fe61934ae62584fd29ab8d9b0d64b7ed98b2e853369417c09a47b4dc581e004f0127694000c335c87ea7090b474c0cbdd2b3b658c53bbf3242af01a8e2aa17c5565a2a20081bc0ec6516dd3ba39ec0643eb3f24453e5b060e2517da80e8a8e985108754286ae2e05c5bcaebfe91eb47701412b84a81cd396770d94d8e0eade7894798edd25277d62325ed7d3439c63f48d7d13b62bdfb9f96b
private def modulus28 : ℕ := 2 ^ 1269
private def seed28 : ℕ := 0xfdaa0003692e85876df2488b7ea9a5fd88d14710dee655cf3cd333b586a1ecb68314ca950b83b3d09aa7a2072a61df26b98ca1e1cd1860db0a347f7aaf2737b8c8549f1cc9ca448d098f58b4bc6870ece4794d03932590f7c9acbe6ea5b475c13c89fbdd1250049521cdbcd5bc2ff254b6a87ec6801623a606eee775b35086696b143f79887b141415a97835868250b278f8f2be831cd73289225ed6f1ab
private def modulus29 : ℕ := 2 ^ 1253
private def seed29 : ℕ := 0x1e63d7d3aa025c64bdd057cb474ca712930dc9d1bbf7bb8e6ad188a01c8f8597dda2ec903db39eb78b8c0b7c114d1e6c069f74c1c8dda08ae84c982f1b1bcb03df830d740c112cf01241ae8083251328695ddd445a0144d9b908f211b09f6d16bc9937701befb1cbbfa21f3ca5441f8a496c58ef1c7dcd125d392977130da5bfe534ddeb61c80e6151e69459835152ed8f72a43c89e5db9b923dc19eb
private def modulus30 : ℕ := 2 ^ 1237
private def seed30 : ℕ := 0x1374370d8f2a83f0113d6fa0d593382a1abf3be36b47c4abd5b7a1cc7fade79bf8db06437a70bd0e4032066a64344224534c3052e017ecd2c1c658fa4fa9115fad1084d453fb703a08e2b5a36eb1d8ea7be8f818b54774b2ca7776f4404ce2c1e513301dbadb6bcec620cfb7178646d59d5e1f20fb7335f463fad9f49fdd964ec68168abbf916943bc47b9827189a6e32684a8f6e60f1bcf6d722b
private def modulus31 : ℕ := 2 ^ 1221
private def seed31 : ℕ := 0x765c6aafcd6fbe69479996d011c5412aa6648cf419f1f37762fa9c9025cd187e2d238ae881220cbff5c0bcef85e18fe33445b28b044bb714983149bba8538861ec2c9b79249764fd9273a40850cdffc3451026a203ab68e6b32730fee36e80789014203f0a0a23cd51cbb3761b9db219c15f4a25aa24964122c7d84e863e032d68cdfe762430c9cba8323f10abe961a6fa5640605d2efa6b
private def modulus32 : ℕ := 2 ^ 1205
private def seed32 : ℕ := 0xa707f10d5932f0ff0cf373106192bbd5195e0b434e6364f90b939a0da158599ec36e9622ee77c6a10086a62d4a6f5b949b5f3cd8ed4a1bcd604a5719fba03b9d2e0a3801983325052a308cc6e7b2b70186cfe2ce1b7d31ca84902c5faef2ba64a0a991f8ba87bbd0cba0087095574de610a10e3b9fde8756b8ed353294a6e8915d8af53cbede424fccd3fdb1f8a5bfb5142b363c4b2ab
private def modulus33 : ℕ := 2 ^ 1189
private def seed33 : ℕ := 0x5aacad3a6dc5eba5ca238c3403f0cd764bef0c192263f36717ac4cd5605bcd2f370780e70395c6aa0cc743ec4eaaae10699c4bc4e3a4565b8807baa8577efc3ddd566ab5a31a93486bafc03c5f5f534b4204c8a06d6ff08b74074d1ad5af7b5aa13eeb3be0ab2d3d687b6d98ff525dc6b91d8b05743185a228d2227ba95a8ba7871b2311851f75de2dc448ca0a124c6b454d29aeb
private def modulus34 : ℕ := 2 ^ 1173
private def seed34 : ℕ := 0xe2eef9e4f29d3915614da7a875d71a3c6a1b1d660ed003b41698f6ac07e8998a3715561650f125bc63386f7bb19b5af847b9e2b8422cfcc80dca02f43f6655d4c027641d834a482372dc92dd397a8247b764fd6cef7362d2d468a095b9e0ffbc45b05b5c619912476c6724cabc3fe6988a8f9d8f4f4144217fe4a5522deb4979d611526f00249cc05c6b6fd6dc901bcfcb32b
private def modulus35 : ℕ := 2 ^ 1157
private def seed35 : ℕ := 0xe7493fe5520097c47a150769cad23389fb7d9a72a6d996fd219fa4d1d70131903d120490a7ad07e77a86d89d64e1878b44412fecd8a7727a31b3e917399584bd078759ae3794d45c7cd22a4aeb899db56b7009ff0e835155242a4f2f5a16b5dfb26dac774922b024e4925e8270daac546d38bd5bc13cbfae54d8baf59222472da7f7f6cc90fd0c34c7c7819f583e6fb6b

/-- One explicitly represented inverse for each source rise1..570. -/
def inverses : Array ℕ := #[
  seed0,
  (seed0 + modulus0 * 1) / 3,
  (seed0 + modulus0 * 1) / 9,
  (seed0 + modulus0 * 19) / 27,
  (seed0 + modulus0 * 73) / 81,
  (seed0 + modulus0 * 154) / 243,
  (seed0 + modulus0 * 154) / 729,
  (seed0 + modulus0 * 154) / 2187,
  (seed0 + modulus0 * 2341) / 6561,
  (seed0 + modulus0 * 15463) / 19683,
  (seed0 + modulus0 * 35146) / 59049,
  (seed0 + modulus0 * 94195) / 177147,
  (seed0 + modulus0 * 448489) / 531441,
  (seed0 + modulus0 * 1511371) / 1594323,
  (seed0 + modulus0 * 3105694) / 4782969,
  (seed0 + modulus0 * 12671632) / 14348907,
  seed1,
  (seed1 + modulus1 * 0) / 3,
  (seed1 + modulus1 * 6) / 9,
  (seed1 + modulus1 * 15) / 27,
  (seed1 + modulus1 * 42) / 81,
  (seed1 + modulus1 * 42) / 243,
  (seed1 + modulus1 * 42) / 729,
  (seed1 + modulus1 * 1500) / 2187,
  (seed1 + modulus1 * 5874) / 6561,
  (seed1 + modulus1 * 18996) / 19683,
  (seed1 + modulus1 * 38679) / 59049,
  (seed1 + modulus1 * 156777) / 177147,
  (seed1 + modulus1 * 511071) / 531441,
  (seed1 + modulus1 * 1042512) / 1594323,
  (seed1 + modulus1 * 1042512) / 4782969,
  (seed1 + modulus1 * 10608450) / 14348907,
  seed2,
  (seed2 + modulus2 * 0) / 3,
  (seed2 + modulus2 * 6) / 9,
  (seed2 + modulus2 * 6) / 27,
  (seed2 + modulus2 * 60) / 81,
  (seed2 + modulus2 * 222) / 243,
  (seed2 + modulus2 * 708) / 729,
  (seed2 + modulus2 * 708) / 2187,
  (seed2 + modulus2 * 2895) / 6561,
  (seed2 + modulus2 * 9456) / 19683,
  (seed2 + modulus2 * 48822) / 59049,
  (seed2 + modulus2 * 48822) / 177147,
  (seed2 + modulus2 * 48822) / 531441,
  (seed2 + modulus2 * 1111704) / 1594323,
  (seed2 + modulus2 * 2706027) / 4782969,
  (seed2 + modulus2 * 12271965) / 14348907,
  seed3,
  (seed3 + modulus3 * 0) / 3,
  (seed3 + modulus3 * 0) / 9,
  (seed3 + modulus3 * 18) / 27,
  (seed3 + modulus3 * 45) / 81,
  (seed3 + modulus3 * 126) / 243,
  (seed3 + modulus3 * 126) / 729,
  (seed3 + modulus3 * 1584) / 2187,
  (seed3 + modulus3 * 5958) / 6561,
  (seed3 + modulus3 * 5958) / 19683,
  (seed3 + modulus3 * 45324) / 59049,
  (seed3 + modulus3 * 45324) / 177147,
  (seed3 + modulus3 * 45324) / 531441,
  (seed3 + modulus3 * 576765) / 1594323,
  (seed3 + modulus3 * 3765411) / 4782969,
  (seed3 + modulus3 * 8548380) / 14348907,
  seed4,
  (seed4 + modulus4 * 0) / 3,
  (seed4 + modulus4 * 6) / 9,
  (seed4 + modulus4 * 6) / 27,
  (seed4 + modulus4 * 33) / 81,
  (seed4 + modulus4 * 114) / 243,
  (seed4 + modulus4 * 357) / 729,
  (seed4 + modulus4 * 357) / 2187,
  (seed4 + modulus4 * 4731) / 6561,
  (seed4 + modulus4 * 4731) / 19683,
  (seed4 + modulus4 * 4731) / 59049,
  (seed4 + modulus4 * 63780) / 177147,
  (seed4 + modulus4 * 240927) / 531441,
  (seed4 + modulus4 * 1303809) / 1594323,
  (seed4 + modulus4 * 4492455) / 4782969,
  (seed4 + modulus4 * 14058393) / 14348907,
  seed5,
  (seed5 + modulus5 * 0) / 3,
  (seed5 + modulus5 * 0) / 9,
  (seed5 + modulus5 * 9) / 27,
  (seed5 + modulus5 * 63) / 81,
  (seed5 + modulus5 * 63) / 243,
  (seed5 + modulus5 * 63) / 729,
  (seed5 + modulus5 * 792) / 2187,
  (seed5 + modulus5 * 792) / 6561,
  (seed5 + modulus5 * 7353) / 19683,
  (seed5 + modulus5 * 7353) / 59049,
  (seed5 + modulus5 * 125451) / 177147,
  (seed5 + modulus5 * 302598) / 531441,
  (seed5 + modulus5 * 1365480) / 1594323,
  (seed5 + modulus5 * 4554126) / 4782969,
  (seed5 + modulus5 * 4554126) / 14348907,
  seed6,
  (seed6 + modulus6 * 0) / 3,
  (seed6 + modulus6 * 3) / 9,
  (seed6 + modulus6 * 3) / 27,
  (seed6 + modulus6 * 3) / 81,
  (seed6 + modulus6 * 84) / 243,
  (seed6 + modulus6 * 570) / 729,
  (seed6 + modulus6 * 1299) / 2187,
  (seed6 + modulus6 * 1299) / 6561,
  (seed6 + modulus6 * 14421) / 19683,
  (seed6 + modulus6 * 53787) / 59049,
  (seed6 + modulus6 * 53787) / 177147,
  (seed6 + modulus6 * 408081) / 531441,
  (seed6 + modulus6 * 1470963) / 1594323,
  (seed6 + modulus6 * 1470963) / 4782969,
  (seed6 + modulus6 * 1470963) / 14348907,
  seed7,
  (seed7 + modulus7 * 1) / 3,
  (seed7 + modulus7 * 1) / 9,
  (seed7 + modulus7 * 19) / 27,
  (seed7 + modulus7 * 19) / 81,
  (seed7 + modulus7 * 19) / 243,
  (seed7 + modulus7 * 505) / 729,
  (seed7 + modulus7 * 1234) / 2187,
  (seed7 + modulus7 * 3421) / 6561,
  (seed7 + modulus7 * 3421) / 19683,
  (seed7 + modulus7 * 23104) / 59049,
  (seed7 + modulus7 * 82153) / 177147,
  (seed7 + modulus7 * 436447) / 531441,
  (seed7 + modulus7 * 436447) / 1594323,
  (seed7 + modulus7 * 3625093) / 4782969,
  (seed7 + modulus7 * 13191031) / 14348907,
  seed8,
  (seed8 + modulus8 * 2) / 3,
  (seed8 + modulus8 * 8) / 9,
  (seed8 + modulus8 * 26) / 27,
  (seed8 + modulus8 * 80) / 81,
  (seed8 + modulus8 * 161) / 243,
  (seed8 + modulus8 * 404) / 729,
  (seed8 + modulus8 * 404) / 2187,
  (seed8 + modulus8 * 4778) / 6561,
  (seed8 + modulus8 * 17900) / 19683,
  (seed8 + modulus8 * 57266) / 59049,
  (seed8 + modulus8 * 57266) / 177147,
  (seed8 + modulus8 * 234413) / 531441,
  (seed8 + modulus8 * 765854) / 1594323,
  (seed8 + modulus8 * 2360177) / 4782969,
  (seed8 + modulus8 * 11926115) / 14348907,
  seed9,
  (seed9 + modulus9 * 0) / 3,
  (seed9 + modulus9 * 0) / 9,
  (seed9 + modulus9 * 18) / 27,
  (seed9 + modulus9 * 72) / 81,
  (seed9 + modulus9 * 153) / 243,
  (seed9 + modulus9 * 153) / 729,
  (seed9 + modulus9 * 882) / 2187,
  (seed9 + modulus9 * 5256) / 6561,
  (seed9 + modulus9 * 18378) / 19683,
  (seed9 + modulus9 * 57744) / 59049,
  (seed9 + modulus9 * 57744) / 177147,
  (seed9 + modulus9 * 57744) / 531441,
  (seed9 + modulus9 * 57744) / 1594323,
  (seed9 + modulus9 * 1652067) / 4782969,
  (seed9 + modulus9 * 1652067) / 14348907,
  seed10,
  (seed10 + modulus10 * 2) / 3,
  (seed10 + modulus10 * 8) / 9,
  (seed10 + modulus10 * 17) / 27,
  (seed10 + modulus10 * 17) / 81,
  (seed10 + modulus10 * 98) / 243,
  (seed10 + modulus10 * 341) / 729,
  (seed10 + modulus10 * 1799) / 2187,
  (seed10 + modulus10 * 6173) / 6561,
  (seed10 + modulus10 * 12734) / 19683,
  (seed10 + modulus10 * 32417) / 59049,
  (seed10 + modulus10 * 32417) / 177147,
  (seed10 + modulus10 * 209564) / 531441,
  (seed10 + modulus10 * 741005) / 1594323,
  (seed10 + modulus10 * 3929651) / 4782969,
  (seed10 + modulus10 * 3929651) / 14348907,
  seed11,
  (seed11 + modulus11 * 1) / 3,
  (seed11 + modulus11 * 1) / 9,
  (seed11 + modulus11 * 10) / 27,
  (seed11 + modulus11 * 10) / 81,
  (seed11 + modulus11 * 172) / 243,
  (seed11 + modulus11 * 415) / 729,
  (seed11 + modulus11 * 1873) / 2187,
  (seed11 + modulus11 * 4060) / 6561,
  (seed11 + modulus11 * 10621) / 19683,
  (seed11 + modulus11 * 49987) / 59049,
  (seed11 + modulus11 * 49987) / 177147,
  (seed11 + modulus11 * 49987) / 531441,
  (seed11 + modulus11 * 581428) / 1594323,
  (seed11 + modulus11 * 2175751) / 4782969,
  (seed11 + modulus11 * 11741689) / 14348907,
  seed12,
  (seed12 + modulus12 * 0) / 3,
  (seed12 + modulus12 * 6) / 9,
  (seed12 + modulus12 * 15) / 27,
  (seed12 + modulus12 * 42) / 81,
  (seed12 + modulus12 * 123) / 243,
  (seed12 + modulus12 * 609) / 729,
  (seed12 + modulus12 * 1338) / 2187,
  (seed12 + modulus12 * 3525) / 6561,
  (seed12 + modulus12 * 10086) / 19683,
  (seed12 + modulus12 * 10086) / 59049,
  (seed12 + modulus12 * 10086) / 177147,
  (seed12 + modulus12 * 364380) / 531441,
  (seed12 + modulus12 * 895821) / 1594323,
  (seed12 + modulus12 * 4084467) / 4782969,
  (seed12 + modulus12 * 4084467) / 14348907,
  seed13,
  (seed13 + modulus13 * 1) / 3,
  (seed13 + modulus13 * 1) / 9,
  (seed13 + modulus13 * 19) / 27,
  (seed13 + modulus13 * 46) / 81,
  (seed13 + modulus13 * 46) / 243,
  (seed13 + modulus13 * 46) / 729,
  (seed13 + modulus13 * 1504) / 2187,
  (seed13 + modulus13 * 3691) / 6561,
  (seed13 + modulus13 * 16813) / 19683,
  (seed13 + modulus13 * 36496) / 59049,
  (seed13 + modulus13 * 36496) / 177147,
  (seed13 + modulus13 * 36496) / 531441,
  (seed13 + modulus13 * 36496) / 1594323,
  (seed13 + modulus13 * 1630819) / 4782969,
  (seed13 + modulus13 * 6413788) / 14348907,
  seed14,
  (seed14 + modulus14 * 2) / 3,
  (seed14 + modulus14 * 2) / 9,
  (seed14 + modulus14 * 11) / 27,
  (seed14 + modulus14 * 11) / 81,
  (seed14 + modulus14 * 11) / 243,
  (seed14 + modulus14 * 254) / 729,
  (seed14 + modulus14 * 983) / 2187,
  (seed14 + modulus14 * 3170) / 6561,
  (seed14 + modulus14 * 9731) / 19683,
  (seed14 + modulus14 * 29414) / 59049,
  (seed14 + modulus14 * 88463) / 177147,
  (seed14 + modulus14 * 265610) / 531441,
  (seed14 + modulus14 * 265610) / 1594323,
  (seed14 + modulus14 * 1859933) / 4782969,
  (seed14 + modulus14 * 11425871) / 14348907,
  seed15,
  (seed15 + modulus15 * 2) / 3,
  (seed15 + modulus15 * 8) / 9,
  (seed15 + modulus15 * 26) / 27,
  (seed15 + modulus15 * 80) / 81,
  (seed15 + modulus15 * 161) / 243,
  (seed15 + modulus15 * 647) / 729,
  (seed15 + modulus15 * 647) / 2187,
  (seed15 + modulus15 * 647) / 6561,
  (seed15 + modulus15 * 13769) / 19683,
  (seed15 + modulus15 * 33452) / 59049,
  (seed15 + modulus15 * 33452) / 177147,
  (seed15 + modulus15 * 33452) / 531441,
  (seed15 + modulus15 * 33452) / 1594323,
  (seed15 + modulus15 * 1627775) / 4782969,
  (seed15 + modulus15 * 6410744) / 14348907,
  seed16,
  (seed16 + modulus16 * 1) / 3,
  (seed16 + modulus16 * 1) / 9,
  (seed16 + modulus16 * 10) / 27,
  (seed16 + modulus16 * 37) / 81,
  (seed16 + modulus16 * 118) / 243,
  (seed16 + modulus16 * 118) / 729,
  (seed16 + modulus16 * 1576) / 2187,
  (seed16 + modulus16 * 1576) / 6561,
  (seed16 + modulus16 * 8137) / 19683,
  (seed16 + modulus16 * 8137) / 59049,
  (seed16 + modulus16 * 67186) / 177147,
  (seed16 + modulus16 * 244333) / 531441,
  (seed16 + modulus16 * 244333) / 1594323,
  (seed16 + modulus16 * 244333) / 4782969,
  (seed16 + modulus16 * 5027302) / 14348907,
  seed17,
  (seed17 + modulus17 * 0) / 3,
  (seed17 + modulus17 * 3) / 9,
  (seed17 + modulus17 * 21) / 27,
  (seed17 + modulus17 * 48) / 81,
  (seed17 + modulus17 * 129) / 243,
  (seed17 + modulus17 * 615) / 729,
  (seed17 + modulus17 * 1344) / 2187,
  (seed17 + modulus17 * 1344) / 6561,
  (seed17 + modulus17 * 14466) / 19683,
  (seed17 + modulus17 * 14466) / 59049,
  (seed17 + modulus17 * 73515) / 177147,
  (seed17 + modulus17 * 73515) / 531441,
  (seed17 + modulus17 * 1136397) / 1594323,
  (seed17 + modulus17 * 2730720) / 4782969,
  (seed17 + modulus17 * 12296658) / 14348907,
  seed18,
  (seed18 + modulus18 * 0) / 3,
  (seed18 + modulus18 * 6) / 9,
  (seed18 + modulus18 * 6) / 27,
  (seed18 + modulus18 * 60) / 81,
  (seed18 + modulus18 * 141) / 243,
  (seed18 + modulus18 * 141) / 729,
  (seed18 + modulus18 * 870) / 2187,
  (seed18 + modulus18 * 870) / 6561,
  (seed18 + modulus18 * 13992) / 19683,
  (seed18 + modulus18 * 13992) / 59049,
  (seed18 + modulus18 * 13992) / 177147,
  (seed18 + modulus18 * 191139) / 531441,
  (seed18 + modulus18 * 191139) / 1594323,
  (seed18 + modulus18 * 1785462) / 4782969,
  (seed18 + modulus18 * 11351400) / 14348907,
  seed19,
  (seed19 + modulus19 * 2) / 3,
  (seed19 + modulus19 * 8) / 9,
  (seed19 + modulus19 * 17) / 27,
  (seed19 + modulus19 * 44) / 81,
  (seed19 + modulus19 * 44) / 243,
  (seed19 + modulus19 * 44) / 729,
  (seed19 + modulus19 * 44) / 2187,
  (seed19 + modulus19 * 44) / 6561,
  (seed19 + modulus19 * 13166) / 19683,
  (seed19 + modulus19 * 32849) / 59049,
  (seed19 + modulus19 * 91898) / 177147,
  (seed19 + modulus19 * 91898) / 531441,
  (seed19 + modulus19 * 623339) / 1594323,
  (seed19 + modulus19 * 2217662) / 4782969,
  (seed19 + modulus19 * 7000631) / 14348907,
  seed20,
  (seed20 + modulus20 * 1) / 3,
  (seed20 + modulus20 * 7) / 9,
  (seed20 + modulus20 * 16) / 27,
  (seed20 + modulus20 * 43) / 81,
  (seed20 + modulus20 * 43) / 243,
  (seed20 + modulus20 * 286) / 729,
  (seed20 + modulus20 * 1744) / 2187,
  (seed20 + modulus20 * 1744) / 6561,
  (seed20 + modulus20 * 1744) / 19683,
  (seed20 + modulus20 * 1744) / 59049,
  (seed20 + modulus20 * 119842) / 177147,
  (seed20 + modulus20 * 474136) / 531441,
  (seed20 + modulus20 * 474136) / 1594323,
  (seed20 + modulus20 * 3662782) / 4782969,
  (seed20 + modulus20 * 13228720) / 14348907,
  seed21,
  (seed21 + modulus21 * 2) / 3,
  (seed21 + modulus21 * 2) / 9,
  (seed21 + modulus21 * 2) / 27,
  (seed21 + modulus21 * 2) / 81,
  (seed21 + modulus21 * 83) / 243,
  (seed21 + modulus21 * 569) / 729,
  (seed21 + modulus21 * 1298) / 2187,
  (seed21 + modulus21 * 1298) / 6561,
  (seed21 + modulus21 * 7859) / 19683,
  (seed21 + modulus21 * 47225) / 59049,
  (seed21 + modulus21 * 47225) / 177147,
  (seed21 + modulus21 * 224372) / 531441,
  (seed21 + modulus21 * 755813) / 1594323,
  (seed21 + modulus21 * 2350136) / 4782969,
  (seed21 + modulus21 * 7133105) / 14348907,
  seed22,
  (seed22 + modulus22 * 1) / 3,
  (seed22 + modulus22 * 1) / 9,
  (seed22 + modulus22 * 10) / 27,
  (seed22 + modulus22 * 64) / 81,
  (seed22 + modulus22 * 145) / 243,
  (seed22 + modulus22 * 145) / 729,
  (seed22 + modulus22 * 874) / 2187,
  (seed22 + modulus22 * 5248) / 6561,
  (seed22 + modulus22 * 5248) / 19683,
  (seed22 + modulus22 * 5248) / 59049,
  (seed22 + modulus22 * 64297) / 177147,
  (seed22 + modulus22 * 64297) / 531441,
  (seed22 + modulus22 * 595738) / 1594323,
  (seed22 + modulus22 * 3784384) / 4782969,
  (seed22 + modulus22 * 3784384) / 14348907,
  seed23,
  (seed23 + modulus23 * 1) / 3,
  (seed23 + modulus23 * 1) / 9,
  (seed23 + modulus23 * 10) / 27,
  (seed23 + modulus23 * 37) / 81,
  (seed23 + modulus23 * 199) / 243,
  (seed23 + modulus23 * 199) / 729,
  (seed23 + modulus23 * 928) / 2187,
  (seed23 + modulus23 * 5302) / 6561,
  (seed23 + modulus23 * 11863) / 19683,
  (seed23 + modulus23 * 31546) / 59049,
  (seed23 + modulus23 * 31546) / 177147,
  (seed23 + modulus23 * 385840) / 531441,
  (seed23 + modulus23 * 1448722) / 1594323,
  (seed23 + modulus23 * 3043045) / 4782969,
  (seed23 + modulus23 * 12608983) / 14348907,
  seed24,
  (seed24 + modulus24 * 2) / 3,
  (seed24 + modulus24 * 8) / 9,
  (seed24 + modulus24 * 26) / 27,
  (seed24 + modulus24 * 53) / 81,
  (seed24 + modulus24 * 215) / 243,
  (seed24 + modulus24 * 215) / 729,
  (seed24 + modulus24 * 1673) / 2187,
  (seed24 + modulus24 * 6047) / 6561,
  (seed24 + modulus24 * 6047) / 19683,
  (seed24 + modulus24 * 25730) / 59049,
  (seed24 + modulus24 * 84779) / 177147,
  (seed24 + modulus24 * 261926) / 531441,
  (seed24 + modulus24 * 261926) / 1594323,
  (seed24 + modulus24 * 1856249) / 4782969,
  (seed24 + modulus24 * 1856249) / 14348907,
  seed25,
  (seed25 + modulus25 * 2) / 3,
  (seed25 + modulus25 * 8) / 9,
  (seed25 + modulus25 * 8) / 27,
  (seed25 + modulus25 * 62) / 81,
  (seed25 + modulus25 * 224) / 243,
  (seed25 + modulus25 * 710) / 729,
  (seed25 + modulus25 * 2168) / 2187,
  (seed25 + modulus25 * 2168) / 6561,
  (seed25 + modulus25 * 8729) / 19683,
  (seed25 + modulus25 * 8729) / 59049,
  (seed25 + modulus25 * 67778) / 177147,
  (seed25 + modulus25 * 67778) / 531441,
  (seed25 + modulus25 * 1130660) / 1594323,
  (seed25 + modulus25 * 2724983) / 4782969,
  (seed25 + modulus25 * 12290921) / 14348907,
  seed26,
  (seed26 + modulus26 * 1) / 3,
  (seed26 + modulus26 * 4) / 9,
  (seed26 + modulus26 * 4) / 27,
  (seed26 + modulus26 * 4) / 81,
  (seed26 + modulus26 * 85) / 243,
  (seed26 + modulus26 * 328) / 729,
  (seed26 + modulus26 * 1057) / 2187,
  (seed26 + modulus26 * 3244) / 6561,
  (seed26 + modulus26 * 16366) / 19683,
  (seed26 + modulus26 * 55732) / 59049,
  (seed26 + modulus26 * 173830) / 177147,
  (seed26 + modulus26 * 173830) / 531441,
  (seed26 + modulus26 * 705271) / 1594323,
  (seed26 + modulus26 * 3893917) / 4782969,
  (seed26 + modulus26 * 13459855) / 14348907,
  seed27,
  (seed27 + modulus27 * 1) / 3,
  (seed27 + modulus27 * 4) / 9,
  (seed27 + modulus27 * 4) / 27,
  (seed27 + modulus27 * 58) / 81,
  (seed27 + modulus27 * 139) / 243,
  (seed27 + modulus27 * 139) / 729,
  (seed27 + modulus27 * 139) / 2187,
  (seed27 + modulus27 * 2326) / 6561,
  (seed27 + modulus27 * 15448) / 19683,
  (seed27 + modulus27 * 35131) / 59049,
  (seed27 + modulus27 * 153229) / 177147,
  (seed27 + modulus27 * 507523) / 531441,
  (seed27 + modulus27 * 1570405) / 1594323,
  (seed27 + modulus27 * 4759051) / 4782969,
  (seed27 + modulus27 * 4759051) / 14348907,
  seed28,
  (seed28 + modulus28 * 0) / 3,
  (seed28 + modulus28 * 0) / 9,
  (seed28 + modulus28 * 18) / 27,
  (seed28 + modulus28 * 45) / 81,
  (seed28 + modulus28 * 45) / 243,
  (seed28 + modulus28 * 531) / 729,
  (seed28 + modulus28 * 1260) / 2187,
  (seed28 + modulus28 * 3447) / 6561,
  (seed28 + modulus28 * 16569) / 19683,
  (seed28 + modulus28 * 16569) / 59049,
  (seed28 + modulus28 * 134667) / 177147,
  (seed28 + modulus28 * 134667) / 531441,
  (seed28 + modulus28 * 134667) / 1594323,
  (seed28 + modulus28 * 1728990) / 4782969,
  (seed28 + modulus28 * 6511959) / 14348907,
  seed29,
  (seed29 + modulus29 * 1) / 3,
  (seed29 + modulus29 * 1) / 9,
  (seed29 + modulus29 * 19) / 27,
  (seed29 + modulus29 * 73) / 81,
  (seed29 + modulus29 * 154) / 243,
  (seed29 + modulus29 * 397) / 729,
  (seed29 + modulus29 * 1855) / 2187,
  (seed29 + modulus29 * 1855) / 6561,
  (seed29 + modulus29 * 1855) / 19683,
  (seed29 + modulus29 * 21538) / 59049,
  (seed29 + modulus29 * 139636) / 177147,
  (seed29 + modulus29 * 493930) / 531441,
  (seed29 + modulus29 * 493930) / 1594323,
  (seed29 + modulus29 * 3682576) / 4782969,
  (seed29 + modulus29 * 8465545) / 14348907,
  seed30,
  (seed30 + modulus30 * 2) / 3,
  (seed30 + modulus30 * 8) / 9,
  (seed30 + modulus30 * 26) / 27,
  (seed30 + modulus30 * 53) / 81,
  (seed30 + modulus30 * 215) / 243,
  (seed30 + modulus30 * 458) / 729,
  (seed30 + modulus30 * 1916) / 2187,
  (seed30 + modulus30 * 4103) / 6561,
  (seed30 + modulus30 * 10664) / 19683,
  (seed30 + modulus30 * 30347) / 59049,
  (seed30 + modulus30 * 89396) / 177147,
  (seed30 + modulus30 * 89396) / 531441,
  (seed30 + modulus30 * 1152278) / 1594323,
  (seed30 + modulus30 * 4340924) / 4782969,
  (seed30 + modulus30 * 13906862) / 14348907,
  seed31,
  (seed31 + modulus31 * 2) / 3,
  (seed31 + modulus31 * 2) / 9,
  (seed31 + modulus31 * 11) / 27,
  (seed31 + modulus31 * 65) / 81,
  (seed31 + modulus31 * 65) / 243,
  (seed31 + modulus31 * 65) / 729,
  (seed31 + modulus31 * 65) / 2187,
  (seed31 + modulus31 * 65) / 6561,
  (seed31 + modulus31 * 65) / 19683,
  (seed31 + modulus31 * 39431) / 59049,
  (seed31 + modulus31 * 157529) / 177147,
  (seed31 + modulus31 * 334676) / 531441,
  (seed31 + modulus31 * 1397558) / 1594323,
  (seed31 + modulus31 * 4586204) / 4782969,
  (seed31 + modulus31 * 9369173) / 14348907,
  seed32,
  (seed32 + modulus32 * 2) / 3,
  (seed32 + modulus32 * 5) / 9,
  (seed32 + modulus32 * 14) / 27,
  (seed32 + modulus32 * 41) / 81,
  (seed32 + modulus32 * 41) / 243,
  (seed32 + modulus32 * 284) / 729,
  (seed32 + modulus32 * 1742) / 2187,
  (seed32 + modulus32 * 3929) / 6561,
  (seed32 + modulus32 * 10490) / 19683,
  (seed32 + modulus32 * 30173) / 59049,
  (seed32 + modulus32 * 89222) / 177147,
  (seed32 + modulus32 * 443516) / 531441,
  (seed32 + modulus32 * 1506398) / 1594323,
  (seed32 + modulus32 * 1506398) / 4782969,
  (seed32 + modulus32 * 6289367) / 14348907,
  seed33,
  (seed33 + modulus33 * 0) / 3,
  (seed33 + modulus33 * 3) / 9,
  (seed33 + modulus33 * 12) / 27,
  (seed33 + modulus33 * 12) / 81,
  (seed33 + modulus33 * 174) / 243,
  (seed33 + modulus33 * 174) / 729,
  (seed33 + modulus33 * 1632) / 2187,
  (seed33 + modulus33 * 6006) / 6561,
  (seed33 + modulus33 * 12567) / 19683,
  (seed33 + modulus33 * 32250) / 59049,
  (seed33 + modulus33 * 150348) / 177147,
  (seed33 + modulus33 * 327495) / 531441,
  (seed33 + modulus33 * 327495) / 1594323,
  (seed33 + modulus33 * 3516141) / 4782969,
  (seed33 + modulus33 * 3516141) / 14348907,
  seed34,
  (seed34 + modulus34 * 2) / 3,
  (seed34 + modulus34 * 2) / 9,
  (seed34 + modulus34 * 11) / 27,
  (seed34 + modulus34 * 65) / 81,
  (seed34 + modulus34 * 65) / 243,
  (seed34 + modulus34 * 65) / 729,
  (seed34 + modulus34 * 794) / 2187,
  (seed34 + modulus34 * 2981) / 6561,
  (seed34 + modulus34 * 2981) / 19683,
  (seed34 + modulus34 * 22664) / 59049,
  (seed34 + modulus34 * 22664) / 177147,
  (seed34 + modulus34 * 376958) / 531441,
  (seed34 + modulus34 * 376958) / 1594323,
  (seed34 + modulus34 * 376958) / 4782969,
  (seed34 + modulus34 * 9942896) / 14348907,
  seed35,
  (seed35 + modulus35 * 0) / 3,
  (seed35 + modulus35 * 0) / 9,
  (seed35 + modulus35 * 0) / 27,
  (seed35 + modulus35 * 27) / 81,
  (seed35 + modulus35 * 189) / 243,
  (seed35 + modulus35 * 432) / 729,
  (seed35 + modulus35 * 1161) / 2187,
  (seed35 + modulus35 * 3348) / 6561,
  (seed35 + modulus35 * 16470) / 19683
]

private theorem band0 : band 570 577 inverses 0 := by decide
private theorem band1 : band 570 577 inverses 1 := by decide
private theorem band2 : band 570 577 inverses 2 := by decide
private theorem band3 : band 570 577 inverses 3 := by decide
private theorem band4 : band 570 577 inverses 4 := by decide
private theorem band5 : band 570 577 inverses 5 := by decide
private theorem band6 : band 570 577 inverses 6 := by decide
private theorem band7 : band 570 577 inverses 7 := by decide
private theorem band8 : band 570 577 inverses 8 := by decide
private theorem band9 : band 570 577 inverses 9 := by decide
private theorem band10 : band 570 577 inverses 10 := by decide
private theorem band11 : band 570 577 inverses 11 := by decide
private theorem band12 : band 570 577 inverses 12 := by decide
private theorem band13 : band 570 577 inverses 13 := by decide
private theorem band14 : band 570 577 inverses 14 := by decide
private theorem band15 : band 570 577 inverses 15 := by decide
private theorem band16 : band 570 577 inverses 16 := by decide
private theorem band17 : band 570 577 inverses 17 := by decide
private theorem band18 : band 570 577 inverses 18 := by decide
private theorem band19 : band 570 577 inverses 19 := by decide
private theorem band20 : band 570 577 inverses 20 := by decide
private theorem band21 : band 570 577 inverses 21 := by decide
private theorem band22 : band 570 577 inverses 22 := by decide
private theorem band23 : band 570 577 inverses 23 := by decide
private theorem band24 : band 570 577 inverses 24 := by decide
private theorem band25 : band 570 577 inverses 25 := by decide
private theorem band26 : band 570 577 inverses 26 := by decide
private theorem band27 : band 570 577 inverses 27 := by decide
private theorem band28 : band 570 577 inverses 28 := by decide
private theorem band29 : band 570 577 inverses 29 := by decide
private theorem band30 : band 570 577 inverses 30 := by decide
private theorem band31 : band 570 577 inverses 31 := by decide
private theorem band32 : band 570 577 inverses 32 := by decide
private theorem band33 : band 570 577 inverses 33 := by decide
private theorem band34 : band 570 577 inverses 34 := by decide
private theorem band35 : band 570 577 inverses 35 := by decide
private theorem band36 : band 570 577 inverses 36 := by decide
private theorem band37 : band 570 577 inverses 37 := by decide
private theorem band38 : band 570 577 inverses 38 := by decide
private theorem band39 : band 570 577 inverses 39 := by decide
private theorem band40 : band 570 577 inverses 40 := by decide
private theorem band41 : band 570 577 inverses 41 := by decide
private theorem band42 : band 570 577 inverses 42 := by decide
private theorem band43 : band 570 577 inverses 43 := by decide
private theorem band44 : band 570 577 inverses 44 := by decide
private theorem band45 : band 570 577 inverses 45 := by decide
private theorem band46 : band 570 577 inverses 46 := by decide
private theorem band47 : band 570 577 inverses 47 := by decide
private theorem band48 : band 570 577 inverses 48 := by decide
private theorem band49 : band 570 577 inverses 49 := by decide
private theorem band50 : band 570 577 inverses 50 := by decide
private theorem band51 : band 570 577 inverses 51 := by decide
private theorem band52 : band 570 577 inverses 52 := by decide
private theorem band53 : band 570 577 inverses 53 := by decide
private theorem band54 : band 570 577 inverses 54 := by decide
private theorem band55 : band 570 577 inverses 55 := by decide
private theorem band56 : band 570 577 inverses 56 := by decide
private theorem band57 : band 570 577 inverses 57 := by decide
private theorem band58 : band 570 577 inverses 58 := by decide
private theorem band59 : band 570 577 inverses 59 := by decide
private theorem band60 : band 570 577 inverses 60 := by decide
private theorem band61 : band 570 577 inverses 61 := by decide
private theorem band62 : band 570 577 inverses 62 := by decide
private theorem band63 : band 570 577 inverses 63 := by decide
private theorem band64 : band 570 577 inverses 64 := by decide
private theorem band65 : band 570 577 inverses 65 := by decide
private theorem band66 : band 570 577 inverses 66 := by decide
private theorem band67 : band 570 577 inverses 67 := by decide
private theorem band68 : band 570 577 inverses 68 := by decide
private theorem band69 : band 570 577 inverses 69 := by decide
private theorem band70 : band 570 577 inverses 70 := by decide
private theorem band71 : band 570 577 inverses 71 := by decide
private theorem band72 : band 570 577 inverses 72 := by decide
private theorem band73 : band 570 577 inverses 73 := by decide
private theorem band74 : band 570 577 inverses 74 := by decide
private theorem band75 : band 570 577 inverses 75 := by decide
private theorem band76 : band 570 577 inverses 76 := by decide
private theorem band77 : band 570 577 inverses 77 := by decide
private theorem band78 : band 570 577 inverses 78 := by decide
private theorem band79 : band 570 577 inverses 79 := by decide
private theorem band80 : band 570 577 inverses 80 := by decide
private theorem band81 : band 570 577 inverses 81 := by decide
private theorem band82 : band 570 577 inverses 82 := by decide
private theorem band83 : band 570 577 inverses 83 := by decide
private theorem band84 : band 570 577 inverses 84 := by decide
private theorem band85 : band 570 577 inverses 85 := by decide
private theorem band86 : band 570 577 inverses 86 := by decide
private theorem band87 : band 570 577 inverses 87 := by decide
private theorem band88 : band 570 577 inverses 88 := by decide
private theorem band89 : band 570 577 inverses 89 := by decide
private theorem band90 : band 570 577 inverses 90 := by decide
private theorem band91 : band 570 577 inverses 91 := by decide
private theorem band92 : band 570 577 inverses 92 := by decide
private theorem band93 : band 570 577 inverses 93 := by decide
private theorem band94 : band 570 577 inverses 94 := by decide
private theorem band95 : band 570 577 inverses 95 := by decide
private theorem band96 : band 570 577 inverses 96 := by decide
private theorem band97 : band 570 577 inverses 97 := by decide
private theorem band98 : band 570 577 inverses 98 := by decide
private theorem band99 : band 570 577 inverses 99 := by decide
private theorem band100 : band 570 577 inverses 100 := by decide
private theorem band101 : band 570 577 inverses 101 := by decide
private theorem band102 : band 570 577 inverses 102 := by decide
private theorem band103 : band 570 577 inverses 103 := by decide
private theorem band104 : band 570 577 inverses 104 := by decide
private theorem band105 : band 570 577 inverses 105 := by decide
private theorem band106 : band 570 577 inverses 106 := by decide
private theorem band107 : band 570 577 inverses 107 := by decide
private theorem band108 : band 570 577 inverses 108 := by decide
private theorem band109 : band 570 577 inverses 109 := by decide
private theorem band110 : band 570 577 inverses 110 := by decide
private theorem band111 : band 570 577 inverses 111 := by decide
private theorem band112 : band 570 577 inverses 112 := by decide
private theorem band113 : band 570 577 inverses 113 := by decide
private theorem band114 : band 570 577 inverses 114 := by decide
private theorem band115 : band 570 577 inverses 115 := by decide
private theorem band116 : band 570 577 inverses 116 := by decide
private theorem band117 : band 570 577 inverses 117 := by decide
private theorem band118 : band 570 577 inverses 118 := by decide
private theorem band119 : band 570 577 inverses 119 := by decide
private theorem band120 : band 570 577 inverses 120 := by decide
private theorem band121 : band 570 577 inverses 121 := by decide
private theorem band122 : band 570 577 inverses 122 := by decide
private theorem band123 : band 570 577 inverses 123 := by decide
private theorem band124 : band 570 577 inverses 124 := by decide
private theorem band125 : band 570 577 inverses 125 := by decide
private theorem band126 : band 570 577 inverses 126 := by decide
private theorem band127 : band 570 577 inverses 127 := by decide
private theorem band128 : band 570 577 inverses 128 := by decide
private theorem band129 : band 570 577 inverses 129 := by decide
private theorem band130 : band 570 577 inverses 130 := by decide
private theorem band131 : band 570 577 inverses 131 := by decide
private theorem band132 : band 570 577 inverses 132 := by decide
private theorem band133 : band 570 577 inverses 133 := by decide
private theorem band134 : band 570 577 inverses 134 := by decide
private theorem band135 : band 570 577 inverses 135 := by decide
private theorem band136 : band 570 577 inverses 136 := by decide
private theorem band137 : band 570 577 inverses 137 := by decide
private theorem band138 : band 570 577 inverses 138 := by decide
private theorem band139 : band 570 577 inverses 139 := by decide
private theorem band140 : band 570 577 inverses 140 := by decide
private theorem band141 : band 570 577 inverses 141 := by decide
private theorem band142 : band 570 577 inverses 142 := by decide

private theorem all_bands : ∀ b : Fin 143, band 570 577 inverses b.val := by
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
  · exact band89
  · exact band90
  · exact band91
  · exact band92
  · exact band93
  · exact band94
  · exact band95
  · exact band96
  · exact band97
  · exact band98
  · exact band99
  · exact band100
  · exact band101
  · exact band102
  · exact band103
  · exact band104
  · exact band105
  · exact band106
  · exact band107
  · exact band108
  · exact band109
  · exact band110
  · exact band111
  · exact band112
  · exact band113
  · exact band114
  · exact band115
  · exact band116
  · exact band117
  · exact band118
  · exact band119
  · exact band120
  · exact band121
  · exact band122
  · exact band123
  · exact band124
  · exact band125
  · exact band126
  · exact band127
  · exact band128
  · exact band129
  · exact band130
  · exact band131
  · exact band132
  · exact band133
  · exact band134
  · exact band135
  · exact band136
  · exact band137
  · exact band138
  · exact band139
  · exact band140
  · exact band141
  · exact band142

theorem checked : certificate 570 577 inverses :=
  certificate_of_bands (blocks := 143) (by decide) all_bands

#print axioms checked
end CollatzConjecture.TwoRiseData570


/-!
The next universal row of the existing 206/247 rise table. The finite
inverse certificate is proved in TwoRiseData570. The imported generic
certificate soundness and six-row integration retain their authors' credit.
This file removes one further row premise; Growth, the other rows and the
explicit verified-convergence premise in the 170-minima theorem remain.
-/

namespace CollatzConjecture.TwoRiseCertificate

theorem row570 : checkRow 570 577 = true :=
  certificate_to_checkRow (N := 570) (B := 577) (by decide)
    TwoRiseData570.inverses TwoRiseData570.checked

end CollatzConjecture.TwoRiseCertificate

namespace CollatzConjecture.Paper206Rise570
open Finset HeavyCyclic ActualTrueTrough

/-- Actual-cycle row: no table, Growth, nontriviality or finite-convergence
input is required. The result is uniform over every cycle length. -/
theorem actual_row (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 570) :
    rise w s j + rise w s (j+1) ≤ 577 :=
  TwoRiseCertificate.of_height (N := 570) (B := 577) (by decide)
    TwoRiseCertificate.row570 w ha hd hi s j hh

def proved : List Paper206Prefix.Row := (2,570,577) :: Paper206DischargedRows.proved

/-- The exact grid with the seven proved universal rows omitted. -/
def RemainingRows (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ R ∈ Paper206Prefix.grid206, R ∉ proved →
    ∀ (s : Fin (heavy w).card) (j : ℕ), height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1, rise w s (j+i)) ≤ R.2.2

theorem old_remaining_of_remaining (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (remaining : RemainingRows w) :
    Paper206DischargedRows.RemainingRows w := by
  intro R hR hold s j hh
  by_cases h570 : R = (2,570,577)
  · subst R
    simpa [sum_range_succ] using actual_row w ha hd hi s j hh
  · exact remaining R hR (by simpa only [proved, List.mem_cons, not_or] using And.intro h570 hold) s j hh

theorem riseRows_of_remaining (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (remaining : RemainingRows w) :
    Paper206Prefix.RiseRows w :=
  Paper206DischargedRows.riseRows_of_remaining w ha hd hi
    (old_remaining_of_remaining w ha hd hi remaining)

/-- The original 170-minimum theorem with exactly 118 table rows still
assumed, compared with 119 after the earlier six-row discharge. -/
theorem at_least_170
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (growth : Paper206Prefix.Growth w)
    (remaining : RemainingRows w) :
    170 ≤ w.countP (fun a => decide (2 ≤ a)) :=
  Paper206Prefix.at_least_170 verified w ha hd hi hne growth
    (riseRows_of_remaining w ha hd hi remaining)

theorem row570_mem_grid : (2,570,577) ∈ Paper206Prefix.grid206 := by decide

theorem row570_new : (2,570,577) ∉ Paper206DischargedRows.proved := by decide

theorem remaining_row_count :
    (Paper206Prefix.grid206.filter fun r => decide (r ∉ proved)).length = 118 := by decide

#print axioms TwoRiseCertificate.row570
#print axioms actual_row
#print axioms old_remaining_of_remaining
#print axioms riseRows_of_remaining
#print axioms at_least_170
#print axioms remaining_row_count
end CollatzConjecture.Paper206Rise570


/-!
An actual positive integer run pair attaining the universal two-rise bound577.
This is not a nontrivial cycle or a new numerical record. The original
570/577 bound is a206/247 table input; the witness checks its exact boundary.
-/
namespace CollatzConjecture.TwoRiseTight570
open ThreeRiseArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def source : ℕ := 2552287014089618686212023180520734524324614538853182480884776033771638076411049093027243955780149154170183771805027036483028774604924195607525119292886833704221757616947199

def middle : ℕ := 2071156518807016345639488730664068272026805040922222249210088268953340858549117387160014829747863351962747814636237837958972041723088086560456038985881153031606395782711272822031204583070738697522079453828261793086717362016370949816844287

def target : ℕ := 256759188622118172392744602327745768124416246039189271626396583153353465912902430258639041280758406245832186425487340272834648220610844522208394699428449935050908641903444351114730490534701903022764936955143933118549658648437740666420127726782737618077930657025159234876153

def firstCofactor : ℕ := 16582543344372426610391644642085001024629457517629702804575

def secondCofactor : ℕ := 644441932968887989703564078448259772494653305109050058277564864041438736535763076089001136883116927338355123660288785971748217693861169353309994251945120883289475481687042414769

theorem first_run : Run 376 1 source middle := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · exact ⟨firstCofactor, by decide +kernel, by decide +kernel⟩

theorem second_run : Run 201 1 middle target := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · exact ⟨secondCofactor, by decide +kernel, by decide +kernel⟩

theorem source_bound : 0 < source ∧ source+1 ≤ 2^570 := by
  decide +kernel

/-- Two genuine runs below the source ceiling have total rise exactly577. -/
theorem actual_pair_attains_577 :
    0 < source ∧ source+1 ≤ 2^570 ∧
      Run 376 1 source middle ∧ Run 201 1 middle target ∧
      (376 : ℕ)+201=577 := by
  exact ⟨source_bound.1, source_bound.2, first_run, second_run, by decide⟩

/-- A literal inverse at the small modulus needed by the failed cell. -/
def inverseAt202 : ℕ := 2^202-firstCofactor

theorem inverse_at_202_valid : (3^376*inverseAt202)%2^202=1 := by
  decide +kernel

theorem lowered_residue :
    (inverseAt202*(2^202+1-2^1))%2^202=firstCofactor := by
  decide +kernel

/-- Tightened B=576 is rejected by the SAME inverse/residue arithmetic. -/
theorem lowered_cell_fails :
    ¬ TwoRiseSmallData.cell 570 576 376 1 inverseAt202 := by
  decide +kernel

#print axioms first_run
#print axioms second_run
#print axioms actual_pair_attains_577
#print axioms inverse_at_202_valid
#print axioms lowered_cell_fails
end CollatzConjecture.TwoRiseTight570
