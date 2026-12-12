import Collatz.Community.Ledger.HeavyLockWordControl
namespace CollatzConjecture.HeavyLockLowWords
open HeavyLockWordControl HeavyLockSeedGeometry HeavyLockSeedWindow
set_option maxRecDepth 102400
set_option maxHeartbeats 30000000
set_option cbv.maxSteps 7000000
set_option exponentiation.threshold 30000
def s0 : Seed := ⟨false,120,65488,69984,6507053721711678514303265608191941770,262304437052315582867519850426453995193326510,688,772⟩
private def l0 : List (ℕ×ℕ) := [(0x217dfc470830b44eb8b860ea42c51452715088de0cf0ed6bc3c7a4a3043a8dc7f654d04a96902f6538edb069507e75bc9b6db6db6db6db6db6db6db6db6db6fa,9),(0xe665a64726652392f6016076410a4677,7),(0x9f911586,5),(0x24c,4)]
private theorem l0ok : ready s0.shift 688 341 l0=true := by decide +kernel
private def r0 : List (ℕ×ℕ) := [(0x93607d72c7cc2269d29d876fb0959d3fac22fda02ab437470d10bdfeee01545348590cdb36618ea26ad57007d775b0e70778ef1de3bc778ef1de3bc778ef19f5,9),(0x306833f010521ce4a05c222276d003628cde38b527dea4dcbca3dca3ee79756a,8),(0x0,2)]
private theorem r0ok : ready (9*s0.shift+1) 772 392 r0=true := by decide +kernel
theorem slopes0 : HeavyLockSignedTrace.prod (first s0) 688=3^341 ∧ HeavyLockSignedTrace.prod (second s0) 772=3^392 := ⟨(landed l0ok).2,(landed r0ok).2⟩
theorem good0 : Valid s0 ∧ Unequal s0 := sound (by decide +kernel) l0ok r0ok
def s1 : Seed := ⟨false,120,8563672,9565938,199710367449177408796809783878499946244,1100400187954204364285339706456074890808566963118,914,765⟩
private def l1 : List (ℕ×ℕ) := [(0xd26f2b8a172adf930b3fb75276608562eb43048fc58bd00303539ff08ed3c0637cfee7fa5f0181fb154b56e535685dd89b6db6db6db6db6db6db6db6db6db6fa,9),(0xee58aad0b890687bb544ccf8f6be11137e40be24daa9d9f86057a59684e61031,8),(0x88a7f1c345a728581ccec93865e3a57f,7),(0x9a5,4),(0x0,1)]
private theorem l1ok : ready s1.shift 914 476 l1=true := by decide +kernel
private def r1 : List (ℕ×ℕ) := [(0x1901034c2102432ab33df940b64868ed838a65f65af26cb1d31cc5fa9d1dc82fa4f21db7d7b025479918c385184d4a330778ef1de3bc778ef1de3bc778ef19f5,9),(0x1866fa6bc4b513bf266655033d49a460,7),(0x63dc8fb39152a1c4,6),(0x675a74c7,5),(0x9bf0,4),(0x49,3),(0x0,2),(0x0,0)]
private theorem r1ok : ready (9*s1.shift+1) 765 380 r1=true := by decide +kernel
theorem slopes1 : HeavyLockSignedTrace.prod (first s1) 914=3^476 ∧ HeavyLockSignedTrace.prod (second s1) 765=3^380 := ⟨(landed l1ok).2,(landed r1ok).2⟩
theorem good1 : Valid s1 ∧ Unequal s1 := sound (by decide +kernel) l1ok r1ok
def s2 : Seed := ⟨false,120,86740,708588,78767226350899834251983487586809945283,32148582558066093169696017889245591652667710382,752,790⟩
private def l2 : List (ℕ×ℕ) := [(0x1e2db2dd3111a899ac3e0199a0c59116d0c1c787d2edf7484394c2c49f686a4f0c5768df36d2516daca850f187d2e0b51b6db6db6db6db6db6db6db6db6db6fa,9),(0x466fc9e2c0908d4bbe85f198327ee9e7,7),(0x9842782ebc49b712,6),(0xdb10700,5),(0x24e,4)]
private theorem l2ok : ready s2.shift 752 377 l2=true := by decide +kernel
private def r2 : List (ℕ×ℕ) := [(0x64043920c0b00e2f85981b91ca5047b4fde1854b08b0b199ceef80039f0227253efbe18ccdfbf559c9d14ae651467c48778ef1de3bc778ef1de3bc778ef19f5,9),(0x68869f0c10bf5c8dffb4d4e259c06dcab51c6cfade4774826fb8faa99f85a465,8),(0x2929,4),(0x2,2),(0x0,1)]
private theorem r2ok : ready (9*s2.shift+1) 790 399 r2=true := by decide +kernel
theorem slopes2 : HeavyLockSignedTrace.prod (first s2) 752=3^377 ∧ HeavyLockSignedTrace.prod (second s2) 790=3^399 := ⟨(landed l2ok).2,(landed r2ok).2⟩
theorem good2 : Valid s2 ∧ Unequal s2 := sound (by decide +kernel) l2ok r2ok
def s3 : Seed := ⟨false,120,109952,236196,45173183327430723051522843570706989436,6145761720502556387641433986575383852188130222,786,729⟩
private def l3 : List (ℕ×ℕ) := [(0xc305c2fd1447ac7b792aeef5ecb2fa91f86851a7805471d9662d42f4873a74565e311d373648d5b2446842a7d44df3079b6db6db6db6db6db6db6db6db6db6fa,9),(0x862e901050fa763b50e7e0640c28036b1a733edf2e90954f270557e2453a9da0,8),(0x22d5,4),(0x0,1)]
private theorem l3ok : ready s3.shift 786 400 l3=true := by decide +kernel
private def r3 : List (ℕ×ℕ) := [(0x61f47b3727b0a2d430bd96d8924d786170c442ea41a0eaea79752ac4d714bafee0d151970cc48b954b5c8fbea47ff2ca0778ef1de3bc778ef1de3bc778ef19f5,9),(0xc28bcee60c0c63a04f9a22126de29061,7),(0x40c8de2c832fe049,6),(0xd29b,4),(0x4,3),(0x0,0)]
private theorem r3ok : ready (9*s3.shift+1) 729 362 r3=true := by decide +kernel
theorem slopes3 : HeavyLockSignedTrace.prod (first s3) 786=3^400 ∧ HeavyLockSignedTrace.prod (second s3) 729=3^362 := ⟨(landed l3ok).2,(landed r3ok).2⟩
theorem good3 : Valid s3 ∧ Unequal s3 := sound (by decide +kernel) l3ok r3ok
def s4 : Seed := ⟨false,120,4243776,12754584,31789494944644362355241656454866852546,233545987347288116996947707390379092254972402606,888,823⟩
private def l4 : List (ℕ×ℕ) := [(0x72ce4aad0455fa19e22b126c84548375e0940d3a3b8b24f8cfdb276b759aa25671c20c98e26348e9da73914a2bdaa21e1b6db6db6db6db6db6db6db6db6db6fa,9),(0x414e186d5b6308b934e1b17ccab5068e98ddbde77a537ead31f6afd3c6ec1fbf,8),(0x56bd76c3cedf0969,6),(0x2a0990c8,5),(0x6038,4),(0x2,3)]
private theorem l4ok : ready s4.shift 888 461 l4=true := by decide +kernel
private def r4 : List (ℕ×ℕ) := [(0x5fc8c9eb4a8d13116789bf9149fa54f216d7cab3e46219d0d8928f0a45a45a4121815ff630ffcdb7cf0cee35718b6d3d8778ef1de3bc778ef1de3bc778ef19f5,9),(0x40b54a8b12c81323db68b4a4f61dea9101486096dc677b29c2342f0baec87598,8),(0x9cfb554a,5),(0x34a6,4),(0x1,2),(0x0,1),(0x0,0)]
private theorem r4ok : ready (9*s4.shift+1) 823 418 r4=true := by decide +kernel
theorem slopes4 : HeavyLockSignedTrace.prod (first s4) 888=3^461 ∧ HeavyLockSignedTrace.prod (second s4) 823=3^418 := ⟨(landed l4ok).2,(landed r4ok).2⟩
theorem good4 : Valid s4 ∧ Unequal s4 := sound (by decide +kernel) l4ok r4ok
def s5 : Seed := ⟨false,120,82808,354294,79706269036796757383485957594455285724,16265924860102773327604669743342686016124443566,816,835⟩
private def l5 : List (ℕ×ℕ) := [(0x489c30d57cdcfdc213d88b72856d019f9c4c5c07e24930a889a6a51d313815fc231363b21e2f64bc7f426f185a96efcd1b6db6db6db6db6db6db6db6db6db6fa,9),(0x5ec875dbd850cbd537a65a372d086f0aaff87ac34f041a7eacc51b16d1a4a9e1,8),(0x9f0a4098,5),(0x24c,4)]
private theorem l5ok : ready s5.shift 816 418 l5=true := by decide +kernel
private def r5 : List (ℕ×ℕ) := [(0xd8209c41192e272feb4a8c7e743f93d93a96be4ee3071ab37cd987ef54e555448cd1e514d7b29258c5e3d5ac0b39eecc8778ef1de3bc778ef1de3bc778ef19f5,9),(0x60577ac2c601674765560daf2aa0a5105077b855dfcede8150b1ec80f232f40a,8),(0x1266fc19d481e9cb,6),(0x0,1),(0x0,0)]
private theorem r5ok : ready (9*s5.shift+1) 835 428 r5=true := by decide +kernel
theorem slopes5 : HeavyLockSignedTrace.prod (first s5) 816=3^418 ∧ HeavyLockSignedTrace.prod (second s5) 835=3^428 := ⟨(landed l5ok).2,(landed r5ok).2⟩
theorem good5 : Valid s5 ∧ Unequal s5 := sound (by decide +kernel) l5ok r5ok
def s6 : Seed := ⟨false,120,373480,708588,32428405658337623011959684253525065922,13235546366570960418123929517602007980830841774,757,784⟩
private def l6 : List (ℕ×ℕ) := [(0x5e4a7f573a8f90492c0945a78163391275aacc41fbc36a1691e0a1c0291247534ceda130018206b7e867fd999b3edde31b6db6db6db6db6db6db6db6db6db6fa,9),(0x78e7192e406ccfb2e9a371b79ba0096d,7),(0xfae2ced766342209,6),(0x411cb882,5),(0x16a8,4),(0x1,2),(0x0,0)]
private theorem l6ok : ready s6.shift 757 381 l6=true := by decide +kernel
private def r6 : List (ℕ×ℕ) := [(0xa81013cdec3d048128dce85c51c5835b27b4f55af53e2d0a406e46f0348b45ffa6aa1f3d9e9b038f9b9cdda52bea1b668778ef1de3bc778ef1de3bc778ef19f5,9),(0x40542ef05ead0c80b7008aaf4191e2a87866fce9dc40ba2792251ebefe76706,8),(0x269,4)]
private theorem r6ok : ready (9*s6.shift+1) 784 396 r6=true := by decide +kernel
theorem slopes6 : HeavyLockSignedTrace.prod (first s6) 757=3^381 ∧ HeavyLockSignedTrace.prod (second s6) 784=3^396 := ⟨(landed l6ok).2,(landed r6ok).2⟩
theorem good6 : Valid s6 ∧ Unequal s6 := sound (by decide +kernel) l6ok r6ok
def s7 : Seed := ⟨false,120,5120568,6377292,23522280374353255425200152185200974734,86404867460997132094321264663371664065534581678,839,755⟩
private def l7 : List (ℕ×ℕ) := [(0xb1085a3077009a3bc4164f2abe679df1c687348516a88a2ece3841dc328d510be429d891b3fec1ef91b2bc3d6236f6d61b6db6db6db6db6db6db6db6db6db6fa,9),(0x85d030a10370f57e3a7b11cfdb83dd295e7e0706398be58fa090ab0ad5709d7d,8),(0x34a69cfb554a6826,6),(0x1,2),(0x0,1),(0x0,0)]
private theorem l7ok : ready s7.shift 839 431 l7=true := by decide +kernel
private def r7 : List (ℕ×ℕ) := [(0x85decac145e999d7ac0fc1d3925b93ca89b646307ef81b3e67a0378360ced3476db10f0ee48b38e3544ab1c08b1921758778ef1de3bc778ef1de3bc778ef19f5,9),(0x630e7a4e1a1ccc735482dd11d464610f,7),(0xa672027a4f30e067,6),(0x69ee1341,5),(0x134a,4),(0x0,1),(0x0,0)]
private theorem r7ok : ready (9*s7.shift+1) 755 376 r7=true := by decide +kernel
theorem slopes7 : HeavyLockSignedTrace.prod (first s7) 839=3^431 ∧ HeavyLockSignedTrace.prod (second s7) 755=3^376 := ⟨(landed l7ok).2,(landed r7ok).2⟩
theorem good7 : Valid s7 ∧ Unequal s7 := sound (by decide +kernel) l7ok r7ok
def s8 : Seed := ⟨false,120,953224060,1549681956,62841500802410617021147864521255162499,56093379771718226592287606048556501386262687734702,926,842⟩
private def l8 : List (ℕ×ℕ) := [(0xac5f7d2ce3316cd6afcf0f5051361b0f66fb0fc5bd129ff0199c32a13b429451f0a8b6d931131b5fa5cd5a64058e9ca99b6db6db6db6db6db6db6db6db6db6fa,9),(0xaabb9db5c38e24f342c43c70b80b6b9d8db868a45a2b271eef2196af4481bc55,8),(0xcea013f911562b44cf31078333d207f7,7),(0x37e0,4),(0x93,3),(0x0,2),(0x0,1)]
private theorem l8ok : ready s8.shift 926 480 l8=true := by decide +kernel
private def r8 : List (ℕ×ℕ) := [(0xa41cf3af68aaf23b97b1aaa02664470cfea48c2b23313872055e92fb25138b25fc8daaaecdc3b478d61236d8ecb326d80778ef1de3bc778ef1de3bc778ef19f5,9),(0x721ae53d8e1a374e7954a2e51d03d5e3a3cfa302405322fa8b7ad0ad92a410f,8),(0x337cc58b4cbb055e,6),(0x9,3),(0x0,1)]
private theorem r8ok : ready (9*s8.shift+1) 842 425 r8=true := by decide +kernel
theorem slopes8 : HeavyLockSignedTrace.prod (first s8) 926=3^480 ∧ HeavyLockSignedTrace.prod (second s8) 842=3^425 := ⟨(landed l8ok).2,(landed r8ok).2⟩
theorem good8 : Valid s8 ∧ Unequal s8 := sound (by decide +kernel) l8ok r8ok
def s9 : Seed := ⟨false,120,397936,2125764,66318905919100702892863582915631412632,81203525407993643472582870608485033483307277230,831,804⟩
private def l9 : List (ℕ×ℕ) := [(0x67fee0f68d2a8fc0aec32a0e255218030dd7b9be38cef2307d5d5d0aba09bb94bbb68ac5850150cf640ffbf22dba10029b6db6db6db6db6db6db6db6db6db6fa,9),(0x51c19fb15d54640046e257774100177b7cd3b0281b17852fcbe741fbdc7457ac,8),(0x49107c7c,5),(0x6d3,4),(0x27,3),(0x1,2),(0x0,1),(0x0,0)]
private theorem l9ok : ready s9.shift 831 426 l9=true := by decide +kernel
private def r9 : List (ℕ×ℕ) := [(0x3a416596ef6f0bc8ae77924f521446205f80d97528c155c68857742b8677f08f0679aac30b575e93d6302daa401c62110778ef1de3bc778ef1de3bc778ef19f5,9),(0x167c8d72817ee24929da322e4d3005e2b4c594f1960e057ecbffe6f7859f779b,8),(0x8b50132f,5),(0x0,2)]
private theorem r9ok : ready (9*s9.shift+1) 804 407 r9=true := by decide +kernel
theorem slopes9 : HeavyLockSignedTrace.prod (first s9) 831=3^426 ∧ HeavyLockSignedTrace.prod (second s9) 804=3^407 := ⟨(landed l9ok).2,(landed r9ok).2⟩
theorem good9 : Valid s9 ∧ Unequal s9 := sound (by decide +kernel) l9ok r9ok
def s10 : Seed := ⟨false,120,59524,236196,18879910482901380705563338774861950933,2568590977777559721867593298393960976806534062,826,799⟩
private def l10 : List (ℕ×ℕ) := [(0x2896c227c9b72e97fdde9efa4953d9c7dc70271f1cdc3c8d4c7838fe465ee4276340824f9ecc48ba8ae6f8254f9d8dcf9b6db6db6db6db6db6db6db6db6db6fa,9),(0x87cdbae3194cb10855b98814380789489ab2941c6e91aed062ac86b8ff0da,8),(0xc58b6d54,5),(0x337c,4),(0x9,3),(0x0,1)]
private theorem l10ok : ready s10.shift 826 426 l10=true := by decide +kernel
private def r10 : List (ℕ×ℕ) := [(0x613ff680f62f3b73e6d226d7676ce1b06f9c7dc584d56ec3344ce839a49929c4148c101c643dde127d6b0a34cb0fe3520778ef1de3bc778ef1de3bc778ef19f5,9),(0xb362567b26bf59c5922ff82a80a998077330d0f0700c11a5a92785b3e3ed2576,8),(0x3d8a,4),(0x5a,3),(0x4,2),(0x0,1),(0x0,0)]
private theorem r10ok : ready (9*s10.shift+1) 799 407 r10=true := by decide +kernel
theorem slopes10 : HeavyLockSignedTrace.prod (first s10) 826=3^426 ∧ HeavyLockSignedTrace.prod (second s10) 799=3^407 := ⟨(landed l10ok).2,(landed r10ok).2⟩
theorem good10 : Valid s10 ∧ Unequal s10 := sound (by decide +kernel) l10ok r10ok
def s11 : Seed := ⟨false,120,5472,26244,48304759903228908216191133920757109844,730201028486595533122014788323017364266507182,737,859⟩
private def l11 : List (ℕ×ℕ) := [(0x840742ba356ec72cc91d4b0a9f0f6ca46dfc83ec54c680a5a28f600322ee9c7f1ca42389bcc47ee7bc300a38082b8f061b6db6db6db6db6db6db6db6db6db6fa,9),(0x13fc2f995aafb9fe0a587d598747cf00,7),(0x7a9b707681599007,6),(0x11056352,5),(0x0,0)]
private theorem l11ok : ready s11.shift 737 371 l11=true := by decide +kernel
private def r11 : List (ℕ×ℕ) := [(0xc9ba56e50d833231c87f4649ab061d6d52f1312cbb5718ad0d5584e6a5f137f6952e32be9b1e52627f7c8d7c6f4b0c658778ef1de3bc778ef1de3bc778ef19f5,9),(0xb5ec19883bd904b6d2a1e1135c7e13f364464d345c5907f8a175da2d945d0f2b,8),(0xab261ce50d672e8e,6),(0xa3d8,4),(0x45,3),(0x0,1),(0x0,0)]
private theorem r11ok : ready (9*s11.shift+1) 859 446 r11=true := by decide +kernel
theorem slopes11 : HeavyLockSignedTrace.prod (first s11) 737=3^371 ∧ HeavyLockSignedTrace.prod (second s11) 859=3^446 := ⟨(landed l11ok).2,(landed r11ok).2⟩
theorem good11 : Valid s11 ∧ Unequal s11 := sound (by decide +kernel) l11ok r11ok
def s12 : Seed := ⟨false,120,850188,1062882,170934788274261841000677122488091031902,104649701547181809073813459951327011169465752494,806,779⟩
private def l12 : List (ℕ×ℕ) := [(0x17b0aae00ecd33dccea194b2a0435453b3b6869317d963b587312596a6425cf7bb793d497443c11a1cd3830afd5603719b6db6db6db6db6db6db6db6db6db6fa,9),(0xe9369190cb47318c14b676c6b697ca411d426574c1ec2bb3dfc721846d1fe16,8),(0xc18c5aae,5),(0x0,2),(0x0,1)]
private theorem l12ok : ready s12.shift 806 410 l12=true := by decide +kernel
private def r12 : List (ℕ×ℕ) := [(0x1c76864f2c4120cc18f17acbd0336faff1642d22adc1b4836c3b030da53dbfce440e8215425fcc26d910efc523ea03900778ef1de3bc778ef1de3bc778ef19f5,9),(0xaa16b8d924ed871b2e4d64e33ad21cf016699f6beb186bc8cb8a12fb55df0078,8),(0x45,3),(0x0,1),(0x0,0)]
private theorem r12ok : ready (9*s12.shift+1) 779 391 r12=true := by decide +kernel
theorem slopes12 : HeavyLockSignedTrace.prod (first s12) 806=3^410 ∧ HeavyLockSignedTrace.prod (second s12) 779=3^391 := ⟨(landed l12ok).2,(landed r12ok).2⟩
theorem good12 : Valid s12 ∧ Unequal s12 := sound (by decide +kernel) l12ok r12ok
def s13 : Seed := ⟨false,120,73219420,86093442,162921456023220321911715593109015796262,8079246100621825596131106548636151052316022365102,630,771⟩
private def l13 : List (ℕ×ℕ) := [(0xad2c1963c503b37d51edf14c08e323015fe1c8f472e4a0185090602304ee53fc2b956156ba010d24ca0a61189d436a789b6db6db6db6db6db6db6db6db6db6fa,9),(0xec6268809910c077,6),(0x512281a,5),(0x9a53,4),(0x0,2),(0x0,1)]
private theorem l13ok : ready s13.shift 630 295 l13=true := by decide +kernel
private def r13 : List (ℕ×ℕ) := [(0xbc61aa0042d2838fc0a12e7ad8842a04117012c2ba0af3a4fb02d28819dbe36b4b118fee09f9e8a63968752c1ffcf2930778ef1de3bc778ef1de3bc778ef19f5,9),(0x45ab20cc7f269a0f73b9f60e849b6fd58161e1301199f3b9ac99e7601eea424a,8),(0x0,1),(0x0,0)]
private theorem r13ok : ready (9*s13.shift+1) 771 382 r13=true := by decide +kernel
theorem slopes13 : HeavyLockSignedTrace.prod (first s13) 630=3^295 ∧ HeavyLockSignedTrace.prod (second s13) 771=3^382 := ⟨(landed l13ok).2,(landed r13ok).2⟩
theorem good13 : Valid s13 ∧ Unequal s13 := sound (by decide +kernel) l13ok r13ok
def s14 : Seed := ⟨false,120,19668760,28697814,56132881578569754565595939726372422796,927873213019673012668294892595444490046956329902,909,695⟩
private def l14 : List (ℕ×ℕ) := [(0x900727d2d4b756bf613e0c6f1a980c6706a71fd22a5d2854d1c2bf80681bd3e103082b69903ce3bd2fe5734c82d1df5d9b6db6db6db6db6db6db6db6db6db6fa,9),(0x361b4db508b5f7ebef639fcbbe468d48f05d4d83557ba29432f430fcc9d27e1b,8),(0x2215eaa26a71995c944613449c787ef1,7),(0x62,3),(0x0,2),(0x0,0)]
private theorem l14ok : ready s14.shift 909 473 l14=true := by decide +kernel
private def r14 : List (ℕ×ℕ) := [(0x9c19763cddcac3c54682b816bb55e1003c465444bb2d61a2eb9a5baa4f1ea2ca2ecc3084800543757347406c3ec68640778ef1de3bc778ef1de3bc778ef19f5,9),(0xc126e6d5f4cfc98b8fb53a00e0fde400,7),(0x74253d0f,5),(0x5240,4),(0x4,2),(0x0,1),(0x0,0)]
private theorem r14ok : ready (9*s14.shift+1) 695 336 r14=true := by decide +kernel
theorem slopes14 : HeavyLockSignedTrace.prod (first s14) 909=3^473 ∧ HeavyLockSignedTrace.prod (second s14) 695=3^336 := ⟨(landed l14ok).2,(landed r14ok).2⟩
theorem good14 : Valid s14 ∧ Unequal s14 := sound (by decide +kernel) l14ok r14ok
def s15 : Seed := ⟨false,120,13017656,38263752,10222676919364320256079654938573072877,225306993265159880406072043477517929591931624366,777,861⟩
private def l15 : List (ℕ×ℕ) := [(0x61dea046af7bdfd302bd470be6f3b259973197ef428d1160aa8ac18ede60c7733f96a36e02b0d7eadb933b3882ae59c99b6db6db6db6db6db6db6db6db6db6fa,9),(0x9c004a70ca0c41db5ac26ae74881864212fc2014ca3eba9608aab41548e4a762,8),(0x4,3),(0x0,0)]
private theorem l15ok : ready s15.shift 777 391 l15=true := by decide +kernel
private def r15 : List (ℕ×ℕ) := [(0xccd02fcb0b224864f8b72171782a27aec07090b63f6d008f857c61419c8fab256379628b1deb972e73dcf246a0cf44780778ef1de3bc778ef1de3bc778ef19f5,9),(0xb3ff8a0b41c82e19fa82bf06b2e61349394d72dd3fc2ee2a3ceac4aef778bc12,8),(0xe5b1bd27391cd21a,6),(0x76d,4),(0x4c,3),(0x0,2),(0x0,0)]
private theorem r15ok : ready (9*s15.shift+1) 861 442 r15=true := by decide +kernel
theorem slopes15 : HeavyLockSignedTrace.prod (first s15) 777=3^391 ∧ HeavyLockSignedTrace.prod (second s15) 861=3^442 := ⟨(landed l15ok).2,(landed r15ok).2⟩
theorem good15 : Valid s15 ∧ Unequal s15 := sound (by decide +kernel) l15ok r15ok
def s16 : Seed := ⟨false,120,194088,354294,116054423414243411160113548990225060964,23683614272136550145411291362143051503415548846,788,761⟩
private def l16 : List (ℕ×ℕ) := [(0xb5d380cd89925fdf1880366c8c62ff57f1459c586a29ee428ffd7b1729230a11aefc330b2a25f18b496a4835a2fd9c731b6db6db6db6db6db6db6db6db6db6fa,9),(0xf24984641a199a56b60aa02640159214396b26d6bba79bae225a10d033bdb8fb,8),(0x24cd,4),(0x0,2)]
private theorem l16ok : ready s16.shift 788 400 l16=true := by decide +kernel
private def r16 : List (ℕ×ℕ) := [(0xd038883242ea7bd2e002d37b03cdb44de57f1e2eea88d130cca1b577d9ce68642935ed025dafb76557dc5e1192c70f768778ef1de3bc778ef1de3bc778ef19f5,9),(0xe7730e3dcd756920460e15b710a84318,7),(0xab2964e622a1e501,6),(0x94a1b05,5),(0x68f6,4),(0x11,3),(0x0,0)]
private theorem r16ok : ready (9*s16.shift+1) 761 381 r16=true := by decide +kernel
theorem slopes16 : HeavyLockSignedTrace.prod (first s16) 788=3^400 ∧ HeavyLockSignedTrace.prod (second s16) 761=3^381 := ⟨(landed l16ok).2,(landed r16ok).2⟩
theorem good16 : Valid s16 ∧ Unequal s16 := sound (by decide +kernel) l16ok r16ok
def s17 : Seed := ⟨false,120,406956,1062882,66348795667640456153092116767075552430,40620061806804301430540652626086731254877871022,765,746⟩
private def l17 : List (ℕ×ℕ) := [(0x669e5dd708ec42f0ca52be70ac0ce40e7b779e5ec5ae2212b00bb7ae7f0b61222e87247ba606d225a0fb42d08284d1651b6db6db6db6db6db6db6db6db6db6fa,9),(0x45550b7188480f23f54f000be1558c27,7),(0x38e2a930e53f635e,6),(0x2936d0ff,5),(0x9be6,4),(0x49,3),(0x0,2),(0x0,0)]
private theorem l17ok : ready s17.shift 765 385 l17=true := by decide +kernel
private def r17 : List (ℕ×ℕ) := [(0xb3a2351a5540a368db41f6f817f8af0dc1166bb62d9c657a2abcbbf9c4115100d1866d64be7af58f87d8e9b5d882c8948778ef1de3bc778ef1de3bc778ef19f5,9),(0xe4e44b331f0751fdd481f5098589cd82,7),(0x15098a10b7cb0340,6),(0x32708b31,5),(0x9,3),(0x0,1)]
private theorem r17ok : ready (9*s17.shift+1) 746 371 r17=true := by decide +kernel
theorem slopes17 : HeavyLockSignedTrace.prod (first s17) 765=3^385 ∧ HeavyLockSignedTrace.prod (second s17) 746=3^371 := ⟨(landed l17ok).2,(landed r17ok).2⟩
theorem good17 : Valid s17 ∧ Unequal s17 := sound (by decide +kernel) l17ok r17ok
def s18 : Seed := ⟨false,120,244846,1062882,144152317727613948635367140571551406879,88252936572073978917190827132463700608965368750,717,885⟩
private def l18 : List (ℕ×ℕ) := [(0x14733ca2820402a018c736262ff895d2f07f2c018521e6ff1b2e1c1ddb2ada7bf50b241a3c2fc8532593041c51dc2e3b1b6db6db6db6db6db6db6db6db6db6fa,9),(0x2235f39b4eb07954498002758a3edcd6,7),(0x93e16ed92561811c,6),(0x49,3),(0x0,2),(0x0,0)]
private theorem l18ok : ready s18.shift 717 354 l18=true := by decide +kernel
private def r18 : List (ℕ×ℕ) := [(0x5331bbb84b9be167c4e8611920ebb1c411b550f0e8e947781b73d7f4d174d077ed515a925dcc7612a448f20167d5777e8778ef1de3bc778ef1de3bc778ef19f5,9),(0xb58b3736aa025199e4a827f15aa2d520307ec3e3c5ac17b12e4e77099d975fb7,8),(0x1418fa8d49ce78e9,6),(0xb42daa4d,5),(0x4d29,4),(0x0,2),(0x0,0)]
private theorem r18ok : ready (9*s18.shift+1) 885 458 r18=true := by decide +kernel
theorem slopes18 : HeavyLockSignedTrace.prod (first s18) 717=3^354 ∧ HeavyLockSignedTrace.prod (second s18) 885=3^458 := ⟨(landed l18ok).2,(landed r18ok).2⟩
theorem good18 : Valid s18 ∧ Unequal s18 := sound (by decide +kernel) l18ok r18ok
def s19 : Seed := ⟨false,120,15750882,28697814,138653630834984003746153104144635831163,2291936318281172524309865279000863591930805836718,747,877⟩
private def l19 : List (ℕ×ℕ) := [(0x30026a33c5cdc954c23b5245263e4b1923d36a04878b6f55bec4a85422ae4721234fa5489e52bbe7dffe825b86c75e439b6db6db6db6db6db6db6db6db6db6fa,9),(0x56cd0f11611559901502bb6c99c94b20,7),(0x99a639c4ca80ddcb,6),(0xa3c11b00,5),(0x45,3),(0x0,1),(0x0,0)]
private theorem l19ok : ready s19.shift 747 370 l19=true := by decide +kernel
private def r19 : List (ℕ×ℕ) := [(0x9aa3d2f527cff18357d91605125acdaed4ce99e101862b4d87d4c68049fff6a2dbda290ca0493debf55936807ae65dce0778ef1de3bc778ef1de3bc778ef19f5,9),(0xad9509722c9f7efe07917ced2476b54aa87ce3dcbb88d6e2101201b136d94d3e,8),(0xd1024905f4f808ed,6),(0x1e0cb5c5,5),(0x6,3),(0x1,2),(0x0,0)]
private theorem r19ok : ready (9*s19.shift+1) 877 450 r19=true := by decide +kernel
theorem slopes19 : HeavyLockSignedTrace.prod (first s19) 747=3^370 ∧ HeavyLockSignedTrace.prod (second s19) 877=3^450 := ⟨(landed l19ok).2,(landed r19ok).2⟩
theorem good19 : Valid s19 ∧ Unequal s19 := sound (by decide +kernel) l19ok r19ok
def s20 : Seed := ⟨false,120,5881644,19131876,162585508473583102016356563200104417471,1791685893607799721680035433624003079610477796270,818,799⟩
private def l20 : List (ℕ×ℕ) := [(0x99703999bb18e69a5cf5d310c9cace7ade789586b1922eebfafd7cd1d900c6cb8be8617d8e65242c05485558dc00275a1b6db6db6db6db6db6db6db6db6db6fa,9),(0x9ddd2948ee564e4afa595df7f0652b8a2398b246f562fa16890b218e01d90334,8),(0xcc0f190,5),(0x20cb,4),(0x0,1)]
private theorem l20ok : ready s20.shift 818 415 l20=true := by decide +kernel
private def r20 : List (ℕ×ℕ) := [(0xbc99b92988c8e94a540f1f84248c3d8daee13e63f458b0792182f86b2ea42c5c98daa53cd2c35430c8c06db636ae63598778ef1de3bc778ef1de3bc778ef19f5,9),(0xf0be96fb59bc1abbc3c2c6c80986297627491a07f4ba1ee07565b2c3bae204af,8),(0xb116,4),(0x34,3),(0x1,2),(0x0,1),(0x0,0)]
private theorem r20ok : ready (9*s20.shift+1) 799 401 r20=true := by decide +kernel
theorem slopes20 : HeavyLockSignedTrace.prod (first s20) 818=3^415 ∧ HeavyLockSignedTrace.prod (second s20) 799=3^401 := ⟨(landed l20ok).2,(landed r20ok).2⟩
theorem good20 : Valid s20 ∧ Unequal s20 := sound (by decide +kernel) l20ok r20ok
def s21 : Seed := ⟨false,120,879076,1062882,92651570483519368621419225046697727114,56723147446270483330025073843504483987553999790,664,775⟩
private def l21 : List (ℕ×ℕ) := [(0xbe8fd52a2241d052c28899fe9424d22237e06d0b3b66c18a484132153483715167a4c96c0e808460f30a0a86f310206d9b6db6db6db6db6db6db6db6db6db6fa,9),(0x23665bd1e657d68c6d76ab034e946e39,7),(0xb478,4),(0x8,3)]
private theorem l21ok : ready s21.shift 664 321 l21=true := by decide +kernel
private def r21 : List (ℕ×ℕ) := [(0x4ea2d50856dd1c9c24180f39b90c5da8df3fc2ad0fb36e25610910ac7f718487230206e9a47f22e767d8b0190436a9340778ef1de3bc778ef1de3bc778ef19f5,9),(0x34a6d0a61ea93bf76ea3b28addf80a9cc0b7efc10a5864df646f096d426799a9,8),(0x1,2),(0x0,1),(0x0,0)]
private theorem r21ok : ready (9*s21.shift+1) 775 389 r21=true := by decide +kernel
theorem slopes21 : HeavyLockSignedTrace.prod (first s21) 664=3^321 ∧ HeavyLockSignedTrace.prod (second s21) 775=3^389 := ⟨(landed l21ok).2,(landed r21ok).2⟩
theorem good21 : Valid s21 ∧ Unequal s21 := sound (by decide +kernel) l21ok r21ok
def s22 : Seed := ⟨false,120,60496,236196,34406715692923947393783323715626387472,4680995685008178054886298454721587963998985134,792,765⟩
private def l22 : List (ℕ×ℕ) := [(0xe8a5c96ab94ad58cdb802c3a5d12392be0762c7830d3688d905aec0db0d403daa847fbce6901b5485b85c39a80410c801b6db6db6db6db6db6db6db6db6db6fa,9),(0x39f6a8cd9a8c65be4a9ea9744d77f27f475c2eadc715fa72bad11d6d1a979294,8),(0x694d,4),(0x2,3)]
private theorem l22ok : ready s22.shift 792 404 l22=true := by decide +kernel
private def r22 : List (ℕ×ℕ) := [(0xcc87fcd96a0457a9352c78630420451b9369845a315862ce3ee360a85da8848d7c8c5ad15ebdaa72730d97ca2f5adf1b8778ef1de3bc778ef1de3bc778ef19f5,9),(0xe8451d265e368c69c8fc4b82de493932,7),(0x4fd9f6474c85300a,6),(0x18db8c8b,5),(0x8f4d,4),(0x16,3),(0x1,2),(0x0,0)]
private theorem r22ok : ready (9*s22.shift+1) 765 385 r22=true := by decide +kernel
theorem slopes22 : HeavyLockSignedTrace.prod (first s22) 792=3^404 ∧ HeavyLockSignedTrace.prod (second s22) 765=3^385 := ⟨(landed l22ok).2,(landed r22ok).2⟩
theorem good22 : Valid s22 ∧ Unequal s22 := sound (by decide +kernel) l22ok r22ok
def s23 : Seed := ⟨false,120,2523500,3188646,109303222018896800919698476966988724954,200752866246336312191266292997243300403477699502,696,780⟩
private def l23 : List (ℕ×ℕ) := [(0xacefa1589b3b1fc126bd1203624610b13c84927311d5f638da25c82005981c07bcd90c118ab41c05576600264bac47079b6db6db6db6db6db6db6db6db6db6fa,9),(0x53c99514252c19f4ee7099e67b209be9,7),(0x8b4ef67e,5),(0x4cd0,4),(0x2,3)]
private theorem l23ok : ready s23.shift 696 340 l23=true := by decide +kernel
private def r23 : List (ℕ×ℕ) := [(0xc3aada4848be8b02e98089a7848fb82b281872678ee13f78a6f3257b0555b3a523a58f5ade3125100427bd14b1a586ca0778ef1de3bc778ef1de3bc778ef19f5,9),(0xcdc092a157122acf0c4be90fdc56d41e74efd7c5a1e7191b65e75af8909475a5,8),(0x24,3),(0x0,2)]
private theorem r23ok : ready (9*s23.shift+1) 780 391 r23=true := by decide +kernel
theorem slopes23 : HeavyLockSignedTrace.prod (first s23) 696=3^340 ∧ HeavyLockSignedTrace.prod (second s23) 780=3^391 := ⟨(landed l23ok).2,(landed r23ok).2⟩
theorem good23 : Valid s23 ∧ Unequal s23 := sound (by decide +kernel) l23ok r23ok
def s24 : Seed := ⟨false,120,476468,1062882,220586813063686084132047305293145760946,135047665752627912465276693472083467146750024622,846,819⟩
private def l24 : List (ℕ×ℕ) := [(0x783305faf16acecf002330c4ab86a0842c13df01df7ef7e4cbc543fb4b5f60abd605ba69ed6a0cbeebfdeddbdf8a270d9b6db6db6db6db6db6db6db6db6db6fa,9),(0xa11d850890a0612ab53d51604c50d687f71687afb028b0511ae51e68b895d048,8),(0xed381adf12ec28f,6),(0x98,3),(0x0,2),(0x0,1)]
private theorem l24ok : ready s24.shift 846 435 l24=true := by decide +kernel
private def r24 : List (ℕ×ℕ) := [(0x562c91a2df704b2095feb1aadb77f3ea0d513df8bace5cfcd10e551da92df25046ce4f00e188b81882921a7ef87876940778ef1de3bc778ef1de3bc778ef19f5,9),(0x1bcbb6543631c38b4a4c4862b906e5f90be07f594ce0e960263e4b076bd56886,8),(0xa355cbb,5),(0x45a3,4),(0x0,1),(0x0,0)]
private theorem r24ok : ready (9*s24.shift+1) 819 416 r24=true := by decide +kernel
theorem slopes24 : HeavyLockSignedTrace.prod (first s24) 846=3^435 ∧ HeavyLockSignedTrace.prod (second s24) 819=3^416 := ⟨(landed l24ok).2,(landed r24ok).2⟩
theorem good24 : Valid s24 ∧ Unequal s24 := sound (by decide +kernel) l24ok r24ok
def s25 : Seed := ⟨false,120,559132,708588,81868758341064637955425704060797415961,33414462567577906375426092742482615963118427054,920,779⟩
private def l25 : List (ℕ×ℕ) := [(0x28ac8444a7f3af7683d553b8cf01e73198fbd9d9ed88e48bf45f60e483fdd70f974a5aa5aee96f49d748084316adc0121b6db6db6db6db6db6db6db6db6db6fa,9),(0xad8e7a8b8ab94b07acb6be94be2210e40202687e603a6bf5a903b7d07466ba0a,8),(0xd7130b71c3ebc98c7a0cbf7d895ef1fb,7),(0xb542,4),(0x8,3)]
private theorem l25ok : ready s25.shift 920 483 l25=true := by decide +kernel
private def r25 : List (ℕ×ℕ) := [(0x332cecd4594b94d655acc8e70a577a34ce0793c28feab28ed0ed7818e181c8d0448ace17454ec6017b8088eb2af53ed18778ef1de3bc778ef1de3bc778ef19f5,9),(0x706d3624c959a6d79115549b41280f750de3ffea00209df89a5a92762fb1c7fc,8),(0x12,3),(0x0,1),(0x0,0)]
private theorem r25ok : ready (9*s25.shift+1) 779 392 r25=true := by decide +kernel
theorem slopes25 : HeavyLockSignedTrace.prod (first s25) 920=3^483 ∧ HeavyLockSignedTrace.prod (second s25) 779=3^392 := ⟨(landed l25ok).2,(landed r25ok).2⟩
theorem good25 : Valid s25 ∧ Unequal s25 := sound (by decide +kernel) l25ok r25ok
def s26 : Seed := ⟨false,120,4575440,6377292,10676809004879890399680667510174599056,39219338103752727939893946317162720155273485230,776,803⟩
private def l26 : List (ℕ×ℕ) := [(0x18f9339a32d275313229a191e26512e8fe04c1b87ed8b44639f8039c8858aceebd160db11c1845cb049982a285c93a661b6db6db6db6db6db6db6db6db6db6fa,9),(0xb47823665bd1f484671fc69da89a0ddac6ad4b91d663f65f3410fdbe86c5525b,8),(0x8,3)]
private theorem l26ok : ready s26.shift 776 392 l26=true := by decide +kernel
private def r26 : List (ℕ×ℕ) := [(0xc6735b295eb1dc9a04156a1396f23965c8b2b47242a6d139dd90015e9ed2e5540710a253d2797368603ff251d5fbdcc58778ef1de3bc778ef1de3bc778ef19f5,9),(0x39476c7f488f21c924f5f72b631d149864019cbc692633d4b596c90e2f346ddf,8),(0x134a4027,5),(0x0,1),(0x0,0)]
private theorem r26ok : ready (9*s26.shift+1) 803 407 r26=true := by decide +kernel
theorem slopes26 : HeavyLockSignedTrace.prod (first s26) 776=3^392 ∧ HeavyLockSignedTrace.prod (second s26) 803=3^407 := ⟨(landed l26ok).2,(landed r26ok).2⟩
theorem good26 : Valid s26 ∧ Unequal s26 := sound (by decide +kernel) l26ok r26ok
def s27 : Seed := ⟨false,120,88684,236196,2174304313653919488080924116029966015,295811701440653472426294884645652779207187374,826,704⟩
private def l27 : List (ℕ×ℕ) := [(0x733f57fc667f65b953dca5f38e01748a0b481f991a4e12337b6c79d6afe81dce8ab097d3242f1926556de3dd608749199b6db6db6db6db6db6db6db6db6db6fa,9),(0x79a3184ddbb0c5138748fa10a1dc79c20b59862b716983dc2a3961c6e337e502,8),(0xa31b42a0,5),(0xd1e9,4),(0x22,3),(0x0,1)]
private theorem l27ok : ready s27.shift 826 428 l27=true := by decide +kernel
private def r27 : List (ℕ×ℕ) := [(0x4ece1408007659a7256c3aa682dc60d100ebe91c8b3714e8bd13b4e076bcc2bf2b8e8f624da45d93f331610e08c682280778ef1de3bc778ef1de3bc778ef19f5,9),(0xefe10d67ce4bd81b7b6ed4533199ef0c,7),(0x830e4c1422391e7,6)]
private theorem r27ok : ready (9*s27.shift+1) 704 349 r27=true := by decide +kernel
theorem slopes27 : HeavyLockSignedTrace.prod (first s27) 826=3^428 ∧ HeavyLockSignedTrace.prod (second s27) 704=3^349 := ⟨(landed l27ok).2,(landed r27ok).2⟩
theorem good27 : Valid s27 ∧ Unequal s27 := sound (by decide +kernel) l27ok r27ok
def s28 : Seed := ⟨false,120,300954,1062882,86690245258371638636706120529115050005,53073504726168132874056657484930672845569350574,786,740⟩
private def l28 : List (ℕ×ℕ) := [(0xc23c472511c52c5ea8e505488b3db8e3177d4558fe239f4695b01490c7cf64bc7612f2291fd33f927d02f2d0f4056c559b6db6db6db6db6db6db6db6db6db6fa,9),(0xef2a39a60e1c422ec3f6cba2c21dd905d62f2a743d48a215157b02cdf07e4c8,8),(0xc1a,4),(0x0,1)]
private theorem l28ok : ready s28.shift 786 398 l28=true := by decide +kernel
private def r28 : List (ℕ×ℕ) := [(0xf744639dc268d263c4b540b3fff25c124475845c57886a3308ef5200c384864e59fe1b4a4f0dd1340c92141508e35b6c0778ef1de3bc778ef1de3bc778ef19f5,9),(0x7b574f46b719b355bd9b16c67073a33e,7),(0xadaa50f843bc988e,6),(0x8b006074,5),(0x0,2)]
private theorem r28ok : ready (9*s28.shift+1) 740 367 r28=true := by decide +kernel
theorem slopes28 : HeavyLockSignedTrace.prod (first s28) 786=3^398 ∧ HeavyLockSignedTrace.prod (second s28) 740=3^367 := ⟨(landed l28ok).2,(landed r28ok).2⟩
theorem good28 : Valid s28 ∧ Unequal s28 := sound (by decide +kernel) l28ok r28ok
def s29 : Seed := ⟨false,120,537904,708588,96195906527608982800521121444727352280,39262040648401186889081660391711243895781415854,860,692⟩
private def l29 : List (ℕ×ℕ) := [(0x9d5aa4f29d4f03772014acbad42ea144110eefab2d130d14d549854ef69f3fcb4eb3c8c7522811b716fa6cbe9501f1f09b6db6db6db6db6db6db6db6db6db6fa,9),(0x2cae2767dfc8e59d6f216d8416ece66db541f0307912230d46d287bf160682bd,8),(0x94c56825fb86e9a3,6),(0x47a4,4),(0x8b,3),(0x0,2)]
private theorem l29ok : ready s29.shift 860 445 l29=true := by decide +kernel
private def r29 : List (ℕ×ℕ) := [(0x54315abf75e9b6bcb853c303e9870b98b34c0877d8e9b2420d625e9a505803996ac7a2d56fb4592c29dc34aa8f81112b0778ef1de3bc778ef1de3bc778ef19f5,9),(0x29a012f58864e3c30f6310bb10f40ca6,7),(0x28176c13,5),(0x8b54,4),(0x0,2)]
private theorem r29ok : ready (9*s29.shift+1) 692 337 r29=true := by decide +kernel
theorem slopes29 : HeavyLockSignedTrace.prod (first s29) 860=3^445 ∧ HeavyLockSignedTrace.prod (second s29) 692=3^337 := ⟨(landed l29ok).2,(landed r29ok).2⟩
theorem good29 : Valid s29 ∧ Unequal s29 := sound (by decide +kernel) l29ok r29ok
def s30 : Seed := ⟨false,120,774100,2125764,88631337996494414191524607602394892161,108523761168833252288312898790251288310442056622,833,749⟩
private def l30 : List (ℕ×ℕ) := [(0x67d33703cb5ce34e48771194ebb83e89e7aa5bd644a18c416b5a9eea13b0439adc0a1cc6aed923152ad0309a8b89bad39b6db6db6db6db6db6db6db6db6db6fa,9),(0x8af76ea0768e4e594892f8048129462c4eea9e73d69f4c44a51a2edf1e1dca7a,8),(0x4993f0992666aae,6),(0x0,0)]
private theorem l30ok : ready s30.shift 833 427 l30=true := by decide +kernel
private def r30 : List (ℕ×ℕ) := [(0xa5964b425eeb90650c0a8e89a78e9866cfb0d69da31f3c33b90f77009211527c08bb975d1820d84aef4334d1708389be0778ef1de3bc778ef1de3bc778ef19f5,9),(0x53b52699aa8ab35c791173f671b972c5,7),(0x329c30076f950c5f,6),(0x93e042e0,5),(0x49,3),(0x0,2),(0x0,0)]
private theorem r30ok : ready (9*s30.shift+1) 749 372 r30=true := by decide +kernel
theorem slopes30 : HeavyLockSignedTrace.prod (first s30) 833=3^427 ∧ HeavyLockSignedTrace.prod (second s30) 749=3^372 := ⟨(landed l30ok).2,(landed r30ok).2⟩
theorem good30 : Valid s30 ∧ Unequal s30 := sound (by decide +kernel) l30ok r30ok
def s31 : Seed := ⟨false,120,550928,708588,5782992106699573762042586806723722368,2360309075079573641989381920116783415213382574,661,856⟩
private def l31 : List (ℕ×ℕ) := [(0x823b8f5297cd199b780f674730d9021ca2b6cb714195234682d17c994cc3c612d693f483ace6ed8645030847c6821ff91b6db6db6db6db6db6db6db6db6db6fa,9),(0x618814b84bfe1a00510e961246867914,7),(0x168e,4),(0x1,2),(0x0,0)]
private theorem l31ok : ready s31.shift 661 322 l31=true := by decide +kernel
private def r31 : List (ℕ×ℕ) := [(0x3708fc21c2cb407722f793469b4385cb6057c39f015531653defb665c4f6afeade0348e953bb4d0a1b4618978c4860508778ef1de3bc778ef1de3bc778ef19f5,9),(0x779793fc57ba18841661b93f1c25b63f2cd64071f2b8ca3b51e9a9bc981f92dc,8),(0x2de17d2df6b37835,6),(0x6962,4),(0x2,3)]
private theorem r31ok : ready (9*s31.shift+1) 856 443 r31=true := by decide +kernel
theorem slopes31 : HeavyLockSignedTrace.prod (first s31) 661=3^322 ∧ HeavyLockSignedTrace.prod (second s31) 856=3^443 := ⟨(landed l31ok).2,(landed r31ok).2⟩
theorem good31 : Valid s31 ∧ Unequal s31 := sound (by decide +kernel) l31ok r31ok
def s32 : Seed := ⟨true,120,8563672,9565938,42964501865733462112731919038252941714,236733558363930598903147707729185626797220258478,693,888⟩
private def l32 : List (ℕ×ℕ) := [(0xcbf07eca18aea380cc605cdc31155cd6af841842c80c6203246bb61683c45e877f6ccd5d4efc437fb2e1e58b13a595d26aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x930a15d6bc0476b5a07ebf5a3746d162,7),(0x316712ca,5),(0x16ac,4),(0x1,2),(0x0,0)]
private theorem l32ok : ready s32.shift 693 338 l32=true := by decide +kernel
private def r32 : List (ℕ×ℕ) := [(0x41223004c3de92ba4bb78b9fe09d2431a730b2c94eb311e72eb0053e1586baae776720546916eb6fa1a31a66bd0b861b1b6db6db6db6db6db6db6db6db6db6f5,9),(0xaeb471063fad06462fb5b938e6bdfdab741307eac33c11fe4d0543bd00cad9e9,8),(0xf9d4b9429f107929,6),(0x3149b687,5),(0x4cdf,4),(0x2,3)]
private theorem r32ok : ready (9*s32.shift+1) 888 459 r32=true := by decide +kernel
theorem slopes32 : HeavyLockSignedTrace.prod (first s32) 693=3^338 ∧ HeavyLockSignedTrace.prod (second s32) 888=3^459 := ⟨(landed l32ok).2,(landed r32ok).2⟩
theorem good32 : Valid s32 ∧ Unequal s32 := sound (by decide +kernel) l32ok r32ok
def s33 : Seed := ⟨true,120,86740,708588,10373768481069456225247088605346203456,4234019247627289256295581195914592033890591406,692,776⟩
private def l33 : List (ℕ×ℕ) := [(0xa32276e178123aceb6c1ffbe8d287431f456128a3e70401454538e82f79e3a53f5df77382c3a2c5966eba93fd60523936aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x7fcac8ab4e8e130ca7e04685c0f6ba01,7),(0xf3160c8d,5),(0x24cd,4),(0x0,2)]
private theorem l33ok : ready s33.shift 692 341 l33=true := by decide +kernel
private def r33 : List (ℕ×ℕ) := [(0x48a9f29764547a08008712ce9d3dd624cbf4eb00374426fe72e0ea9963a33b723077118da387ea7aeea1828e0d45cef41b6db6db6db6db6db6db6db6db6db6f5,9),(0x4cdf8338ca28dd0a8913d07456e570d2343f40a6b8bd4ae79108d26ab52a95f9,8),(0x2,3)]
private theorem r33ok : ready (9*s33.shift+1) 776 392 r33=true := by decide +kernel
theorem slopes33 : HeavyLockSignedTrace.prod (first s33) 692=3^341 ∧ HeavyLockSignedTrace.prod (second s33) 776=3^392 := ⟨(landed l33ok).2,(landed r33ok).2⟩
theorem good33 : Valid s33 ∧ Unequal s33 := sound (by decide +kernel) l33ok r33ok
def s34 : Seed := ⟨true,120,1333117100,3099363912,3289594229465443041209028492294048195,5872694192598897338696520052375263206383846122158,582,750⟩
private def l34 : List (ℕ×ℕ) := [(0x4688d6b5ec1b2ab622346091954626b28bc022b9d00bf982738493df04aa47560607f0b7ca3140f99acf1326060ae612eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x933045a0994d691f,6),(0x0,2),(0x0,1)]
private theorem l34ok : ready s34.shift 582 265 l34=true := by decide +kernel
private def r34 : List (ℕ×ℕ) := [(0xaeecf36c909f2fe49be42e93b78d37c67c08839ba926c1b41d2c4343b614fa35c52092f6d86a51040404042da0c541219b6db6db6db6db6db6db6db6db6db6f5,9),(0x7709ea70ef40896761bca9f58f4af5b0,7),(0x83803d360d53c998,6),(0x27e18284,5),(0x93,3),(0x0,2),(0x0,1)]
private theorem r34ok : ready (9*s34.shift+1) 750 369 r34=true := by decide +kernel
theorem slopes34 : HeavyLockSignedTrace.prod (first s34) 582=3^265 ∧ HeavyLockSignedTrace.prod (second s34) 750=3^369 := ⟨(landed l34ok).2,(landed r34ok).2⟩
theorem good34 : Valid s34 ∧ Unequal s34 := sound (by decide +kernel) l34ok r34ok
def s35 : Seed := ⟨true,120,109952,236196,70613866986622492920124171584955547891,9606938645820836930550709727047772499582345902,755,736⟩
private def l35 : List (ℕ×ℕ) := [(0x5c78227b8433c8f276291995ece5253e858f95aef7e4f38f99caadd04bdd085c10894dcd481cff1f56e4f031855ceb346aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x8b1f3c11661e7b338a1ad550236a4b43,7),(0x960ff9f2e4f94ca8,6),(0x69cfa4b3,5),(0x134a,4),(0x0,1),(0x0,0)]
private theorem l35ok : ready s35.shift 755 380 l35=true := by decide +kernel
private def r35 : List (ℕ×ℕ) := [(0xb9b5d45481ff2496b68b1a322a499cddc95a489274c70094fafe1178aebd65b97e160a6ba6703da4df4495a41bb017311b6db6db6db6db6db6db6db6db6db6f5,9),(0x3804d0280166a7a1c6404ae791afecbe,7),(0x30bfc61ae5c55101,6),(0x248122a,5)]
private theorem r35ok : ready (9*s35.shift+1) 736 366 r35=true := by decide +kernel
theorem slopes35 : HeavyLockSignedTrace.prod (first s35) 755=3^380 ∧ HeavyLockSignedTrace.prod (second s35) 736=3^366 := ⟨(landed l35ok).2,(landed r35ok).2⟩
theorem good35 : Valid s35 ∧ Unequal s35 := sound (by decide +kernel) l35ok r35ok
def s36 : Seed := ⟨true,120,1054852,1417176,21878815224640369207956742839485741538,17859531942601885366649455674407642063309857454,702,683⟩
private def l36 : List (ℕ×ℕ) := [(0xf3be6d630d92790df73dc9aa9020b68b408f40112c38b9e7b008ec97a0bf56155e60ebbf366b65b0e2318de6a814b0946aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x4b875c6f8f7d03a077ed63960abc2656,7),(0x855a392b,5),(0x37e0,4),(0x93,3),(0x0,2),(0x0,1)]
private theorem l36ok : ready s36.shift 702 346 l36=true := by decide +kernel
private def r36 : List (ℕ×ℕ) := [(0xbd36f0480bedd38836a219816dfd610b4036c1007a0740ad0e67e527c85f214ec1d2994748d005cc52e3499fb12906911b6db6db6db6db6db6db6db6db6db6f5,9),(0x12c55931d6c66ac47eb7e50303d8b072,7),(0x1db422e,5),(0x13,3),(0x0,1),(0x0,0)]
private theorem r36ok : ready (9*s36.shift+1) 683 332 r36=true := by decide +kernel
theorem slopes36 : HeavyLockSignedTrace.prod (first s36) 702=3^346 ∧ HeavyLockSignedTrace.prod (second s36) 683=3^332 := ⟨(landed l36ok).2,(landed r36ok).2⟩
theorem good36 : Valid s36 ∧ Unequal s36 := sound (by decide +kernel) l36ok r36ok
def s37 : Seed := ⟨true,120,82808,354294,95780572812401326713950971563767428310,19546261784062223412552506219066928333454271150,710,821⟩
private def l37 : List (ℕ×ℕ) := [(0x367788ba073a876d540ef21e47cd902c529e9cb59ec8229ded251208bb60ecc063e6b41af8b802f693f44f0265056788eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x5face2c917fd3cbb6ca08fd1e55b0aa4,7),(0x2d1ec559b12b3d93,6),(0x2,2),(0x0,1)]
private theorem l37ok : ready s37.shift 710 351 l37=true := by decide +kernel
private def r37 : List (ℕ×ℕ) := [(0x1ac36a38d0e1e35669aa2af2e9dda648f2c53a5a892048db847dd6b161496a35fbdba1c589669d7380db206c4fe343439b6db6db6db6db6db6db6db6db6db6f5,9),(0xb575381f2784ad1be5b7d3b813454098cc02fe7725f3081dc12a06b22e536c8a,8),(0xf0675323,5),(0x499b,4),(0x0,2),(0x0,0)]
private theorem r37ok : ready (9*s37.shift+1) 821 419 r37=true := by decide +kernel
theorem slopes37 : HeavyLockSignedTrace.prod (first s37) 710=3^351 ∧ HeavyLockSignedTrace.prod (second s37) 821=3^419 := ⟨(landed l37ok).2,(landed r37ok).2⟩
theorem good37 : Valid s37 ∧ Unequal s37 := sound (by decide +kernel) l37ok r37ok
def s38 : Seed := ⟨true,120,373480,708588,45782469529279571168807419479302515519,18685963306836375998609037170304006258933326510,729,710⟩
private def l38 : List (ℕ×ℕ) := [(0x664f02f7b26410fbfdee1cda7ec3b264643d43914719173ef2effb64f8512f9c84f0300a8822e87b32d5b1549726c19aeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x6bd028186aaed37646e12b0131b4ccab,7),(0xaf4398f78da1df4d,6),(0x6503,4),(0x10,3),(0x0,0)]
private theorem l38ok : ready s38.shift 729 363 l38=true := by decide +kernel
private def r38 : List (ℕ×ℕ) := [(0x90abe4cab92f042e78dcea492cf4f1ab30a920aaba5b6045044e08d007fa2b1e9220869f46cb2eeee90c44c23e7833499b6db6db6db6db6db6db6db6db6db6f5,9),(0x40e9e19576dc5a8a0208ea875ceb33b4,7),(0xc4471d26560add48,6),(0x0,2),(0x0,1)]
private theorem r38ok : ready (9*s38.shift+1) 710 349 r38=true := by decide +kernel
theorem slopes38 : HeavyLockSignedTrace.prod (first s38) 729=3^363 ∧ HeavyLockSignedTrace.prod (second s38) 710=3^349 := ⟨(landed l38ok).2,(landed r38ok).2⟩
theorem good38 : Valid s38 ∧ Unequal s38 := sound (by decide +kernel) l38ok r38ok
def s39 : Seed := ⟨true,120,5120568,6377292,85485939057116032993084232897487480675,314017226070585765280434509059171428827737842350,546,657⟩
private def l39 : List (ℕ×ℕ) := [(0x9b442b58fa146da005054c9ccaa760108735c1c114c636cc2cb22243b0bb8086d0eeacebd52a14a85bc650358c27c2036aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x22d1ec55,5),(0x0,1)]
private theorem l39ok : ready s39.shift 546 245 l39=true := by decide +kernel
private def r39 : List (ℕ×ℕ) := [(0x474454a332526882436969533057ddd712bee74cc1e621b6088c892c86a53a2dd0afd109fe4744cda620d841971d12041b6db6db6db6db6db6db6db6db6db6f5,9),(0xbf074a2d100f516b1a0b3038501315e2,7),(0x499,4),(0x0,0)]
private theorem r39ok : ready (9*s39.shift+1) 657 313 r39=true := by decide +kernel
theorem slopes39 : HeavyLockSignedTrace.prod (first s39) 546=3^245 ∧ HeavyLockSignedTrace.prod (second s39) 657=3^313 := ⟨(landed l39ok).2,(landed r39ok).2⟩
theorem good39 : Valid s39 ∧ Unequal s39 := sound (by decide +kernel) l39ok r39ok
def s40 : Seed := ⟨true,120,953224060,1549681956,14834031880075020440644137722320209050,13241106166625864699441696205384134256756294378158,851,721⟩
private def l40 : List (ℕ×ℕ) := [(0x9403f465ecba3e33b6f10de501c9d4dd4d43e5248d514be6ba23f0498af8e9c1a3373fe3b5a1e179163edbc1d1f05eefeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x6fcd9985f587f26c8c24f5b87e3a08f88eb80972e78a3cfb4ad09c3393952986,8),(0x949911369ed56ed8,6),(0x4411,4),(0x0,1),(0x0,0)]
private theorem l40ok : ready s40.shift 851 434 l40=true := by decide +kernel
private def r40 : List (ℕ×ℕ) := [(0x68040e71a2b971dbdd031512e81540b66295e6370560cb9a5da1f903d226e10c4813ad2062a20913b95ca00893cb11d29b6db6db6db6db6db6db6db6db6db6f5,9),(0xb79841b75978d9e4470b6b1aba13cd2e,7),(0x85ae8361b44a6a3b,6),(0x116a,4),(0x0,0)]
private theorem r40ok : ready (9*s40.shift+1) 721 350 r40=true := by decide +kernel
theorem slopes40 : HeavyLockSignedTrace.prod (first s40) 851=3^434 ∧ HeavyLockSignedTrace.prod (second s40) 721=3^350 := ⟨(landed l40ok).2,(landed r40ok).2⟩
theorem good40 : Valid s40 ∧ Unequal s40 := sound (by decide +kernel) l40ok r40ok
def s41 : Seed := ⟨true,120,299995796,3099363912,5061898223845330871747437906001174296,9036670856372995031189861428408831397190380249774,852,730⟩
private def l41 : List (ℕ×ℕ) := [(0x6fc72757b6f451845381fa9a0371191ed86ddcd258aaf1162cb7efdc9c696f365411782bca5a70127829d848ea6f66faeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xce2295f228a3eb5c4e7397bd7720115e93989656463c84f8d395c6722a9c975e,8),(0x2d7413dee595b7d1,6),(0x8b54,4),(0x0,2)]
private theorem l41ok : ready s41.shift 852 435 l41=true := by decide +kernel
private def r41 : List (ℕ×ℕ) := [(0x43c2464c281264a9e01f841d08887c13010d9ec80822819427f4849d73caf6898f227850290f1cf44a5624b55313b1699b6db6db6db6db6db6db6db6db6db6f5,9),(0x5d6ce4b8bc2fa550be65285cf449c6b5,7),(0x2868ce11ebf5b937,6),(0x337e,4),(0x9,3),(0x0,1)]
private theorem r41ok : ready (9*s41.shift+1) 730 356 r41=true := by decide +kernel
theorem slopes41 : HeavyLockSignedTrace.prod (first s41) 852=3^435 ∧ HeavyLockSignedTrace.prod (second s41) 730=3^356 := ⟨(landed l41ok).2,(landed r41ok).2⟩
theorem good41 : Valid s41 ∧ Unequal s41 := sound (by decide +kernel) l41ok r41ok
def s42 : Seed := ⟨true,120,7876218692,9298091736,1379607742257490875558449889898459818,7388766343990652483016246128391347964478643724974,820,736⟩
private def l42 : List (ℕ×ℕ) := [(0xcfe9c0e123c474916cbfdd45ab47add28a1349143273124b360df072b7aff6cb546bdf692d40277cdc649f292ff558d16aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x7180a71475f9accaf5fca6deba5a2031a8a79b85c7cd3b14e49334e03874dcc,8),(0xb1566d18,5),(0x8b47,4),(0x0,2)]
private theorem l42ok : ready s42.shift 820 415 l42=true := by decide +kernel
private def r42 : List (ℕ×ℕ) := [(0x269df253731da58212be4c4a6df2684e36778721d884a4897c073826ead4b788360c9922e825cfe0394017899c3076961b6db6db6db6db6db6db6db6db6db6f5,9),(0x43a977f910ac36e74a40134474440b74,7),(0xc6dd4d362955480e,6),(0x8b47a68,5)]
private theorem r42ok : ready (9*s42.shift+1) 736 360 r42=true := by decide +kernel
theorem slopes42 : HeavyLockSignedTrace.prod (first s42) 820=3^415 ∧ HeavyLockSignedTrace.prod (second s42) 736=3^360 := ⟨(landed l42ok).2,(landed r42ok).2⟩
theorem good42 : Valid s42 ∧ Unequal s42 := sound (by decide +kernel) l42ok r42ok
def s43 : Seed := ⟨true,120,988743332,1033121304,7985709694367698303680025474818323102,4752119124178904405938461648363374472139865285294,756,802⟩
private def l43 : List (ℕ×ℕ) := [(0x5b630bf0f90630db84de723f5528630e8dae70b7bad55fa1daa913010a62b78d909d7b61233d38bd470257782c87540d6aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xa3ff0d5d45766938ea64ad80abe25bc4,7),(0x5e3d72a21ab7ae15,6),(0x34a07ec9,5),(0x8a43,4),(0x0,2)]
private theorem l43ok : ready s43.shift 756 375 l43=true := by decide +kernel
private def r43 : List (ℕ×ℕ) := [(0x8c0e0e49ac224acd9454f9b2a41383141a73829e166aec5bb595a33c4f0bfa1530d3c2f178f084993864aafbc1c1e021b6db6db6db6db6db6db6db6db6db6f5,9),(0xb637a4f642b8c2f07ba865d8fd26fdb8b516ae0ab079f1a498fc9953b428021b,8),(0x980edbc,5),(0x0,1)]
private theorem r43ok : ready (9*s43.shift+1) 802 402 r43=true := by decide +kernel
theorem slopes43 : HeavyLockSignedTrace.prod (first s43) 756=3^375 ∧ HeavyLockSignedTrace.prod (second s43) 802=3^402 := ⟨(landed l43ok).2,(landed r43ok).2⟩
theorem good43 : Valid s43 ∧ Unequal s43 := sound (by decide +kernel) l43ok r43ok
def s44 : Seed := ⟨true,120,397936,2125764,8296544740856972918667229491047700759,10158621773473775335379169272721134144173597358,679,782⟩
private def l44 : List (ℕ×ℕ) := [(0x3f8b6317d1890b17bf46bc572a03fa1b979c54d0f588b2867802b59b00eb1a9a0ba9d85dcfcda45f454536d450beab9d6aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x544abedc849efd89c47d820450061660,7),(0x266f924f,5),(0x1,2),(0x0,1),(0x0,0)]
private theorem l44ok : ready s44.shift 679 332 l44=true := by decide +kernel
private def r44 : List (ℕ×ℕ) := [(0x681372e99e188be3499c0ec3ae13974ebb820942286b5b9aa2c9025383ce39933bee0aabd80aec183fc6665ea7d0ad121b6db6db6db6db6db6db6db6db6db6f5,9),(0xc0a3ae02b9ab296c87e9f361a3b1d7f256ab241ff28ce0f41d5d2e401a8a1ba,8),(0x29,3),(0x2,2),(0x0,1)]
private theorem r44ok : ready (9*s44.shift+1) 782 395 r44=true := by decide +kernel
theorem slopes44 : HeavyLockSignedTrace.prod (first s44) 679=3^332 ∧ HeavyLockSignedTrace.prod (second s44) 782=3^395 := ⟨(landed l44ok).2,(landed r44ok).2⟩
theorem good44 : Valid s44 ∧ Unequal s44 := sound (by decide +kernel) l44ok r44ok
def s45 : Seed := ⟨true,120,59524,236196,72234382053576383905144615054997745484,9827407931631279881967093598577422555552899758,633,652⟩
private def l45 : List (ℕ×ℕ) := [(0x73cc721428c0c832f6d90e9aff6cc941075428091c4f643653f41f707ea8877c29a13623a8a2fad2fabc6ac439671edf6aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x74083b5480275324,6),(0x16ed9885,5),(0x993e,4),(0x4,3),(0x0,0)]
private theorem l45ok : ready s45.shift 633 303 l45=true := by decide +kernel
private def r45 : List (ℕ×ℕ) := [(0x1b830d2c003e0e18210bf7bb344645b95f7a2b1328129530f17ca058bf23f5c02b066d48ad3a75d05ac32c8633901b6db6db6db6db6db6db6db6db6db6f5,9),(0x66d119786d6f5cf86b4d0a02a7279b0,7),(0x82,3),(0x0,2)]
private theorem r45ok : ready (9*s45.shift+1) 652 313 r45=true := by decide +kernel
theorem slopes45 : HeavyLockSignedTrace.prod (first s45) 633=3^303 ∧ HeavyLockSignedTrace.prod (second s45) 652=3^313 := ⟨(landed l45ok).2,(landed r45ok).2⟩
theorem good45 : Valid s45 ∧ Unequal s45 := sound (by decide +kernel) l45ok r45ok
def s46 : Seed := ⟨true,120,5472,26244,43991399575702101338984946969793662851,664997927307682145783224866206552575405154990,618,767⟩
private def l46 : List (ℕ×ℕ) := [(0x6eb0f6d3400aa2666abb3915687a864d216e574b14b3793d2f92b17895c14131fdc970c4298be2e3f1d5e85cf0c2d9266aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x6a4ad7683a092433,6),(0x852d90e1,5),(0x20,3),(0x0,1)]
private theorem l46ok : ready s46.shift 618 296 l46=true := by decide +kernel
private def r46 : List (ℕ×ℕ) := [(0x4a6dedc31d2424d58ac3e159609bbe428e644f9119e05f7b9a648cf2919e55e3db5b020ae16c1e1452e88f784cf27c171b6db6db6db6db6db6db6db6db6db6f5,9),(0x3a7eebc50624b06146d59824810e277a,7),(0x6088af9b32d8cde0,6),(0xfeb356b1,5),(0xb114,4),(0x34,3),(0x1,2),(0x0,1),(0x0,0)]
private theorem r46ok : ready (9*s46.shift+1) 767 388 r46=true := by decide +kernel
theorem slopes46 : HeavyLockSignedTrace.prod (first s46) 618=3^296 ∧ HeavyLockSignedTrace.prod (second s46) 767=3^388 := ⟨(landed l46ok).2,(landed r46ok).2⟩
theorem good46 : Valid s46 ∧ Unequal s46 := sound (by decide +kernel) l46ok r46ok
def s47 : Seed := ⟨true,120,850188,1062882,16342454040011820738074010890793615452,10005177735334566172641934565930015756929426094,698,782⟩
private def l47 : List (ℕ×ℕ) := [(0xbc86b5b93fe8dce028440a1202603771cf52c48a42f0fd1f091994bbfcb60fe141b42722634a9c178bde70ad9a619122eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x7fcf97834e3b21aab0ac29bbde5d799,7),(0xe7d259cb,5),(0xa534,4),(0x9,3),(0x0,1)]
private theorem l47ok : ready s47.shift 698 344 l47=true := by decide +kernel
private def r47 : List (ℕ×ℕ) := [(0x62c349a9c094702a18f2c73fce2fb0f2d3532321112670ec1f4f511df2740617c0002462c448f3ff193712f59499e8f19b6db6db6db6db6db6db6db6db6db6f5,9),(0x37cc186903fc6838cee9b04c63334a74ffe8806423431f207cb8b0bb7efe5ae5,8),(0x93,3),(0x0,2),(0x0,1)]
private theorem r47ok : ready (9*s47.shift+1) 782 395 r47=true := by decide +kernel
theorem slopes47 : HeavyLockSignedTrace.prod (first s47) 698=3^344 ∧ HeavyLockSignedTrace.prod (second s47) 782=3^395 := ⟨(landed l47ok).2,(landed r47ok).2⟩
theorem good47 : Valid s47 ∧ Unequal s47 := sound (by decide +kernel) l47ok r47ok
def s48 : Seed := ⟨true,120,73219420,86093442,32520869094453145305550008002936840132,1612704128931587166958622529849818117084771476142,672,802⟩
private def l48 : List (ℕ×ℕ) := [(0x5a834f4e1f5fe75316b17e846b501353ac63767d41b65a85480de600c5adbd6d390da26a08c27e2f02deaccb8548f026eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xcaee0507f30cc75d7442878a00bd11d,7),(0x8b542c7,5)]
private theorem l48ok : ready s48.shift 672 323 l48=true := by decide +kernel
private def r48 : List (ℕ×ℕ) := [(0xb27c3358fa6968b854959729f5069f2004b4589f0b76ef04bd3aff39e943e00bd01368ad9f3b9ec3d0874ec1c543cb159b6db6db6db6db6db6db6db6db6db6f5,9),(0xc92a8125670faa3a8ab351e0f3383365ad5e754840244036c5f9062ba692211d,8),(0x20ca075c,5),(0x0,1)]
private theorem r48ok : ready (9*s48.shift+1) 802 403 r48=true := by decide +kernel
theorem slopes48 : HeavyLockSignedTrace.prod (first s48) 672=3^323 ∧ HeavyLockSignedTrace.prod (second s48) 802=3^403 := ⟨(landed l48ok).2,(landed r48ok).2⟩
theorem good48 : Valid s48 ∧ Unequal s48 := sound (by decide +kernel) l48ok r48ok
def s49 : Seed := ⟨true,120,19668760,28697814,116868639359139621534393584903452710246,1931831697462720801882866900555036449775577686702,685,769⟩
private def l49 : List (ℕ×ℕ) := [(0xeafac896924fee383b633b77c0cdb926460e722289cb646a9d980784f477d4faea889c8221cd91cc6157f4529e6a8171eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xa068b808592930fb3bdfd007082438ce,7),(0x76de5b1,5),(0x4c,3),(0x0,2),(0x0,0)]
private theorem l49ok : ready s49.shift 685 331 l49=true := by decide +kernel
private def r49 : List (ℕ×ℕ) := [(0x512d6da4a1f74a20b1622e40a1bf4642044b8328ecba41cc6dc8c38aff6051e5679b19e176c98f6402a711adb5f6e4709b6db6db6db6db6db6db6db6db6db6f5,9),(0x4993f0d0ec206165dc903ac0dc61e9b4281904a44406fcfbd663fc521b55f0f,8),(0x0,0)]
private theorem r49ok : ready (9*s49.shift+1) 769 382 r49=true := by decide +kernel
theorem slopes49 : HeavyLockSignedTrace.prod (first s49) 685=3^331 ∧ HeavyLockSignedTrace.prod (second s49) 769=3^382 := ⟨(landed l49ok).2,(landed r49ok).2⟩
theorem good49 : Valid s49 ∧ Unequal s49 := sound (by decide +kernel) l49ok r49ok
def s50 : Seed := ⟨true,120,2033812,4251528,5384509107249025501622752176072648216,13186017351777159298289189556653065299325575854,654,784⟩
private def l50 : List (ℕ×ℕ) := [(0x11889a934faa2ee96b3f9414eae654d7ec32ccd49360eb25206914b13e88fa9335946c6344de90a44a3269b983cbc3596aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xb284fb773d88460a8c3ca41c99e34fbe,7),(0xc,3),(0x2,2),(0x0,1)]
private theorem l50ok : ready s50.shift 654 316 l50=true := by decide +kernel
private def r50 : List (ℕ×ℕ) := [(0x83b0d058a91bee8fbf7a203aceed1f0fbf7626d33e84a67f9eab2033548c5c9384287eaf6d2b2d709a0768a88664590e1b6db6db6db6db6db6db6db6db6db6f5,9),(0x3b4e06b7c4b3ca958d5561a24416538a5c658fc0ac8ee4343d92210c809f93e2,8),(0x260,4)]
private theorem r50ok : ready (9*s50.shift+1) 784 396 r50=true := by decide +kernel
theorem slopes50 : HeavyLockSignedTrace.prod (first s50) 654=3^316 ∧ HeavyLockSignedTrace.prod (second s50) 784=3^396 := ⟨(landed l50ok).2,(landed r50ok).2⟩
theorem good50 : Valid s50 ∧ Unequal s50 := sound (by decide +kernel) l50ok r50ok
def s51 : Seed := ⟨true,120,194088,354294,96239571303655251922175772331967899998,19639931141063366682920837615567367453137658542,607,802⟩
private def l51 : List (ℕ×ℕ) := [(0xcb21120b28e2250c47b5014af3fbfa07852e849a993d59d42a003a7189b731fd42f3aed4de0d6d8f34630e53889b17056aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x28b81916fb09d0bc,6),(0x3908,4),(0x5a,3),(0x4,2),(0x0,1),(0x0,0)]
private theorem l51ok : ready s51.shift 607 286 l51=true := by decide +kernel
private def r51 : List (ℕ×ℕ) := [(0x3288ac22a31c38b80e83207070ccb287a9bb1e94ef1f0a51f653847cf0f235d04bd8578aaa498ba6ab8940dba4f76bea1b6db6db6db6db6db6db6db6db6db6f5,9),(0xb8bfb8fe3770cd14402e124e4349012dd9862b14fdc96a358fdef0fba9a99591,8),(0x9a5824c,5),(0x0,1)]
private theorem r51ok : ready (9*s51.shift+1) 802 407 r51=true := by decide +kernel
theorem slopes51 : HeavyLockSignedTrace.prod (first s51) 607=3^286 ∧ HeavyLockSignedTrace.prod (second s51) 802=3^407 := ⟨(landed l51ok).2,(landed r51ok).2⟩
theorem good51 : Valid s51 ∧ Unequal s51 := sound (by decide +kernel) l51ok r51ok
def s52 : Seed := ⟨true,120,406956,1062882,115128344788482564444771485392670856108,70483878930511828835820061019788484091672748718,639,742⟩
private def l52 : List (ℕ×ℕ) := [(0x386b2652adfc3b3d3b24ef4a035dbc641362a1fc4548d0205055c9141dae36643a3bd21243e882f92906b13e1528f5dfeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xff191ad7e4c77cc0,6),(0x320c0150,5),(0x6f98,4),(0x26,3),(0x1,2),(0x0,1),(0x0,0)]
private theorem l52ok : ready s52.shift 639 305 l52=true := by decide +kernel
private def r52 : List (ℕ×ℕ) := [(0xafec55b8954a11bcc1fd6ee327cc9c1d9ea703084140aa5da368dbd9e93b4e4951229e482c70f192aa5a008ec4c093229b6db6db6db6db6db6db6db6db6db6f5,9),(0x9abceb50072d22b9be3225a494fbc406,7),(0x7f527f26c531478,6),(0x290e22b0,5),(0x2,2),(0x0,1)]
private theorem r52ok : ready (9*s52.shift+1) 742 368 r52=true := by decide +kernel
theorem slopes52 : HeavyLockSignedTrace.prod (first s52) 639=3^305 ∧ HeavyLockSignedTrace.prod (second s52) 742=3^368 := ⟨(landed l52ok).2,(landed r52ok).2⟩
theorem good52 : Valid s52 ∧ Unequal s52 := sound (by decide +kernel) l52ok r52ok
def s53 : Seed := ⟨true,120,244846,1062882,77289031215168375984415294952756732445,47317893163799382030566763377266165225552306862,621,762⟩
private def l53 : List (ℕ×ℕ) := [(0x52f204f00d2039892aa0a80b1b526aeee2249fbb893d81eead0b5248fa497c7d89d6934a4f94a2f64a7f96069814b9f16aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x3de10690c21867d5,6),(0x9bc2268b,5),(0x49,3),(0x0,2),(0x0,0)]
private theorem l53ok : ready s53.shift 621 294 l53=true := by decide +kernel
private def r53 : List (ℕ×ℕ) := [(0xb3682286a0e9a829742c20ca98184a9c317f3ed9509097dbb2d38163c27c52bcd9818fa79f17969f4eb98ec7270cfdf61b6db6db6db6db6db6db6db6db6db6f5,9),(0xb087b54eea5fac85409475870834c518,7),(0x60cbef0d0812109a,6),(0x52da7e1,5),(0xd591,4),(0x22,3),(0x0,1)]
private theorem r53ok : ready (9*s53.shift+1) 762 381 r53=true := by decide +kernel
theorem slopes53 : HeavyLockSignedTrace.prod (first s53) 621=3^294 ∧ HeavyLockSignedTrace.prod (second s53) 762=3^381 := ⟨(landed l53ok).2,(landed r53ok).2⟩
theorem good53 : Valid s53 ∧ Unequal s53 := sound (by decide +kernel) l53ok r53ok
def s54 : Seed := ⟨true,120,15750882,28697814,9309785218310900889706339701626844245,153890199115220521673410781593787139955716219566,732,816⟩
private def l54 : List (ℕ×ℕ) := [(0x2deadd8e685e65466b6c7c626e6614787656f3dadc27c845a8176907cd9632c228ed0b3d5723d3db261fd364271c14f26aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x6f4141d5c9c0049d1f3579fa839454e9,7),(0x177a52467c0c4be,6),(0x47b1,4),(0x8b,3),(0x0,2)]
private theorem l54ok : ready s54.shift 732 363 l54=true := by decide +kernel
private def r54 : List (ℕ×ℕ) := [(0x4440249ad5f64bf0b85fbd617e807ffa5e1c51148fbd885da3fd3362271e011e42d38503e32959ed539c103a5b6360bb1b6db6db6db6db6db6db6db6db6db6f5,9),(0xdd6ba54d1fda234c98206b21124aac1c4649d1ea11054766c393977bc54f16d4,8),(0x7b1564c3,5),(0x8b4,4)]
private theorem r54ok : ready (9*s54.shift+1) 816 414 r54=true := by decide +kernel
theorem slopes54 : HeavyLockSignedTrace.prod (first s54) 732=3^363 ∧ HeavyLockSignedTrace.prod (second s54) 816=3^414 := ⟨(landed l54ok).2,(landed r54ok).2⟩
theorem good54 : Valid s54 ∧ Unequal s54 := sound (by decide +kernel) l54ok r54ok
def s55 : Seed := ⟨true,120,27908732,38263752,19235147782471329639339960546361338685,423941140472735752951653327764594745102491935406,789,873⟩
private def l55 : List (ℕ×ℕ) := [(0xf208c235b47e347f90e35b1815034e3f4f714f2f3680d13d2cfc7e95d350500c6c7c75ccbd7cdc2dba9b8292a7e5a7546aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xc00a678a5f9f03e2009b8de4fcd1241af7cee85e825dd7a39b0ce7f00f4b1369,8),(0x499b,4),(0x0,2),(0x0,0)]
private theorem l55ok : ready s55.shift 789 398 l55=true := by decide +kernel
private def r55 : List (ℕ×ℕ) := [(0xa187abfe2f9eb368f19aa9a34ae0647474ec76d2e274f666f56cdae6e49c477495ce25bc20872a42bda2a7d92a48f5511b6db6db6db6db6db6db6db6db6db6f5,9),(0xaa30af5a734e1538c85ceed44d649d826bbb4cf142f6aa1f508c1a6c905f2245,8),(0x473f0721bd62d408,6),(0x22a4682e,5),(0x6,3),(0x0,0)]
private theorem r55ok : ready (9*s55.shift+1) 873 449 r55=true := by decide +kernel
theorem slopes55 : HeavyLockSignedTrace.prod (first s55) 789=3^398 ∧ HeavyLockSignedTrace.prod (second s55) 873=3^449 := ⟨(landed l55ok).2,(landed r55ok).2⟩
theorem good55 : Valid s55 ∧ Unequal s55 := sound (by decide +kernel) l55ok r55ok
def s56 : Seed := ⟨true,120,5881644,19131876,23068087875754998520742506007085064710,254209418954523669933520734445520589779221045934,709,774⟩
private def l56 : List (ℕ×ℕ) := [(0x7f5eea986d9895b009a316dfb992f6a8523d886dfbeb727ec59d575b6fd541cc846ccf83ca9a86e7b2497f55604047d3eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xc51b0d222f0cd5aa41186f570c96984,7),(0x499bf0701813a400,6),(0x0,2),(0x0,0)]
private theorem l56ok : ready s56.shift 709 348 l56=true := by decide +kernel
private def r56 : List (ℕ×ℕ) := [(0x450f41c93abb44f4032af74d747b1f81dd8edc463dd6f2229725852636ee4005641587f21e434d7f56161398fff2701e9b6db6db6db6db6db6db6db6db6db6f5,9),(0x9a10b568c479029b381e54ead8437bf813508de046e522120748f1a3a449c91a,8),(0x0,2),(0x0,1)]
private theorem r56ok : ready (9*s56.shift+1) 774 387 r56=true := by decide +kernel
theorem slopes56 : HeavyLockSignedTrace.prod (first s56) 709=3^348 ∧ HeavyLockSignedTrace.prod (second s56) 774=3^387 := ⟨(landed l56ok).2,(landed r56ok).2⟩
theorem good56 : Valid s56 ∧ Unequal s56 := sound (by decide +kernel) l56ok r56ok
def s57 : Seed := ⟨true,120,2366238404,3099363912,29763385145515017509876519109544244334,53134595607724481620315806856876688056556449653422,685,807⟩
private def l57 : List (ℕ×ℕ) := [(0xf04448252e9206d88cff9a6da3482800c57022ced63c45baaf9e08d09ec4202a03e7291e62799792c762cc47c4ba4ff26aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x718f5d69b8f72d874a635baeb22a7a6e,7),(0x503ae605,5),(0x6,3),(0x1,2),(0x0,0)]
private theorem l57ok : ready s57.shift 685 328 l57=true := by decide +kernel
private def r57 : List (ℕ×ℕ) := [(0xc4a2f8e6b4b23c1b79e745cc8a21baa5032c75893ef819c96745481a0de6cc6147d9a0a1d62215c871f984f909cda5bb1b6db6db6db6db6db6db6db6db6db6f5,9),(0x233051070529f082d93c9396a9d12672a683a742751b3eaf0c954ebdc2353937,8),(0x5a3d8891,5),(0x4,2),(0x0,1),(0x0,0)]
private theorem r57ok : ready (9*s57.shift+1) 807 403 r57=true := by decide +kernel
theorem slopes57 : HeavyLockSignedTrace.prod (first s57) 685=3^328 ∧ HeavyLockSignedTrace.prod (second s57) 807=3^403 := ⟨(landed l57ok).2,(landed r57ok).2⟩
theorem good57 : Valid s57 ∧ Unequal s57 := sound (by decide +kernel) l57ok r57ok
def s58 : Seed := ⟨true,120,644369564,3099363912,12557267200076939821732794384804228433,22417655496917616522359617664550796870809680831150,801,885⟩
private def l58 : List (ℕ×ℕ) := [(0xae551a17d10ec8133f83e832c80cf5b6024d8cea766f7d17f4de69be23bd6aac3fa83a20ffa381cf781ec11a526ce2d36aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x8db8c8b4fddc34302c833700f5749fe9cab63df843f0085107c556571505f8d9,8),(0x1168f4d1,5),(0x0,0)]
private theorem l58ok : ready s58.shift 801 402 l58=true := by decide +kernel
private def r58 : List (ℕ×ℕ) := [(0x83ef65d10614cb007c0a46dbb8e86e92bd61a125ef1c4e40b17e9e36750f39f7c0313c162dc57dcb838fe1503856ba341b6db6db6db6db6db6db6db6db6db6f5,9),(0xc4678be70723db008592a09407ef9e4dd67c81fc3d58ee32494a5497b77292ac,8),(0xca8acb228bb7b932,6),(0x62acd891,5),(0x168f,4),(0x1,2),(0x0,0)]
private theorem r58ok : ready (9*s58.shift+1) 885 453 r58=true := by decide +kernel
theorem slopes58 : HeavyLockSignedTrace.prod (first s58) 801=3^402 ∧ HeavyLockSignedTrace.prod (second s58) 885=3^453 := ⟨(landed l58ok).2,(landed r58ok).2⟩
theorem good58 : Valid s58 ∧ Unequal s58 := sound (by decide +kernel) l58ok r58ok
def s59 : Seed := ⟨true,120,1677490868,9298091736,12899583705726761774058111078994779476,69086311287585557486636402961045927685206059213486,641,912⟩
private def l59 : List (ℕ×ℕ) := [(0x25a2f520781e994168345141a2e9e36acde00c20df623b8b805fd1a032c8cf36dd3322d6c569b9eddc80971b95541f056aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x1065082f08ce8be24f01ea25d307097b,7),(0x0,0)]
private theorem l59ok : ready s59.shift 641 300 l59=true := by decide +kernel
private def r59 : List (ℕ×ℕ) := [(0xcbc13dcb51f718556dfee083cd9e77b09f0d2e647f12ceaa34a49eca68f1376444dd4c0a0e5c3bd0be81c45b748213ea1b6db6db6db6db6db6db6db6db6db6f5,9),(0xb807147ae77f0c2f5d10e9a45ff79cb9bea18c0b108b824ca3233d31419fd8d8,8),(0x1b51785ef12990781a66eb748e500f5,7),(0x8b5,4)]
private theorem r59ok : ready (9*s59.shift+1) 912 469 r59=true := by decide +kernel
theorem slopes59 : HeavyLockSignedTrace.prod (first s59) 641=3^300 ∧ HeavyLockSignedTrace.prod (second s59) 912=3^469 := ⟨(landed l59ok).2,(landed r59ok).2⟩
theorem good59 : Valid s59 ∧ Unequal s59 := sound (by decide +kernel) l59ok r59ok
def s60 : Seed := ⟨true,120,4776854780,9298091736,6474981726099668388356376954306447359,34678065069042245080771315496680873610185000575662,770,808⟩
private def l60 : List (ℕ×ℕ) := [(0x3a6b28e802039962949c784c3e9487e6f5f4d7dc67917e82a204d91314c8f3a739100a0a7dfbe99f99fa96e46a7449866aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x980ed3e6d28f5d65ea0cb9277cc827a77f27c0012e72bcac3a9ae23fa432ce6,8),(0x0,1)]
private theorem l60ok : ready s60.shift 770 382 l60=true := by decide +kernel
private def r60 : List (ℕ×ℕ) := [(0xf8ccbe8e721ba74a4b4a5035f97750fe85da51ec0946039a2407a7bc02e84272342e6e911ca0c8a6363c9f894ad3daf71b6db6db6db6db6db6db6db6db6db6f5,9),(0xc4874194f86b8388ba319b94a8b0a79261e9068840a3f312d11afa6befe15b0a,8),(0xa4a525ea,5),(0x8,3)]
private theorem r60ok : ready (9*s60.shift+1) 808 404 r60=true := by decide +kernel
theorem slopes60 : HeavyLockSignedTrace.prod (first s60) 770=3^382 ∧ HeavyLockSignedTrace.prod (second s60) 808=3^404 := ⟨(landed l60ok).2,(landed r60ok).2⟩
theorem good60 : Valid s60 ∧ Unequal s60 := sound (by decide +kernel) l60ok r60ok
def s61 : Seed := ⟨true,120,2710612172,3099363912,10674194206048309001785734382740406951,19055930291657637724085442452515130668077738320558,674,804⟩
private def l61 : List (ℕ×ℕ) := [(0xf3780351d5f18f4801d0d2be67313ab950715901a440be2527265c7682218cdc643c392f27f1558cbded5457beb0260eeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x80e446f83999e98d8417fe1b53279392,7),(0x2292861c,5),(0x0,1)]
private theorem l61ok : ready s61.shift 674 322 l61=true := by decide +kernel
private def r61 : List (ℕ×ℕ) := [(0xc22d4ce632f2fdebb409284dcdff49f5f3bcbc4b2413badaf6b8110935165a6ce398c3a891c025250c2ba2f0f700a3dd9b6db6db6db6db6db6db6db6db6db6f5,9),(0xd201ebc68f5eb32b864c03e9fc0c46e8169a8432e6427929a240ce80a541e27a,8),(0x26940a37,5),(0x0,2)]
private theorem r61ok : ready (9*s61.shift+1) 804 402 r61=true := by decide +kernel
theorem slopes61 : HeavyLockSignedTrace.prod (first s61) 674=3^322 ∧ HeavyLockSignedTrace.prod (second s61) 804=3^402 := ⟨(landed l61ok).2,(landed r61ok).2⟩
theorem good61 : Valid s61 ∧ Unequal s61 := sound (by decide +kernel) l61ok r61ok
def s62 : Seed := ⟨true,120,879076,1062882,51043615890987197555639713573229599624,31249924154175890599104067224273459824646120110,725,763⟩
private def l62 : List (ℕ×ℕ) := [(0x54ba1320f9cff5f3093e3d0cf200257908e97c8891ad62f2195f1f06ad5072e611af63dde17175f0b31fb86bad1cec626aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x42411a068927211235ae3c4e5cdfe73c,7),(0xe493d512afb78da2,6),(0x499b,4),(0x0,2),(0x0,0)]
private theorem l62ok : ready s62.shift 725 360 l62=true := by decide +kernel
private def r62 : List (ℕ×ℕ) := [(0x657d9f8c0f289281a5fef831b0c9dad299914014aba65a831b9357c4d8524bdfe5604ea1de3ed196f34d98569278c02b1b6db6db6db6db6db6db6db6db6db6f5,9),(0x3841258c77270526407e4e320f32fd20,7),(0x98041697f8ba9d97,6),(0x344a8e8b,5),(0xa30a,4),(0x45,3),(0x0,1),(0x0,0)]
private theorem r62ok : ready (9*s62.shift+1) 763 382 r62=true := by decide +kernel
theorem slopes62 : HeavyLockSignedTrace.prod (first s62) 725=3^360 ∧ HeavyLockSignedTrace.prod (second s62) 763=3^382 := ⟨(landed l62ok).2,(landed r62ok).2⟩
theorem good62 : Valid s62 ∧ Unequal s62 := sound (by decide +kernel) l62ok r62ok
def s63 : Seed := ⟨true,120,60496,236196,43896663402696726787538967006510811015,5972092594020493102258303018216220650620543662,618,767⟩
private def l63 : List (ℕ×ℕ) := [(0x4ad80b043e108d81ba99864d4ec2c18575fa0bf7265ecd00c9d879015fab67617e2942c3ccb230176e20ad8f22a39e6eeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xc750e3ca42993632,6),(0x337e0e0b,5),(0x9,3),(0x0,1)]
private theorem l63ok : ready s63.shift 618 294 l63=true := by decide +kernel
private def r63 : List (ℕ×ℕ) := [(0x77180ed4fbaf16a1c820eb363d9d0a3fe71b2047c463c37d1bbb9f8c830e441e0c2cce202c928ea684eb1d25892ec0fd9b6db6db6db6db6db6db6db6db6db6f5,9),(0x7e28a00f99740473d14491dd151add5b,7),(0xbb96867649dec38,6),(0xe56708e9,5),(0x1830,4),(0x83,3),(0x1,2),(0x0,1),(0x0,0)]
private theorem r63ok : ready (9*s63.shift+1) 767 386 r63=true := by decide +kernel
theorem slopes63 : HeavyLockSignedTrace.prod (first s63) 618=3^294 ∧ HeavyLockSignedTrace.prod (second s63) 767=3^386 := ⟨(landed l63ok).2,(landed r63ok).2⟩
theorem good63 : Valid s63 ∧ Unequal s63 := sound (by decide +kernel) l63ok r63ok
def s64 : Seed := ⟨true,120,437140,5668704,2371072868645744677957636277406998618,7741964306755357884816286807458525711406424750,677,742⟩
private def l64 : List (ℕ×ℕ) := [(0x85fb4df109cde9d56ab8b43dc3163480f922ecb3cb893016fc114176444fb06f66c1474673dbad5d52b9328f0e0737876aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xfd92bd40fcc4c33996f09116e0442afc,7),(0x14866940,5),(0x1,2),(0x0,0)]
private theorem l64ok : ready s64.shift 677 331 l64=true := by decide +kernel
private def r64 : List (ℕ×ℕ) := [(0xd6c8f4960d84e951f902e00c28272ec4abbc65b922d436310319158d06d1c899ee31e72a47e05d138e137649042f6e681b6db6db6db6db6db6db6db6db6db6f5,9),(0x4a4ce5b96b748c9ab1ee403eb65382c0,7),(0xb60b1ed85d567a36,6),(0x9337e0ce,5),(0x0,2),(0x0,1)]
private theorem r64ok : ready (9*s64.shift+1) 742 370 r64=true := by decide +kernel
theorem slopes64 : HeavyLockSignedTrace.prod (first s64) 677=3^331 ∧ HeavyLockSignedTrace.prod (second s64) 742=3^370 := ⟨(landed l64ok).2,(landed r64ok).2⟩
theorem good64 : Valid s64 ∧ Unequal s64 := sound (by decide +kernel) l64ok r64ok
def s65 : Seed := ⟨true,120,844084,1417176,2943298474748838508725482657530569540,2402595048528380138366329695745080432523174574,726,753⟩
private def l65 : List (ℕ×ℕ) := [(0x6910f5331ed731033f6545ec8670fc7ab1d21c67c62c4e08f94d6c8f6a87d691acf0baa0960f499e310865a661441dab6aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x46fd7474c6d2a9ee6fabbb8941eebeac,7),(0x66bf0c8198ad792,6),(0x2d59,4),(0x2,2),(0x0,1)]
private theorem l65ok : ready s65.shift 726 363 l65=true := by decide +kernel
private def r65 : List (ℕ×ℕ) := [(0x2f2ef74ee1e58c0306bf70ce9b65b76d0929644a4f1b609da605e1b6444a27f22a74a4315176d901f26cef1923c708dc1b6db6db6db6db6db6db6db6db6db6f5,9),(0x6357260249361aa93dc9cabb593e4124,7),(0x8438062e1d9b83c1,6),(0x9a73ed12,5),(0x4d2,4),(0x0,0)]
private theorem r65ok : ready (9*s65.shift+1) 753 378 r65=true := by decide +kernel
theorem slopes65 : HeavyLockSignedTrace.prod (first s65) 726=3^363 ∧ HeavyLockSignedTrace.prod (second s65) 753=3^378 := ⟨(landed l65ok).2,(landed r65ok).2⟩
theorem good65 : Valid s65 ∧ Unequal s65 := sound (by decide +kernel) l65ok r65ok
def s66 : Seed := ⟨true,120,2523500,3188646,27200200037760395755376544048108327556,49957522012572212093067875907546869505948869294,797,835⟩
private def l66 : List (ℕ×ℕ) := [(0x2bcbaaee51c2a6b2eb90e95c41f30c68b71f43425ea9e136830ae45bee5121fdcef31dcdf27341c7edaff7652cde06a56aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x93d5567119d385f5830f7324f01b6d28f6430a562a65ca3e363cb6e1c7302e48,8),(0x9be4,4),(0x49,3),(0x0,2),(0x0,0)]
private theorem l66ok : ready s66.shift 797 405 l66=true := by decide +kernel
private def r66 : List (ℕ×ℕ) := [(0xa3b44a5dc0c91ec77d67c72c83cba5319b9072ed87a6896bcb0bf559ef02706b1132f8f9319c665d6fd8a03c274030a1b6db6db6db6db6db6db6db6db6db6f5,9),(0xff5b6d0d71703ae14a56f221c06db448d6ceb92592ea84a870ccc22a855cff62,8),(0x45a30a355c30bf31,6),(0x0,1),(0x0,0)]
private theorem r66ok : ready (9*s66.shift+1) 835 427 r66=true := by decide +kernel
theorem slopes66 : HeavyLockSignedTrace.prod (first s66) 797=3^405 ∧ HeavyLockSignedTrace.prod (second s66) 835=3^427 := ⟨(landed l66ok).2,(landed r66ok).2⟩
theorem good66 : Valid s66 ∧ Unequal s66 := sound (by decide +kernel) l66ok r66ok
def s67 : Seed := ⟨true,120,476468,1062882,35422234926382998792656631309400419248,21686201800141717165096204185253326572549530286,726,753⟩
private def l67 : List (ℕ×ℕ) := [(0x3316c1a6fd3d7c489a15e8d12dd5cbdfcd1431e70a5e5b6970d61321a092f34de83151ad2ce17a63f837d44528354ea06aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xf635c2afd452d721163f11a335586722,7),(0xc55930f75ae95347,6),(0x2d1e,4),(0x2,2),(0x0,1)]
private theorem l67ok : ready s67.shift 726 361 l67=true := by decide +kernel
private def r67 : List (ℕ×ℕ) := [(0x425092b6a67985c2465bc901441832bd7ba624a71e93dd6edf5330434f0c2ec636f029a190bdeeb515291ad80d8a8cf51b6db6db6db6db6db6db6db6db6db6f5,9),(0xc4274a3318d94f870998370a71fe5b09,7),(0x327e481e3402ff5,6),(0xbe62c5b4,5),(0x499,4),(0x0,0)]
private theorem r67ok : ready (9*s67.shift+1) 753 376 r67=true := by decide +kernel
theorem slopes67 : HeavyLockSignedTrace.prod (first s67) 726=3^361 ∧ HeavyLockSignedTrace.prod (second s67) 753=3^376 := ⟨(landed l67ok).2,(landed r67ok).2⟩
theorem good67 : Valid s67 ∧ Unequal s67 := sound (by decide +kernel) l67ok r67ok
def s68 : Seed := ⟨true,120,559132,708588,29426036420653250403534989802697809046,12010139306056998948637469580084884226659279534,600,741⟩
private def l68 : List (ℕ×ℕ) := [(0xb72a9dfbb101299b0fa3e8592a888a4ba44364eee429ad44064051d00d74021e57f8e67766980413175ab5798c61ade06aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x3908388856f7d51f,6),(0x694d,4),(0x2,3)]
private theorem l68ok : ready s68.shift 600 282 l68=true := by decide +kernel
private def r68 : List (ℕ×ℕ) := [(0xca75804cc713f092190f913b154471e0405d547b29c0906398893224ea5aa20b71cb324fac7b26443342a44f76010cb51b6db6db6db6db6db6db6db6db6db6f5,9),(0xb37c6732f497a0bfdc0aa763894fd933,7),(0x19c9237ee5b9273c,6),(0x168f6225,5),(0x1,2),(0x0,0)]
private theorem r68ok : ready (9*s68.shift+1) 741 369 r68=true := by decide +kernel
theorem slopes68 : HeavyLockSignedTrace.prod (first s68) 600=3^282 ∧ HeavyLockSignedTrace.prod (second s68) 741=3^369 := ⟨(landed l68ok).2,(landed r68ok).2⟩
theorem good68 : Valid s68 ∧ Unequal s68 := sound (by decide +kernel) l68ok r68ok
def s69 : Seed := ⟨true,120,4575440,6377292,34092855809880107653354343474331112293,125233975649377112542200246415163908477060866734,578,681⟩
private def l69 : List (ℕ×ℕ) := [(0xa2aef608be7c134b2de94d3d39ace4600a9df1a4cc4311ee997a380806ec46a9d80692ce5c251898756bb200184c80626aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x20cb0ee96871e839,6),(0x0,1)]
private theorem l69ok : ready s69.shift 578 266 l69=true := by decide +kernel
private def r69 : List (ℕ×ℕ) := [(0xc61810145ae3b00484f1e33a1ac00f12f47f48425abdf07754830880453df74667e1c8755f02947edcfd2a0b5c3bc2b1b6db6db6db6db6db6db6db6db6db6f5,9),(0xc984024da80af654bf318b1dc2181c62,7),(0x68c09623,5),(0x11,3),(0x0,0)]
private theorem r69ok : ready (9*s69.shift+1) 681 329 r69=true := by decide +kernel
theorem slopes69 : HeavyLockSignedTrace.prod (first s69) 578=3^266 ∧ HeavyLockSignedTrace.prod (second s69) 681=3^329 := ⟨(landed l69ok).2,(landed r69ok).2⟩
theorem good69 : Valid s69 ∧ Unequal s69 := sound (by decide +kernel) l69ok r69ok
def s70 : Seed := ⟨true,120,88684,236196,39578039934909932212816515672801625654,5384548638988408136988524007851358397180895918,732,808⟩
private def l70 : List (ℕ×ℕ) := [(0xf373e9070b9ab2aa2549687e460232e994ed1b1b3a3fd3a230f3cf937ea8945caae7b009c7778cfffbdea7b98b264c016aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x27e3944fcaa82b59cd27e92d917acba8,7),(0x18c44f5a89c5aa8,6),(0x51c1,4),(0x20,3),(0x0,2)]
private theorem l70ok : ready s70.shift 732 366 l70=true := by decide +kernel
private def r70 : List (ℕ×ℕ) := [(0x642a07ae14b435db6aa89cc7c0d0fc6c6fc67eddd091320e51b45a8f7c14783bbf26e1be75429cd062e8b89681ab4da61b6db6db6db6db6db6db6db6db6db6f5,9),(0x19226e99db9c3cd03e588e052473595c4b5fd9867493b8214f69c6f06136935,8),(0xb5612631,5),(0x8,3)]
private theorem r70ok : ready (9*s70.shift+1) 808 412 r70=true := by decide +kernel
theorem slopes70 : HeavyLockSignedTrace.prod (first s70) 732=3^366 ∧ HeavyLockSignedTrace.prod (second s70) 808=3^412 := ⟨(landed l70ok).2,(landed r70ok).2⟩
theorem good70 : Valid s70 ∧ Unequal s70 := sound (by decide +kernel) l70ok r70ok
def s71 : Seed := ⟨true,120,300954,1062882,49069974653194215189638030236487956243,30041621452417751325615080939799624138530710190,698,820⟩
private def l71 : List (ℕ×ℕ) := [(0x9c67139b65c99f2e8184043245369303a7f6fa8e86f637c558bdaa4a655f8683ae86635b09ce90c34580d50aeb60fbaaeaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x8d63cc332eb548242abea03677d6e79a,7),(0x92702867,5),(0x337c,4),(0x9,3),(0x0,1)]
private theorem l71ok : ready s71.shift 698 343 l71=true := by decide +kernel
private def r71 : List (ℕ×ℕ) := [(0x3cc658f583ed2cad204a399020ee826ad5688a50285772ec5ee052865e567d85e2f68ed7e9849e3006aec1039471bbd99b6db6db6db6db6db6db6db6db6db6f5,9),(0x26875a972b2f9726936d49e81e39305d675be6e25cf49048ce7ba8f9260fa75b,8),(0x1a4b1a22,5),(0x8b50,4),(0x0,2)]
private theorem r71ok : ready (9*s71.shift+1) 820 418 r71=true := by decide +kernel
theorem slopes71 : HeavyLockSignedTrace.prod (first s71) 698=3^343 ∧ HeavyLockSignedTrace.prod (second s71) 820=3^418 := ⟨(landed l71ok).2,(landed r71ok).2⟩
theorem good71 : Valid s71 ∧ Unequal s71 := sound (by decide +kernel) l71ok r71ok
def s72 : Seed := ⟨true,120,537904,708588,39100886621950389693467082475646539349,15958897372612559653697924949457975693646193326,827,743⟩
private def l72 : List (ℕ×ℕ) := [(0xb70a4c869f723bb418f67eb143ee4406b83858eaba07f64e812ce8342bce4c3a3ad245365c8e8d3abe1556b2affeb8936aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xed46dbd2d0aff900fc720ba8d5e464f6961ca1f66d4cceeb08ce25bead5d5f0f,8),(0xcd708bd7,5),(0xab20,4),(0x45,3),(0x0,1),(0x0,0)]
private theorem l72ok : ready s72.shift 827 425 l72=true := by decide +kernel
private def r72 : List (ℕ×ℕ) := [(0xa5ea00454bbf72176b45c01b552e0ab8baf1d4704bc7b5dc24b48ce72ba10b427d5a7c814160ea7625c0f4c28f9af9f41b6db6db6db6db6db6db6db6db6db6f5,9),(0x158981c52bbc14bc63541209c5a5ee5b,7),(0x3e82638de437b121,6),(0x5ab00213,5),(0x4,2),(0x0,1),(0x0,0)]
private theorem r72ok : ready (9*s72.shift+1) 743 370 r72=true := by decide +kernel
theorem slopes72 : HeavyLockSignedTrace.prod (first s72) 827=3^425 ∧ HeavyLockSignedTrace.prod (second s72) 743=3^370 := ⟨(landed l72ok).2,(landed r72ok).2⟩
theorem good72 : Valid s72 ∧ Unequal s72 := sound (by decide +kernel) l72ok r72ok
def s73 : Seed := ⟨true,120,774100,2125764,21968994845648731043453508285988940544,26899717454821802360365000466720828662541673134,766,850⟩
private def l73 : List (ℕ×ℕ) := [(0x4b78fd2ad19519dd8d69dae172dda1d5b5fd658ee8d722a28c02f64cc72b0f6a11cf726e5da36d07b43aa45a4eb68790eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0xbce95c2843014f00fb1d1cd93554132e,7),(0x5610f02fdaaf34df,6),(0xd5109fdb,5),(0x442b,4),(0xc4,3),(0x0,2),(0x0,1)]
private theorem l73ok : ready s73.shift 766 386 l73=true := by decide +kernel
private def r73 : List (ℕ×ℕ) := [(0x2462ee3a1b5fe60d45c9ab900f02294de446d996a849b08e71eb63e7ae85fffc90c3f9f2e9104bfeadc86f6ae8192a0b9b6db6db6db6db6db6db6db6db6db6f5,9),(0x48a1ec064fc5ba48a976b583ca3ddf5ec32fae7bd22c6e656c70090007ce047,8),(0x7c089be848b71941,6),(0x933,4),(0x0,1)]
private theorem r73ok : ready (9*s73.shift+1) 850 437 r73=true := by decide +kernel
theorem slopes73 : HeavyLockSignedTrace.prod (first s73) 766=3^386 ∧ HeavyLockSignedTrace.prod (second s73) 850=3^437 := ⟨(landed l73ok).2,(landed r73ok).2⟩
theorem good73 : Valid s73 ∧ Unequal s73 := sound (by decide +kernel) l73ok r73ok
def s74 : Seed := ⟨true,120,550928,708588,1857092032437615571140830248856692477,757965962350601361978358247641074820804731566,634,802⟩
private def l74 : List (ℕ×ℕ) := [(0x3d46e06b9253104cc2c61482517fe032ba70f6909f5eeccc02b0efcdf35fefc72666c65860cf8d7059b534a1dc293ab9eaaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x45b9f1b1b3060a02,6),(0x5920f014,5),(0xd50b,4),(0x22,3),(0x0,1)]
private theorem l74ok : ready s74.shift 634 306 l74=true := by decide +kernel
private def r74 : List (ℕ×ℕ) := [(0x1572af0a38800f4efc1418a6d105fcfdf681c3a0bf0446f6468c017f62976901fa8caf7e5976f1d2eda87653bf4c2c289b6db6db6db6db6db6db6db6db6db6f5,9),(0xeaac019ece6154231d374423b9a58e53050b9c30c0fde0195ff3928d3b766385,8),(0x22d5862c,5),(0x0,1)]
private theorem r74ok : ready (9*s74.shift+1) 802 410 r74=true := by decide +kernel
theorem slopes74 : HeavyLockSignedTrace.prod (first s74) 634=3^306 ∧ HeavyLockSignedTrace.prod (second s74) 802=3^410 := ⟨(landed l74ok).2,(landed r74ok).2⟩
theorem good74 : Valid s74 ∧ Unequal s74 := sound (by decide +kernel) l74ok r74ok
def s75 : Seed := ⟨true,120,110264380372,66119763456,70530161221639183809320342531896364,2686140044057276249502623648450620960812725920430,798,855⟩
private def l75 : List (ℕ×ℕ) := [(0xa229d042db165fa57474527ab8a8bf7c07e9ae37dc55a55c60eedb501b5336000c33452d26195387cf8f59883771e7616aaaaaaaaaaaaaaaaaaaaaaaaaa897fa,9),(0x785f4b7d00e54782b852787fb6ac3fd09eae65f3026e8e655838e4f32eb678f4,8),(0x588b,4),(0x9a,3),(0x0,2),(0x0,1)]
private theorem l75ok : ready s75.shift 798 402 l75=true := by decide +kernel
private def r75 : List (ℕ×ℕ) := [(0xe093f7de63008bd2e750daaaeed8bd43198c0af42bae8245fea2008162c3d4fd535362d9a84e61c156fa7940433dde461b6db6db6db6db6db6db6db6db6db6f5,9),(0x151a1b2a725dee658d1c3e207932fb16e7533d0071afe12b5b43dcc0104e3b49,8),(0xc59d55a8dd46e946,6),(0x5ab0,4),(0x4,2),(0x0,1),(0x0,0)]
private theorem r75ok : ready (9*s75.shift+1) 855 436 r75=true := by decide +kernel
theorem slopes75 : HeavyLockSignedTrace.prod (first s75) 798=3^402 ∧ HeavyLockSignedTrace.prod (second s75) 855=3^436 := ⟨(landed l75ok).2,(landed r75ok).2⟩
theorem good75 : Valid s75 ∧ Unequal s75 := sound (by decide +kernel) l75ok r75ok
def rows : List Seed := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75]
theorem all_good {s : Seed} (mem : s∈rows) : Valid s ∧ Unequal s := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
#print axioms all_good
end CollatzConjecture.HeavyLockLowWords
