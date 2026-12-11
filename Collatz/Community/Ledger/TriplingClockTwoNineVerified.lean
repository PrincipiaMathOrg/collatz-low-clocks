import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
import Collatz.Community.Ledger.TriplingClockTwoNineKernelBatchMNQR
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalA
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalB
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalC
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalD
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalE
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalF
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalG
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalH
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalI
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalJ
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalK
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalL
import Collatz.Community.Ledger.TriplingClockTwoNineKernelIntervalP
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingClockTwoNineReduction

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def z0 : NCover := tree 0x5530ae614d5308e612cc2798434c939923
theorem z1 : gSafe mask 38 38 z0 2463 165888 = true := by decide +kernel
noncomputable def z2 : NCover := tree 0x98e7
theorem z3 : gSafe mask 38 38 z2 85407 331776 = true := by decide +kernel
noncomputable def z4 : NCover := tree 0xd416f3002e005e2df65bdcb7b96fb3826704e8bb197638bb197632ec6704cbad9757
theorem z5 : gSafe mask 38 38 z4 251295 5308416 = true := by decide +kernel
noncomputable def z6 : NCover := tree 0x54384e005ce0da708c383e005ce0d9c17
theorem z7 : gSafe mask 38 38 z6 2905503 21233664 = true := by decide +kernel
noncomputable def z8 : NCover := tree 0x2a9ca70e519c9f3936d2a71cce3b9c734e2fa71bc38d6719ce3197632eb716fb8e4bca717d0e359c6738c671bd38e69c7338eea9c7338ee71cd38be9c6f0e359c6738c61c93002e005e0e478017002ea717d38de1c6b38ce718d38e69c7738e754722ce439c8338fea71cd38ee71cd38be871ace339c6338de71ed4e39a71dce39a9c6f0e359c6738c6717e38b751c5738a6713ce259c47388670fce1d9c3738665d5c385e005ce0d9c2b
theorem z9 : gSafe mask 38 38 z8 13522335 21233664 = true := by decide +kernel
noncomputable def za : NCover := .two z6 z8
theorem zb : gSafe mask 38 38 za 2905503 10616832 = true := pair z7 z9
noncomputable def zc : NCover := tree 0x98a7
theorem zd : gSafe mask 38 38 zc 8213919 10616832 = true := by decide +kernel
noncomputable def ze : NCover := .two za zc
theorem zf : gSafe mask 38 38 ze 2905503 5308416 = true := pair zb zd
noncomputable def zg : NCover := .two z4 ze
theorem zh : gSafe mask 38 38 zg 251295 2654208 = true := pair z5 zf
noncomputable def zi : NCover := tree 0x15430c6005cc2fa72bce55a6dccdbb9867
theorem zj : gSafe mask 38 38 zi 1578399 2654208 = true := by decide +kernel
noncomputable def zk : NCover := .two zg zi
theorem zl : gSafe mask 38 38 zk 251295 1327104 = true := pair zh zj
noncomputable def zm : NCover := tree 0x14c57b175794c5ba98d743186000cc5fa98cb4c6798d3318e62ed31b6a72dd4397e000cc5f9cc34e659cc7397705bcc00b80172dee5bed53176aa98cf31a6632cc638630c00198bf31ae62dd4e5daa732ce63a730c397e000cc5f9cb731b7175b8bb197638bb197632ec6a9cbb4e5b9cb331b698b7531aea98cb4c6998cf318e18c3000662fcc5d98b3
theorem zn : gSafe mask 38 38 zm 914847 1327104 = true := by decide +kernel
noncomputable def zo : NCover := .two zk zm
theorem zp : gSafe mask 38 38 zo 251295 663552 = true := pair zl zn
noncomputable def zq : NCover := tree 0x98e3
theorem zr : gSafe mask 38 38 zq 583071 663552 = true := by decide +kernel
noncomputable def zs : NCover := .two zo zq
theorem zt : gSafe mask 38 38 zs 251295 331776 = true := pair zp zr
noncomputable def zu : NCover := .two z2 zs
theorem zv : gSafe mask 38 38 zu 85407 165888 = true := pair z3 zt
noncomputable def zw : NCover := .two z0 zu
theorem zx : gSafe mask 38 38 zw 2463 82944 = true := pair z1 zv
noncomputable def zy : NCover := tree 0x298f74399e005cdcd98f3
theorem zz : gSafe mask 38 38 zy 43935 82944 = true := by decide +kernel
noncomputable def z10 : NCover := .two zw zy
theorem z11 : gSafe mask 38 38 z10 2463 41472 = true := pair zx zz
noncomputable def z12 : NCover := tree 0x983f
theorem z13 : gSafe mask 38 38 z12 23199 41472 = true := by decide +kernel
noncomputable def z14 : NCover := .two z10 z12
theorem z15 : gSafe mask 38 38 z14 2463 20736 = true := pair z11 z13
noncomputable def z16 : NCover := tree 0x14c7daa641c3236005cc8b9913553206641cc81a642cc8798ff
theorem z17 : gSafe mask 38 38 z16 12831 20736 = true := by decide +kernel
noncomputable def z18 : NCover := .two z14 z16
theorem z19 : gSafe mask 38 38 z18 2463 10368 = true := pair z15 z17
noncomputable def z1a : NCover := tree 0x991f
theorem z1b : gSafe mask 38 38 z1a 7647 10368 = true := by decide +kernel
noncomputable def z1c : NCover := .two z18 z1a
theorem z1d : gSafe mask 38 38 z1c 2463 5184 = true := pair z19 z1b
noncomputable def z1e : NCover := tree 0xa659d4e69a9c03380e6ffd532fe734e8e699cd3a39a65bece699cd339a6734ea39a6734cbb19cd339a6734ce699983
theorem z1f : gSafe mask 38 38 z1e 5055 10368 = true := by decide +kernel
noncomputable def z1g : NCover := tree 0xaa66be39af1cd339a6735ce69994b4c9fa64fd5327ea64fd327e993f342664fcc9f993f
theorem z1h : gSafe mask 38 38 z1g 10239 20736 = true := by decide +kernel
noncomputable def z1i : NCover := tree 0xd1cd3a39a6734cbb19cd339a6734ce69d1cd38b7d9cd339a6734ce699cd3
theorem z1j : gSafe mask 38 38 z1i 20607 82944 = true := by decide +kernel
noncomputable def z1k : NCover := tree 0x554d4ba734cd49995753536a6f0d376e9bbb377eb51cd38e69976339a6734ce699cd38e69d16fb39a6734ce699cd339a6734d37a69be34deb86f7c00b9bdb37ce734da39a6734e8e6996fb39a6734ce69c734e8bb19cd339a6734ce699cd339a69befa8e69b1cd339a6737e39b6734ce699cd339a6734ce69c734ce69d1cd339a65d8ce699cd3
theorem z1l : gSafe mask 38 38 z1k 62079 82944 = true := by decide +kernel
noncomputable def z1m : NCover := .two z1i z1k
theorem z1n : gSafe mask 38 38 z1m 20607 41472 = true := pair z1j z1l
noncomputable def z1o : NCover := tree 0x9963
theorem z1p : gSafe mask 38 38 z1o 41343 41472 = true := by decide +kernel
noncomputable def z1q : NCover := .two z1m z1o
theorem z1r : gSafe mask 38 38 z1q 20607 20736 = true := pair z1n z1p
noncomputable def z1s : NCover := .two z1g z1q
theorem z1t : gSafe mask 38 38 z1s 10239 10368 = true := pair z1h z1r
noncomputable def z1u : NCover := .two z1e z1s
theorem z1v : gSafe mask 38 38 z1u 5055 5184 = true := pair z1f z1t
noncomputable def z1w : NCover := .two z1c z1u
theorem z1x : gSafe mask 38 38 z1w 2463 2592 = true := pair z1d z1v
noncomputable def z1y : NCover := tree 0x55307f46e8cdc99b9354c7986e7c00b9b9b31ef1b933727124f37266e4e37266e4ea37266e4cdcb9b9337266e4cdc9a16d7002e005cc7d991f
theorem z1z : gSafe mask 38 38 z1y 735 5184 = true := by decide +kernel
noncomputable def z20 : NCover := tree 0x15533cea9a074d05a683cd05a67dcdd3a19f3002e67bccf5aa99cb4338666fccdda66dc2dae005c00b99cb4ce999cf4cf1a99df33b6676ccd7994b
theorem z21 : gSafe mask 38 38 z20 3327 41472 = true := by decide +kernel
noncomputable def z22 : NCover := tree 0x993f
theorem z23 : gSafe mask 38 38 z22 24063 82944 = true := by decide +kernel
noncomputable def z24 : NCover := tree 0x993f
theorem z25 : gSafe mask 38 38 z24 65535 10616832 = true := by decide +kernel
noncomputable def z26 : NCover := tree 0x993f
theorem z27 : gSafe mask 38 38 z26 5373951 21233664 = true := by decide +kernel
noncomputable def z28 : NCover := tree 0x993f
theorem z29 : gSafe mask 38 38 z28 15990783 42467328 = true := by decide +kernel
noncomputable def z2a : NCover := tree 0x993f
theorem z2b : gSafe mask 38 38 z2a 37224447 84934656 = true := by decide +kernel
noncomputable def z2c : NCover := tree 0x993f
theorem z2d : gSafe mask 38 38 z2c 79691775 679477248 = true := by decide +kernel
noncomputable def z2e : NCover := tree 0x993f
theorem z2f : gSafe mask 38 38 z2e 419430399 2717908992 = true := by decide +kernel
noncomputable def z2g : NCover := tree 0x993f
theorem z2h : gSafe mask 38 38 z2g 1778384895 5435817984 = true := by decide +kernel
noncomputable def z2i : NCover := tree 0x993f
theorem z2j : gSafe mask 38 38 z2i 4496293887 10871635968 = true := by decide +kernel
noncomputable def z2k : NCover := tree 0x993f
theorem z2l : gSafe mask 38 38 z2k 9932111871 43486543872 = true := by decide +kernel
noncomputable def z2m : NCover := tree 0x993f
theorem z2n : gSafe mask 38 38 z2m 31675383807 86973087744 = true := by decide +kernel
noncomputable def z2o : NCover := tree 0x993f
theorem z2p : gSafe mask 38 38 z2o 75161927679 347892350976 = true := by decide +kernel
noncomputable def z2q : NCover := tree 0x993f
theorem z2r : gSafe mask 38 38 z2q 249108103167 1391569403904 = true := by decide +kernel
noncomputable def z2s : NCover := tree 0x993f
theorem z2t : gSafe mask 38 38 z2s 944892805119 2783138807808 = true := by decide +kernel
noncomputable def z2u : NCover := tree 0x993f
theorem z2v : gSafe mask 38 38 z2u 2336462209023 22265110462464 = true := by decide +kernel
noncomputable def z2w : NCover := tree 0x993f
theorem z2x : gSafe mask 38 38 z2w 13469017440255 44530220924928 = true := by decide +kernel
noncomputable def z2y : NCover := tree 0x993f
theorem z2z : gSafe mask 38 38 z2y 35734127902719 89060441849856 = true := by decide +kernel
noncomputable def z30 : NCover := tree 0x993f
theorem z31 : gSafe mask 38 38 z30 80264348827647 178120883699712 = true := by decide +kernel
noncomputable def z32 : NCover := tree 0x993f
theorem z33 : gSafe mask 38 38 z32 169324790677503 356241767399424 = true := by decide +kernel
noncomputable def z34 : NCover := tree 0x993f
theorem z35 : gSafe mask 38 38 z34 347445674377215 712483534798848 = true := by decide +kernel
noncomputable def z36 : NCover := tree 0x9b3f
theorem z37 : gSafe mask 38 38 z36 703687441776639 22799473113563136 = true := by decide +kernel
noncomputable def z38 : NCover := tree 0x9b3f
theorem z39 : gSafe mask 38 38 z38 12103423998558207 45598946227126272 = true := by decide +kernel
noncomputable def z3a : NCover := tree 0x9b3f
theorem z3b : gSafe mask 38 38 z3a 34902897112121343 182395784908505088 = true := by decide +kernel
noncomputable def z3c : NCover := tree 0x9b3f
theorem z3d : gSafe mask 38 38 z3c 126100789566373887 2918332558536081408 = true := by decide +kernel
noncomputable def z3e : NCover := tree 0x9b3f
theorem z3f : gSafe mask 38 38 z3e 1585267068834414591 23346660468288651264 = true := by decide +kernel
noncomputable def z3g : NCover := tree 0x9b3f
theorem z3h : gSafe mask 38 38 z3g 13258597302978740223 93386641873154605056 = true := by decide +kernel
noncomputable def z3i : NCover := tree 0x9b3f
theorem z3j : gSafe mask 38 38 z3i 59951918239556042751 747093134985236840448 = true := by decide +kernel
noncomputable def z3k : NCover := tree 0x9b3f
theorem z3l : gSafe mask 38 38 z3k 433498485732174462975 1494186269970473680896 = true := by decide +kernel
noncomputable def z3m : NCover := tree 0x9b3f
theorem z3n : gSafe mask 38 38 z3m 1180591620717411303423 191255842556220631154688 = true := by decide +kernel
noncomputable def z3o : NCover := tree 0x9b3f
theorem z3p : gSafe mask 38 38 z3o 96808512898827726880767 382511685112441262309376 = true := by decide +kernel
noncomputable def z3q : NCover := tree 0x9b3f
theorem z3r : gSafe mask 38 38 z3q 288064355455048358035455 765023370224882524618752 = true := by decide +kernel
noncomputable def z3s : NCover := tree 0x9b3f
theorem z3t : gSafe mask 38 38 z3s 670576040567489620344831 1530046740449765049237504 = true := by decide +kernel
noncomputable def z3u : NCover := tree 0xa9b3f553686a9b435368ea9b474da3aaaa6d1d368e9b474da3aa6d1d4da3a6d1d368ea6d1d368ea6d1d4da3a6d1d5368e9b47aa375e6ebc2dae005c00b9baf375e1bb3002e005cdd7c16d7002e005e0b758017002f124f249f124f249f124f249f124f3756493c92785b5c00b80170b6b8017002e6d1cda39b47368e6d1cda39b47368e6d1cda39b47368e6d1cda39b47368e6d0cda19b4336866d0cd9f9b3f
theorem z3v : gSafe mask 38 38 z3u 1435599410792372144963583 6120186961799060196950016 = true := by decide +kernel
noncomputable def z3w : NCover := tree 0x9b3f
theorem z3x : gSafe mask 38 38 z3w 4495692891691902243438591 6120186961799060196950016 = true := by decide +kernel
noncomputable def z3y : NCover := .two z3u z3w
theorem z3z : gSafe mask 38 38 z3y 1435599410792372144963583 3060093480899530098475008 = true := pair z3v z3x
noncomputable def z40 : NCover := tree 0x9b3f
theorem z41 : gSafe mask 38 38 z40 2965646151242137194201087 3060093480899530098475008 = true := by decide +kernel
noncomputable def z42 : NCover := .two z3y z40
theorem z43 : gSafe mask 38 38 z42 1435599410792372144963583 1530046740449765049237504 = true := pair z3z z41
noncomputable def z44 : NCover := .two z3s z42
theorem z45 : gSafe mask 38 38 z44 670576040567489620344831 765023370224882524618752 = true := pair z3t z43
noncomputable def z46 : NCover := .two z3q z44
theorem z47 : gSafe mask 38 38 z46 288064355455048358035455 382511685112441262309376 = true := pair z3r z45
noncomputable def z48 : NCover := .two z3o z46
theorem z49 : gSafe mask 38 38 z48 96808512898827726880767 191255842556220631154688 = true := pair z3p z47
noncomputable def z4a : NCover := .two z3m z48
theorem z4b : gSafe mask 38 38 z4a 1180591620717411303423 95627921278110315577344 = true := pair z3n z49
noncomputable def z4c : NCover := tree 0x9b3f
theorem z4d : gSafe mask 38 38 z4c 48994552259772569092095 95627921278110315577344 = true := by decide +kernel
noncomputable def z4e : NCover := .two z4a z4c
theorem z4f : gSafe mask 38 38 z4e 1180591620717411303423 47813960639055157788672 = true := pair z4b z4d
noncomputable def z4g : NCover := tree 0x9b3f
theorem z4h : gSafe mask 38 38 z4g 25087571940244990197759 47813960639055157788672 = true := by decide +kernel
noncomputable def z4i : NCover := .two z4e z4g
theorem z4j : gSafe mask 38 38 z4i 1180591620717411303423 23906980319527578894336 = true := pair z4f z4h
noncomputable def z4k : NCover := tree 0x9b3f
theorem z4l : gSafe mask 38 38 z4k 13134081780481200750591 23906980319527578894336 = true := by decide +kernel
noncomputable def z4m : NCover := .two z4i z4k
theorem z4n : gSafe mask 38 38 z4m 1180591620717411303423 11953490159763789447168 = true := pair z4j z4l
noncomputable def z4o : NCover := tree 0x9b3f
theorem z4p : gSafe mask 38 38 z4o 7157336700599306027007 11953490159763789447168 = true := by decide +kernel
noncomputable def z4q : NCover := .two z4m z4o
theorem z4r : gSafe mask 38 38 z4q 1180591620717411303423 5976745079881894723584 = true := pair z4n z4p
noncomputable def z4s : NCover := tree 0x9b3f
theorem z4t : gSafe mask 38 38 z4s 4168964160658358665215 5976745079881894723584 = true := by decide +kernel
noncomputable def z4u : NCover := .two z4q z4s
theorem z4v : gSafe mask 38 38 z4u 1180591620717411303423 2988372539940947361792 = true := pair z4r z4t
noncomputable def z4w : NCover := tree 0x9b3f
theorem z4x : gSafe mask 38 38 z4w 2674777890687884984319 2988372539940947361792 = true := by decide +kernel
noncomputable def z4y : NCover := .two z4u z4w
theorem z4z : gSafe mask 38 38 z4y 1180591620717411303423 1494186269970473680896 = true := pair z4v z4x
noncomputable def z50 : NCover := .two z3k z4y
theorem z51 : gSafe mask 38 38 z50 433498485732174462975 747093134985236840448 = true := pair z3l z4z
noncomputable def z52 : NCover := .two z3i z50
theorem z53 : gSafe mask 38 38 z52 59951918239556042751 373546567492618420224 = true := pair z3j z51
noncomputable def z54 : NCover := tree 0x9b3f
theorem z55 : gSafe mask 38 38 z54 246725201985865252863 373546567492618420224 = true := by decide +kernel
noncomputable def z56 : NCover := .two z52 z54
theorem z57 : gSafe mask 38 38 z56 59951918239556042751 186773283746309210112 = true := pair z53 z55
noncomputable def z58 : NCover := tree 0x9b3f
theorem z59 : gSafe mask 38 38 z58 153338560112710647807 186773283746309210112 = true := by decide +kernel
noncomputable def z5a : NCover := .two z56 z58
theorem z5b : gSafe mask 38 38 z5a 59951918239556042751 93386641873154605056 = true := pair z57 z59
noncomputable def z5c : NCover := .two z3g z5a
theorem z5d : gSafe mask 38 38 z5c 13258597302978740223 46693320936577302528 = true := pair z3h z5b
noncomputable def z5e : NCover := tree 0x9b3f
theorem z5f : gSafe mask 38 38 z5e 36605257771267391487 46693320936577302528 = true := by decide +kernel
noncomputable def z5g : NCover := .two z5c z5e
theorem z5h : gSafe mask 38 38 z5g 13258597302978740223 23346660468288651264 = true := pair z5d z5f
noncomputable def z5i : NCover := .two z3e z5g
theorem z5j : gSafe mask 38 38 z5i 1585267068834414591 11673330234144325632 = true := pair z3f z5h
noncomputable def z5k : NCover := tree 0x9b3f
theorem z5l : gSafe mask 38 38 z5k 7421932185906577407 11673330234144325632 = true := by decide +kernel
noncomputable def z5m : NCover := .two z5i z5k
theorem z5n : gSafe mask 38 38 z5m 1585267068834414591 5836665117072162816 = true := pair z5j z5l
noncomputable def z5o : NCover := tree 0x9b3f
theorem z5p : gSafe mask 38 38 z5o 4503599627370495999 5836665117072162816 = true := by decide +kernel
noncomputable def z5q : NCover := .two z5m z5o
theorem z5r : gSafe mask 38 38 z5q 1585267068834414591 2918332558536081408 = true := pair z5n z5p
noncomputable def z5s : NCover := .two z3c z5q
theorem z5t : gSafe mask 38 38 z5s 126100789566373887 1459166279268040704 = true := pair z3d z5r
noncomputable def z5u : NCover := tree 0x9b3f
theorem z5v : gSafe mask 38 38 z5u 855683929200394239 1459166279268040704 = true := by decide +kernel
noncomputable def z5w : NCover := .two z5s z5u
theorem z5x : gSafe mask 38 38 z5w 126100789566373887 729583139634020352 = true := pair z5t z5v
noncomputable def z5y : NCover := tree 0x9b3f
theorem z5z : gSafe mask 38 38 z5y 490892359383384063 729583139634020352 = true := by decide +kernel
noncomputable def z60 : NCover := .two z5w z5y
theorem z61 : gSafe mask 38 38 z60 126100789566373887 364791569817010176 = true := pair z5x z5z
noncomputable def z62 : NCover := tree 0x9b3f
theorem z63 : gSafe mask 38 38 z62 308496574474878975 364791569817010176 = true := by decide +kernel
noncomputable def z64 : NCover := .two z60 z62
theorem z65 : gSafe mask 38 38 z64 126100789566373887 182395784908505088 = true := pair z61 z63
noncomputable def z66 : NCover := .two z3a z64
theorem z67 : gSafe mask 38 38 z66 34902897112121343 91197892454252544 = true := pair z3b z65
noncomputable def z68 : NCover := tree 0x9b3f
theorem z69 : gSafe mask 38 38 z68 80501843339247615 91197892454252544 = true := by decide +kernel
noncomputable def z6a : NCover := .two z66 z68
theorem z6b : gSafe mask 38 38 z6a 34902897112121343 45598946227126272 = true := pair z67 z69
noncomputable def z6c : NCover := .two z38 z6a
theorem z6d : gSafe mask 38 38 z6c 12103423998558207 22799473113563136 = true := pair z39 z6b
noncomputable def z6e : NCover := .two z36 z6c
theorem z6f : gSafe mask 38 38 z6e 703687441776639 11399736556781568 = true := pair z37 z6d
noncomputable def z6g : NCover := tree 0x9b3f
theorem z6h : gSafe mask 38 38 z6g 6403555720167423 11399736556781568 = true := by decide +kernel
noncomputable def z6i : NCover := .two z6e z6g
theorem z6j : gSafe mask 38 38 z6i 703687441776639 5699868278390784 = true := pair z6f z6h
noncomputable def z6k : NCover := tree 0x9b3f
theorem z6l : gSafe mask 38 38 z6k 3553621580972031 5699868278390784 = true := by decide +kernel
noncomputable def z6m : NCover := .two z6i z6k
theorem z6n : gSafe mask 38 38 z6m 703687441776639 2849934139195392 = true := pair z6j z6l
noncomputable def z6o : NCover := tree 0x9b3b
theorem z6p : gSafe mask 38 38 z6o 2128654511374335 2849934139195392 = true := by decide +kernel
noncomputable def z6q : NCover := .two z6m z6o
theorem z6r : gSafe mask 38 38 z6q 703687441776639 1424967069597696 = true := pair z6n z6p
noncomputable def z6s : NCover := tree 0x9b3b
theorem z6t : gSafe mask 38 38 z6s 1416170976575487 1424967069597696 = true := by decide +kernel
noncomputable def z6u : NCover := .two z6q z6s
theorem z6v : gSafe mask 38 38 z6u 703687441776639 712483534798848 = true := pair z6r z6t
noncomputable def z6w : NCover := .two z34 z6u
theorem z6x : gSafe mask 38 38 z6w 347445674377215 356241767399424 = true := pair z35 z6v
noncomputable def z6y : NCover := .two z32 z6w
theorem z6z : gSafe mask 38 38 z6y 169324790677503 178120883699712 = true := pair z33 z6x
noncomputable def z70 : NCover := .two z30 z6y
theorem z71 : gSafe mask 38 38 z70 80264348827647 89060441849856 = true := pair z31 z6z
noncomputable def z72 : NCover := .two z2y z70
theorem z73 : gSafe mask 38 38 z72 35734127902719 44530220924928 = true := pair z2z z71
noncomputable def z74 : NCover := .two z2w z72
theorem z75 : gSafe mask 38 38 z74 13469017440255 22265110462464 = true := pair z2x z73
noncomputable def z76 : NCover := .two z2u z74
theorem z77 : gSafe mask 38 38 z76 2336462209023 11132555231232 = true := pair z2v z75
noncomputable def z78 : NCover := tree 0x993f
theorem z79 : gSafe mask 38 38 z78 7902739824639 11132555231232 = true := by decide +kernel
noncomputable def z7a : NCover := .two z76 z78
theorem z7b : gSafe mask 38 38 z7a 2336462209023 5566277615616 = true := pair z77 z79
noncomputable def z7c : NCover := tree 0x993f
theorem z7d : gSafe mask 38 38 z7c 5119601016831 5566277615616 = true := by decide +kernel
noncomputable def z7e : NCover := .two z7a z7c
theorem z7f : gSafe mask 38 38 z7e 2336462209023 2783138807808 = true := pair z7b z7d
noncomputable def z7g : NCover := .two z2s z7e
theorem z7h : gSafe mask 38 38 z7g 944892805119 1391569403904 = true := pair z2t z7f
noncomputable def z7i : NCover := .two z2q z7g
theorem z7j : gSafe mask 38 38 z7i 249108103167 695784701952 = true := pair z2r z7h
noncomputable def z7k : NCover := tree 0x993f
theorem z7l : gSafe mask 38 38 z7k 597000454143 695784701952 = true := by decide +kernel
noncomputable def z7m : NCover := .two z7i z7k
theorem z7n : gSafe mask 38 38 z7m 249108103167 347892350976 = true := pair z7j z7l
noncomputable def z7o : NCover := .two z2o z7m
theorem z7p : gSafe mask 38 38 z7o 75161927679 173946175488 = true := pair z2p z7n
noncomputable def z7q : NCover := tree 0x993f
theorem z7r : gSafe mask 38 38 z7q 162135015423 173946175488 = true := by decide +kernel
noncomputable def z7s : NCover := .two z7o z7q
theorem z7t : gSafe mask 38 38 z7s 75161927679 86973087744 = true := pair z7p z7r
noncomputable def z7u : NCover := .two z2m z7s
theorem z7v : gSafe mask 38 38 z7u 31675383807 43486543872 = true := pair z2n z7t
noncomputable def z7w : NCover := .two z2k z7u
theorem z7x : gSafe mask 38 38 z7w 9932111871 21743271936 = true := pair z2l z7v
noncomputable def z7y : NCover := tree 0x993f
theorem z7z : gSafe mask 38 38 z7y 20803747839 21743271936 = true := by decide +kernel
noncomputable def z80 : NCover := .two z7w z7y
theorem z81 : gSafe mask 38 38 z80 9932111871 10871635968 = true := pair z7x z7z
noncomputable def z82 : NCover := .two z2i z80
theorem z83 : gSafe mask 38 38 z82 4496293887 5435817984 = true := pair z2j z81
noncomputable def z84 : NCover := .two z2g z82
theorem z85 : gSafe mask 38 38 z84 1778384895 2717908992 = true := pair z2h z83
noncomputable def z86 : NCover := .two z2e z84
theorem z87 : gSafe mask 38 38 z86 419430399 1358954496 = true := pair z2f z85
noncomputable def z88 : NCover := tree 0x993f
theorem z89 : gSafe mask 38 38 z88 1098907647 1358954496 = true := by decide +kernel
noncomputable def z8a : NCover := .two z86 z88
theorem z8b : gSafe mask 38 38 z8a 419430399 679477248 = true := pair z87 z89
noncomputable def z8c : NCover := .two z2c z8a
theorem z8d : gSafe mask 38 38 z8c 79691775 339738624 = true := pair z2d z8b
noncomputable def z8e : NCover := tree 0x993f
theorem z8f : gSafe mask 38 38 z8e 249561087 339738624 = true := by decide +kernel
noncomputable def z8g : NCover := .two z8c z8e
theorem z8h : gSafe mask 38 38 z8g 79691775 169869312 = true := pair z8d z8f
noncomputable def z8i : NCover := tree 0x993f
theorem z8j : gSafe mask 38 38 z8i 164626431 169869312 = true := by decide +kernel
noncomputable def z8k : NCover := .two z8g z8i
theorem z8l : gSafe mask 38 38 z8k 79691775 84934656 = true := pair z8h z8j
noncomputable def z8m : NCover := .two z2a z8k
theorem z8n : gSafe mask 38 38 z8m 37224447 42467328 = true := pair z2b z8l
noncomputable def z8o : NCover := .two z28 z8m
theorem z8p : gSafe mask 38 38 z8o 15990783 21233664 = true := pair z29 z8n
noncomputable def z8q : NCover := .two z26 z8o
theorem z8r : gSafe mask 38 38 z8q 5373951 10616832 = true := pair z27 z8p
noncomputable def z8s : NCover := .two z24 z8q
theorem z8t : gSafe mask 38 38 z8s 65535 5308416 = true := pair z25 z8r
noncomputable def z8u : NCover := tree 0x993f
theorem z8v : gSafe mask 38 38 z8u 2719743 5308416 = true := by decide +kernel
noncomputable def z8w : NCover := .two z8s z8u
theorem z8x : gSafe mask 38 38 z8w 65535 2654208 = true := pair z8t z8v
noncomputable def z8y : NCover := tree 0x993f
theorem z8z : gSafe mask 38 38 z8y 1392639 2654208 = true := by decide +kernel
noncomputable def z90 : NCover := .two z8w z8y
theorem z91 : gSafe mask 38 38 z90 65535 1327104 = true := pair z8x z8z
noncomputable def z92 : NCover := tree 0x993f
theorem z93 : gSafe mask 38 38 z92 729087 1327104 = true := by decide +kernel
noncomputable def z94 : NCover := .two z90 z92
theorem z95 : gSafe mask 38 38 z94 65535 663552 = true := pair z91 z93
noncomputable def z96 : NCover := tree 0x993f
theorem z97 : gSafe mask 38 38 z96 397311 663552 = true := by decide +kernel
noncomputable def z98 : NCover := .two z94 z96
theorem z99 : gSafe mask 38 38 z98 65535 331776 = true := pair z95 z97
noncomputable def z9a : NCover := tree 0x993f
theorem z9b : gSafe mask 38 38 z9a 231423 331776 = true := by decide +kernel
noncomputable def z9c : NCover := .two z98 z9a
theorem z9d : gSafe mask 38 38 z9c 65535 165888 = true := pair z99 z9b
noncomputable def z9e : NCover := tree 0x993f
theorem z9f : gSafe mask 38 38 z9e 148479 165888 = true := by decide +kernel
noncomputable def z9g : NCover := .two z9c z9e
theorem z9h : gSafe mask 38 38 z9g 65535 82944 = true := pair z9d z9f
noncomputable def z9i : NCover := .two z22 z9g
theorem z9j : gSafe mask 38 38 z9i 24063 41472 = true := pair z23 z9h
noncomputable def z9k : NCover := .two z20 z9i
theorem z9l : gSafe mask 38 38 z9k 3327 20736 = true := pair z21 z9j
noncomputable def z9m : NCover := tree 0x9963
theorem z9n : gSafe mask 38 38 z9m 13695 41472 = true := by decide +kernel
noncomputable def z9o : NCover := tree 0x2a9bef8df5c6f1cde79bc78de39bcb378f46f1cde39bcb8de39bcf378e6fad4caba6a5d352616d7002e005d0b6b8017002e9a9b537cea9be3437be005cded9bd737a746f1cde79bc78de39bc737971bc78de39baf378e6f1d3786a6efcddd9bb7
theorem z9p : gSafe mask 38 38 z9o 34431 82944 = true := by decide +kernel
noncomputable def z9q : NCover := tree 0x2a6a0d834b6695cd29c6f1cde39bcba378e6f1cdd79bc7378f46f1cde3c6ebcde39bc78de79bc7378f1bcb378e6f1da378e6f2cde3c6f3cde39bc7a378e6f1cdd79bc7378ed1bc78dd79bc7378e6f1e378e6f1cde7c6f1cde39bcb54d0fa688cd0fa687cd139a1b
theorem z9r : gSafe mask 38 38 z9q 75903 82944 = true := by decide +kernel
noncomputable def z9s : NCover := .two z9o z9q
theorem z9t : gSafe mask 38 38 z9s 34431 41472 = true := pair z9p z9r
noncomputable def z9u : NCover := .two z9m z9s
theorem z9v : gSafe mask 38 38 z9u 13695 20736 = true := pair z9n z9t
noncomputable def z9w : NCover := .two z9k z9u
theorem z9x : gSafe mask 38 38 z9w 3327 10368 = true := pair z9l z9v
noncomputable def z9y : NCover := tree 0xaaa701ce019bff0b6b8017002e998368df99bfb37e66fce37e66fdcdf9a65fc2dae005c00b9967
theorem z9z : gSafe mask 38 38 z9y 8511 10368 = true := by decide +kernel
noncomputable def za0 : NCover := .two z9w z9y
theorem za1 : gSafe mask 38 38 za0 3327 5184 = true := pair z9x z9z
noncomputable def za2 : NCover := .two z1y za0
theorem za3 : gSafe mask 38 38 za2 735 2592 = true := pair z1z za1
noncomputable def za4 : NCover := tree 0x549c1aa94d74a6994cf662996532ca4994c7296f14c38a5f94b7297652dd296694af4a5594a7552946527ca4d949758a45948f8a49948f2916a520ca4394835528fe51ec10a6005ca3b947328dea851ac00b94672826505d283694634a2fa516ca2b938f
theorem za5 : gSafe mask 38 38 za4 879 20736 = true := by decide +kernel
noncomputable def za6 : NCover := tree 0xaa4ecc275e005c9d5a13a7002e4e8c9cfa93bb276ea538ca6f94db
theorem za7 : gSafe mask 38 38 za6 11247 41472 = true := by decide +kernel
noncomputable def za8 : NCover := tree 0x93df
theorem za9 : gSafe mask 38 38 za8 31983 165888 = true := by decide +kernel
noncomputable def zaa : NCover := tree 0xd151f2a4f151f2a46547d2a3693f754a8b95134a87a542ca83a9503929fe53ed29f653fd29fe53eca7bc539e8a7994ef29ce539ca73d14e78a7394e78a7594e729ce539ca7394e7
theorem zab : gSafe mask 38 38 zaa 114927 497664 = true := by decide +kernel
noncomputable def zac : NCover := tree 0x552a7e54ed286e94434a1d943f954a8995174a87a541ca85a53dd4a7f94fb2a064fdd27eeaa541ca85950f4a89951752a0694fb29fe53de0a9b95332a5e54ae552a2e544d4a8595072a1e94f74a81a53eca7f93f749fbaa543d2a0e542d2a2e544d529f653fca8194f7552a0694ff29f653dd4a8995174a87a542ca8393f7
theorem zad : gSafe mask 38 38 zac 280815 1492992 = true := by decide +kernel
noncomputable def zae : NCover := tree 0x14a61c550ca61c530e2a86530ca6194c3
theorem zaf : gSafe mask 38 38 zae 778479 1492992 = true := by decide +kernel
noncomputable def zag : NCover := tree 0xd14bb297e52ee297e52eca5d94bb
theorem zah : gSafe mask 38 38 zag 1276143 1492992 = true := by decide +kernel
noncomputable def zai : NCover := .three zac zae zag
theorem zaj : gSafe mask 38 38 zai 280815 497664 = true := triple zad zaf zah
noncomputable def zak : NCover := tree 0x2b4524caa39493292714932a8e524c9fbc524e2a8e524ca49c524caa39493
theorem zal : gSafe mask 38 38 zak 446703 497664 = true := by decide +kernel
noncomputable def zam : NCover := .three zaa zai zak
theorem zan : gSafe mask 38 38 zam 114927 165888 = true := triple zab zaj zal
noncomputable def zao : NCover := .two za8 zam
theorem zap : gSafe mask 38 38 zao 31983 82944 = true := pair za9 zan
noncomputable def zaq : NCover := tree 0xa95a752b46959f2b36a565d4ac9958f2b1e562d94abf8050c00b958368ac3951f2a4e561e29cf14e729ce539cac3a561cabdc524e2926551ca49c551ca499493640286005cac1957f2987452eca5f94bf297e52fda297f14bf297e52eca5f94c34abda957752ae655bcab5956752ac6557d4aaba556caaba554caa7954b
theorem zar : gSafe mask 38 38 zaq 73455 165888 = true := by decide +kernel
noncomputable def zas : NCover := tree 0x1627d64fac9f5d1493292715472926524d58af794e72a3e8574c00b95cf2b96575d4af18577c00b95eb2bcf295e74af18577c00b95db4aeba8574c00b95cf2b9695c7552b8656fd2b6e95bb2b6e56cd2b5e56aca6194bf
theorem zat : gSafe mask 38 38 zas 156399 165888 = true := by decide +kernel
noncomputable def zau : NCover := .two zaq zas
theorem zav : gSafe mask 38 38 zau 73455 82944 = true := pair zar zat
noncomputable def zaw : NCover := .two zao zau
theorem zax : gSafe mask 38 38 zaw 31983 41472 = true := pair zap zav
noncomputable def zay : NCover := .two za6 zaw
theorem zaz : gSafe mask 38 38 zay 11247 20736 = true := pair za7 zax
noncomputable def zb0 : NCover := .two za4 zay
theorem zb1 : gSafe mask 38 38 zb0 879 10368 = true := pair za5 zaz
noncomputable def zb2 : NCover := tree 0x552c0e580d2bfe95fb52be657dcaf9935b
theorem zb3 : gSafe mask 38 38 zb2 6063 10368 = true := by decide +kernel
noncomputable def zb4 : NCover := .two zb0 zb2
theorem zb5 : gSafe mask 38 38 zb4 879 5184 = true := pair zb1 zb3
noncomputable def zb6 : NCover := tree 0x934f
theorem zb7 : gSafe mask 38 38 zb6 3471 5184 = true := by decide +kernel
noncomputable def zb8 : NCover := .two zb4 zb6
theorem zb9 : gSafe mask 38 38 zb8 879 2592 = true := pair zb5 zb7
noncomputable def zba : NCover := tree 0xb18fb31f663ee65457527934f26a88d511a7935446a88e544ea88d511a63fd4c85990f4c81aa87cc81aa990f3216aa752cea39d4b3206640cc7faaa24f7002e93cd27da9d3f3a86a19b3a76a9f5b4fa1a7d5d3ea6a1f4f002e005d46987d1ce9598bf54361d2f3a5662fd4fb9a8cf049580173a36a31e5518eca7fd4ffaa079503a9ff53fea7fd4ffd4a7fe53fea7fd501a9ff53fea7fd4ffa9ff
theorem zbb : gSafe mask 38 38 zba 543 6912 = true := by decide +kernel
noncomputable def zbc : NCover := tree 0xaa0f
theorem zbd : gSafe mask 38 38 zbc 3999 82944 = true := by decide +kernel
noncomputable def zbe : NCover := tree 0x140c5e005cc2da1fa700067e7d1483a90351fea611cc25984f
theorem zbf : gSafe mask 38 38 zbe 45471 165888 = true := by decide +kernel
noncomputable def zbg : NCover := tree 0x298e3950baa1355554a5aa53d552d6a59d554aba95b52bea58d4a9aa5bd4b9a29075256a49d525eaa9475286a4fd527629375266a3fd4a3e72ad40366dccc33aa621d5312e624c311e005cc45a627cc4daa92355521e8a44c00b80170e51a91739361ca35236726c523e005c00ba90b4c35986f4c53aa8728ce4f9c9b394eaa71bc38d6719ce319c5f55019a80bd404e80ad01ba71dd4394680fce4da03b40861c2f002e706ce15a705d0e13801738368707c00b9c1b384698af54bb98b3
theorem zbh : gSafe mask 38 38 zbg 128415 331776 = true := by decide +kernel
noncomputable def zbi : NCover := tree 0xa97b
theorem zbj : gSafe mask 38 38 zbi 294303 331776 = true := by decide +kernel
noncomputable def zbk : NCover := .two zbg zbi
theorem zbl : gSafe mask 38 38 zbk 128415 165888 = true := pair zbh zbj
noncomputable def zbm : NCover := .two zbe zbk
theorem zbn : gSafe mask 38 38 zbm 45471 82944 = true := pair zbf zbl
noncomputable def zbo : NCover := .two zbc zbm
theorem zbp : gSafe mask 38 38 zbo 3999 41472 = true := pair zbd zbn
noncomputable def zbq : NCover := tree 0x983f
theorem zbr : gSafe mask 38 38 zbq 24735 41472 = true := by decide +kernel
noncomputable def zbs : NCover := .two zbo zbq
theorem zbt : gSafe mask 38 38 zbs 3999 20736 = true := pair zbp zbr
noncomputable def zbu : NCover := tree 0xa9ff
theorem zbv : gSafe mask 38 38 zbu 10911 20736 = true := by decide +kernel
noncomputable def zbw : NCover := tree 0x2983f54547e005cdcd98f331eeaa615cc29ca89d519aa2f4c93992354bdd0a8ec475aa3793c9c9e4d3c9a7934f26a8cd513aa2f
theorem zbx : gSafe mask 38 38 zbw 17823 20736 = true := by decide +kernel
noncomputable def zby : NCover := .three zbs zbu zbw
theorem zbz : gSafe mask 38 38 zby 3999 6912 = true := triple zbt zbv zbx
noncomputable def zc0 : NCover := .two zba zby
theorem zc1 : gSafe mask 38 38 zc0 543 3456 = true := pair zbb zbz
noncomputable def zc2 : NCover := tree 0xc647cc8f991f
theorem zc3 : gSafe mask 38 38 zc2 2271 3456 = true := by decide +kernel
noncomputable def zc4 : NCover := .two zc0 zc2
theorem zc5 : gSafe mask 38 38 zc4 543 1728 = true := pair zc1 zc3
noncomputable def zc6 : NCover := tree 0xcaaacca82e5416a90d505aa0b5416a82d505aa82cd53ca82d529aa0b9505b4a90d505aa0b5416a82cf61aa0b9505aa93e5416a82e5486a82d505aa0b59505b2a0b9505aa435416a82d525aa0b541699579505a6a5d523aa0b9505ca82d505ca82d505aa435416658e53fea82d505ca82e5416a82c24baa0b
theorem zc7 : gSafe mask 38 38 zc6 1407 6912 = true := by decide +kernel
noncomputable def zc8 : NCover := tree 0x2ab193f327e64fd6327e64fcc9fca82d505aa0b8c9f993f327f193f327e64fe327e64fcc9fd4a82d50584975416a82e5416a82d4ffd2a0b9521aa0b5416a82d505aa0b
theorem zc9 : gSafe mask 38 38 zc8 4863 6912 = true := by decide +kernel
noncomputable def zca : NCover := .two zc6 zc8
theorem zcb : gSafe mask 38 38 zca 1407 3456 = true := pair zc7 zc9
noncomputable def zcc : NCover := tree 0x659505aa0b9505ca82d521aa0b5416ca82d505aa0b3306659e5416a82e092ea82d505ca82d505a9ff
theorem zcd : gSafe mask 38 38 zcc 3135 3456 = true := by decide +kernel
noncomputable def zce : NCover := .two zca zcc
theorem zcf : gSafe mask 38 38 zce 1407 1728 = true := pair zcb zcd
noncomputable def zcg : NCover := .two zc4 zce
theorem zch : gSafe mask 38 38 zcg 543 864 = true := pair zc5 zcf
end CollatzConjecture.TriplingClockTwoNineKernelInterval

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def zci : NCover := tree 0x54cb39b8b5554c9fa64fd327e993f4d09993f327e64fcc9f993f4da9994b4cb19b57
theorem zcj : gSafe mask 38 38 zci 2175 5184 = true := by decide +kernel
noncomputable def zck : NCover := tree 0x14c8fac6d6ca49c52fca619b5b31f6b4524ca499493531ce98e35315e98b336ce6d8d54c27a612cc2398434c2b98530317801730b6a99273246a614cc2bd46e3ca5f94bf297e52fca61a984f4c23984b308698e7536c714c38a5f94bf8a5f94bf371ea62ccdb398af31c698f74c79a63acc77983f
theorem zcl : gSafe mask 38 38 zck 4767 5184 = true := by decide +kernel
noncomputable def zcm : NCover := .two zci zck
theorem zcn : gSafe mask 38 38 zcm 2175 2592 = true := pair zcj zcl
noncomputable def zco : NCover := tree 0x1859baa01bd501468082c00b820742ef85dba165e2cac5978b2f1656026d5685978b2f163e2c7c597801f600a1801700262cbe165e2cbc599a008e16470b23165e2cbc597a00fe858d8b2f165e2cbc58da01ad500a18017002607ef0fd603ec031a805785978b276164e2cbc59780e7a164e2cbc5978b27165e118d08c6a2cac037a8b2700d6aa008c5918050c00b8013458f801f458d803f
theorem zcp : gSafe mask 38 38 zco 411 432 = true := by decide +kernel
noncomputable def zcq : NCover := tree 0x2a658d56191b0c8d50eff9d2b3beeab6fc3bfe89dcefb877fd13b9df72197944b86569aa7864f0c7e199ade6d866ea433f2a670cad21a195338656433f2a670cae19dab7bf3296b37bb6f76deee4ca6994d329aac999d333a6679bd9b7b36f66d3f377e6f44c37e6f44c38986fcddf9bbf37671c6e38dc71c997d32fa65f66f56deadbd5c685cd0b9a1766f6ededdbdbc995d32ba657
theorem zcr : gSafe mask 38 38 zcq 5119 10368 = true := by decide +kernel
noncomputable def zcs : NCover := tree 0x541c76005c00ba0e3b002e005d924eaab249d924eab249d924eac9276493ac9275924eac9275924ec92755924eb249d924ec92b6495aac92b559256b24ad6495d249e924f249e493d249e493c927925724ae495c92b925724ae495c92b924f249e493c927924f249e493c927924f249e493c927924f249e493c927924f249e493838ec00b8017
theorem zct : gSafe mask 38 38 zcs 31231 124416 = true := by decide +kernel
noncomputable def zcu : NCover := tree 0x15a08ce119e08ce119e08fe119c233d0467a08ee119c233846708ce119c2338467a08cf046708d6119c233846708cec01bc037806f823dac119c233d046708ce11ac23384674051c119e08ce119c08de005c103846701372026d602378017040e119c23380a38233c0473002e089c233846708ce119c233c118c2318463
theorem zcv : gSafe mask 38 38 zcu 75 432 = true := by decide +kernel
noncomputable def zcw : NCover := tree 0x2ab34bef97de4b9b002f2e5e25cd8017972f2fae5f5c225e97cf2f8e5efcbdba5e9cbd3a5ebcbd3979eb2f2e25e3800b796e4bc70016f2dc978e002de5bcaff32cf4bbfa5dfcbbfa5dfcbbfa5df92e6c00bcb97977f4bbfa5dfd2efea5dfa9963977e1f27002f2f0e5dfcbbf977f2efe5dfcbbf5a925ddcbb79766cbaf1d1181c797572e9e5d18897973e4b9b002f2e5e5c9a63ee5c5991f
theorem zcx : gSafe mask 38 38 zcw 991 2592 = true := by decide +kernel
noncomputable def zcy : NCover := tree 0x149a7accd1e627cc4f66627b313d989e4edea5662793b7989f313e629d314e629cbcf98a7313d989ea4ede627cc4f5989ecc4f276f313d6806a4edc9ddd313e627a0143002e500d29be538ea627b313e627cc4f989f4c4f989f313d89ad935b26b7296072c06d02d681696072c06a580cb03b40b
theorem zcz : gSafe mask 38 38 zcy 559 864 = true := by decide +kernel
noncomputable def zd0 : NCover := tree 0x2b40a9c16182c38161c0b0c16180adc00b801305860b0c037ad02bf815f82bf015b801700260afe054e0afc15f82bf00d6ad02bb054e0aec15dc0aec15d82af003ec02b7002e004e055e0acc159c0acc15382b34011c0aae05560a9c155c0abc15582ab401fd029f054e0a7e053e007f002e0a8c14f829f
theorem zd1 : gSafe mask 38 38 zd0 1179 2592 = true := by decide +kernel
noncomputable def zd2 : NCover := tree 0x5553e36a7caea0f9380173e4718de31bc6070f9380173e461f27002e7c8ea319c4eb89d7130c3e4e005cf919f1f60bab8017002f462f22898017002e16a7002e005e319d463389d7130e31bc16a7002e005e3179144c00b80174f99d42778c67130c7eae005dfa9c277a8c6f181e8c6f18de31bd18ce261d13ae319c4eb88a26005c00bc62f0b538017002e90c6c00b996f4e039c03
theorem zd3 : gSafe mask 38 38 zd2 20671 41472 = true := by decide +kernel
noncomputable def zd4 : NCover := tree 0x5a08c6118c23184638231846308c74a01be61cee39dc73b809b1cee39de1cee39dea1cf639dc73b8e771cee39dc73b8e771cef3439de1cee39de1cef0e771d0639dc73b8e771cee39dd873b8e7761cee39fc73b809b00de39dc73b8e77
theorem zd5 : gSafe mask 38 38 zd4 91 144 = true := by decide +kernel
noncomputable def zd6 : NCover := tree 0xac215c42db085710be215d400fc217c42b8857610ae217c42bb085710be215c011ab4215c42b885f10b6215d842b885b10ae015d842d885710ae018c035b085b540518082c00b820710ae026c42b806f
theorem zd7 : gSafe mask 38 38 zd6 699 2592 = true := by decide +kernel
noncomputable def zd8 : NCover := tree 0x14c8faa98ff971f4b8b97172e2cc7dd428eb002e005e892e6005c00bc96792b6494f002e005e49fc937a557d4a0725198017002f2e1ea5a5c9d39707272e93fe49f7002e005c93be005c00bc4a47002e005c9476005c00bcb7f937f2dee5bbc92f
theorem zd9 : gSafe mask 38 38 zd8 2719 5184 = true := by decide +kernel
noncomputable def zda : NCover := tree 0xaaed3c9adabb335a01a93bb276ea537ca71ab89f500a1801728060143002e500d712ee26d2e6e5ccd9a3934f
theorem zdb : gSafe mask 38 38 zda 2383 2592 = true := by decide +kernel
noncomputable def zdc : NCover := tree 0x654ca6deee925f492f6497924cc00b8017925f24be497d24be497d24be497d24bc0e06005c00bc92f
theorem zdd : gSafe mask 38 38 zdc 72703 124416 = true := by decide +kernel
noncomputable def zde : NCover := tree 0x2a703cc8f8702c00b8017
theorem zdf : gSafe mask 38 38 zde 1599 2592 = true := by decide +kernel
noncomputable def zdg : NCover := tree 0x2996364919247e48dc917
theorem zdh : gSafe mask 38 38 zdg 127 20736 = true := by decide +kernel
noncomputable def zdi : NCover := tree 0x15bdf994b
theorem zdj : gSafe mask 38 38 zdi 10495 41472 = true := by decide +kernel
noncomputable def zdk : NCover := tree 0x8003
theorem zdl : gSafe mask 38 38 zdk 2 2 = true := by decide +kernel
noncomputable def zdm : NCover := tree 0x8007
theorem zdn : gSafe mask 38 38 zdm 3 16 = true := by decide +kernel
noncomputable def zdo : NCover := tree 0x800b
theorem zdp : gSafe mask 38 38 zdo 11 48 = true := by decide +kernel
noncomputable def zdq : NCover := tree 0x8463
theorem zdr : gSafe mask 38 38 zdq 171 288 = true := by decide +kernel
noncomputable def zds : NCover := tree 0x8463
theorem zdt : gSafe mask 38 38 zds 267 864 = true := by decide +kernel
noncomputable def zdu : NCover := tree 0x8e87
theorem zdv : gSafe mask 38 38 zdu 139 144 = true := by decide +kernel
noncomputable def zdw : NCover := tree 0x8e87
theorem zdx : gSafe mask 38 38 zdw 103 144 = true := by decide +kernel
noncomputable def zdy : NCover := tree 0x800b
theorem zdz : gSafe mask 38 38 zdy 23 48 = true := by decide +kernel
noncomputable def ze0 : NCover := tree 0x8e87
theorem ze1 : gSafe mask 38 38 ze0 31 144 = true := by decide +kernel
noncomputable def ze2 : NCover := tree 0x9967
theorem ze3 : gSafe mask 38 38 ze2 10303 20736 = true := by decide +kernel
noncomputable def ze4 : NCover := tree 0x800b
theorem ze5 : gSafe mask 38 38 ze4 47 48 = true := by decide +kernel
noncomputable def ze6 : NCover := tree 0xac0b
theorem ze7 : gSafe mask 38 38 ze6 5 4 = true := by decide +kernel
end CollatzConjecture.TriplingClockTwoNineKernelInterval

namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t13 : NCover := .three t14 zd0 t16
theorem c13 : gSafe mask 38 38 t13 315 864 = true := triple c14 zd1 c16
noncomputable def t11 : NCover := .three t12 t13 t17
theorem c11 : gSafe mask 38 38 t11 27 288 = true := triple c12 c13 c17
noncomputable def t10 : NCover := .two t11 zdq
theorem c10 : gSafe mask 38 38 t10 27 144 = true := pair c11 zdr
noncomputable def t19 : NCover := .three zcu t21 t22
theorem c19 : gSafe mask 38 38 t19 75 144 = true := triple zcv c21 c22
noncomputable def t27 : NCover := .three zd6 t29 t30
theorem c27 : gSafe mask 38 38 t27 699 864 = true := triple zd7 c29 c30
noncomputable def t25 : NCover := .two zds t27
theorem c25 : gSafe mask 38 38 t25 267 432 = true := pair zdt c27
noncomputable def t23 : NCover := .three t24 t25 zco
theorem c23 : gSafe mask 38 38 t23 123 144 = true := triple c24 c25 zcp
noncomputable def t9 : NCover := .three t10 t19 t23
theorem c9 : gSafe mask 38 38 t9 27 48 = true := triple c10 c19 c23
noncomputable def t33 : NCover := .three t34 t35 t36
theorem c33 : gSafe mask 38 38 t33 43 144 = true := triple c34 c35 c36
noncomputable def t32 : NCover := .three t33 zd4 zdu
theorem c32 : gSafe mask 38 38 t32 43 48 = true := triple c33 zd5 zdv
noncomputable def t7 : NCover := .three zdo t9 t32
theorem c7 : gSafe mask 38 38 t7 11 16 = true := triple zdp c9 c32
noncomputable def t5 : NCover := .two zdm t7
theorem c5 : gSafe mask 38 38 t5 3 8 = true := pair zdn c7
noncomputable def t42 : NCover := .three t43 t44 t45
theorem c42 : gSafe mask 38 38 t42 7 144 = true := triple c43 c44 c45
noncomputable def t41 : NCover := .three t42 t46 zdw
theorem c41 : gSafe mask 38 38 t41 7 48 = true := triple c42 c46 zdx
noncomputable def t40 : NCover := .three t41 zdy t49
theorem c40 : gSafe mask 38 38 t40 7 16 = true := triple c41 zdz c49
noncomputable def t54 : NCover := .three t55 zb8 t57
theorem c54 : gSafe mask 38 38 t54 15 864 = true := triple c55 zb9 c57
noncomputable def t53 : NCover := .three t54 t58 t59
theorem c53 : gSafe mask 38 38 t53 15 288 = true := triple c54 c58 c59
noncomputable def t61 : NCover := .two t62 t63
theorem c61 : gSafe mask 38 38 t61 159 864 = true := pair c62 c63
noncomputable def t64 : NCover := .three t65 t66 zcm
theorem c64 : gSafe mask 38 38 t64 447 864 = true := triple c65 c66 zcn
noncomputable def t68 : NCover := .three za2 zde z1w
theorem c68 : gSafe mask 38 38 t68 735 864 = true := triple za3 zdf z1x
noncomputable def t60 : NCover := .three t61 t64 t68
theorem c60 : gSafe mask 38 38 t60 159 288 = true := triple c61 c64 c68
noncomputable def t52 : NCover := .two t53 t60
theorem c52 : gSafe mask 38 38 t52 15 144 = true := pair c53 c60
noncomputable def t73 : NCover := .three t74 t75 t76
theorem c73 : gSafe mask 38 38 t73 63 432 = true := triple c74 c75 c76
noncomputable def t79 : NCover := .two t80 t81
theorem c79 : gSafe mask 38 38 t79 639 864 = true := pair c80 c81
noncomputable def t77 : NCover := .two t78 t79
theorem c77 : gSafe mask 38 38 t77 207 432 = true := pair c78 c79
noncomputable def t85 : NCover := .two t86 t87
theorem c85 : gSafe mask 38 38 t85 1215 2592 = true := pair c86 c87
noncomputable def t83 : NCover := .three t84 t85 t88
theorem c83 : gSafe mask 38 38 t83 351 864 = true := triple c84 c85 c88
noncomputable def t82 : NCover := .two t83 t89
theorem c82 : gSafe mask 38 38 t82 351 432 = true := pair c83 c89
noncomputable def t72 : NCover := .three t73 t77 t82
theorem c72 : gSafe mask 38 38 t72 63 144 = true := triple c73 c77 c82
noncomputable def t92 : NCover := .three t93 zcg t95
theorem c92 : gSafe mask 38 38 t92 255 288 = true := triple c93 zch c95
noncomputable def t90 : NCover := .two t91 t92
theorem c90 : gSafe mask 38 38 t90 111 144 = true := pair c91 c92
noncomputable def t51 : NCover := .three t52 t72 t90
theorem c51 : gSafe mask 38 38 t51 15 48 = true := triple c52 c72 c90
noncomputable def t102 : NCover := .two t103 t104
theorem c102 : gSafe mask 38 38 t102 1375 2592 = true := pair c103 c104
noncomputable def t100 : NCover := .two t101 t102
theorem c100 : gSafe mask 38 38 t100 79 1296 = true := pair c101 c102
noncomputable def t99 : NCover := .three t100 t105 t106
theorem c99 : gSafe mask 38 38 t99 79 432 = true := triple c100 c105 c106
noncomputable def t111 : NCover := .two t112 t113
theorem c111 : gSafe mask 38 38 t111 1087 2592 = true := pair c112 c113
noncomputable def t110 : NCover := .two t111 zda
theorem c110 : gSafe mask 38 38 t110 1087 1296 = true := pair c111 zdb
noncomputable def t107 : NCover := .three t108 t109 t110
theorem c107 : gSafe mask 38 38 t107 223 432 = true := triple c108 c109 c110
noncomputable def t118 : NCover := .two t119 t120
theorem c118 : gSafe mask 38 38 t118 799 2592 = true := pair c119 c120
noncomputable def t117 : NCover := .two t118 t121
theorem c117 : gSafe mask 38 38 t117 799 1296 = true := pair c118 c121
noncomputable def t133 : NCover := .two t134 t135
theorem c133 : gSafe mask 38 38 t133 41407 82944 = true := pair c134 c135
noncomputable def t132 : NCover := .two t133 t136
theorem c132 : gSafe mask 38 38 t132 41407 41472 = true := pair c133 c136
noncomputable def t130 : NCover := .two zd2 t132
theorem c130 : gSafe mask 38 38 t130 20671 20736 = true := pair zd3 c132
noncomputable def t128 : NCover := .two ze2 t130
theorem c128 : gSafe mask 38 38 t128 10303 10368 = true := pair ze3 c130
noncomputable def t126 : NCover := .two zcq t128
theorem c126 : gSafe mask 38 38 t126 5119 5184 = true := pair zcr c128
noncomputable def t124 : NCover := .two t125 t126
theorem c124 : gSafe mask 38 38 t124 2527 2592 = true := pair c125 c126
noncomputable def t122 : NCover := .two t123 t124
theorem c122 : gSafe mask 38 38 t122 1231 1296 = true := pair c123 c124
noncomputable def t115 : NCover := .three t116 t117 t122
theorem c115 : gSafe mask 38 38 t115 367 432 = true := triple c116 c117 c122
noncomputable def t98 : NCover := .three t99 t107 t115
theorem c98 : gSafe mask 38 38 t98 79 144 = true := triple c99 c107 c115
noncomputable def t146 : NCover := .three zcs zdc t149
theorem c146 : gSafe mask 38 38 t146 31231 41472 = true := triple zct zdd c149
noncomputable def t144 : NCover := .two zdi t146
theorem c144 : gSafe mask 38 38 t144 10495 20736 = true := pair zdj c146
noncomputable def t142 : NCover := .two zdg t144
theorem c142 : gSafe mask 38 38 t142 127 10368 = true := pair zdh c144
noncomputable def t141 : NCover := .two t142 t150
theorem c141 : gSafe mask 38 38 t141 127 5184 = true := pair c142 c150
noncomputable def t140 : NCover := .two t141 zd8
theorem c140 : gSafe mask 38 38 t140 127 2592 = true := pair c141 zd9
noncomputable def t139 : NCover := .three t140 zcw t153
theorem c139 : gSafe mask 38 38 t139 127 864 = true := triple c140 zcx c153
noncomputable def t138 : NCover := .two t139 zcy
theorem c138 : gSafe mask 38 38 t138 127 432 = true := pair c139 zcz
noncomputable def t137 : NCover := .three t138 t155 t156
theorem c137 : gSafe mask 38 38 t137 127 144 = true := triple c138 c155 c156
noncomputable def t96 : NCover := .three ze0 t98 t137
theorem c96 : gSafe mask 38 38 t96 31 48 = true := triple ze1 c98 c137
noncomputable def t50 : NCover := .three t51 t96 ze4
theorem c50 : gSafe mask 38 38 t50 15 16 = true := triple c51 c96 ze5
noncomputable def t39 : NCover := .two t40 t50
theorem c39 : gSafe mask 38 38 t39 7 8 = true := pair c40 c50
noncomputable def t4 : NCover := .two t5 t39
theorem c4 : gSafe mask 38 38 t4 3 4 = true := pair c5 c39
noncomputable def t3 : NCover := .two t4 ze6
theorem c3 : gSafe mask 38 38 t3 3 2 = true := pair c4 ze7
noncomputable def t1 : NCover := .two zdk t3
theorem c1 : gSafe mask 38 38 t1 2 1 = true := pair zdl c3
theorem numeric_certified : ∃ t : NCover, gSafe mask 38 38 t 2 1 = true := ⟨t1,c1⟩
#print axioms numeric_certified
end CollatzConjecture.TriplingClockTwoNineKernelInterval

-- Restore ordinary limits for the canonical client.
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

/-! The complete common M9 certificate and its actual physical consequences.
The literal certificate is Sven Ullrich's public nine-index packet (findings
n-4944a353e4 and n-985cb573ea). The arithmetic replay is translated by a proved
checker equality, using genuine canonical imports and the original Below. -/
namespace CollatzConjecture.TriplingClockTwoNineVerified
open Function
open TriplingClockTwoNine (rank Free marks profiles)
open private free_false from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- A concrete canonical tree, exposed so later rank amendments can reuse it. -/
noncomputable def tree : TriplingLowClockTree.NCover :=
  TriplingGatesKernelBridge.toCanonical TriplingClockTwoNineKernelInterval.t1

theorem checked : TriplingChargedClassRank.gSafe marks 38 38 tree 2 1 = true :=
  TriplingGatesKernelBridge.canonical_accepts TriplingClockTwoNineKernelInterval.c1

theorem certified : TriplingClockTwoNine.Certified := ⟨tree,checked⟩

theorem interval {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (price : TriplingChargedClassRank.Prices marks V) {B n : Nat}
    (below : TriplingAgreementBelowWith V P B) (pos : 0<n) (fee : 38*n<V B) :
    P n ↔ P 1 := by
  obtain ⟨t,passed⟩ := certified
  exact TriplingChargedClassRank.interval_of passed hp price below pos fee

theorem charged_original {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : Nat} (pos : 0<B)
    (charged : ¬Free B) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).ge
    (fun _ pn fee => interval hp (TriplingChargedClassRank.prices marks) below pn fee)

/-- All previous physical exclusions, including every higher clock, are kept
at the same rank and original parent, with the interval premise discharged. -/
theorem excluded_physical {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (admit : B%9=1)
    (excluded : (g,d,triplingFiniteUpperPhase d u) ∉ profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  have nc : ¬Free B := by
    intro hf
    rw [pr.base] at hf admit
    apply excluded
    exact (TriplingClockTwoNine.free_iff_profile (Nat.odd_iff.mp pr.odd_u)
      (Nat.odd_iff.mp pr.odd_v) admit pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).mp (free_false hf)
  have positive : 0<B := pr.base ▸ Nat.mul_pos (Nat.pow_pos (by decide)) pr.odd_u.pos
  exact (triplingFiniteUpper_comparison hp pr).mp (charged_original hp positive nc below)

def removed_physical : List (Nat × Nat × Nat) :=
  [(2,4,6),(2,4,7),(3,2,4),(3,3,5),(2,3,6)]

/-- Five full rows from the previous fourteen, with no new certificate input. -/
theorem original_rows {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (admit : B%9=1)
    (index : (g,d,triplingFiniteUpperPhase d u) ∈ removed_physical)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  have split : removed_physical.all (fun s => decide (s ∉ profiles))=true := by decide +kernel
  exact excluded_physical hp pr admit
    (of_decide_eq_true (List.all_eq_true.mp split _ index)) below

private theorem odd_rhs_mod8 (v : Nat) (ov : Odd v) : (1+4*v)%8=5 := by
  rcases ov with ⟨k,rfl⟩
  omega

private theorem shape_mod8 (u v : Nat) (ov : Odd v) (shape : 729*u=1+4*v) :
    u%8=5 := by
  have h : (729*u)%8=5 := (congrArg (fun n : Nat => n%8) shape).trans (odd_rhs_mod8 v ov)
  simpa only [Nat.mul_mod, Nat.reduceMod, Nat.one_mul, Nat.mod_mod] using h

private theorem admit_mod9 (u : Nat) (admit : (8*u)%9=1) : u%9=8 := by
  omega

private theorem crt72 (u : Nat) (h8 : u%8=5) (h9 : u%9=8) : u=53+72*(u/72) := by
  omega

private theorem cofactor_value (u v k : Nat) (hu : u=53+72*k)
    (shape : 729*u=1+4*v) : v=9659+13122*k := by
  omega

theorem coordinates_236 (u v : Nat) (ov : Odd v) (admit : (8*u)%9=1)
    (shape : 729*u=1+4*v) :
    ∃ k : Nat, u=53+72*k ∧ v=9659+13122*k := by
  have hu := crt72 u (shape_mod8 u v ov shape) (admit_mod9 u admit)
  exact ⟨u/72, hu, cofactor_value u v (u/72) hu shape⟩

theorem upper_orbit_236 (u v : Nat) (ov : Odd v) (admit : (8*u)%9=1)
    (shape : 729*u=1+4*v) : shortcutStep^[5] (9*(8*u)-1)=v := by
  obtain ⟨k,hu,hv⟩ := coordinates_236 u v ov admit shape
  have e : 9*(8*u)-1=3815+2^5*(162*k) := by
    rw [hu]
    norm_num
    omega
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[5] 3815=9659 by decide +kernel,
    show shortcutSlope 5 3815=81 by decide +kernel, hv]
  omega

/-- The entire (g;d,D)=(2;3,6) profile, for every admitted cofactor.
Only its own original induction hypothesis remains as a premise. -/
theorem clock_two_depth_three {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : Nat}
    (ov : Odd v) (admit : (8*u)%9=1) (shape : 729*u=1+4*v)
    (below : TriplingAgreementBelowWith rank P (8*u)) : P u ↔ P v := by
  obtain ⟨k,hu,_⟩ := coordinates_236 u v ov admit shape
  have pos : 0<8*u := by omega
  have blocked : ¬Free (8*u) := by
    intro hf
    have miss := hf (288,136) (by decide +kernel)
    have hit : (8*u)%288=136 := by rw [hu]; omega
    exact miss hit
  have paid := charged_original hp pos blocked below
  have lower := iter_label hp (shortcutFork_halvings 3 u)
  have upper := iter_label hp (upper_orbit_236 u v ov admit shape)
  exact lower.symm.trans (paid.trans upper)

/-- The full M9 reduction: exactly the nine original-parent callbacks remain. -/
theorem collatz (low : TriplingClockTwoNine.Remaining ReachesOne)
    (n : Nat) (pos : 0<n) : ReachesOne n :=
  TriplingClockTwoNine.collatz certified low n pos

#print axioms certified
#print axioms checked
#print axioms original_rows
#print axioms clock_two_depth_three
#print axioms collatz
end CollatzConjecture.TriplingClockTwoNineVerified
