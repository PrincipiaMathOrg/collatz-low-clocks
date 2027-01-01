import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 height 44 by a cofactor split: part 2 of 3 (classes 32 to 62)

The 93 classes of `ThreeSplit303A44` are split across 3 files only for the server's file size
limit. Each part is self contained and proves `cls<j>`, the label link on one class;
the assembly file `ThreeSplit303A44` proves the row callback from them and contains the Lean proof
that the classes partition the odd cofactors. See `ThreeSplit303A44` for the construction. -/

namespace CollatzConjecture.ThreeSplit303A44p2
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `359` runs -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d395 : Rn 37 129155035300084 40452147154 16 := by decide
theorem d396 : Rn 37 1162395317700755 3276623919338 18 := by decide
theorem d397 : Rn 41 229608951645556 40452147154 18 := by decide
theorem d398 : Rn 41 2066480564810003 121356441458 17 := by decide
theorem d399 : Rn 34 145299414710827 3276623919332 18 := by decide
theorem d400 : Rn 34 1307694732397442 121356441458 13 := by decide
theorem d401 : Rn 17 196375697464411 265406537465885 11 := by decide
theorem d402 : Rn 17 1767381277179698 3276623919332 5 := by decide
theorem d403 : Rn 28 183894571745362 265406537465885 18 := by decide
theorem d404 : Rn 28 1655051145708257 796219612397635 17 := by decide
theorem d405 : Rn 25 206881393213531 796219612397635 17 := by decide
theorem d406 : Rn 25 1861932538921778 29489615273990 12 := by decide
theorem d407 : Rn 7 1725958278497 3276623919338 5 := by decide
theorem d408 : Rn 7 5177874835487 29489615273990 6 := by decide
theorem d409 : Rn 8 983273201083 933341358842 5 := by decide
theorem d410 : Rn 8 8849458809746 2800024076522 4 := by decide
theorem d411 : Rn 34 124164954390619 2041217551783646 24 := by decide
theorem d412 : Rn 34 1117484589515570 2800024076522 16 := by decide
theorem d413 : Rn 45 116273354637394 2041217551783646 31 := by decide
theorem d414 : Rn 45 1046460191736545 75600650066060 26 := by decide
theorem d415 : Rn 23 132592165650523 8400072229562 12 := by decide
theorem d416 : Rn 23 1193329490854706 75600650066060 12 := by decide
theorem d417 : Rn 7 1474909801625 933341358842 4 := by decide
theorem d418 : Rn 7 4424729404871 8400072229562 5 := by decide
theorem d419 : Rn 27 213150526341364 31258477345 9 := by decide
theorem d420 : Rn 27 1918354737072275 2531936664940 11 := by decide
theorem d421 : Rn 32 252622846032427 843978888314 15 := by decide
theorem d422 : Rn 32 2273605614291842 31258477345 10 := by decide
theorem d423 : Rn 11 64017361602388 843978888314 3 := by decide
theorem d424 : Rn 11 576156254421491 205086869859995 6 := by decide
theorem d425 : Rn 38 199603236372562 205086869859995 24 := by decide
theorem d426 : Rn 38 1796429127353057 22787429984444 20 := by decide
theorem d427 : Rn 8 2667390066767 2531936664940 5 := by decide
theorem d428 : Rn 8 8002170200297 22787429984444 6 := by decide
theorem d429 : Rn 27 534130142478580 234990200276 10 := by decide
theorem d430 : Rn 27 4807171282307219 19034206222301 12 := by decide
theorem d431 : Rn 32 633043131824683 704970600826 14 := by decide
theorem d432 : Rn 32 5697388186422146 234990200276 11 := by decide
theorem d433 : Rn 11 160419976721236 704970600826 2 := by decide
theorem d434 : Rn 11 1443779790491123 171307856000656 5 := by decide
theorem d435 : Rn 38 500182227615826 171307856000656 23 := by decide
theorem d436 : Rn 38 4501640048542433 171307856000657 21 := by decide
theorem d437 : Rn 32 633043131826267 513923568001955 20 := by decide
theorem d438 : Rn 32 5697388186436402 171307856000657 17 := by decide
theorem d439 : Rn 43 592808566063186 513923568001955 27 := by decide
theorem d440 : Rn 43 5335277094568673 19034206222295 22 := by decide
theorem d441 : Rn 8 6684165696719 19034206222301 6 := by decide
theorem d442 : Rn 8 20052497090153 19034206222295 5 := by decide
theorem d443 : Rn 36 237762678620539 12063933521198 20 := by decide
theorem d444 : Rn 36 2139864107584850 108575401690712 20 := by decide
theorem d445 : Rn 18 53557008399442 108575401690712 12 := by decide
theorem d446 : Rn 18 482013075594977 108575401690705 10 := by decide
theorem d447 : Rn 17 241006537797490 1340437057910 6 := by decide
theorem d448 : Rn 17 2169058840177409 108575401690705 8 := by decide
theorem d449 : Rn 8 1412147682407 12063933521198 7 := by decide
theorem d450 : Rn 8 4236443047217 1340437057910 4 := by decide
theorem d451 : Rn 17 926536245309460 1717745266802 5 := by decide
theorem d452 : Rn 17 8338826207785139 15459707401213 5 := by decide
theorem d453 : Rn 39 270834195233035 1717745266802 20 := by decide
theorem d454 : Rn 39 2437507757097314 5153235800372 19 := by decide
theorem d455 : Rn 36 33854274404146 5153235800402 21 := by decide
theorem d456 : Rn 36 304688469637313 5153235800372 19 := by decide
theorem d457 : Rn 9 10857846624715 1717745266801 4 := by decide
theorem d458 : Rn 9 97720619622434 5153235800402 3 := by decide
theorem d459 : Rn 8 5428923312359 15459707401213 6 := by decide
theorem d460 : Rn 8 16286769937073 1717745266801 3 := by decide
theorem d461 : Rn 36 15850845239851 29787490178 17 := by decide
theorem d462 : Rn 36 142657607158658 9929163392 14 := by decide
theorem d463 : Rn 8 94143178829 29787490178 4 := by decide
theorem d464 : Rn 8 282429536483 9929163392 2 := by decide
theorem d465 : Rn 35 346076787767851 433573468114 16 := by decide
theorem d466 : Rn 35 3114691089910658 144524489372 13 := by decide
theorem d467 : Rn 47 648162104574331 144524489372 22 := by decide
theorem d468 : Rn 47 5833458941168978 316075058254865 27 := by decide
theorem d469 : Rn 18 155910402229339 316075058254865 12 := by decide
theorem d470 : Rn 18 1403193620064050 1300720404341 5 := by decide
theorem d471 : Rn 8 4110918808781 433573468114 3 := by decide
theorem d472 : Rn 8 12332756426339 1300720404341 3 := by decide
theorem d473 : Rn 36 174359297654875 238865883719311 23 := by decide
theorem d474 : Rn 36 1569233678893874 982987175801 16 := by decide
theorem d475 : Rn 31 441346972188907 238865883719318 19 := by decide
theorem d476 : Rn 31 3972122749700162 238865883719311 17 := by decide
theorem d477 : Rn 39 154986042359890 716597651157956 26 := by decide
theorem d478 : Rn 39 1394874381239009 238865883719318 23 := by decide
theorem d479 : Rn 23 418934821257451 2948961527399 10 := by decide
theorem d480 : Rn 23 3770413391317058 716597651157956 13 := by decide
theorem d481 : Rn 8 3106724901293 982987175801 4 := by decide
theorem d482 : Rn 8 9320174703875 2948961527399 4 := by decide
theorem d483 : Rn 42 947658764059156 83478521852 18 := by decide
theorem d484 : Rn 42 8528928876532403 751306696655 18 := by decide
theorem d485 : Rn 32 674651600584948 83478521852 12 := by decide
theorem d486 : Rn 32 6071864405264531 6761760269894 14 := by decide
theorem d487 : Rn 35 599690311630939 14787969710253524 25 := by decide
theorem d488 : Rn 35 5397212804678450 6761760269894 16 := by decide
theorem d489 : Rn 46 561575563886674 14787969710253524 32 := by decide
theorem d490 : Rn 46 5054180074980065 547702581861242 27 := by decide
theorem d491 : Rn 16 607872045332827 547702581861242 10 := by decide
theorem d492 : Rn 16 5470848407995442 60855842429027 6 := by decide
theorem d493 : Rn 34 899535467446363 4929323236750919 23 := by decide
theorem d494 : Rn 34 8095819207017266 60855842429027 17 := by decide
theorem d495 : Rn 45 842363345829970 4929323236750919 30 := by decide
theorem d496 : Rn 45 7581270112469729 20285280809675 23 := by decide
theorem d497 : Rn 32 674651600584786 1643107745583680 21 := by decide
theorem d498 : Rn 32 6071864405263073 20285280809675 15 := by decide
theorem d499 : Rn 21 720440942616667 1643107745583680 14 := by decide
theorem d500 : Rn 21 6483968483550002 182567527287077 10 := by decide
theorem d501 : Rn 43 631772509372498 1643107745583697 28 := by decide
theorem d502 : Rn 43 5685952584352481 182567527287077 24 := by decide
theorem d503 : Rn 32 674651600584795 1643107745583697 21 := by decide
theorem d504 : Rn 32 6071864405263154 2253920089964 13 := by decide
theorem d505 : Rn 8 7123500531245 751306696655 3 := by decide
theorem d506 : Rn 8 21370501593731 2253920089964 3 := by decide
theorem d507 : Rn 41 39659728009483 188654104448 21 := by decide
theorem d508 : Rn 41 356937552085346 188654104439 19 := by decide
theorem d509 : Rn 38 44617194010891 62884701485 18 := by decide
theorem d510 : Rn 38 401554746098018 188654104439 17 := by decide
theorem d511 : Rn 47 94008244174939 5093660820055 27 := by decide
theorem d512 : Rn 47 846074197574450 62884701485 21 := by decide
theorem d513 : Rn 39 89234388025426 137528842141484 25 := by decide
theorem d514 : Rn 39 803109492228833 5093660820055 20 := by decide
theorem d515 : Rn 28 95290823540827 137528842141484 18 := by decide
theorem d516 : Rn 28 857617411867442 565962313340 11 := by decide
theorem d517 : Rn 8 596240132573 188654104448 4 := by decide
theorem d518 : Rn 8 1788720397715 565962313340 4 := by decide
theorem d519 : Rn 30 327666691473499 13136283167501 16 := by decide
theorem d520 : Rn 30 2949000223261490 486529006204 11 := by decide
theorem d521 : Rn 8 4613015762525 486529006204 3 := by decide
theorem d522 : Rn 8 13839047287571 13136283167501 5 := by decide
theorem d523 : Rn 41 507227047723252 9929163392 16 := by decide
theorem d524 : Rn 41 4565043429509267 7238360112707 20 := by decide
theorem d525 : Rn 47 1202315964973300 9929163392 19 := by decide
theorem d526 : Rn 47 10820843684759699 195435723043010 26 := by decide
theorem d527 : Rn 28 406239826673746 195435723043010 17 := by decide
theorem d528 : Rn 28 3656158440063713 7238360112704 12 := by decide
theorem d529 : Rn 8 7625597484989 7238360112707 5 := by decide
theorem d530 : Rn 8 22876792454963 7238360112704 4 := by decide
theorem d531 : Rn 26 73975770906715 427063246649986 18 := by decide
theorem d532 : Rn 26 665781938160434 65091182236 8 := by decide
theorem d533 : Rn 28 295903083626866 1757461920371 13 := by decide
theorem d534 : Rn 28 2663127752641793 427063246649986 16 := by decide
theorem d535 : Rn 20 93625585053643 1757461920371 9 := by decide
theorem d536 : Rn 20 842630265482786 142354415549740 11 := by decide
theorem d537 : Rn 47 291920337174331 142354415549740 29 := by decide
theorem d538 : Rn 47 2627283034568978 585820640123 22 := by decide
theorem d539 : Rn 8 1851482516933 65091182236 2 := by decide
theorem d540 : Rn 8 5554447550795 585820640123 3 := by decide
theorem d541 : Rn 44 1040893914120283 451191113691830 27 := by decide
theorem d542 : Rn 44 9368045227082546 618917851430 19 := by decide
theorem d543 : Rn 28 937862315901010 1353573341075494 18 := by decide
theorem d544 : Rn 28 8440760843109089 451191113691830 15 := by decide
theorem d545 : Rn 47 925239034773586 36546480209038402 33 := by decide
theorem d546 : Rn 47 8327151312962273 1353573341075494 28 := by decide
theorem d547 : Rn 36 988036020043867 36546480209038402 26 := by decide
theorem d548 : Rn 36 8892324180394802 5570260662863 16 := by decide
theorem d549 : Rn 8 5868258146885 618917851430 3 := by decide
theorem d550 : Rn 8 17604774440651 5570260662863 4 := by decide
theorem d551 : Rn 38 54010287489268 8458176224 16 := by decide
theorem d552 : Rn 38 486092587403411 76123586005 16 := by decide
theorem d553 : Rn 34 30380786710795 8458176224 14 := by decide
theorem d554 : Rn 34 273427080397154 25374528667 13 := by decide
theorem d555 : Rn 29 949399584715 2055336822128 19 := by decide
theorem d556 : Rn 29 8544596262434 25374528667 13 := by decide
theorem d557 : Rn 18 82120746212443 55494094197449 11 := by decide
theorem d558 : Rn 18 739086715911986 2055336822128 6 := by decide
theorem d559 : Rn 29 76901366366290 55494094197449 18 := by decide
theorem d560 : Rn 29 692112297296609 499446847777013 18 := by decide
theorem d561 : Rn 26 86514037162075 499446847777013 18 := by decide
theorem d562 : Rn 26 778626334458674 18498031399154 13 := by decide
theorem d563 : Rn 8 721764371009 76123586005 3 := by decide
theorem d564 : Rn 8 2165293113023 18498031399154 7 := by decide
theorem d565 : Rn 9 1820101457323 2591511645293 6 := by decide
theorem d566 : Rn 9 16380913115906 7774534935872 5 := by decide
theorem d567 : Rn 31 387850369499380 863837215100 14 := by decide
theorem d568 : Rn 31 3490653325494419 7774534935872 14 := by decide
theorem d569 : Rn 45 322844101705819 209912443268435 28 := by decide
theorem d570 : Rn 45 2905596915352370 863837215100 21 := by decide
theorem d571 : Rn 31 387850369499227 629737329805271 20 := by decide
theorem d572 : Rn 31 3490653325493042 209912443268435 17 := by decide
theorem d573 : Rn 42 363199614419026 629737329805271 27 := by decide
theorem d574 : Rn 42 3268796529771233 23323604807603 22 := by decide
theorem d575 : Rn 28 436331665686619 23323604807602 15 := by decide
theorem d576 : Rn 28 3926984991179570 23323604807603 13 := by decide
theorem d577 : Rn 25 490873123897435 69970814422805 14 := by decide
theorem d578 : Rn 25 4417858115076914 23323604807602 11 := by decide
theorem d579 : Rn 28 436331665686610 629737329805244 18 := by decide
theorem d580 : Rn 28 3926984991179489 69970814422805 14 := by decide
theorem d581 : Rn 47 430458802274386 153026171142674777 35 := by decide
theorem d582 : Rn 47 3874129220469473 629737329805244 28 := by decide
theorem d583 : Rn 36 459674511999067 153026171142674777 28 := by decide
theorem d584 : Rn 36 4137070607991602 69970814422816 19 := by decide
theorem d585 : Rn 8 2730152185985 2591511645293 5 := by decide
theorem d586 : Rn 8 8190456557951 69970814422816 7 := by decide
theorem d587 : Rn 38 504878774354164 79065560344 16 := by decide
theorem d588 : Rn 38 4543908969187475 2134770129262 17 := by decide
theorem d589 : Rn 33 425991465859339 79065560344 13 := by decide
theorem d590 : Rn 33 3833923192734050 172916380469411 18 := by decide
theorem d591 : Rn 41 149593710919060 172916380470116 26 := by decide
theorem d592 : Rn 41 1346343398271539 172916380469411 24 := by decide
theorem d593 : Rn 28 359430299320276 172916380470116 17 := by decide
theorem d594 : Rn 28 3234872693882483 19212931163348 13 := by decide
theorem d595 : Rn 23 909807945154642 19212931163348 11 := by decide
theorem d596 : Rn 23 8188271506391777 172916380470131 11 := by decide
theorem d597 : Rn 25 1213077260206171 57638793490043 13 := by decide
theorem d598 : Rn 25 10917695341855538 172916380470131 12 := by decide
theorem d599 : Rn 28 1078290897961042 518749141410388 17 := by decide
theorem d600 : Rn 28 9704618081649377 57638793490043 13 := by decide
theorem d601 : Rn 47 1063777499873362 126056041362724486 34 := by decide
theorem d602 : Rn 47 9573997498860257 518749141410388 27 := by decide
theorem d603 : Rn 36 1135977242296411 126056041362724486 27 := by decide
theorem d604 : Rn 36 10223795180667698 518749141410422 20 := by decide
theorem d605 : Rn 8 6746927815937 2134770129262 4 := by decide
theorem d606 : Rn 8 20240783447807 518749141410422 8 := by decide
theorem d607 : Rn 38 35224100536564 16548605657 17 := by decide
theorem d608 : Rn 38 317016904829075 1340437057919 19 := by decide
theorem d609 : Rn 38 35224100536852 16548605657 17 := by decide
theorem d610 : Rn 38 317016904831667 446812352644 18 := by decide
theorem d611 : Rn 45 55662776156251 12063933521192 27 := by decide
theorem d612 : Rn 45 500964985406258 446812352644 22 := by decide
theorem d613 : Rn 29 50153065021522 12063933521192 17 := by decide
theorem d614 : Rn 29 451377585193697 12063933521191 15 := by decide
theorem d615 : Rn 26 56422198149211 12063933521191 15 := by decide
theorem d616 : Rn 26 507799783342898 12063933521198 13 := by decide
theorem d617 : Rn 8 470715894137 1340437057919 6 := by decide
theorem d618 : Rn 9 4330586226043 6166010466380 6 := by decide
theorem d619 : Rn 9 38975276034386 166482282592205 7 := by decide
theorem d620 : Rn 35 546854160826459 1498340543329675 23 := by decide
theorem d621 : Rn 35 4921687447438130 166482282592205 19 := by decide
theorem d622 : Rn 46 512097540636754 1498340543329675 30 := by decide
theorem d623 : Rn 46 4608877865730785 499446847776557 27 := by decide
theorem d624 : Rn 24 583969750843483 55494094197395 13 := by decide
theorem d625 : Rn 24 5255727757591346 499446847776557 13 := by decide
theorem d626 : Rn 8 6495879339065 6166010466380 5 := by decide
theorem d627 : Rn 8 19487638017191 55494094197395 6 := by decide
theorem d628 : Rn 9 5000048831035 2373070050668 5 := by decide
theorem d629 : Rn 9 45000439479314 21357630456004 5 := by decide
theorem d630 : Rn 25 449496845254747 576656022312086 16 := by decide
theorem d631 : Rn 25 4045471607292722 21357630456004 11 := by decide
theorem d632 : Rn 36 420928001409106 576656022312086 23 := by decide
theorem d633 : Rn 36 3788352012681953 2373070050667 16 := by decide
theorem d634 : Rn 27 599329127006299 192218674104020 16 := by decide
theorem d635 : Rn 27 5393962143056690 2373070050667 10 := by decide
theorem d636 : Rn 38 561237335212114 192218674104020 23 := by decide
theorem d637 : Rn 38 5051136016909025 21357630456002 19 := by decide
theorem d638 : Rn 8 7500073246553 2373070050668 4 := by decide
theorem d639 : Rn 8 22500219739655 21357630456002 5 := by decide
theorem d640 : Rn 41 65751654334843 34752071872 19 := by decide
theorem d641 : Rn 41 591764889013586 312768646847 19 := by decide
theorem d642 : Rn 12 15816054042964 34752071872 2 := by decide
theorem d643 : Rn 12 142344486386675 25334260394504 6 := by decide
theorem d644 : Rn 39 49313740750930 25334260394504 24 := by decide
theorem d645 : Rn 39 443823666758369 8444753464835 21 := by decide
theorem d646 : Rn 9 659002251791 312768646847 5 := by decide
theorem d647 : Rn 9 1977006755369 8444753464835 7 := by decide
theorem d648 : Rn 19 329673140591707 37130106504059 10 := by decide
theorem d649 : Rn 19 2967058265325362 1375189129780 5 := by decide
theorem d650 : Rn 48 1370541244023163 458396376596 23 := by decide
theorem d651 : Rn 48 12334871196208466 37130106504059 25 := by decide
theorem d652 : Rn 45 1541858899527019 1375189129781 22 := by decide
theorem d653 : Rn 45 13876730095743170 458396376596 19 := by decide
theorem d654 : Rn 12 208621284280660 1375189129781 3 := by decide
theorem d655 : Rn 12 1877591558525939 1002512875609433 7 := by decide
theorem d656 : Rn 39 650471723237458 1002512875609433 25 := by decide
theorem d657 : Rn 39 5854245509137121 334170958536479 22 := by decide
theorem d658 : Rn 33 823253274722395 111390319512157 19 := by decide
theorem d659 : Rn 33 7409279472501554 334170958536479 18 := by decide
theorem d660 : Rn 44 770929449762898 111390319512157 26 := by decide
theorem d661 : Rn 44 6938365047866081 37130106504053 23 := by decide
theorem d662 : Rn 9 8692553511695 1375189129780 4 := by decide
theorem d663 : Rn 9 26077660535081 37130106504053 6 := by decide
theorem d664 : Rn 37 787258646987284 27397136026 14 := by decide
theorem d665 : Rn 37 7085327822885555 6657504054281 17 := by decide
theorem d666 : Rn 46 552916909817947 59917536488492 27 := by decide
theorem d667 : Rn 46 4976252188361522 27397136026 18 := by decide
theorem d668 : Rn 38 524839097991250 1617773485189279 25 := by decide
theorem d669 : Rn 38 4723551881921249 59917536488492 20 := by decide
theorem d670 : Rn 27 560460501614683 1617773485189279 18 := by decide
theorem d671 : Rn 27 5044144514532146 59917536488497 13 := by decide
theorem d672 : Rn 9 4675777881743 6657504054281 6 := by decide
theorem d673 : Rn 9 14027333645225 59917536488497 7 := by decide
theorem d674 : Rn 37 2139864107581972 223406176319 15 := by decide
theorem d675 : Rn 37 19258776968237747 6031966760587 16 := by decide
theorem d676 : Rn 43 1690756825741579 54287700845273 24 := by decide
theorem d677 : Rn 43 15216811431674210 223406176319 17 := by decide
theorem d678 : Rn 44 1127171217162322 54287700845273 25 := by decide
theorem d679 : Rn 44 10144540954460897 162863102535821 24 := by decide
theorem d680 : Rn 10 228767924549620 162863102535821 6 := by decide
theorem d681 : Rn 10 2058911320946579 488589307607441 5 := by decide
theorem d682 : Rn 48 2003859941621842 118727201748608011 34 := by decide
theorem d683 : Rn 48 18034739474596577 488589307607441 27 := by decide
theorem d684 : Rn 37 2139864107581531 118727201748608011 27 := by decide
theorem d685 : Rn 37 19258776968233778 488589307607465 20 := by decide
theorem d686 : Rn 9 12709329141647 6031966760587 5 := by decide
theorem d687 : Rn 9 38127987424937 488589307607465 8 := by decide
theorem d688 : Rn 39 495485680877947 1047526737848 19 := by decide
theorem d689 : Rn 39 4459371127901522 3142580213542 18 := by decide
theorem d690 : Rn 31 470324298645595 28283221921862 17 := by decide
theorem d691 : Rn 31 4232918687810354 1047526737848 12 := by decide
theorem d692 : Rn 9 6621403577501 3142580213542 5 := by decide
theorem d693 : Rn 9 19864210732499 28283221921862 6 := by decide
theorem d694 : Rn 40 540102874888459 1712780685107 20 := by decide
theorem d695 : Rn 40 4860925873996130 5138342055298 19 := by decide
theorem d696 : Rn 38 15002857635787 5138342055314 23 := by decide
theorem d697 : Rn 38 135025718722082 5138342055298 21 := by decide
theorem d698 : Rn 9 10826465565106 570926895035 3 := by decide
theorem d699 : Rn 9 97438190085953 5138342055314 3 := by decide
theorem d700 : Rn 9 3608821855037 1712780685107 5 := by decide
theorem d701 : Rn 9 10826465565107 570926895035 3 := by decide
theorem d702 : Rn 31 1134387265492 1841859809200 20 := by decide
theorem d703 : Rn 31 10209485389427 7579669997 13 := by decide
theorem d704 : Rn 45 688362998465044 7579669997 18 := by decide
theorem d705 : Rn 45 6195266986185395 1841859809201 21 := by decide
theorem d706 : Rn 32 1653936633151732 1841859809201 14 := by decide
theorem d707 : Rn 32 14885429698365587 5525579427599 13 := by decide
theorem d708 : Rn 9 11642373114941 1841859809200 4 := by decide
theorem d709 : Rn 9 34927119344819 5525579427599 4 := by decide
theorem d710 : Rn 10 3159026667307 749651836090 5 := by decide
theorem d711 : Rn 10 28431240005762 2248955508269 4 := by decide
theorem d712 : Rn 32 673165583843572 249883945364 13 := by decide
theorem d713 : Rn 32 6058490254592147 2248955508269 13 := by decide
theorem d714 : Rn 46 560338613305435 60721798723237 27 := by decide
theorem d715 : Rn 46 5043047519748914 249883945364 20 := by decide
theorem d716 : Rn 32 673165583843419 60721798723235 18 := by decide
theorem d717 : Rn 32 6058490254590770 60721798723237 16 := by decide
theorem d718 : Rn 26 851975192051803 182165396169701 15 := by decide
theorem d719 : Rn 26 7667776728466226 60721798723235 12 := by decide
theorem d720 : Rn 29 757311281823826 546496188509102 18 := by decide
theorem d721 : Rn 29 6815801536414433 182165396169701 15 := by decide
theorem d722 : Rn 48 747118151073874 44266191269237353 34 := by decide
theorem d723 : Rn 48 6724063359664865 546496188509102 28 := by decide
theorem d724 : Rn 37 797825877147739 44266191269237353 27 := by decide
theorem d725 : Rn 37 7180432894329650 20240599574413 18 := by decide
theorem d726 : Rn 9 4738540000961 749651836090 4 := by decide
theorem d727 : Rn 9 14215620002879 20240599574413 6 := by decide
theorem d728 : Rn 10 7845264902251 16755463223855 7 := by decide
theorem d729 : Rn 10 70607384120258 50266389671554 6 := by decide
theorem d730 : Rn 32 1671768834048244 16755463223864 16 := by decide
theorem d731 : Rn 32 15045919506434195 50266389671554 15 := by decide
theorem d732 : Rn 48 1855425871872091 1357192521131789 30 := by decide
theorem d733 : Rn 48 16698832846848818 16755463223864 24 := by decide
theorem d734 : Rn 29 1880739938304091 1357192521131789 18 := by decide
theorem d735 : Rn 29 16926659444736818 150799169014645 14 := by decide
theorem d736 : Rn 19 1338925209984082 452397507043936 11 := by decide
theorem d737 : Rn 19 12050326889856737 150799169014645 8 := by decide
theorem d738 : Rn 38 1320903770112082 12214732690186285 26 := by decide
theorem d739 : Rn 38 11888133931008737 452397507043936 21 := by decide
theorem d740 : Rn 27 1410554953728091 12214732690186285 19 := by decide
theorem d741 : Rn 27 12694994583552818 150799169014649 13 := by decide
theorem d742 : Rn 9 11767897353377 16755463223855 6 := by decide
theorem d743 : Rn 9 35303692060127 150799169014649 7 := by decide
theorem d744 : Rn 10 5167414482283 3678755036705 6 := by decide
theorem d745 : Rn 10 46506730340546 11036265110111 5 := by decide
theorem d746 : Rn 36 652526462435419 24136311795809962 26 := by decide
theorem d747 : Rn 36 5872738161918770 11036265110111 17 := by decide
theorem d748 : Rn 47 611053587136594 24136311795809962 33 := by decide
theorem d749 : Rn 47 5499482284229345 297979157972963 27 := by decide
theorem d750 : Rn 17 661429053732187 297979157972963 10 := by decide
theorem d751 : Rn 17 5952861483589682 33108795330329 6 := by decide
theorem d752 : Rn 9 7751121723425 3678755036705 5 := by decide
theorem d753 : Rn 9 23253365170271 33108795330329 6 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {i m c S E Q R : ℕ} (hsrc : 272 + 432*i = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 3*c ≤ Q) (hR : 3*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  have h1 : 3*(2^S*3^E*m) ≤ R*m := by
    calc 3*(2^S*3^E*m) = (3*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-- **The folded helper step.** One parent `c + 2^S 3^E m` of the class, bought by `below` and
run on both arms in a single lemma: the whole `q` / `lo` / `up` block of one helper, with the
numeral side conditions bundled into `hn` so a call site is one line. `hlo` and `hup` are the
two `decide` facts of the helper's centre and of `9c - 1`. -/
theorem link {i m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 272 + 432*i = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 3*c ≤ Q ∧ 3*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (vl + 3^Dl*m) ↔ P (vu + 3^Du*m) := by
  obtain ⟨hS, hE, hc9, hc0, hQ, hR, hu, hDl, hDu⟩ := hn
  obtain ⟨m288, m144, m9⟩ := facts c S E m hS hE
  have hbot : Bottom (c + 2^S*3^E*m) := by
    rcases hb with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have q := buyC hp hsrc hbot (by omega) hc0 hQ hR below
  have hl2 : P (c + 2^S*3^E*m) ↔ P (vl + 3^Dl*m) := arm hp hlo.1 hlo.2 hDl
  have hu2 : P (9*(c + 2^S*3^E*m) - 1) ↔ P (vu + 3^Du*m) :=
    up hp (by omega) hu hup.1 hup.2 hDu
  exact hl2.symm.trans (q.trans hu2)

/-! ## The classes -/

/-- The class `n = 55 mod 128` of height 44: 6 parents link the two labels. -/
theorem cls32 (i m : ℕ) (h : 272 + 432*i = 2^44*(55 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(55 + 128*m)) ↔ P (1 + 2^45*(55 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*55 + 2^51*m := by rw [h]; ring
  have e1 : P (40452147154 + 3^23*m) ↔ P (3276623919338 + 3^27*m) :=
    link hp 129155035300084 37 7 hsrc (Or.inl (by norm_num)) d395 d396 (by norm_num) below
  have e2 : P (40452147154 + 3^23*m) ↔ P (121356441458 + 3^24*m) :=
    link hp 229608951645556 41 5 hsrc (Or.inl (by norm_num)) d397 d398 (by norm_num) below
  have e3 : P (3276623919332 + 3^27*m) ↔ P (121356441458 + 3^24*m) :=
    link hp 145299414710827 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d399 d400 (by norm_num) below
  have e4 : P (265406537465885 + 3^31*m) ↔ P (3276623919332 + 3^27*m) :=
    link hp 196375697464411 17 20 hsrc (Or.inr (Or.inl (by norm_num))) d401 d402 (by norm_num) below
  have e5 : P (265406537465885 + 3^31*m) ↔ P (796219612397635 + 3^32*m) :=
    link hp 183894571745362 28 13 hsrc (Or.inr (Or.inr (by norm_num))) d403 d404 (by norm_num) below
  have e6 : P (796219612397635 + 3^32*m) ↔ P (29489615273990 + 3^29*m) :=
    link hp 206881393213531 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d405 d406 (by norm_num) below
  have L10 := lab_odd hp 21 (55 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(55 + 128*m)) ↔ P (3276623919338 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(55 + 128*m) = 1725958278497 + 2^7*3^22*m by ring]
    exact arm hp d407.1 d407.2 (by norm_num)
  have L20 := lab_odd hp 22 (55 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(55 + 128*m)) ↔ P (29489615273990 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(55 + 128*m) = 5177874835487 + 2^7*3^23*m by ring]
    exact arm hp d408.1 d408.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 47 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls33 (i m : ℕ) (h : 272 + 432*i = 2^44*(47 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(47 + 128*m)) ↔ P (1 + 2^45*(47 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*47 + 2^51*m := by rw [h]; ring
  have e1 : P (933341358842 + 3^26*m) ↔ P (2800024076522 + 3^27*m) :=
    link hp 983273201083 8 21 hsrc (Or.inr (Or.inl (by norm_num))) d409 d410 (by norm_num) below
  have e2 : P (2041217551783646 + 3^33*m) ↔ P (2800024076522 + 3^27*m) :=
    link hp 124164954390619 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d411 d412 (by norm_num) below
  have e3 : P (2041217551783646 + 3^33*m) ↔ P (75600650066060 + 3^30*m) :=
    link hp 116273354637394 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d413 d414 (by norm_num) below
  have e4 : P (8400072229562 + 3^28*m) ↔ P (75600650066060 + 3^30*m) :=
    link hp 132592165650523 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d415 d416 (by norm_num) below
  have L10 := lab_odd hp 21 (47 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(47 + 128*m)) ↔ P (933341358842 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(47 + 128*m) = 1474909801625 + 2^7*3^22*m by ring]
    exact arm hp d417.1 d417.2 (by norm_num)
  have L20 := lab_odd hp 22 (47 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(47 + 128*m)) ↔ P (8400072229562 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(47 + 128*m) = 4424729404871 + 2^7*3^23*m by ring]
    exact arm hp d418.1 d418.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 85 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls34 (i m : ℕ) (h : 272 + 432*i = 2^44*(85 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(85 + 256*m)) ↔ P (1 + 2^45*(85 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*85 + 2^52*m := by rw [h]; ring
  have e1 : P (31258477345 + 3^23*m) ↔ P (2531936664940 + 3^27*m) :=
    link hp 213150526341364 27 14 hsrc (Or.inl (by norm_num)) d419 d420 (by norm_num) below
  have e2 : P (843978888314 + 3^26*m) ↔ P (31258477345 + 3^23*m) :=
    link hp 252622846032427 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d421 d422 (by norm_num) below
  have e3 : P (843978888314 + 3^26*m) ↔ P (205086869859995 + 3^31*m) :=
    link hp 64017361602388 11 23 hsrc (Or.inl (by norm_num)) d423 d424 (by norm_num) below
  have e4 : P (205086869859995 + 3^31*m) ↔ P (22787429984444 + 3^29*m) :=
    link hp 199603236372562 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d425 d426 (by norm_num) below
  have L10 := lab_odd hp 21 (85 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(85 + 256*m)) ↔ P (2531936664940 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(85 + 256*m) = 2667390066767 + 2^8*3^22*m by ring]
    exact arm hp d427.1 d427.2 (by norm_num)
  have L20 := lab_odd hp 22 (85 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(85 + 256*m)) ↔ P (22787429984444 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(85 + 256*m) = 8002170200297 + 2^8*3^23*m by ring]
    exact arm hp d428.1 d428.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 213 mod 256` of height 44: 6 parents link the two labels. -/
theorem cls35 (i m : ℕ) (h : 272 + 432*i = 2^44*(213 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(213 + 256*m)) ↔ P (1 + 2^45*(213 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*213 + 2^52*m := by rw [h]; ring
  have e1 : P (234990200276 + 3^24*m) ↔ P (19034206222301 + 3^28*m) :=
    link hp 534130142478580 27 14 hsrc (Or.inl (by norm_num)) d429 d430 (by norm_num) below
  have e2 : P (704970600826 + 3^25*m) ↔ P (234990200276 + 3^24*m) :=
    link hp 633043131824683 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d431 d432 (by norm_num) below
  have e3 : P (704970600826 + 3^25*m) ↔ P (171307856000656 + 3^30*m) :=
    link hp 160419976721236 11 23 hsrc (Or.inl (by norm_num)) d433 d434 (by norm_num) below
  have e4 : P (171307856000656 + 3^30*m) ↔ P (171307856000657 + 3^30*m) :=
    link hp 500182227615826 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d435 d436 (by norm_num) below
  have e5 : P (513923568001955 + 3^31*m) ↔ P (171307856000657 + 3^30*m) :=
    link hp 633043131826267 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d437 d438 (by norm_num) below
  have e6 : P (513923568001955 + 3^31*m) ↔ P (19034206222295 + 3^28*m) :=
    link hp 592808566063186 43 4 hsrc (Or.inr (Or.inr (by norm_num))) d439 d440 (by norm_num) below
  have L10 := lab_odd hp 21 (213 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(213 + 256*m)) ↔ P (19034206222301 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(213 + 256*m) = 6684165696719 + 2^8*3^22*m by ring]
    exact arm hp d441.1 d441.2 (by norm_num)
  have L20 := lab_odd hp 22 (213 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(213 + 256*m)) ↔ P (19034206222295 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(213 + 256*m) = 20052497090153 + 2^8*3^23*m by ring]
    exact arm hp d442.1 d442.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 45 mod 256` of height 44: 3 parents link the two labels. -/
theorem cls36 (i m : ℕ) (h : 272 + 432*i = 2^44*(45 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(45 + 256*m)) ↔ P (1 + 2^45*(45 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*45 + 2^52*m := by rw [h]; ring
  have e1 : P (12063933521198 + 3^29*m) ↔ P (108575401690712 + 3^31*m) :=
    link hp 237762678620539 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d443 d444 (by norm_num) below
  have e2 : P (108575401690712 + 3^31*m) ↔ P (108575401690705 + 3^31*m) :=
    link hp 53557008399442 18 19 hsrc (Or.inr (Or.inr (by norm_num))) d445 d446 (by norm_num) below
  have e3 : P (1340437057910 + 3^27*m) ↔ P (108575401690705 + 3^31*m) :=
    link hp 241006537797490 17 21 hsrc (Or.inr (Or.inr (by norm_num))) d447 d448 (by norm_num) below
  have L10 := lab_odd hp 21 (45 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(45 + 256*m)) ↔ P (12063933521198 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(45 + 256*m) = 1412147682407 + 2^8*3^22*m by ring]
    exact arm hp d449.1 d449.2 (by norm_num)
  have L20 := lab_odd hp 22 (45 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(45 + 256*m)) ↔ P (1340437057910 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(45 + 256*m) = 4236443047217 + 2^8*3^23*m by ring]
    exact arm hp d450.1 d450.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 173 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls37 (i m : ℕ) (h : 272 + 432*i = 2^44*(173 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(173 + 256*m)) ↔ P (1 + 2^45*(173 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*173 + 2^52*m := by rw [h]; ring
  have e1 : P (1717745266802 + 3^26*m) ↔ P (15459707401213 + 3^28*m) :=
    link hp 926536245309460 17 21 hsrc (Or.inl (by norm_num)) d451 d452 (by norm_num) below
  have e2 : P (1717745266802 + 3^26*m) ↔ P (5153235800372 + 3^27*m) :=
    link hp 270834195233035 39 6 hsrc (Or.inr (Or.inl (by norm_num))) d453 d454 (by norm_num) below
  have e3 : P (5153235800402 + 3^27*m) ↔ P (5153235800372 + 3^27*m) :=
    link hp 33854274404146 36 6 hsrc (Or.inr (Or.inr (by norm_num))) d455 d456 (by norm_num) below
  have e4 : P (1717745266801 + 3^26*m) ↔ P (5153235800402 + 3^27*m) :=
    link hp 10857846624715 9 22 hsrc (Or.inr (Or.inl (by norm_num))) d457 d458 (by norm_num) below
  have L10 := lab_odd hp 21 (173 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(173 + 256*m)) ↔ P (15459707401213 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(173 + 256*m) = 5428923312359 + 2^8*3^22*m by ring]
    exact arm hp d459.1 d459.2 (by norm_num)
  have L20 := lab_odd hp 22 (173 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(173 + 256*m)) ↔ P (1717745266801 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(173 + 256*m) = 16286769937073 + 2^8*3^23*m by ring]
    exact arm hp d460.1 d460.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 3 mod 256` of height 44: 1 parents link the two labels. -/
theorem cls38 (i m : ℕ) (h : 272 + 432*i = 2^44*(3 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(3 + 256*m)) ↔ P (1 + 2^45*(3 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*3 + 2^52*m := by rw [h]; ring
  have e1 : P (29787490178 + 3^26*m) ↔ P (9929163392 + 3^25*m) :=
    link hp 15850845239851 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d461 d462 (by norm_num) below
  have L10 := lab_odd hp 21 (3 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(3 + 256*m)) ↔ P (29787490178 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(3 + 256*m) = 94143178829 + 2^8*3^22*m by ring]
    exact arm hp d463.1 d463.2 (by norm_num)
  have L20 := lab_odd hp 22 (3 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(3 + 256*m)) ↔ P (9929163392 + 3^25*m) := by
    rw [L20, show 2 + 3^23*(3 + 256*m) = 282429536483 + 2^8*3^23*m by ring]
    exact arm hp d464.1 d464.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 131 mod 256` of height 44: 3 parents link the two labels. -/
theorem cls39 (i m : ℕ) (h : 272 + 432*i = 2^44*(131 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(131 + 256*m)) ↔ P (1 + 2^45*(131 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*131 + 2^52*m := by rw [h]; ring
  have e1 : P (433573468114 + 3^25*m) ↔ P (144524489372 + 3^24*m) :=
    link hp 346076787767851 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d465 d466 (by norm_num) below
  have e2 : P (144524489372 + 3^24*m) ↔ P (316075058254865 + 3^31*m) :=
    link hp 648162104574331 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d467 d468 (by norm_num) below
  have e3 : P (316075058254865 + 3^31*m) ↔ P (1300720404341 + 3^26*m) :=
    link hp 155910402229339 18 19 hsrc (Or.inr (Or.inl (by norm_num))) d469 d470 (by norm_num) below
  have L10 := lab_odd hp 21 (131 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(131 + 256*m)) ↔ P (433573468114 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(131 + 256*m) = 4110918808781 + 2^8*3^22*m by ring]
    exact arm hp d471.1 d471.2 (by norm_num)
  have L20 := lab_odd hp 22 (131 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(131 + 256*m)) ↔ P (1300720404341 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(131 + 256*m) = 12332756426339 + 2^8*3^23*m by ring]
    exact arm hp d472.1 d472.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 99 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls40 (i m : ℕ) (h : 272 + 432*i = 2^44*(99 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(99 + 256*m)) ↔ P (1 + 2^45*(99 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*99 + 2^52*m := by rw [h]; ring
  have e1 : P (238865883719311 + 3^31*m) ↔ P (982987175801 + 3^26*m) :=
    link hp 174359297654875 36 8 hsrc (Or.inr (Or.inl (by norm_num))) d473 d474 (by norm_num) below
  have e2 : P (238865883719318 + 3^31*m) ↔ P (238865883719311 + 3^31*m) :=
    link hp 441346972188907 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d475 d476 (by norm_num) below
  have e3 : P (716597651157956 + 3^32*m) ↔ P (238865883719318 + 3^31*m) :=
    link hp 154986042359890 39 6 hsrc (Or.inr (Or.inr (by norm_num))) d477 d478 (by norm_num) below
  have e4 : P (2948961527399 + 3^27*m) ↔ P (716597651157956 + 3^32*m) :=
    link hp 418934821257451 23 17 hsrc (Or.inr (Or.inl (by norm_num))) d479 d480 (by norm_num) below
  have L10 := lab_odd hp 21 (99 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(99 + 256*m)) ↔ P (982987175801 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(99 + 256*m) = 3106724901293 + 2^8*3^22*m by ring]
    exact arm hp d481.1 d481.2 (by norm_num)
  have L20 := lab_odd hp 22 (99 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(99 + 256*m)) ↔ P (2948961527399 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(99 + 256*m) = 9320174703875 + 2^8*3^23*m by ring]
    exact arm hp d482.1 d482.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 227 mod 256` of height 44: 11 parents link the two labels. -/
theorem cls41 (i m : ℕ) (h : 272 + 432*i = 2^44*(227 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(227 + 256*m)) ↔ P (1 + 2^45*(227 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*227 + 2^52*m := by rw [h]; ring
  have e1 : P (83478521852 + 3^23*m) ↔ P (751306696655 + 3^25*m) :=
    link hp 947658764059156 42 5 hsrc (Or.inl (by norm_num)) d483 d484 (by norm_num) below
  have e2 : P (83478521852 + 3^23*m) ↔ P (6761760269894 + 3^27*m) :=
    link hp 674651600584948 32 11 hsrc (Or.inl (by norm_num)) d485 d486 (by norm_num) below
  have e3 : P (14787969710253524 + 3^34*m) ↔ P (6761760269894 + 3^27*m) :=
    link hp 599690311630939 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d487 d488 (by norm_num) below
  have e4 : P (14787969710253524 + 3^34*m) ↔ P (547702581861242 + 3^31*m) :=
    link hp 561575563886674 46 2 hsrc (Or.inr (Or.inr (by norm_num))) d489 d490 (by norm_num) below
  have e5 : P (547702581861242 + 3^31*m) ↔ P (60855842429027 + 3^29*m) :=
    link hp 607872045332827 16 21 hsrc (Or.inr (Or.inl (by norm_num))) d491 d492 (by norm_num) below
  have e6 : P (4929323236750919 + 3^33*m) ↔ P (60855842429027 + 3^29*m) :=
    link hp 899535467446363 34 10 hsrc (Or.inr (Or.inl (by norm_num))) d493 d494 (by norm_num) below
  have e7 : P (4929323236750919 + 3^33*m) ↔ P (20285280809675 + 3^28*m) :=
    link hp 842363345829970 45 3 hsrc (Or.inr (Or.inr (by norm_num))) d495 d496 (by norm_num) below
  have e8 : P (1643107745583680 + 3^32*m) ↔ P (20285280809675 + 3^28*m) :=
    link hp 674651600584786 32 11 hsrc (Or.inr (Or.inr (by norm_num))) d497 d498 (by norm_num) below
  have e9 : P (1643107745583680 + 3^32*m) ↔ P (182567527287077 + 3^30*m) :=
    link hp 720440942616667 21 18 hsrc (Or.inr (Or.inl (by norm_num))) d499 d500 (by norm_num) below
  have e10 : P (1643107745583697 + 3^32*m) ↔ P (182567527287077 + 3^30*m) :=
    link hp 631772509372498 43 4 hsrc (Or.inr (Or.inr (by norm_num))) d501 d502 (by norm_num) below
  have e11 : P (1643107745583697 + 3^32*m) ↔ P (2253920089964 + 3^26*m) :=
    link hp 674651600584795 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d503 d504 (by norm_num) below
  have L10 := lab_odd hp 21 (227 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(227 + 256*m)) ↔ P (751306696655 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(227 + 256*m) = 7123500531245 + 2^8*3^22*m by ring]
    exact arm hp d505.1 d505.2 (by norm_num)
  have L20 := lab_odd hp 22 (227 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(227 + 256*m)) ↔ P (2253920089964 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(227 + 256*m) = 21370501593731 + 2^8*3^23*m by ring]
    exact arm hp d506.1 d506.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.trans
    (e8.symm.trans
    (e9.trans
    (e10.symm.trans
    (e11))))))))))).trans L2.symm)

/-- The class `n = 19 mod 256` of height 44: 5 parents link the two labels. -/
theorem cls42 (i m : ℕ) (h : 272 + 432*i = 2^44*(19 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(19 + 256*m)) ↔ P (1 + 2^45*(19 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*19 + 2^52*m := by rw [h]; ring
  have e1 : P (188654104448 + 3^26*m) ↔ P (188654104439 + 3^26*m) :=
    link hp 39659728009483 41 5 hsrc (Or.inr (Or.inl (by norm_num))) d507 d508 (by norm_num) below
  have e2 : P (62884701485 + 3^25*m) ↔ P (188654104439 + 3^26*m) :=
    link hp 44617194010891 38 7 hsrc (Or.inr (Or.inl (by norm_num))) d509 d510 (by norm_num) below
  have e3 : P (5093660820055 + 3^29*m) ↔ P (62884701485 + 3^25*m) :=
    link hp 94008244174939 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d511 d512 (by norm_num) below
  have e4 : P (137528842141484 + 3^32*m) ↔ P (5093660820055 + 3^29*m) :=
    link hp 89234388025426 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d513 d514 (by norm_num) below
  have e5 : P (137528842141484 + 3^32*m) ↔ P (565962313340 + 3^27*m) :=
    link hp 95290823540827 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d515 d516 (by norm_num) below
  have L10 := lab_odd hp 21 (19 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(19 + 256*m)) ↔ P (188654104448 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(19 + 256*m) = 596240132573 + 2^8*3^22*m by ring]
    exact arm hp d517.1 d517.2 (by norm_num)
  have L20 := lab_odd hp 22 (19 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(19 + 256*m)) ↔ P (565962313340 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(19 + 256*m) = 1788720397715 + 2^8*3^23*m by ring]
    exact arm hp d518.1 d518.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 147 mod 256` of height 44: 1 parents link the two labels. -/
theorem cls43 (i m : ℕ) (h : 272 + 432*i = 2^44*(147 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(147 + 256*m)) ↔ P (1 + 2^45*(147 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*147 + 2^52*m := by rw [h]; ring
  have e1 : P (13136283167501 + 3^28*m) ↔ P (486529006204 + 3^25*m) :=
    link hp 327666691473499 30 12 hsrc (Or.inr (Or.inl (by norm_num))) d519 d520 (by norm_num) below
  have L10 := lab_odd hp 21 (147 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(147 + 256*m)) ↔ P (486529006204 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(147 + 256*m) = 4613015762525 + 2^8*3^22*m by ring]
    exact arm hp d521.1 d521.2 (by norm_num)
  have L20 := lab_odd hp 22 (147 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(147 + 256*m)) ↔ P (13136283167501 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(147 + 256*m) = 13839047287571 + 2^8*3^23*m by ring]
    exact arm hp d522.1 d522.2 (by norm_num)
  exact L1.trans ((e1.symm).trans L2.symm)

/-- The class `n = 243 mod 256` of height 44: 3 parents link the two labels. -/
theorem cls44 (i m : ℕ) (h : 272 + 432*i = 2^44*(243 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(243 + 256*m)) ↔ P (1 + 2^45*(243 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*243 + 2^52*m := by rw [h]; ring
  have e1 : P (9929163392 + 3^21*m) ↔ P (7238360112707 + 3^27*m) :=
    link hp 507227047723252 41 5 hsrc (Or.inl (by norm_num)) d523 d524 (by norm_num) below
  have e2 : P (9929163392 + 3^21*m) ↔ P (195435723043010 + 3^30*m) :=
    link hp 1202315964973300 47 2 hsrc (Or.inl (by norm_num)) d525 d526 (by norm_num) below
  have e3 : P (195435723043010 + 3^30*m) ↔ P (7238360112704 + 3^27*m) :=
    link hp 406239826673746 28 13 hsrc (Or.inr (Or.inr (by norm_num))) d527 d528 (by norm_num) below
  have L10 := lab_odd hp 21 (243 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(243 + 256*m)) ↔ P (7238360112707 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(243 + 256*m) = 7625597484989 + 2^8*3^22*m by ring]
    exact arm hp d529.1 d529.2 (by norm_num)
  have L20 := lab_odd hp 22 (243 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(243 + 256*m)) ↔ P (7238360112704 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(243 + 256*m) = 22876792454963 + 2^8*3^23*m by ring]
    exact arm hp d530.1 d530.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 59 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls45 (i m : ℕ) (h : 272 + 432*i = 2^44*(59 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(59 + 256*m)) ↔ P (1 + 2^45*(59 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*59 + 2^52*m := by rw [h]; ring
  have e1 : P (427063246649986 + 3^32*m) ↔ P (65091182236 + 3^24*m) :=
    link hp 73975770906715 26 14 hsrc (Or.inr (Or.inl (by norm_num))) d531 d532 (by norm_num) below
  have e2 : P (1757461920371 + 3^27*m) ↔ P (427063246649986 + 3^32*m) :=
    link hp 295903083626866 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d533 d534 (by norm_num) below
  have e3 : P (1757461920371 + 3^27*m) ↔ P (142354415549740 + 3^31*m) :=
    link hp 93625585053643 20 18 hsrc (Or.inr (Or.inl (by norm_num))) d535 d536 (by norm_num) below
  have e4 : P (142354415549740 + 3^31*m) ↔ P (585820640123 + 3^26*m) :=
    link hp 291920337174331 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d537 d538 (by norm_num) below
  have L10 := lab_odd hp 21 (59 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(59 + 256*m)) ↔ P (65091182236 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(59 + 256*m) = 1851482516933 + 2^8*3^22*m by ring]
    exact arm hp d539.1 d539.2 (by norm_num)
  have L20 := lab_odd hp 22 (59 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(59 + 256*m)) ↔ P (585820640123 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(59 + 256*m) = 5554447550795 + 2^8*3^23*m by ring]
    exact arm hp d540.1 d540.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 187 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls46 (i m : ℕ) (h : 272 + 432*i = 2^44*(187 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(187 + 256*m)) ↔ P (1 + 2^45*(187 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*187 + 2^52*m := by rw [h]; ring
  have e1 : P (451191113691830 + 3^31*m) ↔ P (618917851430 + 3^25*m) :=
    link hp 1040893914120283 44 4 hsrc (Or.inr (Or.inl (by norm_num))) d541 d542 (by norm_num) below
  have e2 : P (1353573341075494 + 3^32*m) ↔ P (451191113691830 + 3^31*m) :=
    link hp 937862315901010 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d543 d544 (by norm_num) below
  have e3 : P (36546480209038402 + 3^35*m) ↔ P (1353573341075494 + 3^32*m) :=
    link hp 925239034773586 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d545 d546 (by norm_num) below
  have e4 : P (36546480209038402 + 3^35*m) ↔ P (5570260662863 + 3^27*m) :=
    link hp 988036020043867 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d547 d548 (by norm_num) below
  have L10 := lab_odd hp 21 (187 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(187 + 256*m)) ↔ P (618917851430 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(187 + 256*m) = 5868258146885 + 2^8*3^22*m by ring]
    exact arm hp d549.1 d549.2 (by norm_num)
  have L20 := lab_odd hp 22 (187 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(187 + 256*m)) ↔ P (5570260662863 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(187 + 256*m) = 17604774440651 + 2^8*3^23*m by ring]
    exact arm hp d550.1 d550.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 23 mod 256` of height 44: 6 parents link the two labels. -/
theorem cls47 (i m : ℕ) (h : 272 + 432*i = 2^44*(23 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(23 + 256*m)) ↔ P (1 + 2^45*(23 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*23 + 2^52*m := by rw [h]; ring
  have e1 : P (8458176224 + 3^23*m) ↔ P (76123586005 + 3^25*m) :=
    link hp 54010287489268 38 7 hsrc (Or.inl (by norm_num)) d551 d552 (by norm_num) below
  have e2 : P (8458176224 + 3^23*m) ↔ P (25374528667 + 3^24*m) :=
    link hp 30380786710795 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d553 d554 (by norm_num) below
  have e3 : P (2055336822128 + 3^28*m) ↔ P (25374528667 + 3^24*m) :=
    link hp 949399584715 29 9 hsrc (Or.inr (Or.inl (by norm_num))) d555 d556 (by norm_num) below
  have e4 : P (55494094197449 + 3^31*m) ↔ P (2055336822128 + 3^28*m) :=
    link hp 82120746212443 18 20 hsrc (Or.inr (Or.inl (by norm_num))) d557 d558 (by norm_num) below
  have e5 : P (55494094197449 + 3^31*m) ↔ P (499446847777013 + 3^33*m) :=
    link hp 76901366366290 29 13 hsrc (Or.inr (Or.inr (by norm_num))) d559 d560 (by norm_num) below
  have e6 : P (499446847777013 + 3^33*m) ↔ P (18498031399154 + 3^30*m) :=
    link hp 86514037162075 26 15 hsrc (Or.inr (Or.inl (by norm_num))) d561 d562 (by norm_num) below
  have L10 := lab_odd hp 21 (23 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(23 + 256*m)) ↔ P (76123586005 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(23 + 256*m) = 721764371009 + 2^8*3^22*m by ring]
    exact arm hp d563.1 d563.2 (by norm_num)
  have L20 := lab_odd hp 22 (23 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(23 + 256*m)) ↔ P (18498031399154 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(23 + 256*m) = 2165293113023 + 2^8*3^23*m by ring]
    exact arm hp d564.1 d564.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 87 mod 256` of height 44: 10 parents link the two labels. -/
theorem cls48 (i m : ℕ) (h : 272 + 432*i = 2^44*(87 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(87 + 256*m)) ↔ P (1 + 2^45*(87 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*87 + 2^52*m := by rw [h]; ring
  have e1 : P (2591511645293 + 3^27*m) ↔ P (7774534935872 + 3^28*m) :=
    link hp 1820101457323 9 21 hsrc (Or.inr (Or.inl (by norm_num))) d565 d566 (by norm_num) below
  have e2 : P (863837215100 + 3^26*m) ↔ P (7774534935872 + 3^28*m) :=
    link hp 387850369499380 31 12 hsrc (Or.inl (by norm_num)) d567 d568 (by norm_num) below
  have e3 : P (209912443268435 + 3^31*m) ↔ P (863837215100 + 3^26*m) :=
    link hp 322844101705819 45 3 hsrc (Or.inr (Or.inl (by norm_num))) d569 d570 (by norm_num) below
  have e4 : P (629737329805271 + 3^32*m) ↔ P (209912443268435 + 3^31*m) :=
    link hp 387850369499227 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d571 d572 (by norm_num) below
  have e5 : P (629737329805271 + 3^32*m) ↔ P (23323604807603 + 3^29*m) :=
    link hp 363199614419026 42 5 hsrc (Or.inr (Or.inr (by norm_num))) d573 d574 (by norm_num) below
  have e6 : P (23323604807602 + 3^29*m) ↔ P (23323604807603 + 3^29*m) :=
    link hp 436331665686619 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d575 d576 (by norm_num) below
  have e7 : P (69970814422805 + 3^30*m) ↔ P (23323604807602 + 3^29*m) :=
    link hp 490873123897435 25 16 hsrc (Or.inr (Or.inl (by norm_num))) d577 d578 (by norm_num) below
  have e8 : P (629737329805244 + 3^32*m) ↔ P (69970814422805 + 3^30*m) :=
    link hp 436331665686610 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d579 d580 (by norm_num) below
  have e9 : P (153026171142674777 + 3^37*m) ↔ P (629737329805244 + 3^32*m) :=
    link hp 430458802274386 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d581 d582 (by norm_num) below
  have e10 : P (153026171142674777 + 3^37*m) ↔ P (69970814422816 + 3^30*m) :=
    link hp 459674511999067 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d583 d584 (by norm_num) below
  have L10 := lab_odd hp 21 (87 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(87 + 256*m)) ↔ P (2591511645293 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(87 + 256*m) = 2730152185985 + 2^8*3^22*m by ring]
    exact arm hp d585.1 d585.2 (by norm_num)
  have L20 := lab_odd hp 22 (87 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(87 + 256*m)) ↔ P (69970814422816 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(87 + 256*m) = 8190456557951 + 2^8*3^23*m by ring]
    exact arm hp d586.1 d586.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9.symm.trans
    (e10)))))))))).trans L2.symm)

/-- The class `n = 215 mod 256` of height 44: 9 parents link the two labels. -/
theorem cls49 (i m : ℕ) (h : 272 + 432*i = 2^44*(215 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(215 + 256*m)) ↔ P (1 + 2^45*(215 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*215 + 2^52*m := by rw [h]; ring
  have e1 : P (79065560344 + 3^23*m) ↔ P (2134770129262 + 3^26*m) :=
    link hp 504878774354164 38 7 hsrc (Or.inl (by norm_num)) d587 d588 (by norm_num) below
  have e2 : P (79065560344 + 3^23*m) ↔ P (172916380469411 + 3^30*m) :=
    link hp 425991465859339 33 10 hsrc (Or.inr (Or.inl (by norm_num))) d589 d590 (by norm_num) below
  have e3 : P (172916380470116 + 3^30*m) ↔ P (172916380469411 + 3^30*m) :=
    link hp 149593710919060 41 4 hsrc (Or.inl (by norm_num)) d591 d592 (by norm_num) below
  have e4 : P (172916380470116 + 3^30*m) ↔ P (19212931163348 + 3^28*m) :=
    link hp 359430299320276 28 13 hsrc (Or.inl (by norm_num)) d593 d594 (by norm_num) below
  have e5 : P (19212931163348 + 3^28*m) ↔ P (172916380470131 + 3^30*m) :=
    link hp 909807945154642 23 17 hsrc (Or.inr (Or.inr (by norm_num))) d595 d596 (by norm_num) below
  have e6 : P (57638793490043 + 3^29*m) ↔ P (172916380470131 + 3^30*m) :=
    link hp 1213077260206171 25 16 hsrc (Or.inr (Or.inl (by norm_num))) d597 d598 (by norm_num) below
  have e7 : P (518749141410388 + 3^31*m) ↔ P (57638793490043 + 3^29*m) :=
    link hp 1078290897961042 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d599 d600 (by norm_num) below
  have e8 : P (126056041362724486 + 3^36*m) ↔ P (518749141410388 + 3^31*m) :=
    link hp 1063777499873362 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d601 d602 (by norm_num) below
  have e9 : P (126056041362724486 + 3^36*m) ↔ P (518749141410422 + 3^31*m) :=
    link hp 1135977242296411 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d603 d604 (by norm_num) below
  have L10 := lab_odd hp 21 (215 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(215 + 256*m)) ↔ P (2134770129262 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(215 + 256*m) = 6746927815937 + 2^8*3^22*m by ring]
    exact arm hp d605.1 d605.2 (by norm_num)
  have L20 := lab_odd hp 22 (215 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(215 + 256*m)) ↔ P (518749141410422 + 3^31*m) := by
    rw [L20, show 2 + 3^23*(215 + 256*m) = 20240783447807 + 2^8*3^23*m by ring]
    exact arm hp d606.1 d606.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9))))))))).trans L2.symm)

/-- The class `n = 15 mod 256` of height 44: 5 parents link the two labels. -/
theorem cls50 (i m : ℕ) (h : 272 + 432*i = 2^44*(15 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(15 + 256*m)) ↔ P (1 + 2^45*(15 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*15 + 2^52*m := by rw [h]; ring
  have e1 : P (16548605657 + 3^24*m) ↔ P (1340437057919 + 3^28*m) :=
    link hp 35224100536564 38 7 hsrc (Or.inl (by norm_num)) d607 d608 (by norm_num) below
  have e2 : P (16548605657 + 3^24*m) ↔ P (446812352644 + 3^27*m) :=
    link hp 35224100536852 38 7 hsrc (Or.inl (by norm_num)) d609 d610 (by norm_num) below
  have e3 : P (12063933521192 + 3^30*m) ↔ P (446812352644 + 3^27*m) :=
    link hp 55662776156251 45 3 hsrc (Or.inr (Or.inl (by norm_num))) d611 d612 (by norm_num) below
  have e4 : P (12063933521192 + 3^30*m) ↔ P (12063933521191 + 3^30*m) :=
    link hp 50153065021522 29 13 hsrc (Or.inr (Or.inr (by norm_num))) d613 d614 (by norm_num) below
  have e5 : P (12063933521191 + 3^30*m) ↔ P (12063933521198 + 3^30*m) :=
    link hp 56422198149211 26 15 hsrc (Or.inr (Or.inl (by norm_num))) d615 d616 (by norm_num) below
  have L10 := lab_odd hp 21 (15 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(15 + 256*m)) ↔ P (1340437057919 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(15 + 256*m) = 470715894137 + 2^8*3^22*m by ring]
    exact arm hp d617.1 d617.2 (by norm_num)
  have L20 := lab_odd hp 22 (15 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(15 + 256*m)) ↔ P (12063933521198 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(15 + 256*m) = 1412147682407 + 2^8*3^23*m by ring]
    exact arm hp d449.1 d449.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 207 mod 256` of height 44: 4 parents link the two labels. -/
theorem cls51 (i m : ℕ) (h : 272 + 432*i = 2^44*(207 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(207 + 256*m)) ↔ P (1 + 2^45*(207 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*207 + 2^52*m := by rw [h]; ring
  have e1 : P (6166010466380 + 3^27*m) ↔ P (166482282592205 + 3^30*m) :=
    link hp 4330586226043 9 21 hsrc (Or.inr (Or.inl (by norm_num))) d618 d619 (by norm_num) below
  have e2 : P (1498340543329675 + 3^32*m) ↔ P (166482282592205 + 3^30*m) :=
    link hp 546854160826459 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d620 d621 (by norm_num) below
  have e3 : P (1498340543329675 + 3^32*m) ↔ P (499446847776557 + 3^31*m) :=
    link hp 512097540636754 46 2 hsrc (Or.inr (Or.inr (by norm_num))) d622 d623 (by norm_num) below
  have e4 : P (55494094197395 + 3^29*m) ↔ P (499446847776557 + 3^31*m) :=
    link hp 583969750843483 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d624 d625 (by norm_num) below
  have L10 := lab_odd hp 21 (207 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(207 + 256*m)) ↔ P (6166010466380 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(207 + 256*m) = 6495879339065 + 2^8*3^22*m by ring]
    exact arm hp d626.1 d626.2 (by norm_num)
  have L20 := lab_odd hp 22 (207 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(207 + 256*m)) ↔ P (55494094197395 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(207 + 256*m) = 19487638017191 + 2^8*3^23*m by ring]
    exact arm hp d627.1 d627.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 239 mod 256` of height 44: 5 parents link the two labels. -/
theorem cls52 (i m : ℕ) (h : 272 + 432*i = 2^44*(239 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(239 + 256*m)) ↔ P (1 + 2^45*(239 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^44*239 + 2^52*m := by rw [h]; ring
  have e1 : P (2373070050668 + 3^26*m) ↔ P (21357630456004 + 3^28*m) :=
    link hp 5000048831035 9 21 hsrc (Or.inr (Or.inl (by norm_num))) d628 d629 (by norm_num) below
  have e2 : P (576656022312086 + 3^31*m) ↔ P (21357630456004 + 3^28*m) :=
    link hp 449496845254747 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d630 d631 (by norm_num) below
  have e3 : P (576656022312086 + 3^31*m) ↔ P (2373070050667 + 3^26*m) :=
    link hp 420928001409106 36 8 hsrc (Or.inr (Or.inr (by norm_num))) d632 d633 (by norm_num) below
  have e4 : P (192218674104020 + 3^30*m) ↔ P (2373070050667 + 3^26*m) :=
    link hp 599329127006299 27 14 hsrc (Or.inr (Or.inl (by norm_num))) d634 d635 (by norm_num) below
  have e5 : P (192218674104020 + 3^30*m) ↔ P (21357630456002 + 3^28*m) :=
    link hp 561237335212114 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d636 d637 (by norm_num) below
  have L10 := lab_odd hp 21 (239 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(239 + 256*m)) ↔ P (2373070050668 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(239 + 256*m) = 7500073246553 + 2^8*3^22*m by ring]
    exact arm hp d638.1 d638.2 (by norm_num)
  have L20 := lab_odd hp 22 (239 + 256*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(239 + 256*m)) ↔ P (21357630456002 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(239 + 256*m) = 22500219739655 + 2^8*3^23*m by ring]
    exact arm hp d639.1 d639.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 21 mod 512` of height 44: 3 parents link the two labels. -/
theorem cls53 (i m : ℕ) (h : 272 + 432*i = 2^44*(21 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(21 + 512*m)) ↔ P (1 + 2^45*(21 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*21 + 2^53*m := by rw [h]; ring
  have e1 : P (34752071872 + 3^25*m) ↔ P (312768646847 + 3^27*m) :=
    link hp 65751654334843 41 6 hsrc (Or.inr (Or.inl (by norm_num))) d640 d641 (by norm_num) below
  have e2 : P (34752071872 + 3^25*m) ↔ P (25334260394504 + 3^31*m) :=
    link hp 15816054042964 12 23 hsrc (Or.inl (by norm_num)) d642 d643 (by norm_num) below
  have e3 : P (25334260394504 + 3^31*m) ↔ P (8444753464835 + 3^30*m) :=
    link hp 49313740750930 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d644 d645 (by norm_num) below
  have L10 := lab_odd hp 21 (21 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(21 + 512*m)) ↔ P (312768646847 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(21 + 512*m) = 659002251791 + 2^9*3^22*m by ring]
    exact arm hp d646.1 d646.2 (by norm_num)
  have L20 := lab_odd hp 22 (21 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(21 + 512*m)) ↔ P (8444753464835 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(21 + 512*m) = 1977006755369 + 2^9*3^23*m by ring]
    exact arm hp d647.1 d647.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 277 mod 512` of height 44: 7 parents link the two labels. -/
theorem cls54 (i m : ℕ) (h : 272 + 432*i = 2^44*(277 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(277 + 512*m)) ↔ P (1 + 2^45*(277 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*277 + 2^53*m := by rw [h]; ring
  have e1 : P (37130106504059 + 3^29*m) ↔ P (1375189129780 + 3^26*m) :=
    link hp 329673140591707 19 19 hsrc (Or.inr (Or.inl (by norm_num))) d648 d649 (by norm_num) below
  have e2 : P (458396376596 + 3^25*m) ↔ P (37130106504059 + 3^29*m) :=
    link hp 1370541244023163 48 2 hsrc (Or.inr (Or.inl (by norm_num))) d650 d651 (by norm_num) below
  have e3 : P (1375189129781 + 3^26*m) ↔ P (458396376596 + 3^25*m) :=
    link hp 1541858899527019 45 4 hsrc (Or.inr (Or.inl (by norm_num))) d652 d653 (by norm_num) below
  have e4 : P (1375189129781 + 3^26*m) ↔ P (1002512875609433 + 3^32*m) :=
    link hp 208621284280660 12 23 hsrc (Or.inl (by norm_num)) d654 d655 (by norm_num) below
  have e5 : P (1002512875609433 + 3^32*m) ↔ P (334170958536479 + 3^31*m) :=
    link hp 650471723237458 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d656 d657 (by norm_num) below
  have e6 : P (111390319512157 + 3^30*m) ↔ P (334170958536479 + 3^31*m) :=
    link hp 823253274722395 33 11 hsrc (Or.inr (Or.inl (by norm_num))) d658 d659 (by norm_num) below
  have e7 : P (111390319512157 + 3^30*m) ↔ P (37130106504053 + 3^29*m) :=
    link hp 770929449762898 44 4 hsrc (Or.inr (Or.inr (by norm_num))) d660 d661 (by norm_num) below
  have L10 := lab_odd hp 21 (277 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(277 + 512*m)) ↔ P (1375189129780 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(277 + 512*m) = 8692553511695 + 2^9*3^22*m by ring]
    exact arm hp d662.1 d662.2 (by norm_num)
  have L20 := lab_odd hp 22 (277 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(277 + 512*m)) ↔ P (37130106504053 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(277 + 512*m) = 26077660535081 + 2^9*3^23*m by ring]
    exact arm hp d663.1 d663.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 149 mod 512` of height 44: 4 parents link the two labels. -/
theorem cls55 (i m : ℕ) (h : 272 + 432*i = 2^44*(149 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(149 + 512*m)) ↔ P (1 + 2^45*(149 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*149 + 2^53*m := by rw [h]; ring
  have e1 : P (27397136026 + 3^23*m) ↔ P (6657504054281 + 3^28*m) :=
    link hp 787258646987284 37 9 hsrc (Or.inl (by norm_num)) d664 d665 (by norm_num) below
  have e2 : P (59917536488492 + 3^30*m) ↔ P (27397136026 + 3^23*m) :=
    link hp 552916909817947 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d666 d667 (by norm_num) below
  have e3 : P (1617773485189279 + 3^33*m) ↔ P (59917536488492 + 3^30*m) :=
    link hp 524839097991250 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d668 d669 (by norm_num) below
  have e4 : P (1617773485189279 + 3^33*m) ↔ P (59917536488497 + 3^30*m) :=
    link hp 560460501614683 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d670 d671 (by norm_num) below
  have L10 := lab_odd hp 21 (149 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(149 + 512*m)) ↔ P (6657504054281 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(149 + 512*m) = 4675777881743 + 2^9*3^22*m by ring]
    exact arm hp d672.1 d672.2 (by norm_num)
  have L20 := lab_odd hp 22 (149 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(149 + 512*m)) ↔ P (59917536488497 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(149 + 512*m) = 14027333645225 + 2^9*3^23*m by ring]
    exact arm hp d673.1 d673.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 405 mod 512` of height 44: 6 parents link the two labels. -/
theorem cls56 (i m : ℕ) (h : 272 + 432*i = 2^44*(405 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(405 + 512*m)) ↔ P (1 + 2^45*(405 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*405 + 2^53*m := by rw [h]; ring
  have e1 : P (223406176319 + 3^24*m) ↔ P (6031966760587 + 3^27*m) :=
    link hp 2139864107581972 37 9 hsrc (Or.inl (by norm_num)) d674 d675 (by norm_num) below
  have e2 : P (54287700845273 + 3^29*m) ↔ P (223406176319 + 3^24*m) :=
    link hp 1690756825741579 43 5 hsrc (Or.inr (Or.inl (by norm_num))) d676 d677 (by norm_num) below
  have e3 : P (54287700845273 + 3^29*m) ↔ P (162863102535821 + 3^30*m) :=
    link hp 1127171217162322 44 4 hsrc (Or.inr (Or.inr (by norm_num))) d678 d679 (by norm_num) below
  have e4 : P (162863102535821 + 3^30*m) ↔ P (488589307607441 + 3^31*m) :=
    link hp 228767924549620 10 24 hsrc (Or.inl (by norm_num)) d680 d681 (by norm_num) below
  have e5 : P (118727201748608011 + 3^36*m) ↔ P (488589307607441 + 3^31*m) :=
    link hp 2003859941621842 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d682 d683 (by norm_num) below
  have e6 : P (118727201748608011 + 3^36*m) ↔ P (488589307607465 + 3^31*m) :=
    link hp 2139864107581531 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d684 d685 (by norm_num) below
  have L10 := lab_odd hp 21 (405 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(405 + 512*m)) ↔ P (6031966760587 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(405 + 512*m) = 12709329141647 + 2^9*3^22*m by ring]
    exact arm hp d686.1 d686.2 (by norm_num)
  have L20 := lab_odd hp 22 (405 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(405 + 512*m)) ↔ P (488589307607465 + 3^31*m) := by
    rw [L20, show 2 + 3^23*(405 + 512*m) = 38127987424937 + 2^9*3^23*m by ring]
    exact arm hp d687.1 d687.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 211 mod 512` of height 44: 2 parents link the two labels. -/
theorem cls57 (i m : ℕ) (h : 272 + 432*i = 2^44*(211 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(211 + 512*m)) ↔ P (1 + 2^45*(211 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*211 + 2^53*m := by rw [h]; ring
  have e1 : P (1047526737848 + 3^26*m) ↔ P (3142580213542 + 3^27*m) :=
    link hp 495485680877947 39 7 hsrc (Or.inr (Or.inl (by norm_num))) d688 d689 (by norm_num) below
  have e2 : P (28283221921862 + 3^29*m) ↔ P (1047526737848 + 3^26*m) :=
    link hp 470324298645595 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d690 d691 (by norm_num) below
  have L10 := lab_odd hp 21 (211 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(211 + 512*m)) ↔ P (3142580213542 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(211 + 512*m) = 6621403577501 + 2^9*3^22*m by ring]
    exact arm hp d692.1 d692.2 (by norm_num)
  have L20 := lab_odd hp 22 (211 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(211 + 512*m)) ↔ P (28283221921862 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(211 + 512*m) = 19864210732499 + 2^9*3^23*m by ring]
    exact arm hp d693.1 d693.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 115 mod 512` of height 44: 3 parents link the two labels. -/
theorem cls58 (i m : ℕ) (h : 272 + 432*i = 2^44*(115 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(115 + 512*m)) ↔ P (1 + 2^45*(115 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*115 + 2^53*m := by rw [h]; ring
  have e1 : P (1712780685107 + 3^27*m) ↔ P (5138342055298 + 3^28*m) :=
    link hp 540102874888459 40 7 hsrc (Or.inr (Or.inl (by norm_num))) d694 d695 (by norm_num) below
  have e2 : P (5138342055314 + 3^28*m) ↔ P (5138342055298 + 3^28*m) :=
    link hp 15002857635787 38 5 hsrc (Or.inr (Or.inl (by norm_num))) d696 d697 (by norm_num) below
  have e3 : P (570926895035 + 3^26*m) ↔ P (5138342055314 + 3^28*m) :=
    link hp 10826465565106 9 23 hsrc (Or.inr (Or.inr (by norm_num))) d698 d699 (by norm_num) below
  have L10 := lab_odd hp 21 (115 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(115 + 512*m)) ↔ P (1712780685107 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(115 + 512*m) = 3608821855037 + 2^9*3^22*m by ring]
    exact arm hp d700.1 d700.2 (by norm_num)
  have L20 := lab_odd hp 22 (115 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(115 + 512*m)) ↔ P (570926895035 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(115 + 512*m) = 10826465565107 + 2^9*3^23*m by ring]
    exact arm hp d701.1 d701.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 371 mod 512` of height 44: 3 parents link the two labels. -/
theorem cls59 (i m : ℕ) (h : 272 + 432*i = 2^44*(371 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(371 + 512*m)) ↔ P (1 + 2^45*(371 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*371 + 2^53*m := by rw [h]; ring
  have e1 : P (1841859809200 + 3^26*m) ↔ P (7579669997 + 3^21*m) :=
    link hp 1134387265492 31 6 hsrc (Or.inl (by norm_num)) d702 d703 (by norm_num) below
  have e2 : P (7579669997 + 3^21*m) ↔ P (1841859809201 + 3^26*m) :=
    link hp 688362998465044 45 3 hsrc (Or.inl (by norm_num)) d704 d705 (by norm_num) below
  have e3 : P (1841859809201 + 3^26*m) ↔ P (5525579427599 + 3^27*m) :=
    link hp 1653936633151732 32 12 hsrc (Or.inl (by norm_num)) d706 d707 (by norm_num) below
  have L10 := lab_odd hp 21 (371 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(371 + 512*m)) ↔ P (1841859809200 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(371 + 512*m) = 11642373114941 + 2^9*3^22*m by ring]
    exact arm hp d708.1 d708.2 (by norm_num)
  have L20 := lab_odd hp 22 (371 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(371 + 512*m)) ↔ P (5525579427599 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(371 + 512*m) = 34927119344819 + 2^9*3^23*m by ring]
    exact arm hp d709.1 d709.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 151 mod 512` of height 44: 8 parents link the two labels. -/
theorem cls60 (i m : ℕ) (h : 272 + 432*i = 2^44*(151 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(151 + 512*m)) ↔ P (1 + 2^45*(151 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*151 + 2^53*m := by rw [h]; ring
  have e1 : P (749651836090 + 3^26*m) ↔ P (2248955508269 + 3^27*m) :=
    link hp 3159026667307 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d710 d711 (by norm_num) below
  have e2 : P (249883945364 + 3^25*m) ↔ P (2248955508269 + 3^27*m) :=
    link hp 673165583843572 32 12 hsrc (Or.inl (by norm_num)) d712 d713 (by norm_num) below
  have e3 : P (60721798723237 + 3^30*m) ↔ P (249883945364 + 3^25*m) :=
    link hp 560338613305435 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d714 d715 (by norm_num) below
  have e4 : P (60721798723235 + 3^30*m) ↔ P (60721798723237 + 3^30*m) :=
    link hp 673165583843419 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d716 d717 (by norm_num) below
  have e5 : P (182165396169701 + 3^31*m) ↔ P (60721798723235 + 3^30*m) :=
    link hp 851975192051803 26 16 hsrc (Or.inr (Or.inl (by norm_num))) d718 d719 (by norm_num) below
  have e6 : P (546496188509102 + 3^32*m) ↔ P (182165396169701 + 3^31*m) :=
    link hp 757311281823826 29 14 hsrc (Or.inr (Or.inr (by norm_num))) d720 d721 (by norm_num) below
  have e7 : P (44266191269237353 + 3^36*m) ↔ P (546496188509102 + 3^32*m) :=
    link hp 747118151073874 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d722 d723 (by norm_num) below
  have e8 : P (44266191269237353 + 3^36*m) ↔ P (20240599574413 + 3^29*m) :=
    link hp 797825877147739 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d724 d725 (by norm_num) below
  have L10 := lab_odd hp 21 (151 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(151 + 512*m)) ↔ P (749651836090 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(151 + 512*m) = 4738540000961 + 2^9*3^22*m by ring]
    exact arm hp d726.1 d726.2 (by norm_num)
  have L20 := lab_odd hp 22 (151 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(151 + 512*m)) ↔ P (20240599574413 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(151 + 512*m) = 14215620002879 + 2^9*3^23*m by ring]
    exact arm hp d727.1 d727.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 375 mod 512` of height 44: 7 parents link the two labels. -/
theorem cls61 (i m : ℕ) (h : 272 + 432*i = 2^44*(375 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(375 + 512*m)) ↔ P (1 + 2^45*(375 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*375 + 2^53*m := by rw [h]; ring
  have e1 : P (16755463223855 + 3^28*m) ↔ P (50266389671554 + 3^29*m) :=
    link hp 7845264902251 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d728 d729 (by norm_num) below
  have e2 : P (16755463223864 + 3^28*m) ↔ P (50266389671554 + 3^29*m) :=
    link hp 1671768834048244 32 12 hsrc (Or.inl (by norm_num)) d730 d731 (by norm_num) below
  have e3 : P (1357192521131789 + 3^32*m) ↔ P (16755463223864 + 3^28*m) :=
    link hp 1855425871872091 48 2 hsrc (Or.inr (Or.inl (by norm_num))) d732 d733 (by norm_num) below
  have e4 : P (1357192521131789 + 3^32*m) ↔ P (150799169014645 + 3^30*m) :=
    link hp 1880739938304091 29 14 hsrc (Or.inr (Or.inl (by norm_num))) d734 d735 (by norm_num) below
  have e5 : P (452397507043936 + 3^31*m) ↔ P (150799169014645 + 3^30*m) :=
    link hp 1338925209984082 19 20 hsrc (Or.inr (Or.inr (by norm_num))) d736 d737 (by norm_num) below
  have e6 : P (12214732690186285 + 3^34*m) ↔ P (452397507043936 + 3^31*m) :=
    link hp 1320903770112082 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d738 d739 (by norm_num) below
  have e7 : P (12214732690186285 + 3^34*m) ↔ P (150799169014649 + 3^30*m) :=
    link hp 1410554953728091 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d740 d741 (by norm_num) below
  have L10 := lab_odd hp 21 (375 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(375 + 512*m)) ↔ P (16755463223855 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(375 + 512*m) = 11767897353377 + 2^9*3^22*m by ring]
    exact arm hp d742.1 d742.2 (by norm_num)
  have L20 := lab_odd hp 22 (375 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(375 + 512*m)) ↔ P (150799169014649 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(375 + 512*m) = 35303692060127 + 2^9*3^23*m by ring]
    exact arm hp d743.1 d743.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 247 mod 512` of height 44: 4 parents link the two labels. -/
theorem cls62 (i m : ℕ) (h : 272 + 432*i = 2^44*(247 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(247 + 512*m)) ↔ P (1 + 2^45*(247 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*247 + 2^53*m := by rw [h]; ring
  have e1 : P (3678755036705 + 3^27*m) ↔ P (11036265110111 + 3^28*m) :=
    link hp 5167414482283 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d744 d745 (by norm_num) below
  have e2 : P (24136311795809962 + 3^35*m) ↔ P (11036265110111 + 3^28*m) :=
    link hp 652526462435419 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d746 d747 (by norm_num) below
  have e3 : P (24136311795809962 + 3^35*m) ↔ P (297979157972963 + 3^31*m) :=
    link hp 611053587136594 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d748 d749 (by norm_num) below
  have e4 : P (297979157972963 + 3^31*m) ↔ P (33108795330329 + 3^29*m) :=
    link hp 661429053732187 17 21 hsrc (Or.inr (Or.inl (by norm_num))) d750 d751 (by norm_num) below
  have L10 := lab_odd hp 21 (247 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(247 + 512*m)) ↔ P (3678755036705 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(247 + 512*m) = 7751121723425 + 2^9*3^22*m by ring]
    exact arm hp d752.1 d752.2 (by norm_num)
  have L20 := lab_odd hp 22 (247 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(247 + 512*m)) ↔ P (33108795330329 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(247 + 512*m) = 23253365170271 + 2^9*3^23*m by ring]
    exact arm hp d753.1 d753.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

end CollatzConjecture.ThreeSplit303A44p2
