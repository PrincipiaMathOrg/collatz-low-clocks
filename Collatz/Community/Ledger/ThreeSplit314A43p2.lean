import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 height 43 by a cofactor split: part 2 of 2 (classes 29 to 55)

The 55 classes of `ThreeSplit314A43` are split across 2 files only for the server's file size
limit. Each part is self contained and proves `cls<j>`, the label link on one class;
the assembly file `ThreeSplit314A43` proves the row callback from them and contains the Lean proof
that the classes partition the odd cofactors. See `ThreeSplit314A43` for the construction. -/

namespace CollatzConjecture.ThreeSplit314A43p2
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `278` runs -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d327 : Rn 31 548340177567988 407095699070 13 := by decide
theorem d328 : Rn 31 4935061598111891 1221287097206 12 := by decide
theorem d329 : Rn 35 324942327447643 2670954881587993 24 := by decide
theorem d330 : Rn 35 2924480947028786 1221287097206 15 := by decide
theorem d331 : Rn 46 304289842987090 2670954881587993 31 := by decide
theorem d332 : Rn 46 2738608586883809 98924254873631 26 := by decide
theorem d333 : Rn 16 329375601656155 98924254873631 9 := by decide
theorem d334 : Rn 16 2964380414905394 296772764620886 8 := by decide
theorem d335 : Rn 19 292778312583250 296772764620891 12 := by decide
theorem d336 : Rn 19 2635004813249249 296772764620886 10 := by decide
theorem d337 : Rn 38 288837624397906 296772764620895 24 := by decide
theorem d338 : Rn 38 2599538619581153 296772764620891 22 := by decide
theorem d339 : Rn 30 274170088783954 296772764620897 19 := by decide
theorem d340 : Rn 30 2467530799055585 296772764620895 17 := by decide
theorem d341 : Rn 19 292778312583259 296772764620897 12 := by decide
theorem d342 : Rn 19 2635004813249330 3663861291616 6 := by decide
theorem d343 : Rn 8 1286623443971 407095699070 4 := by decide
theorem d344 : Rn 8 11579610995723 3663861291616 4 := by decide
theorem d345 : Rn 31 1404285820600564 1042562156152 13 := by decide
theorem d346 : Rn 31 12638572385405075 9383059405358 13 := by decide
theorem d347 : Rn 20 499865411727307 9383059405358 9 := by decide
theorem d348 : Rn 20 4498788705545762 760027811833687 11 := by decide
theorem d349 : Rn 47 1558557732372283 760027811833687 29 := by decide
theorem d350 : Rn 47 14027019591350546 3127686468452 22 := by decide
theorem d351 : Rn 8 3295011258947 1042562156152 4 := by decide
theorem d352 : Rn 8 29655101330507 3127686468452 3 := by decide
theorem d353 : Rn 31 3116177106665716 6940485210950 14 := by decide
theorem d354 : Rn 31 28045593959991443 6940485210946 12 := by decide
theorem d355 : Rn 30 1558088553332827 1686537906259787 19 := by decide
theorem d356 : Rn 30 14022796979995442 6940485210946 12 := by decide
theorem d357 : Rn 41 1459060519993426 1686537906259787 26 := by decide
theorem d358 : Rn 41 13131544679940833 187393100695532 22 := by decide
theorem d359 : Rn 19 1663837727606875 1686537906259778 12 := by decide
theorem d360 : Rn 19 14974539548461874 187393100695532 8 := by decide
theorem d361 : Rn 30 1558088553332818 1686537906259778 19 := by decide
theorem d362 : Rn 30 14022796979995361 562179302086592 16 := by decide
theorem d363 : Rn 27 1752849622499419 562179302086592 16 := by decide
theorem d364 : Rn 27 15775646602494770 20821455632837 11 := by decide
theorem d365 : Rn 8 7311786888899 6940485210950 5 := by decide
theorem d366 : Rn 8 65806082000075 20821455632837 4 := by decide
theorem d367 : Rn 44 306145268858971 1194329418596279 29 := by decide
theorem d368 : Rn 44 2755307419730738 1638311959669 21 := by decide
theorem d369 : Rn 39 774930211799275 1194329418596291 25 := by decide
theorem d370 : Rn 39 6974371906193474 1194329418596279 23 := by decide
theorem d371 : Rn 28 275841857618002 1194329418596291 19 := by decide
theorem d372 : Rn 28 2482576718562017 4914935878997 12 := by decide
theorem d373 : Rn 8 1725958278497 1638311959669 5 := by decide
theorem d374 : Rn 8 15533624506457 4914935878997 4 := by decide
theorem d375 : Rn 11 15313957089202 201892988969 3 := by decide
theorem d376 : Rn 11 137825613802817 16353332106488 5 := by decide
theorem d377 : Rn 47 905447825471755 49059996319430 27 := by decide
theorem d378 : Rn 47 8149030429245794 201892988969 20 := by decide
theorem d379 : Rn 34 2175528509374546 1324619900624612 21 := by decide
theorem d380 : Rn 34 19579756584370913 49059996319430 16 := by decide
theorem d381 : Rn 23 2323184008790107 1324619900624612 14 := by decide
theorem d382 : Rn 23 20908656079110962 441539966874872 11 := by decide
theorem d383 : Rn 15 2205209820843739 3973859701873843 10 := by decide
theorem d384 : Rn 15 19846888387593650 441539966874872 6 := by decide
theorem d385 : Rn 45 2037257607315538 11921579105621537 30 := by decide
theorem d386 : Rn 45 18335318465839841 3973859701873843 27 := by decide
theorem d387 : Rn 34 2175528509374555 11921579105621537 23 := by decide
theorem d388 : Rn 34 19579756584370994 5451110702159 14 := by decide
theorem d389 : Rn 8 5742733908449 16353332106488 6 := by decide
theorem d390 : Rn 8 51684605176025 5451110702159 3 := by decide
theorem d391 : Rn 35 276068887953499 28015134510284 20 := by decide
theorem d392 : Rn 35 2484619991581490 9338378170097 17 := by decide
theorem d393 : Rn 42 1308771024372091 1037597574455 20 := by decide
theorem d394 : Rn 42 11778939219348818 28015134510284 21 := by decide
theorem d395 : Rn 46 2326704043325995 28015134510275 25 := by decide
theorem d396 : Rn 46 20940336389933954 1037597574455 20 := by decide
theorem d397 : Rn 9 59027773124530 3112792723364 3 := by decide
theorem d398 : Rn 9 531249958120769 28015134510275 3 := by decide
theorem d399 : Rn 9 6558641458283 9338378170097 6 := by decide
theorem d400 : Rn 9 59027773124531 3112792723364 3 := by decide
theorem d401 : Rn 32 6218980062658804 6925591465859 14 := by decide
theorem d402 : Rn 32 55970820563929235 20776774397573 13 := by decide
theorem d403 : Rn 9 14592192718187 6925591465859 5 := by decide
theorem d404 : Rn 9 131329734463667 20776774397573 4 := by decide
theorem d405 : Rn 40 1131867763900948 132940465415 17 := by decide
theorem d406 : Rn 40 10186809875108531 10768177698533 19 := by decide
theorem d407 : Rn 44 2012209358045707 3589392566177 22 := by decide
theorem d408 : Rn 44 18109884222411362 132940465415 17 := by decide
theorem d409 : Rn 31 1611585156022363 96913599286745 17 := by decide
theorem d410 : Rn 31 14504266404201266 3589392566177 12 := by decide
theorem d411 : Rn 9 7562835365771 10768177698533 6 := by decide
theorem d412 : Rn 9 68065518291923 96913599286745 6 := by decide
theorem d413 : Rn 48 2508535778771323 279671435539 22 := by decide
theorem d414 : Rn 48 22576822008941906 67960158835940 25 := by decide
theorem d415 : Rn 34 1004547317170267 1834924288570256 22 := by decide
theorem d416 : Rn 34 9040925854532402 67960158835940 17 := by decide
theorem d417 : Rn 29 2542760396587243 203880476507807 16 := by decide
theorem d418 : Rn 29 22884843569285186 1834924288570256 16 := by decide
theorem d419 : Rn 37 892930948595794 1834924288570265 24 := by decide
theorem d420 : Rn 37 8036378537362145 203880476507807 20 := by decide
theorem d421 : Rn 21 2413635845198059 67960158835936 10 := by decide
theorem d422 : Rn 21 21722722606782530 1834924288570265 11 := by decide
theorem d423 : Rn 28 1271380198293595 611641429523408 17 := by decide
theorem d424 : Rn 28 11442421784642354 67960158835936 13 := by decide
theorem d425 : Rn 31 1130115731816530 5504772865710680 21 := by decide
theorem d426 : Rn 31 10171041586348769 611641429523408 17 := by decide
theorem d427 : Rn 20 1206817922599003 5504772865710680 14 := by decide
theorem d428 : Rn 20 10861361303391026 22653386278645 7 := by decide
theorem d429 : Rn 9 5303399073923 279671435539 3 := by decide
theorem d430 : Rn 9 47730591665291 22653386278645 5 := by decide
theorem d431 : Rn 48 6308447964365179 2109947220782 23 := by decide
theorem d432 : Rn 48 56776031679286610 56968574961088 24 := by decide
theorem d433 : Rn 34 2526228460339291 13843363715544053 23 := by decide
theorem d434 : Rn 34 22736056143053618 56968574961088 16 := by decide
theorem d435 : Rn 29 6394515790233835 170905724883260 15 := by decide
theorem d436 : Rn 29 57550642112104514 13843363715544053 17 := by decide
theorem d437 : Rn 9 13336950333827 2109947220782 4 := by decide
theorem d438 : Rn 9 120032553004427 170905724883260 6 := by decide
theorem d439 : Rn 10 146444944843 34752071873 5 := by decide
theorem d440 : Rn 10 1318004503586 34752071872 3 := by decide
theorem d441 : Rn 12 15816054042964 34752071872 2 := by decide
theorem d442 : Rn 12 142344486386675 25334260394504 6 := by decide
theorem d443 : Rn 39 49313740750930 25334260394504 24 := by decide
theorem d444 : Rn 39 443823666758369 8444753464835 21 := by decide
theorem d445 : Rn 9 219667417265 34752071873 4 := by decide
theorem d446 : Rn 9 1977006755369 8444753464835 7 := by decide
theorem d447 : Rn 10 5502145784779 435228328679 4 := by decide
theorem d448 : Rn 10 49519312063010 3917054958110 4 := by decide
theorem d449 : Rn 12 594231744756052 3917054958110 3 := by decide
theorem d450 : Rn 12 5348085702804467 2855533064461274 7 := by decide
theorem d451 : Rn 39 1852787688210514 2855533064461274 25 := by decide
theorem d452 : Rn 39 16675089193894625 951844354820426 22 := by decide
theorem d453 : Rn 33 2344934417891419 317281451606806 19 := by decide
theorem d454 : Rn 33 21104409761022770 951844354820426 18 := by decide
theorem d455 : Rn 44 2195896519360594 317281451606806 26 := by decide
theorem d456 : Rn 44 19763068674245345 105760483868936 23 := by decide
theorem d457 : Rn 9 8253218677169 435228328679 3 := by decide
theorem d458 : Rn 9 74278968094505 105760483868936 6 := by decide
theorem d459 : Rn 10 2824295364811 670218528955 5 := by decide
theorem d460 : Rn 10 25418658283298 2010655586863 4 := by decide
theorem d461 : Rn 31 902755170386452 223406176319 12 := by decide
theorem d462 : Rn 31 8124796533478067 2010655586863 12 := by decide
theorem d463 : Rn 43 1690756825741579 54287700845273 24 := by decide
theorem d464 : Rn 43 15216811431674210 223406176319 17 := by decide
theorem d465 : Rn 44 1127171217162322 54287700845273 25 := by decide
theorem d466 : Rn 44 10144540954460897 162863102535821 24 := by decide
theorem d467 : Rn 29 2031199133368411 1465767922822325 18 := by decide
theorem d468 : Rn 29 18280792200315698 162863102535821 14 := by decide
theorem d469 : Rn 40 1902101428961362 1465767922822325 25 := by decide
theorem d470 : Rn 40 17118912860652257 162863102535815 21 := by decide
theorem d471 : Rn 10 25418658283291 488589307607465 9 := by decide
theorem d472 : Rn 10 228767924549618 162863102535815 6 := by decide
theorem d473 : Rn 9 4236443047217 670218528955 4 := by decide
theorem d474 : Rn 9 38127987424937 488589307607465 8 := by decide
theorem d475 : Rn 10 8179996204747 5823454329359 6 := by decide
theorem d476 : Rn 10 73619965842722 17470362988070 5 := by decide
theorem d477 : Rn 31 2614646456451604 215683493680 11 := by decide
theorem d478 : Rn 31 23531818108064435 17470362988070 13 := by decide
theorem d479 : Rn 46 4352829095411803 471699800677790 27 := by decide
theorem d480 : Rn 46 39175461858706226 215683493680 18 := by decide
theorem d481 : Rn 38 4131786992910418 12735894618300325 25 := by decide
theorem d482 : Rn 38 37186082936193761 471699800677790 20 := by decide
theorem d483 : Rn 27 4412215895261275 12735894618300325 18 := by decide
theorem d484 : Rn 27 39709943057351474 471699800677795 13 := by decide
theorem d485 : Rn 9 12269994307121 5823454329359 5 := by decide
theorem d486 : Rn 9 110429948764073 471699800677795 7 := by decide
theorem d487 : Rn 32 2467530799054939 222579573465611 18 := by decide
theorem d488 : Rn 32 22207777191494450 915965322904 11 := by decide
theorem d489 : Rn 10 11579610995723 915965322904 4 := by decide
theorem d490 : Rn 10 104216498961491 222579573465611 7 := by decide
theorem d491 : Rn 37 6982297328812123 129134154000642578 26 := by decide
theorem d492 : Rn 37 62840675959309106 6560694711206 15 := by decide
theorem d493 : Rn 48 6538520772477010 129134154000642578 33 := by decide
theorem d494 : Rn 48 58846686952293089 177138757202528 25 := by decide
theorem d495 : Rn 10 27646713515531 6560694711206 5 := by decide
theorem d496 : Rn 10 248820421639763 177138757202528 6 := by decide
theorem d497 : Rn 42 1556122485915739 2698098732010021 27 := by decide
theorem d498 : Rn 42 14005102373241650 11103286963007 20 := by decide
theorem d499 : Rn 37 3938935042474219 899366244003344 22 := by decide
theorem d500 : Rn 37 35450415382267970 2698098732010021 21 := by decide
theorem d501 : Rn 15 1497253116064699 899366244003344 9 := by decide
theorem d502 : Rn 15 13475278044582290 99929582667038 5 := by decide
theorem d503 : Rn 35 2954201281855579 8094296196029834 23 := by decide
theorem d504 : Rn 35 26587811536700210 99929582667038 17 := by decide
theorem d505 : Rn 30 7477821994696939 99929582667035 15 := by decide
theorem d506 : Rn 30 67300397952272450 8094296196029834 17 := by decide
theorem d507 : Rn 10 15596386625675 11103286963007 6 := by decide
theorem d508 : Rn 10 140367479631059 99929582667035 6 := by decide
theorem d509 : Rn 28 637570839086002 140249432911 10 := by decide
theorem d510 : Rn 28 5738137551774017 3786734688596 11 := by decide
theorem d511 : Rn 38 895572756136027 920176529327402 24 := by decide
theorem d512 : Rn 38 8060154805224242 140249432911 14 := by decide
theorem d513 : Rn 49 838652494086226 920176529327402 31 := by decide
theorem d514 : Rn 49 7547872446776033 34080612197312 26 := by decide
theorem d515 : Rn 11 3546059735819 3786734688596 7 := by decide
theorem d516 : Rn 11 31914537622355 34080612197312 7 := by decide
theorem d517 : Rn 28 6415203929555890 4233547041227 11 := by decide
theorem d518 : Rn 28 57736835366003009 12700641123679 10 := by decide
theorem d519 : Rn 33 7603204657250395 1028751931017857 19 := by decide
theorem d520 : Rn 33 68428841915253554 4233547041227 12 := by decide
theorem d521 : Rn 11 35680264775435 12700641123679 6 := by decide
theorem d522 : Rn 11 321122382978899 1028751931017857 8 := by decide
theorem d523 : Rn 37 1828246781908 11270841595244 25 := by decide
theorem d524 : Rn 37 16454221037171 46382064178 18 := by decide
theorem d525 : Rn 50 14976997637751028 46382064178 20 := by decide
theorem d526 : Rn 50 134792978739759251 8216443522931573 29 := by decide
theorem d527 : Rn 31 5060444260663378 8216443522931573 20 := by decide
theorem d528 : Rn 31 45543998345970401 101437574357180 14 := by decide
theorem d529 : Rn 11 31663489145483 11270841595244 6 := by decide
theorem d530 : Rn 11 284971402309331 101437574357180 6 := by decide
theorem d531 : Rn 46 7827577896961387 10472164514909 23 := by decide
theorem d532 : Rn 46 70448201072652482 3490721504972 20 := by decide
theorem d533 : Rn 46 7827577896957202 3490721504972 22 := by decide
theorem d534 : Rn 46 70448201072614817 10472164514905 21 := by decide
theorem d535 : Rn 49 6957847019519659 94249480634149 27 := by decide
theorem d536 : Rn 49 62620623175676930 10472164514905 23 := by decide
theorem d537 : Rn 17 5648590729620091 94249480634149 7 := by decide
theorem d538 : Rn 17 50837316566580818 2544735977122016 8 := by decide
theorem d539 : Rn 20 5020969537440082 2544735977122018 12 := by decide
theorem d540 : Rn 20 45188725836960737 2544735977122016 10 := by decide
theorem d541 : Rn 39 4953389137920082 7634207931366059 25 := by decide
theorem d542 : Rn 39 44580502241280737 2544735977122018 22 := by decide
theorem d543 : Rn 28 5289581076480091 7634207931366059 18 := by decide
theorem d544 : Rn 28 47606229688320818 848245325707345 14 := by decide
theorem d545 : Rn 12 19613162255627 10472164514909 7 := by decide
theorem d546 : Rn 12 176518460300627 848245325707345 9 := by decide
theorem d547 : Rn 46 20652281523340651 9209919618710 22 := by decide
theorem d548 : Rn 46 185870533710065858 1023324402079 18 := by decide
theorem d549 : Rn 34 11026987229380699 2238010467346226 20 := by decide
theorem d550 : Rn 34 99242885064426290 1023324402079 11 := by decide
theorem d551 : Rn 12 51747367295243 9209919618710 6 := by decide
theorem d552 : Rn 12 465726305657171 2238010467346226 9 := by decide
theorem d553 : Rn 46 46301688776099179 6882771948730 21 := by decide
theorem d554 : Rn 46 416715198984892610 6882771948731 19 := by decide
theorem d555 : Rn 39 29300287428624475 406420800800542622 27 := by decide
theorem d556 : Rn 39 263702586857620274 6882771948731 15 := by decide
theorem d557 : Rn 50 27438037793243218 406420800800542622 34 := by decide
theorem d558 : Rn 50 246942340139188961 1672513583541329 27 := by decide
theorem d559 : Rn 12 116015777374475 6882771948730 5 := by decide
theorem d560 : Rn 12 1044141996370259 1672513583541329 8 := by decide
theorem d561 : Rn 42 14322119278068091 3784872970454 19 := by decide
theorem d562 : Rn 42 128899073502612818 306574710606764 21 := by decide
theorem d563 : Rn 41 21483178917101659 223492964032324616 28 := by decide
theorem d564 : Rn 41 193348610253914930 306574710606764 20 := by decide
theorem d565 : Rn 52 20117764253417554 223492964032324616 35 := by decide
theorem d566 : Rn 52 181059878280757985 24832551559147181 31 := by decide
theorem d567 : Rn 33 20392236237717586 24832551559147181 21 := by decide
theorem d568 : Rn 33 183530126139458273 24832551559147175 19 := by decide
theorem d569 : Rn 12 15502839686978635 919724131820267 5 := by decide
theorem d570 : Rn 12 139525557182807714 24832551559147175 6 := by decide
theorem d571 : Rn 43 28644238556135506 8277517186382384 26 := by decide
theorem d572 : Rn 43 257798147005219553 919724131820267 22 := by decide
theorem d573 : Rn 32 30588354356576347 8277517186382384 19 := by decide
theorem d574 : Rn 32 275295189209187122 34063856734084 12 := by decide
theorem d575 : Rn 12 63797694185099 3784872970454 5 := by decide
theorem d576 : Rn 12 574179247665875 34063856734084 5 := by decide
theorem d577 : Rn 38 7394524397524 22793015138843 25 := by decide
theorem d578 : Rn 38 66550719577715 281395248628 19 := by decide
theorem d579 : Rn 49 45431957898658036 281395248628 20 := by decide
theorem d580 : Rn 49 408887621087922323 205137136249577 24 := by decide
theorem d581 : Rn 12 128066104264331 22793015138843 6 := by decide
theorem d582 : Rn 12 1152594938378963 205137136249577 6 := by decide
theorem d583 : Rn 47 33476985149719915 7464558866225 22 := by decide
theorem d584 : Rn 47 301292866347479234 2488186288742 19 := by decide
theorem d585 : Rn 52 39676426844110939 1813887804492548 30 := by decide
theorem d586 : Rn 52 357087841596998450 2488186288742 22 := by decide
theorem d587 : Rn 39 31776981997584466 16324990240432936 24 := by decide
theorem d588 : Rn 39 285992837978260193 1813887804492548 20 := by decide
theorem d589 : Rn 23 28631576690297938 48974970721298813 15 := by decide
theorem d590 : Rn 23 257684190212681441 16324990240432936 12 := by decide
theorem d591 : Rn 42 28246206220075090 48974970721298816 27 := by decide
theorem d592 : Rn 42 254215855980675809 48974970721298813 25 := by decide
theorem d593 : Rn 31 30163307130519643 48974970721298816 20 := by decide
theorem d594 : Rn 31 271469764174676786 5441663413477660 16 := by decide
theorem d595 : Rn 13 83881572334859 7464558866225 6 := by decide
theorem d596 : Rn 13 754934151013715 5441663413477660 10 := by decide
theorem d597 : Rn 27 14322069722677780 18902955093707 11 := by decide
theorem d598 : Rn 27 128898627504100019 56708865281117 10 := by decide
theorem d599 : Rn 48 56517199770157147 41340762789932810 30 := by decide
theorem d600 : Rn 48 508654797931414322 18902955093707 21 := by decide
theorem d601 : Rn 29 57288278890709083 41340762789932810 18 := by decide
theorem d602 : Rn 29 515594510016381746 41340762789932834 16 := by decide
theorem d603 : Rn 13 212418392493323 56708865281117 7 := by decide
theorem d604 : Rn 13 1911765532439891 41340762789932834 11 := by decide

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
theorem buyC {k m c S E Q R : ℕ} (hsrc : 736 + 2592*k = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 9*c ≤ 1 + Q) (hR : 9*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (82 + 288*k) (Or.inr (Or.inr (by omega)))]
  have h1 : 9*(2^S*3^E*m) ≤ R*m := by
    calc 9*(2^S*3^E*m) = (9*(2^S*3^E))*m := by ring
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
theorem link {k m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 736 + 2592*k = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 9*c ≤ 1 + Q ∧ 9*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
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

/-- The class `n = 41 mod 256` of height 43: 8 parents link the two labels. -/
theorem cls29 (k m : ℕ) (h : 46 + 162*k = 2^43*(41 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(41 + 256*m)) ↔ P (1 + 2^47*(41 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*41 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (407095699070 + 3^26*m) ↔ P (1221287097206 + 3^27*m) :=
    link hp 548340177567988 31 13 hsrc (Or.inl (by norm_num)) d327 d328 (by norm_num) below
  have e2 : P (2670954881587993 + 3^34*m) ↔ P (1221287097206 + 3^27*m) :=
    link hp 324942327447643 35 10 hsrc (Or.inr (Or.inl (by norm_num))) d329 d330 (by norm_num) below
  have e3 : P (2670954881587993 + 3^34*m) ↔ P (98924254873631 + 3^31*m) :=
    link hp 304289842987090 46 3 hsrc (Or.inr (Or.inr (by norm_num))) d331 d332 (by norm_num) below
  have e4 : P (98924254873631 + 3^31*m) ↔ P (296772764620886 + 3^32*m) :=
    link hp 329375601656155 16 22 hsrc (Or.inr (Or.inl (by norm_num))) d333 d334 (by norm_num) below
  have e5 : P (296772764620891 + 3^32*m) ↔ P (296772764620886 + 3^32*m) :=
    link hp 292778312583250 19 20 hsrc (Or.inr (Or.inr (by norm_num))) d335 d336 (by norm_num) below
  have e6 : P (296772764620895 + 3^32*m) ↔ P (296772764620891 + 3^32*m) :=
    link hp 288837624397906 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d337 d338 (by norm_num) below
  have e7 : P (296772764620897 + 3^32*m) ↔ P (296772764620895 + 3^32*m) :=
    link hp 274170088783954 30 13 hsrc (Or.inr (Or.inr (by norm_num))) d339 d340 (by norm_num) below
  have e8 : P (296772764620897 + 3^32*m) ↔ P (3663861291616 + 3^28*m) :=
    link hp 292778312583259 19 20 hsrc (Or.inr (Or.inl (by norm_num))) d341 d342 (by norm_num) below
  have L10 := lab_odd hp 21 (41 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(41 + 256*m)) ↔ P (407095699070 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(41 + 256*m) = 1286623443971 + 2^8*3^22*m by ring]
    exact arm hp d343.1 d343.2 (by norm_num)
  have L20 := lab_odd hp 23 (41 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(41 + 256*m)) ↔ P (3663861291616 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(41 + 256*m) = 11579610995723 + 2^8*3^24*m by ring]
    exact arm hp d344.1 d344.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 105 mod 256` of height 43: 3 parents link the two labels. -/
theorem cls30 (k m : ℕ) (h : 46 + 162*k = 2^43*(105 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(105 + 256*m)) ↔ P (1 + 2^47*(105 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*105 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1042562156152 + 3^26*m) ↔ P (9383059405358 + 3^28*m) :=
    link hp 1404285820600564 31 13 hsrc (Or.inl (by norm_num)) d345 d346 (by norm_num) below
  have e2 : P (9383059405358 + 3^28*m) ↔ P (760027811833687 + 3^32*m) :=
    link hp 499865411727307 20 19 hsrc (Or.inr (Or.inl (by norm_num))) d347 d348 (by norm_num) below
  have e3 : P (760027811833687 + 3^32*m) ↔ P (3127686468452 + 3^27*m) :=
    link hp 1558557732372283 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d349 d350 (by norm_num) below
  have L10 := lab_odd hp 21 (105 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(105 + 256*m)) ↔ P (1042562156152 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(105 + 256*m) = 3295011258947 + 2^8*3^22*m by ring]
    exact arm hp d351.1 d351.2 (by norm_num)
  have L20 := lab_odd hp 23 (105 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(105 + 256*m)) ↔ P (3127686468452 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(105 + 256*m) = 29655101330507 + 2^8*3^24*m by ring]
    exact arm hp d352.1 d352.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 233 mod 256` of height 43: 6 parents link the two labels. -/
theorem cls31 (k m : ℕ) (h : 46 + 162*k = 2^43*(233 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(233 + 256*m)) ↔ P (1 + 2^47*(233 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*233 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (6940485210950 + 3^27*m) ↔ P (6940485210946 + 3^27*m) :=
    link hp 3116177106665716 31 13 hsrc (Or.inl (by norm_num)) d353 d354 (by norm_num) below
  have e2 : P (1686537906259787 + 3^32*m) ↔ P (6940485210946 + 3^27*m) :=
    link hp 1558088553332827 30 13 hsrc (Or.inr (Or.inl (by norm_num))) d355 d356 (by norm_num) below
  have e3 : P (1686537906259787 + 3^32*m) ↔ P (187393100695532 + 3^30*m) :=
    link hp 1459060519993426 41 6 hsrc (Or.inr (Or.inr (by norm_num))) d357 d358 (by norm_num) below
  have e4 : P (1686537906259778 + 3^32*m) ↔ P (187393100695532 + 3^30*m) :=
    link hp 1663837727606875 19 20 hsrc (Or.inr (Or.inl (by norm_num))) d359 d360 (by norm_num) below
  have e5 : P (1686537906259778 + 3^32*m) ↔ P (562179302086592 + 3^31*m) :=
    link hp 1558088553332818 30 13 hsrc (Or.inr (Or.inr (by norm_num))) d361 d362 (by norm_num) below
  have e6 : P (562179302086592 + 3^31*m) ↔ P (20821455632837 + 3^28*m) :=
    link hp 1752849622499419 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d363 d364 (by norm_num) below
  have L10 := lab_odd hp 21 (233 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(233 + 256*m)) ↔ P (6940485210950 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(233 + 256*m) = 7311786888899 + 2^8*3^22*m by ring]
    exact arm hp d365.1 d365.2 (by norm_num)
  have L20 := lab_odd hp 23 (233 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(233 + 256*m)) ↔ P (20821455632837 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(233 + 256*m) = 65806082000075 + 2^8*3^24*m by ring]
    exact arm hp d366.1 d366.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 55 mod 256` of height 43: 3 parents link the two labels. -/
theorem cls32 (k m : ℕ) (h : 46 + 162*k = 2^43*(55 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(55 + 256*m)) ↔ P (1 + 2^47*(55 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*55 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1194329418596279 + 3^33*m) ↔ P (1638311959669 + 3^27*m) :=
    link hp 306145268858971 44 4 hsrc (Or.inr (Or.inl (by norm_num))) d367 d368 (by norm_num) below
  have e2 : P (1194329418596291 + 3^33*m) ↔ P (1194329418596279 + 3^33*m) :=
    link hp 774930211799275 39 8 hsrc (Or.inr (Or.inl (by norm_num))) d369 d370 (by norm_num) below
  have e3 : P (1194329418596291 + 3^33*m) ↔ P (4914935878997 + 3^28*m) :=
    link hp 275841857618002 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d371 d372 (by norm_num) below
  have L10 := lab_odd hp 21 (55 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(55 + 256*m)) ↔ P (1638311959669 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(55 + 256*m) = 1725958278497 + 2^8*3^22*m by ring]
    exact arm hp d373.1 d373.2 (by norm_num)
  have L20 := lab_odd hp 23 (55 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(55 + 256*m)) ↔ P (4914935878997 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(55 + 256*m) = 15533624506457 + 2^8*3^24*m by ring]
    exact arm hp d374.1 d374.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 183 mod 256` of height 43: 7 parents link the two labels. -/
theorem cls33 (k m : ℕ) (h : 46 + 162*k = 2^43*(183 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(183 + 256*m)) ↔ P (1 + 2^47*(183 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*183 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (201892988969 + 3^24*m) ↔ P (16353332106488 + 3^28*m) :=
    link hp 15313957089202 11 21 hsrc (Or.inr (Or.inr (by norm_num))) d375 d376 (by norm_num) below
  have e2 : P (49059996319430 + 3^29*m) ↔ P (201892988969 + 3^24*m) :=
    link hp 905447825471755 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d377 d378 (by norm_num) below
  have e3 : P (1324619900624612 + 3^32*m) ↔ P (49059996319430 + 3^29*m) :=
    link hp 2175528509374546 34 11 hsrc (Or.inr (Or.inr (by norm_num))) d379 d380 (by norm_num) below
  have e4 : P (1324619900624612 + 3^32*m) ↔ P (441539966874872 + 3^31*m) :=
    link hp 2323184008790107 23 18 hsrc (Or.inr (Or.inl (by norm_num))) d381 d382 (by norm_num) below
  have e5 : P (3973859701873843 + 3^33*m) ↔ P (441539966874872 + 3^31*m) :=
    link hp 2205209820843739 15 23 hsrc (Or.inr (Or.inl (by norm_num))) d383 d384 (by norm_num) below
  have e6 : P (11921579105621537 + 3^34*m) ↔ P (3973859701873843 + 3^33*m) :=
    link hp 2037257607315538 45 4 hsrc (Or.inr (Or.inr (by norm_num))) d385 d386 (by norm_num) below
  have e7 : P (11921579105621537 + 3^34*m) ↔ P (5451110702159 + 3^27*m) :=
    link hp 2175528509374555 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d387 d388 (by norm_num) below
  have L10 := lab_odd hp 21 (183 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(183 + 256*m)) ↔ P (16353332106488 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(183 + 256*m) = 5742733908449 + 2^8*3^22*m by ring]
    exact arm hp d389.1 d389.2 (by norm_num)
  have L20 := lab_odd hp 23 (183 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(183 + 256*m)) ↔ P (5451110702159 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(183 + 256*m) = 51684605176025 + 2^8*3^24*m by ring]
    exact arm hp d390.1 d390.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 209 mod 512` of height 43: 4 parents link the two labels. -/
theorem cls34 (k m : ℕ) (h : 46 + 162*k = 2^43*(209 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(209 + 512*m)) ↔ P (1 + 2^47*(209 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*209 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (28015134510284 + 3^29*m) ↔ P (9338378170097 + 3^28*m) :=
    link hp 276068887953499 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d391 d392 (by norm_num) below
  have e2 : P (1037597574455 + 3^26*m) ↔ P (28015134510284 + 3^29*m) :=
    link hp 1308771024372091 42 6 hsrc (Or.inr (Or.inl (by norm_num))) d393 d394 (by norm_num) below
  have e3 : P (28015134510275 + 3^29*m) ↔ P (1037597574455 + 3^26*m) :=
    link hp 2326704043325995 46 4 hsrc (Or.inr (Or.inl (by norm_num))) d395 d396 (by norm_num) below
  have e4 : P (3112792723364 + 3^27*m) ↔ P (28015134510275 + 3^29*m) :=
    link hp 59027773124530 9 24 hsrc (Or.inr (Or.inr (by norm_num))) d397 d398 (by norm_num) below
  have L10 := lab_odd hp 21 (209 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(209 + 512*m)) ↔ P (9338378170097 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(209 + 512*m) = 6558641458283 + 2^9*3^22*m by ring]
    exact arm hp d399.1 d399.2 (by norm_num)
  have L20 := lab_odd hp 23 (209 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(209 + 512*m)) ↔ P (3112792723364 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(209 + 512*m) = 59027773124531 + 2^9*3^24*m by ring]
    exact arm hp d400.1 d400.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 465 mod 512` of height 43: 1 parents link the two labels. -/
theorem cls35 (k m : ℕ) (h : 46 + 162*k = 2^43*(465 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(465 + 512*m)) ↔ P (1 + 2^47*(465 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*465 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (6925591465859 + 3^27*m) ↔ P (20776774397573 + 3^28*m) :=
    link hp 6218980062658804 32 13 hsrc (Or.inl (by norm_num)) d401 d402 (by norm_num) below
  have L10 := lab_odd hp 21 (465 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(465 + 512*m)) ↔ P (6925591465859 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(465 + 512*m) = 14592192718187 + 2^9*3^22*m by ring]
    exact arm hp d403.1 d403.2 (by norm_num)
  have L20 := lab_odd hp 23 (465 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(465 + 512*m)) ↔ P (20776774397573 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(465 + 512*m) = 131329734463667 + 2^9*3^24*m by ring]
    exact arm hp d404.1 d404.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 241 mod 512` of height 43: 3 parents link the two labels. -/
theorem cls36 (k m : ℕ) (h : 46 + 162*k = 2^43*(241 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(241 + 512*m)) ↔ P (1 + 2^47*(241 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*241 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (132940465415 + 3^24*m) ↔ P (10768177698533 + 3^28*m) :=
    link hp 1131867763900948 40 7 hsrc (Or.inl (by norm_num)) d405 d406 (by norm_num) below
  have e2 : P (3589392566177 + 3^27*m) ↔ P (132940465415 + 3^24*m) :=
    link hp 2012209358045707 44 5 hsrc (Or.inr (Or.inl (by norm_num))) d407 d408 (by norm_num) below
  have e3 : P (96913599286745 + 3^30*m) ↔ P (3589392566177 + 3^27*m) :=
    link hp 1611585156022363 31 13 hsrc (Or.inr (Or.inl (by norm_num))) d409 d410 (by norm_num) below
  have L10 := lab_odd hp 21 (241 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(241 + 512*m)) ↔ P (10768177698533 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(241 + 512*m) = 7562835365771 + 2^9*3^22*m by ring]
    exact arm hp d411.1 d411.2 (by norm_num)
  have L20 := lab_odd hp 23 (241 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(241 + 512*m)) ↔ P (96913599286745 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(241 + 512*m) = 68065518291923 + 2^9*3^24*m by ring]
    exact arm hp d412.1 d412.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 169 mod 512` of height 43: 8 parents link the two labels. -/
theorem cls37 (k m : ℕ) (h : 46 + 162*k = 2^43*(169 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(169 + 512*m)) ↔ P (1 + 2^47*(169 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*169 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (279671435539 + 3^25*m) ↔ P (67960158835940 + 3^30*m) :=
    link hp 2508535778771323 48 3 hsrc (Or.inr (Or.inl (by norm_num))) d413 d414 (by norm_num) below
  have e2 : P (1834924288570256 + 3^33*m) ↔ P (67960158835940 + 3^30*m) :=
    link hp 1004547317170267 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d415 d416 (by norm_num) below
  have e3 : P (203880476507807 + 3^31*m) ↔ P (1834924288570256 + 3^33*m) :=
    link hp 2542760396587243 29 15 hsrc (Or.inr (Or.inl (by norm_num))) d417 d418 (by norm_num) below
  have e4 : P (1834924288570265 + 3^33*m) ↔ P (203880476507807 + 3^31*m) :=
    link hp 892930948595794 37 9 hsrc (Or.inr (Or.inr (by norm_num))) d419 d420 (by norm_num) below
  have e5 : P (67960158835936 + 3^30*m) ↔ P (1834924288570265 + 3^33*m) :=
    link hp 2413635845198059 21 20 hsrc (Or.inr (Or.inl (by norm_num))) d421 d422 (by norm_num) below
  have e6 : P (611641429523408 + 3^32*m) ↔ P (67960158835936 + 3^30*m) :=
    link hp 1271380198293595 28 15 hsrc (Or.inr (Or.inl (by norm_num))) d423 d424 (by norm_num) below
  have e7 : P (5504772865710680 + 3^34*m) ↔ P (611641429523408 + 3^32*m) :=
    link hp 1130115731816530 31 13 hsrc (Or.inr (Or.inr (by norm_num))) d425 d426 (by norm_num) below
  have e8 : P (5504772865710680 + 3^34*m) ↔ P (22653386278645 + 3^29*m) :=
    link hp 1206817922599003 20 20 hsrc (Or.inr (Or.inl (by norm_num))) d427 d428 (by norm_num) below
  have L10 := lab_odd hp 21 (169 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(169 + 512*m)) ↔ P (279671435539 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(169 + 512*m) = 5303399073923 + 2^9*3^22*m by ring]
    exact arm hp d429.1 d429.2 (by norm_num)
  have L20 := lab_odd hp 23 (169 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(169 + 512*m)) ↔ P (22653386278645 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(169 + 512*m) = 47730591665291 + 2^9*3^24*m by ring]
    exact arm hp d430.1 d430.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 425 mod 512` of height 43: 3 parents link the two labels. -/
theorem cls38 (k m : ℕ) (h : 46 + 162*k = 2^43*(425 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(425 + 512*m)) ↔ P (1 + 2^47*(425 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*425 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2109947220782 + 3^26*m) ↔ P (56968574961088 + 3^29*m) :=
    link hp 6308447964365179 48 3 hsrc (Or.inr (Or.inl (by norm_num))) d431 d432 (by norm_num) below
  have e2 : P (13843363715544053 + 3^34*m) ↔ P (56968574961088 + 3^29*m) :=
    link hp 2526228460339291 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d433 d434 (by norm_num) below
  have e3 : P (170905724883260 + 3^30*m) ↔ P (13843363715544053 + 3^34*m) :=
    link hp 6394515790233835 29 15 hsrc (Or.inr (Or.inl (by norm_num))) d435 d436 (by norm_num) below
  have L10 := lab_odd hp 21 (425 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(425 + 512*m)) ↔ P (2109947220782 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(425 + 512*m) = 13336950333827 + 2^9*3^22*m by ring]
    exact arm hp d437.1 d437.2 (by norm_num)
  have L20 := lab_odd hp 23 (425 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(425 + 512*m)) ↔ P (170905724883260 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(425 + 512*m) = 120032553004427 + 2^9*3^24*m by ring]
    exact arm hp d438.1 d438.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 7 mod 512` of height 43: 3 parents link the two labels. -/
theorem cls39 (k m : ℕ) (h : 46 + 162*k = 2^43*(7 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(7 + 512*m)) ↔ P (1 + 2^47*(7 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*7 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (34752071873 + 3^26*m) ↔ P (34752071872 + 3^26*m) :=
    link hp 146444944843 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d439 d440 (by norm_num) below
  have e2 : P (34752071872 + 3^26*m) ↔ P (25334260394504 + 3^32*m) :=
    link hp 15816054042964 12 24 hsrc (Or.inl (by norm_num)) d441 d442 (by norm_num) below
  have e3 : P (25334260394504 + 3^32*m) ↔ P (8444753464835 + 3^31*m) :=
    link hp 49313740750930 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d443 d444 (by norm_num) below
  have L10 := lab_odd hp 21 (7 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(7 + 512*m)) ↔ P (34752071873 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(7 + 512*m) = 219667417265 + 2^9*3^22*m by ring]
    exact arm hp d445.1 d445.2 (by norm_num)
  have L20 := lab_odd hp 23 (7 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(7 + 512*m)) ↔ P (8444753464835 + 3^31*m) := by
    rw [L20, show 2 + 3^24*(7 + 512*m) = 1977006755369 + 2^9*3^24*m by ring]
    exact arm hp d446.1 d446.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 263 mod 512` of height 43: 5 parents link the two labels. -/
theorem cls40 (k m : ℕ) (h : 46 + 162*k = 2^43*(263 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(263 + 512*m)) ↔ P (1 + 2^47*(263 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*263 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (435228328679 + 3^25*m) ↔ P (3917054958110 + 3^27*m) :=
    link hp 5502145784779 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d447 d448 (by norm_num) below
  have e2 : P (3917054958110 + 3^27*m) ↔ P (2855533064461274 + 3^33*m) :=
    link hp 594231744756052 12 24 hsrc (Or.inl (by norm_num)) d449 d450 (by norm_num) below
  have e3 : P (2855533064461274 + 3^33*m) ↔ P (951844354820426 + 3^32*m) :=
    link hp 1852787688210514 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d451 d452 (by norm_num) below
  have e4 : P (317281451606806 + 3^31*m) ↔ P (951844354820426 + 3^32*m) :=
    link hp 2344934417891419 33 12 hsrc (Or.inr (Or.inl (by norm_num))) d453 d454 (by norm_num) below
  have e5 : P (317281451606806 + 3^31*m) ↔ P (105760483868936 + 3^30*m) :=
    link hp 2195896519360594 44 5 hsrc (Or.inr (Or.inr (by norm_num))) d455 d456 (by norm_num) below
  have L10 := lab_odd hp 21 (263 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(263 + 512*m)) ↔ P (435228328679 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(263 + 512*m) = 8253218677169 + 2^9*3^22*m by ring]
    exact arm hp d457.1 d457.2 (by norm_num)
  have L20 := lab_odd hp 23 (263 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(263 + 512*m)) ↔ P (105760483868936 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(263 + 512*m) = 74278968094505 + 2^9*3^24*m by ring]
    exact arm hp d458.1 d458.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 135 mod 512` of height 43: 7 parents link the two labels. -/
theorem cls41 (k m : ℕ) (h : 46 + 162*k = 2^43*(135 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(135 + 512*m)) ↔ P (1 + 2^47*(135 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*135 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (670218528955 + 3^26*m) ↔ P (2010655586863 + 3^27*m) :=
    link hp 2824295364811 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d459 d460 (by norm_num) below
  have e2 : P (223406176319 + 3^25*m) ↔ P (2010655586863 + 3^27*m) :=
    link hp 902755170386452 31 13 hsrc (Or.inl (by norm_num)) d461 d462 (by norm_num) below
  have e3 : P (54287700845273 + 3^30*m) ↔ P (223406176319 + 3^25*m) :=
    link hp 1690756825741579 43 6 hsrc (Or.inr (Or.inl (by norm_num))) d463 d464 (by norm_num) below
  have e4 : P (54287700845273 + 3^30*m) ↔ P (162863102535821 + 3^31*m) :=
    link hp 1127171217162322 44 5 hsrc (Or.inr (Or.inr (by norm_num))) d465 d466 (by norm_num) below
  have e5 : P (1465767922822325 + 3^33*m) ↔ P (162863102535821 + 3^31*m) :=
    link hp 2031199133368411 29 15 hsrc (Or.inr (Or.inl (by norm_num))) d467 d468 (by norm_num) below
  have e6 : P (1465767922822325 + 3^33*m) ↔ P (162863102535815 + 3^31*m) :=
    link hp 1902101428961362 40 8 hsrc (Or.inr (Or.inr (by norm_num))) d469 d470 (by norm_num) below
  have e7 : P (488589307607465 + 3^32*m) ↔ P (162863102535815 + 3^31*m) :=
    link hp 25418658283291 10 23 hsrc (Or.inr (Or.inl (by norm_num))) d471 d472 (by norm_num) below
  have L10 := lab_odd hp 21 (135 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(135 + 512*m)) ↔ P (670218528955 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(135 + 512*m) = 4236443047217 + 2^9*3^22*m by ring]
    exact arm hp d473.1 d473.2 (by norm_num)
  have L20 := lab_odd hp 23 (135 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(135 + 512*m)) ↔ P (488589307607465 + 3^32*m) := by
    rw [L20, show 2 + 3^24*(135 + 512*m) = 38127987424937 + 2^9*3^24*m by ring]
    exact arm hp d474.1 d474.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm))))))).trans L2.symm)

/-- The class `n = 391 mod 512` of height 43: 5 parents link the two labels. -/
theorem cls42 (k m : ℕ) (h : 46 + 162*k = 2^43*(391 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(391 + 512*m)) ↔ P (1 + 2^47*(391 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^47*391 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5823454329359 + 3^27*m) ↔ P (17470362988070 + 3^28*m) :=
    link hp 8179996204747 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d475 d476 (by norm_num) below
  have e2 : P (215683493680 + 3^24*m) ↔ P (17470362988070 + 3^28*m) :=
    link hp 2614646456451604 31 13 hsrc (Or.inl (by norm_num)) d477 d478 (by norm_num) below
  have e3 : P (471699800677790 + 3^31*m) ↔ P (215683493680 + 3^24*m) :=
    link hp 4352829095411803 46 4 hsrc (Or.inr (Or.inl (by norm_num))) d479 d480 (by norm_num) below
  have e4 : P (12735894618300325 + 3^34*m) ↔ P (471699800677790 + 3^31*m) :=
    link hp 4131786992910418 38 9 hsrc (Or.inr (Or.inr (by norm_num))) d481 d482 (by norm_num) below
  have e5 : P (12735894618300325 + 3^34*m) ↔ P (471699800677795 + 3^31*m) :=
    link hp 4412215895261275 27 16 hsrc (Or.inr (Or.inl (by norm_num))) d483 d484 (by norm_num) below
  have L10 := lab_odd hp 21 (391 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(391 + 512*m)) ↔ P (5823454329359 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(391 + 512*m) = 12269994307121 + 2^9*3^22*m by ring]
    exact arm hp d485.1 d485.2 (by norm_num)
  have L20 := lab_odd hp 23 (391 + 512*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(391 + 512*m)) ↔ P (471699800677795 + 3^31*m) := by
    rw [L20, show 2 + 3^24*(391 + 512*m) = 110429948764073 + 2^9*3^24*m by ring]
    exact arm hp d486.1 d486.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 369 mod 1024` of height 43: 1 parents link the two labels. -/
theorem cls43 (k m : ℕ) (h : 46 + 162*k = 2^43*(369 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(369 + 1024*m)) ↔ P (1 + 2^47*(369 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^47*369 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (222579573465611 + 3^31*m) ↔ P (915965322904 + 3^26*m) :=
    link hp 2467530799054939 32 13 hsrc (Or.inr (Or.inl (by norm_num))) d487 d488 (by norm_num) below
  have L10 := lab_odd hp 21 (369 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(369 + 1024*m)) ↔ P (915965322904 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(369 + 1024*m) = 11579610995723 + 2^10*3^22*m by ring]
    exact arm hp d489.1 d489.2 (by norm_num)
  have L20 := lab_odd hp 23 (369 + 1024*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(369 + 1024*m)) ↔ P (222579573465611 + 3^31*m) := by
    rw [L20, show 2 + 3^24*(369 + 1024*m) = 104216498961491 + 2^10*3^24*m by ring]
    exact arm hp d490.1 d490.2 (by norm_num)
  exact L1.trans ((e1.symm).trans L2.symm)

/-- The class `n = 881 mod 1024` of height 43: 2 parents link the two labels. -/
theorem cls44 (k m : ℕ) (h : 46 + 162*k = 2^43*(881 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(881 + 1024*m)) ↔ P (1 + 2^47*(881 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^47*881 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (129134154000642578 + 3^36*m) ↔ P (6560694711206 + 3^27*m) :=
    link hp 6982297328812123 37 10 hsrc (Or.inr (Or.inl (by norm_num))) d491 d492 (by norm_num) below
  have e2 : P (129134154000642578 + 3^36*m) ↔ P (177138757202528 + 3^30*m) :=
    link hp 6538520772477010 48 3 hsrc (Or.inr (Or.inr (by norm_num))) d493 d494 (by norm_num) below
  have L10 := lab_odd hp 21 (881 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(881 + 1024*m)) ↔ P (6560694711206 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(881 + 1024*m) = 27646713515531 + 2^10*3^22*m by ring]
    exact arm hp d495.1 d495.2 (by norm_num)
  have L20 := lab_odd hp 23 (881 + 1024*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(881 + 1024*m)) ↔ P (177138757202528 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(881 + 1024*m) = 248820421639763 + 2^10*3^24*m by ring]
    exact arm hp d496.1 d496.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 497 mod 1024` of height 43: 5 parents link the two labels. -/
theorem cls45 (k m : ℕ) (h : 46 + 162*k = 2^43*(497 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(497 + 1024*m)) ↔ P (1 + 2^47*(497 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^47*497 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2698098732010021 + 3^33*m) ↔ P (11103286963007 + 3^28*m) :=
    link hp 1556122485915739 42 6 hsrc (Or.inr (Or.inl (by norm_num))) d497 d498 (by norm_num) below
  have e2 : P (899366244003344 + 3^32*m) ↔ P (2698098732010021 + 3^33*m) :=
    link hp 3938935042474219 37 10 hsrc (Or.inr (Or.inl (by norm_num))) d499 d500 (by norm_num) below
  have e3 : P (899366244003344 + 3^32*m) ↔ P (99929582667038 + 3^30*m) :=
    link hp 1497253116064699 15 23 hsrc (Or.inr (Or.inl (by norm_num))) d501 d502 (by norm_num) below
  have e4 : P (8094296196029834 + 3^34*m) ↔ P (99929582667038 + 3^30*m) :=
    link hp 2954201281855579 35 11 hsrc (Or.inr (Or.inl (by norm_num))) d503 d504 (by norm_num) below
  have e5 : P (99929582667035 + 3^30*m) ↔ P (8094296196029834 + 3^34*m) :=
    link hp 7477821994696939 30 15 hsrc (Or.inr (Or.inl (by norm_num))) d505 d506 (by norm_num) below
  have L10 := lab_odd hp 21 (497 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(497 + 1024*m)) ↔ P (11103286963007 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(497 + 1024*m) = 15596386625675 + 2^10*3^22*m by ring]
    exact arm hp d507.1 d507.2 (by norm_num)
  have L20 := lab_odd hp 23 (497 + 1024*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(497 + 1024*m)) ↔ P (99929582667035 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(497 + 1024*m) = 140367479631059 + 2^10*3^24*m by ring]
    exact arm hp d508.1 d508.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm))))).trans L2.symm)

/-- The class `n = 113 mod 2048` of height 43: 3 parents link the two labels. -/
theorem cls46 (k m : ℕ) (h : 46 + 162*k = 2^43*(113 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(113 + 2048*m)) ↔ P (1 + 2^47*(113 + 2048*m)) := by
  have hsrc : 736 + 2592*k = 2^47*113 + 2^58*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (140249432911 + 3^26*m) ↔ P (3786734688596 + 3^29*m) :=
    link hp 637570839086002 28 16 hsrc (Or.inr (Or.inr (by norm_num))) d509 d510 (by norm_num) below
  have e2 : P (920176529327402 + 3^34*m) ↔ P (140249432911 + 3^26*m) :=
    link hp 895572756136027 38 10 hsrc (Or.inr (Or.inl (by norm_num))) d511 d512 (by norm_num) below
  have e3 : P (920176529327402 + 3^34*m) ↔ P (34080612197312 + 3^31*m) :=
    link hp 838652494086226 49 3 hsrc (Or.inr (Or.inr (by norm_num))) d513 d514 (by norm_num) below
  have L10 := lab_odd hp 21 (113 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(113 + 2048*m)) ↔ P (3786734688596 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(113 + 2048*m) = 3546059735819 + 2^11*3^22*m by ring]
    exact arm hp d515.1 d515.2 (by norm_num)
  have L20 := lab_odd hp 23 (113 + 2048*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(113 + 2048*m)) ↔ P (34080612197312 + 3^31*m) := by
    rw [L20, show 2 + 3^24*(113 + 2048*m) = 31914537622355 + 2^11*3^24*m by ring]
    exact arm hp d516.1 d516.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 1137 mod 2048` of height 43: 2 parents link the two labels. -/
theorem cls47 (k m : ℕ) (h : 46 + 162*k = 2^43*(1137 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(1137 + 2048*m)) ↔ P (1 + 2^47*(1137 + 2048*m)) := by
  have hsrc : 736 + 2592*k = 2^47*1137 + 2^58*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (4233547041227 + 3^27*m) ↔ P (12700641123679 + 3^28*m) :=
    link hp 6415203929555890 28 16 hsrc (Or.inr (Or.inr (by norm_num))) d517 d518 (by norm_num) below
  have e2 : P (1028751931017857 + 3^32*m) ↔ P (4233547041227 + 3^27*m) :=
    link hp 7603204657250395 33 13 hsrc (Or.inr (Or.inl (by norm_num))) d519 d520 (by norm_num) below
  have L10 := lab_odd hp 21 (1137 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1137 + 2048*m)) ↔ P (12700641123679 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(1137 + 2048*m) = 35680264775435 + 2^11*3^22*m by ring]
    exact arm hp d521.1 d521.2 (by norm_num)
  have L20 := lab_odd hp 23 (1137 + 2048*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(1137 + 2048*m)) ↔ P (1028751931017857 + 3^32*m) := by
    rw [L20, show 2 + 3^24*(1137 + 2048*m) = 321122382978899 + 2^11*3^24*m by ring]
    exact arm hp d522.1 d522.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 1009 mod 2048` of height 43: 3 parents link the two labels. -/
theorem cls48 (k m : ℕ) (h : 46 + 162*k = 2^43*(1009 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(1009 + 2048*m)) ↔ P (1 + 2^47*(1009 + 2048*m)) := by
  have hsrc : 736 + 2592*k = 2^47*1009 + 2^58*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (11270841595244 + 3^28*m) ↔ P (46382064178 + 3^23*m) :=
    link hp 1828246781908 37 3 hsrc (Or.inl (by norm_num)) d523 d524 (by norm_num) below
  have e2 : P (46382064178 + 3^23*m) ↔ P (8216443522931573 + 3^34*m) :=
    link hp 14976997637751028 50 3 hsrc (Or.inl (by norm_num)) d525 d526 (by norm_num) below
  have e3 : P (8216443522931573 + 3^34*m) ↔ P (101437574357180 + 3^30*m) :=
    link hp 5060444260663378 31 14 hsrc (Or.inr (Or.inr (by norm_num))) d527 d528 (by norm_num) below
  have L10 := lab_odd hp 21 (1009 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1009 + 2048*m)) ↔ P (11270841595244 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(1009 + 2048*m) = 31663489145483 + 2^11*3^22*m by ring]
    exact arm hp d529.1 d529.2 (by norm_num)
  have L20 := lab_odd hp 23 (1009 + 2048*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(1009 + 2048*m)) ↔ P (101437574357180 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(1009 + 2048*m) = 284971402309331 + 2^11*3^24*m by ring]
    exact arm hp d530.1 d530.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 625 mod 4096` of height 43: 7 parents link the two labels. -/
theorem cls49 (k m : ℕ) (h : 46 + 162*k = 2^43*(625 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(625 + 4096*m)) ↔ P (1 + 2^47*(625 + 4096*m)) := by
  have hsrc : 736 + 2592*k = 2^47*625 + 2^59*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (10472164514909 + 3^29*m) ↔ P (3490721504972 + 3^28*m) :=
    link hp 7827577896961387 46 6 hsrc (Or.inr (Or.inl (by norm_num))) d531 d532 (by norm_num) below
  have e2 : P (3490721504972 + 3^28*m) ↔ P (10472164514905 + 3^29*m) :=
    link hp 7827577896957202 46 6 hsrc (Or.inr (Or.inr (by norm_num))) d533 d534 (by norm_num) below
  have e3 : P (94249480634149 + 3^31*m) ↔ P (10472164514905 + 3^29*m) :=
    link hp 6957847019519659 49 4 hsrc (Or.inr (Or.inl (by norm_num))) d535 d536 (by norm_num) below
  have e4 : P (94249480634149 + 3^31*m) ↔ P (2544735977122016 + 3^34*m) :=
    link hp 5648590729620091 17 24 hsrc (Or.inr (Or.inl (by norm_num))) d537 d538 (by norm_num) below
  have e5 : P (2544735977122018 + 3^34*m) ↔ P (2544735977122016 + 3^34*m) :=
    link hp 5020969537440082 20 22 hsrc (Or.inr (Or.inr (by norm_num))) d539 d540 (by norm_num) below
  have e6 : P (7634207931366059 + 3^35*m) ↔ P (2544735977122018 + 3^34*m) :=
    link hp 4953389137920082 39 10 hsrc (Or.inr (Or.inr (by norm_num))) d541 d542 (by norm_num) below
  have e7 : P (7634207931366059 + 3^35*m) ↔ P (848245325707345 + 3^33*m) :=
    link hp 5289581076480091 28 17 hsrc (Or.inr (Or.inl (by norm_num))) d543 d544 (by norm_num) below
  have L10 := lab_odd hp 21 (625 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(625 + 4096*m)) ↔ P (10472164514909 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(625 + 4096*m) = 19613162255627 + 2^12*3^22*m by ring]
    exact arm hp d545.1 d545.2 (by norm_num)
  have L20 := lab_odd hp 23 (625 + 4096*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(625 + 4096*m)) ↔ P (848245325707345 + 3^33*m) := by
    rw [L20, show 2 + 3^24*(625 + 4096*m) = 176518460300627 + 2^12*3^24*m by ring]
    exact arm hp d546.1 d546.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 1649 mod 4096` of height 43: 2 parents link the two labels. -/
theorem cls50 (k m : ℕ) (h : 46 + 162*k = 2^43*(1649 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(1649 + 4096*m)) ↔ P (1 + 2^47*(1649 + 4096*m)) := by
  have hsrc : 736 + 2592*k = 2^47*1649 + 2^59*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (9209919618710 + 3^28*m) ↔ P (1023324402079 + 3^26*m) :=
    link hp 20652281523340651 46 6 hsrc (Or.inr (Or.inl (by norm_num))) d547 d548 (by norm_num) below
  have e2 : P (2238010467346226 + 3^33*m) ↔ P (1023324402079 + 3^26*m) :=
    link hp 11026987229380699 34 13 hsrc (Or.inr (Or.inl (by norm_num))) d549 d550 (by norm_num) below
  have L10 := lab_odd hp 21 (1649 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1649 + 4096*m)) ↔ P (9209919618710 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(1649 + 4096*m) = 51747367295243 + 2^12*3^22*m by ring]
    exact arm hp d551.1 d551.2 (by norm_num)
  have L20 := lab_odd hp 23 (1649 + 4096*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(1649 + 4096*m)) ↔ P (2238010467346226 + 3^33*m) := by
    rw [L20, show 2 + 3^24*(1649 + 4096*m) = 465726305657171 + 2^12*3^24*m by ring]
    exact arm hp d552.1 d552.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 3697 mod 4096` of height 43: 3 parents link the two labels. -/
theorem cls51 (k m : ℕ) (h : 46 + 162*k = 2^43*(3697 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(3697 + 4096*m)) ↔ P (1 + 2^47*(3697 + 4096*m)) := by
  have hsrc : 736 + 2592*k = 2^47*3697 + 2^59*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (6882771948730 + 3^27*m) ↔ P (6882771948731 + 3^27*m) :=
    link hp 46301688776099179 46 6 hsrc (Or.inr (Or.inl (by norm_num))) d553 d554 (by norm_num) below
  have e2 : P (406420800800542622 + 3^37*m) ↔ P (6882771948731 + 3^27*m) :=
    link hp 29300287428624475 39 10 hsrc (Or.inr (Or.inl (by norm_num))) d555 d556 (by norm_num) below
  have e3 : P (406420800800542622 + 3^37*m) ↔ P (1672513583541329 + 3^32*m) :=
    link hp 27438037793243218 50 3 hsrc (Or.inr (Or.inr (by norm_num))) d557 d558 (by norm_num) below
  have L10 := lab_odd hp 21 (3697 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(3697 + 4096*m)) ↔ P (6882771948730 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(3697 + 4096*m) = 116015777374475 + 2^12*3^22*m by ring]
    exact arm hp d559.1 d559.2 (by norm_num)
  have L20 := lab_odd hp 23 (3697 + 4096*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(3697 + 4096*m)) ↔ P (1672513583541329 + 3^32*m) := by
    rw [L20, show 2 + 3^24*(3697 + 4096*m) = 1044141996370259 + 2^12*3^24*m by ring]
    exact arm hp d560.1 d560.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 2033 mod 4096` of height 43: 7 parents link the two labels. -/
theorem cls52 (k m : ℕ) (h : 46 + 162*k = 2^43*(2033 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(2033 + 4096*m)) ↔ P (1 + 2^47*(2033 + 4096*m)) := by
  have hsrc : 736 + 2592*k = 2^47*2033 + 2^59*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (3784872970454 + 3^27*m) ↔ P (306574710606764 + 3^31*m) :=
    link hp 14322119278068091 42 8 hsrc (Or.inr (Or.inl (by norm_num))) d561 d562 (by norm_num) below
  have e2 : P (223492964032324616 + 3^37*m) ↔ P (306574710606764 + 3^31*m) :=
    link hp 21483178917101659 41 9 hsrc (Or.inr (Or.inl (by norm_num))) d563 d564 (by norm_num) below
  have e3 : P (223492964032324616 + 3^37*m) ↔ P (24832551559147181 + 3^35*m) :=
    link hp 20117764253417554 52 2 hsrc (Or.inr (Or.inr (by norm_num))) d565 d566 (by norm_num) below
  have e4 : P (24832551559147181 + 3^35*m) ↔ P (24832551559147175 + 3^35*m) :=
    link hp 20392236237717586 33 14 hsrc (Or.inr (Or.inr (by norm_num))) d567 d568 (by norm_num) below
  have e5 : P (919724131820267 + 3^32*m) ↔ P (24832551559147175 + 3^35*m) :=
    link hp 15502839686978635 12 27 hsrc (Or.inr (Or.inl (by norm_num))) d569 d570 (by norm_num) below
  have e6 : P (8277517186382384 + 3^34*m) ↔ P (919724131820267 + 3^32*m) :=
    link hp 28644238556135506 43 8 hsrc (Or.inr (Or.inr (by norm_num))) d571 d572 (by norm_num) below
  have e7 : P (8277517186382384 + 3^34*m) ↔ P (34063856734084 + 3^29*m) :=
    link hp 30588354356576347 32 15 hsrc (Or.inr (Or.inl (by norm_num))) d573 d574 (by norm_num) below
  have L10 := lab_odd hp 21 (2033 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(2033 + 4096*m)) ↔ P (3784872970454 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(2033 + 4096*m) = 63797694185099 + 2^12*3^22*m by ring]
    exact arm hp d575.1 d575.2 (by norm_num)
  have L20 := lab_odd hp 23 (2033 + 4096*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(2033 + 4096*m)) ↔ P (34063856734084 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(2033 + 4096*m) = 574179247665875 + 2^12*3^24*m by ring]
    exact arm hp d576.1 d576.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 4081 mod 4096` of height 43: 2 parents link the two labels. -/
theorem cls53 (k m : ℕ) (h : 46 + 162*k = 2^43*(4081 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(4081 + 4096*m)) ↔ P (1 + 2^47*(4081 + 4096*m)) := by
  have hsrc : 736 + 2592*k = 2^47*4081 + 2^59*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (22793015138843 + 3^28*m) ↔ P (281395248628 + 3^24*m) :=
    link hp 7394524397524 38 3 hsrc (Or.inl (by norm_num)) d577 d578 (by norm_num) below
  have e2 : P (281395248628 + 3^24*m) ↔ P (205137136249577 + 3^30*m) :=
    link hp 45431957898658036 49 4 hsrc (Or.inl (by norm_num)) d579 d580 (by norm_num) below
  have L10 := lab_odd hp 21 (4081 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(4081 + 4096*m)) ↔ P (22793015138843 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(4081 + 4096*m) = 128066104264331 + 2^12*3^22*m by ring]
    exact arm hp d581.1 d581.2 (by norm_num)
  have L20 := lab_odd hp 23 (4081 + 4096*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(4081 + 4096*m)) ↔ P (205137136249577 + 3^30*m) := by
    rw [L20, show 2 + 3^24*(4081 + 4096*m) = 1152594938378963 + 2^12*3^24*m by ring]
    exact arm hp d582.1 d582.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 2673 mod 8192` of height 43: 6 parents link the two labels. -/
theorem cls54 (k m : ℕ) (h : 46 + 162*k = 2^43*(2673 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(2673 + 8192*m)) ↔ P (1 + 2^47*(2673 + 8192*m)) := by
  have hsrc : 736 + 2592*k = 2^47*2673 + 2^60*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (7464558866225 + 3^28*m) ↔ P (2488186288742 + 3^27*m) :=
    link hp 33476985149719915 47 6 hsrc (Or.inr (Or.inl (by norm_num))) d583 d584 (by norm_num) below
  have e2 : P (1813887804492548 + 3^33*m) ↔ P (2488186288742 + 3^27*m) :=
    link hp 39676426844110939 52 3 hsrc (Or.inr (Or.inl (by norm_num))) d585 d586 (by norm_num) below
  have e3 : P (16324990240432936 + 3^35*m) ↔ P (1813887804492548 + 3^33*m) :=
    link hp 31776981997584466 39 11 hsrc (Or.inr (Or.inr (by norm_num))) d587 d588 (by norm_num) below
  have e4 : P (48974970721298813 + 3^36*m) ↔ P (16324990240432936 + 3^35*m) :=
    link hp 28631576690297938 23 21 hsrc (Or.inr (Or.inr (by norm_num))) d589 d590 (by norm_num) below
  have e5 : P (48974970721298816 + 3^36*m) ↔ P (48974970721298813 + 3^36*m) :=
    link hp 28246206220075090 42 9 hsrc (Or.inr (Or.inr (by norm_num))) d591 d592 (by norm_num) below
  have e6 : P (48974970721298816 + 3^36*m) ↔ P (5441663413477660 + 3^34*m) :=
    link hp 30163307130519643 31 16 hsrc (Or.inr (Or.inl (by norm_num))) d593 d594 (by norm_num) below
  have L10 := lab_odd hp 21 (2673 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(2673 + 8192*m)) ↔ P (7464558866225 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(2673 + 8192*m) = 83881572334859 + 2^13*3^22*m by ring]
    exact arm hp d595.1 d595.2 (by norm_num)
  have L20 := lab_odd hp 23 (2673 + 8192*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(2673 + 8192*m)) ↔ P (5441663413477660 + 3^34*m) := by
    rw [L20, show 2 + 3^24*(2673 + 8192*m) = 754934151013715 + 2^13*3^24*m by ring]
    exact arm hp d596.1 d596.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 6769 mod 8192` of height 43: 3 parents link the two labels. -/
theorem cls55 (k m : ℕ) (h : 46 + 162*k = 2^43*(6769 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(6769 + 8192*m)) ↔ P (1 + 2^47*(6769 + 8192*m)) := by
  have hsrc : 736 + 2592*k = 2^47*6769 + 2^60*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (18902955093707 + 3^28*m) ↔ P (56708865281117 + 3^29*m) :=
    link hp 14322069722677780 27 17 hsrc (Or.inl (by norm_num)) d597 d598 (by norm_num) below
  have e2 : P (41340762789932810 + 3^35*m) ↔ P (18902955093707 + 3^28*m) :=
    link hp 56517199770157147 48 5 hsrc (Or.inr (Or.inl (by norm_num))) d599 d600 (by norm_num) below
  have e3 : P (41340762789932810 + 3^35*m) ↔ P (41340762789932834 + 3^35*m) :=
    link hp 57288278890709083 29 17 hsrc (Or.inr (Or.inl (by norm_num))) d601 d602 (by norm_num) below
  have L10 := lab_odd hp 21 (6769 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(6769 + 8192*m)) ↔ P (56708865281117 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(6769 + 8192*m) = 212418392493323 + 2^13*3^22*m by ring]
    exact arm hp d603.1 d603.2 (by norm_num)
  have L20 := lab_odd hp 23 (6769 + 8192*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(6769 + 8192*m)) ↔ P (41340762789932834 + 3^35*m) := by
    rw [L20, show 2 + 3^24*(6769 + 8192*m) = 1911765532439891 + 2^13*3^24*m by ring]
    exact arm hp d604.1 d604.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

end CollatzConjecture.ThreeSplit314A43p2
