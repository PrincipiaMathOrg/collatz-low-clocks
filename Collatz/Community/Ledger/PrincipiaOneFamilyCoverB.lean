import Collatz.Community.Ledger.PrincipiaOneFamilyCoverA

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem branch02380 {P : Nat → Prop} (L : Laws P) : AtRow P 6169 20736 :=
  splitTwo (r:=6169) (h:=20736) (branch02378 L) (branch02379 L)


theorem branch02381 {P : Nat → Prop} (L : Laws P) : AtRow P 6169 10368 :=
  splitTwo (r:=6169) (h:=10368) (branch02380 L) (l00472 L)


theorem branch02382 {P : Nat → Prop} (L : Laws P) : AtRow P 19993 41472 :=
  splitThree (r:=19993) (h:=41472) (l07360 L) (l02904 L) (l07361 L)


theorem branch02383 {P : Nat → Prop} (L : Laws P) : AtRow P 40729 41472 :=
  splitThree (r:=40729) (h:=41472) (l07362 L) (l07363 L) (l02905 L)


theorem branch02384 {P : Nat → Prop} (L : Laws P) : AtRow P 19993 20736 :=
  splitTwo (r:=19993) (h:=20736) (branch02382 L) (branch02383 L)


theorem branch02385 {P : Nat → Prop} (L : Laws P) : AtRow P 9625 10368 :=
  splitTwo (r:=9625) (h:=10368) (l00473 L) (branch02384 L)


theorem branch02386 {P : Nat → Prop} (L : Laws P) : AtRow P 2713 3456 :=
  splitThree (r:=2713) (h:=3456) (l00226 L) (branch02381 L) (branch02385 L)


theorem branch02387 {P : Nat → Prop} (L : Laws P) : AtRow P 409 1152 :=
  splitThree (r:=409) (h:=1152) (branch02368 L) (branch02377 L) (branch02386 L)


theorem branch02388 {P : Nat → Prop} (L : Laws P) : AtRow P 42457 248832 :=
  splitThree (r:=42457) (h:=248832) (l10205 L) (l10206 L) (l10207 L)


theorem branch02389 {P : Nat → Prop} (L : Laws P) : AtRow P 166873 248832 :=
  splitThree (r:=166873) (h:=248832) (l10208 L) (l10209 L) (l10210 L)


theorem branch02390 {P : Nat → Prop} (L : Laws P) : AtRow P 42457 124416 :=
  splitTwo (r:=42457) (h:=124416) (branch02388 L) (branch02389 L)


theorem branch02391 {P : Nat → Prop} (L : Laws P) : AtRow P 985 41472 :=
  splitThree (r:=985) (h:=41472) (l02898 L) (branch02390 L) (l07344 L)


theorem branch02392 {P : Nat → Prop} (L : Laws P) : AtRow P 104665 124416 :=
  splitTwo (r:=104665) (h:=124416) (l09475 L) (l09476 L)


theorem branch02393 {P : Nat → Prop} (L : Laws P) : AtRow P 21721 41472 :=
  splitThree (r:=21721) (h:=41472) (l07345 L) (l02899 L) (branch02392 L)


theorem branch02394 {P : Nat → Prop} (L : Laws P) : AtRow P 985 20736 :=
  splitTwo (r:=985) (h:=20736) (branch02391 L) (branch02393 L)


theorem branch02395 {P : Nat → Prop} (L : Laws P) : AtRow P 32089 41472 :=
  splitThree (r:=32089) (h:=41472) (l02900 L) (l07346 L) (l07347 L)


theorem branch02396 {P : Nat → Prop} (L : Laws P) : AtRow P 11353 20736 :=
  splitTwo (r:=11353) (h:=20736) (l00922 L) (branch02395 L)


theorem branch02397 {P : Nat → Prop} (L : Laws P) : AtRow P 985 10368 :=
  splitTwo (r:=985) (h:=10368) (branch02394 L) (branch02396 L)


theorem branch02398 {P : Nat → Prop} (L : Laws P) : AtRow P 4441 41472 :=
  splitThree (r:=4441) (h:=41472) (l07348 L) (l02901 L) (l07349 L)


theorem branch02399 {P : Nat → Prop} (L : Laws P) : AtRow P 4441 20736 :=
  splitTwo (r:=4441) (h:=20736) (branch02398 L) (l00923 L)


theorem branch02400 {P : Nat → Prop} (L : Laws P) : AtRow P 14809 41472 :=
  splitThree (r:=14809) (h:=41472) (l02902 L) (l07350 L) (l07351 L)


theorem branch02401 {P : Nat → Prop} (L : Laws P) : AtRow P 35545 41472 :=
  splitThree (r:=35545) (h:=41472) (l07352 L) (l02903 L) (l07353 L)


theorem branch02402 {P : Nat → Prop} (L : Laws P) : AtRow P 14809 20736 :=
  splitTwo (r:=14809) (h:=20736) (branch02400 L) (branch02401 L)


theorem branch02403 {P : Nat → Prop} (L : Laws P) : AtRow P 4441 10368 :=
  splitTwo (r:=4441) (h:=10368) (branch02399 L) (branch02402 L)


theorem branch02404 {P : Nat → Prop} (L : Laws P) : AtRow P 985 3456 :=
  splitThree (r:=985) (h:=3456) (branch02397 L) (branch02403 L) (l00225 L)


theorem branch02405 {P : Nat → Prop} (L : Laws P) : AtRow P 2137 13824 :=
  splitThree (r:=2137) (h:=13824) (l00924 L) (l00925 L) (l00926 L)


theorem branch02406 {P : Nat → Prop} (L : Laws P) : AtRow P 9049 41472 :=
  splitThree (r:=9049) (h:=41472) (l02924 L) (l02925 L) (l02926 L)


theorem branch02407 {P : Nat → Prop} (L : Laws P) : AtRow P 22873 41472 :=
  splitThree (r:=22873) (h:=41472) (l02914 L) (l02915 L) (l01350 L)


theorem branch02408 {P : Nat → Prop} (L : Laws P) : AtRow P 36697 41472 :=
  splitThree (r:=36697) (h:=41472) (l02922 L) (l07374 L) (l02923 L)


theorem branch02409 {P : Nat → Prop} (L : Laws P) : AtRow P 9049 13824 :=
  splitThree (r:=9049) (h:=13824) (branch02406 L) (branch02407 L) (branch02408 L)


theorem branch02410 {P : Nat → Prop} (L : Laws P) : AtRow P 2137 6912 :=
  splitTwo (r:=2137) (h:=6912) (branch02405 L) (branch02409 L)


theorem branch02411 {P : Nat → Prop} (L : Laws P) : AtRow P 5593 41472 :=
  splitThree (r:=5593) (h:=41472) (l02918 L) (l07372 L) (l02919 L)


theorem branch02412 {P : Nat → Prop} (L : Laws P) : AtRow P 19417 41472 :=
  splitThree (r:=19417) (h:=41472) (l02927 L) (l02928 L) (l02929 L)


theorem branch02413 {P : Nat → Prop} (L : Laws P) : AtRow P 33241 41472 :=
  splitThree (r:=33241) (h:=41472) (l02917 L) (l07370 L) (l07371 L)


theorem branch02414 {P : Nat → Prop} (L : Laws P) : AtRow P 5593 13824 :=
  splitThree (r:=5593) (h:=13824) (branch02411 L) (branch02412 L) (branch02413 L)


theorem branch02415 {P : Nat → Prop} (L : Laws P) : AtRow P 12505 41472 :=
  splitThree (r:=12505) (h:=41472) (l07368 L) (l07369 L) (l02916 L)


theorem branch02416 {P : Nat → Prop} (L : Laws P) : AtRow P 26329 41472 :=
  splitThree (r:=26329) (h:=41472) (l02920 L) (l02921 L) (l07373 L)


theorem branch02417 {P : Nat → Prop} (L : Laws P) : AtRow P 40153 41472 :=
  splitThree (r:=40153) (h:=41472) (l02930 L) (l02931 L) (l02932 L)


theorem branch02418 {P : Nat → Prop} (L : Laws P) : AtRow P 12505 13824 :=
  splitThree (r:=12505) (h:=13824) (branch02415 L) (branch02416 L) (branch02417 L)


theorem branch02419 {P : Nat → Prop} (L : Laws P) : AtRow P 5593 6912 :=
  splitTwo (r:=5593) (h:=6912) (branch02414 L) (branch02418 L)


theorem branch02420 {P : Nat → Prop} (L : Laws P) : AtRow P 2137 3456 :=
  splitTwo (r:=2137) (h:=3456) (branch02410 L) (branch02419 L)


theorem branch02421 {P : Nat → Prop} (L : Laws P) : AtRow P 3289 41472 :=
  splitThree (r:=3289) (h:=41472) (l02976 L) (l02977 L) (l02978 L)


theorem branch02422 {P : Nat → Prop} (L : Laws P) : AtRow P 24025 41472 :=
  splitThree (r:=24025) (h:=41472) (l02979 L) (l02980 L) (l02981 L)


theorem branch02423 {P : Nat → Prop} (L : Laws P) : AtRow P 3289 20736 :=
  splitTwo (r:=3289) (h:=20736) (branch02421 L) (branch02422 L)


theorem branch02424 {P : Nat → Prop} (L : Laws P) : AtRow P 13657 41472 :=
  splitThree (r:=13657) (h:=41472) (l02982 L) (l02983 L) (l02984 L)


theorem branch02425 {P : Nat → Prop} (L : Laws P) : AtRow P 13657 20736 :=
  splitTwo (r:=13657) (h:=20736) (branch02424 L) (l00932 L)


theorem branch02426 {P : Nat → Prop} (L : Laws P) : AtRow P 3289 10368 :=
  splitTwo (r:=3289) (h:=10368) (branch02423 L) (branch02425 L)


theorem branch02427 {P : Nat → Prop} (L : Laws P) : AtRow P 10201 41472 :=
  splitThree (r:=10201) (h:=41472) (l02985 L) (l02986 L) (l02987 L)


theorem branch02428 {P : Nat → Prop} (L : Laws P) : AtRow P 30937 41472 :=
  splitThree (r:=30937) (h:=41472) (l02988 L) (l02989 L) (l02990 L)


theorem branch02429 {P : Nat → Prop} (L : Laws P) : AtRow P 10201 20736 :=
  splitTwo (r:=10201) (h:=20736) (branch02427 L) (branch02428 L)


theorem branch02430 {P : Nat → Prop} (L : Laws P) : AtRow P 41305 41472 :=
  splitThree (r:=41305) (h:=41472) (l02991 L) (l02992 L) (l02993 L)


theorem branch02431 {P : Nat → Prop} (L : Laws P) : AtRow P 20569 20736 :=
  splitTwo (r:=20569) (h:=20736) (l00933 L) (branch02430 L)


theorem branch02432 {P : Nat → Prop} (L : Laws P) : AtRow P 10201 10368 :=
  splitTwo (r:=10201) (h:=10368) (branch02429 L) (branch02431 L)


theorem branch02433 {P : Nat → Prop} (L : Laws P) : AtRow P 3289 3456 :=
  splitThree (r:=3289) (h:=3456) (branch02426 L) (l00229 L) (branch02432 L)


theorem branch02434 {P : Nat → Prop} (L : Laws P) : AtRow P 985 1152 :=
  splitThree (r:=985) (h:=1152) (branch02404 L) (branch02420 L) (branch02433 L)


theorem branch02435 {P : Nat → Prop} (L : Laws P) : AtRow P 409 576 :=
  splitTwo (r:=409) (h:=576) (branch02387 L) (branch02434 L)


theorem branch02436 {P : Nat → Prop} (L : Laws P) : AtRow P 121 288 :=
  splitTwo (r:=121) (h:=288) (branch02342 L) (branch02435 L)


theorem branch02437 {P : Nat → Prop} (L : Laws P) : AtRow P 265 576 :=
  splitThree (r:=265) (h:=576) (l00072 L) (l00074 L) (l00073 L)


theorem branch02438 {P : Nat → Prop} (L : Laws P) : AtRow P 553 41472 :=
  splitThree (r:=553) (h:=41472) (l07397 L) (l03011 L) (l07398 L)


theorem branch02439 {P : Nat → Prop} (L : Laws P) : AtRow P 21289 41472 :=
  splitThree (r:=21289) (h:=41472) (l07399 L) (l07400 L) (l03012 L)


theorem branch02440 {P : Nat → Prop} (L : Laws P) : AtRow P 553 20736 :=
  splitTwo (r:=553) (h:=20736) (branch02438 L) (branch02439 L)


theorem branch02441 {P : Nat → Prop} (L : Laws P) : AtRow P 7465 41472 :=
  splitThree (r:=7465) (h:=41472) (l07405 L) (l07406 L) (l07407 L)


theorem branch02442 {P : Nat → Prop} (L : Laws P) : AtRow P 28201 41472 :=
  splitThree (r:=28201) (h:=41472) (l07408 L) (l03015 L) (l07409 L)


theorem branch02443 {P : Nat → Prop} (L : Laws P) : AtRow P 7465 20736 :=
  splitTwo (r:=7465) (h:=20736) (branch02441 L) (branch02442 L)


theorem branch02444 {P : Nat → Prop} (L : Laws P) : AtRow P 553 6912 :=
  splitThree (r:=553) (h:=6912) (branch02440 L) (branch02443 L) (l00481 L)


theorem branch02445 {P : Nat → Prop} (L : Laws P) : AtRow P 4009 13824 :=
  splitThree (r:=4009) (h:=13824) (l00937 L) (l00938 L) (l00936 L)


theorem branch02446 {P : Nat → Prop} (L : Laws P) : AtRow P 10921 41472 :=
  splitThree (r:=10921) (h:=41472) (l03013 L) (l07401 L) (l07402 L)


theorem branch02447 {P : Nat → Prop} (L : Laws P) : AtRow P 24745 41472 :=
  splitThree (r:=24745) (h:=41472) (l07403 L) (l03014 L) (l07404 L)


theorem branch02448 {P : Nat → Prop} (L : Laws P) : AtRow P 38569 41472 :=
  splitThree (r:=38569) (h:=41472) (l07410 L) (l07411 L) (l07412 L)


theorem branch02449 {P : Nat → Prop} (L : Laws P) : AtRow P 10921 13824 :=
  splitThree (r:=10921) (h:=13824) (branch02446 L) (branch02447 L) (branch02448 L)


theorem branch02450 {P : Nat → Prop} (L : Laws P) : AtRow P 4009 6912 :=
  splitTwo (r:=4009) (h:=6912) (branch02445 L) (branch02449 L)


theorem branch02451 {P : Nat → Prop} (L : Laws P) : AtRow P 553 3456 :=
  splitTwo (r:=553) (h:=3456) (branch02444 L) (branch02450 L)


theorem branch02452 {P : Nat → Prop} (L : Laws P) : AtRow P 15529 41472 :=
  splitThree (r:=15529) (h:=41472) (l03042 L) (l03043 L) (l03044 L)


theorem branch02453 {P : Nat → Prop} (L : Laws P) : AtRow P 29353 41472 :=
  splitThree (r:=29353) (h:=41472) (l03045 L) (l01358 L) (l03046 L)


theorem branch02454 {P : Nat → Prop} (L : Laws P) : AtRow P 1705 13824 :=
  splitThree (r:=1705) (h:=13824) (l00939 L) (branch02452 L) (branch02453 L)


theorem branch02455 {P : Nat → Prop} (L : Laws P) : AtRow P 8617 13824 :=
  splitThree (r:=8617) (h:=13824) (l00942 L) (l00940 L) (l00941 L)


theorem branch02456 {P : Nat → Prop} (L : Laws P) : AtRow P 1705 6912 :=
  splitTwo (r:=1705) (h:=6912) (branch02454 L) (branch02455 L)


theorem branch02457 {P : Nat → Prop} (L : Laws P) : AtRow P 5161 41472 :=
  splitThree (r:=5161) (h:=41472) (l03036 L) (l03037 L) (l03038 L)


theorem branch02458 {P : Nat → Prop} (L : Laws P) : AtRow P 18985 41472 :=
  splitThree (r:=18985) (h:=41472) (l03047 L) (l03048 L) (l01359 L)


theorem branch02459 {P : Nat → Prop} (L : Laws P) : AtRow P 32809 41472 :=
  splitThree (r:=32809) (h:=41472) (l03033 L) (l03034 L) (l03035 L)


theorem branch02460 {P : Nat → Prop} (L : Laws P) : AtRow P 5161 13824 :=
  splitThree (r:=5161) (h:=13824) (branch02457 L) (branch02458 L) (branch02459 L)


theorem branch02461 {P : Nat → Prop} (L : Laws P) : AtRow P 12073 41472 :=
  splitThree (r:=12073) (h:=41472) (l03030 L) (l03031 L) (l03032 L)


theorem branch02462 {P : Nat → Prop} (L : Laws P) : AtRow P 25897 41472 :=
  splitThree (r:=25897) (h:=41472) (l03039 L) (l03040 L) (l03041 L)


theorem branch02463 {P : Nat → Prop} (L : Laws P) : AtRow P 39721 41472 :=
  splitThree (r:=39721) (h:=41472) (l01360 L) (l03049 L) (l01361 L)


theorem branch02464 {P : Nat → Prop} (L : Laws P) : AtRow P 12073 13824 :=
  splitThree (r:=12073) (h:=13824) (branch02461 L) (branch02462 L) (branch02463 L)


theorem branch02465 {P : Nat → Prop} (L : Laws P) : AtRow P 5161 6912 :=
  splitTwo (r:=5161) (h:=6912) (branch02460 L) (branch02464 L)


theorem branch02466 {P : Nat → Prop} (L : Laws P) : AtRow P 1705 3456 :=
  splitTwo (r:=1705) (h:=3456) (branch02456 L) (branch02465 L)


theorem branch02467 {P : Nat → Prop} (L : Laws P) : AtRow P 6313 41472 :=
  splitThree (r:=6313) (h:=41472) (l07390 L) (l03000 L) (l07391 L)


theorem branch02468 {P : Nat → Prop} (L : Laws P) : AtRow P 6313 20736 :=
  splitTwo (r:=6313) (h:=20736) (branch02467 L) (l00934 L)


theorem branch02469 {P : Nat → Prop} (L : Laws P) : AtRow P 16681 41472 :=
  splitThree (r:=16681) (h:=41472) (l07392 L) (l07393 L) (l07394 L)


theorem branch02470 {P : Nat → Prop} (L : Laws P) : AtRow P 37417 41472 :=
  splitThree (r:=37417) (h:=41472) (l07395 L) (l07396 L) (l03001 L)


theorem branch02471 {P : Nat → Prop} (L : Laws P) : AtRow P 16681 20736 :=
  splitTwo (r:=16681) (h:=20736) (branch02469 L) (branch02470 L)


theorem branch02472 {P : Nat → Prop} (L : Laws P) : AtRow P 6313 10368 :=
  splitTwo (r:=6313) (h:=10368) (branch02468 L) (branch02471 L)


theorem branch02473 {P : Nat → Prop} (L : Laws P) : AtRow P 9769 41472 :=
  splitThree (r:=9769) (h:=41472) (l03002 L) (l03003 L) (l03004 L)


theorem branch02474 {P : Nat → Prop} (L : Laws P) : AtRow P 30505 41472 :=
  splitThree (r:=30505) (h:=41472) (l03005 L) (l03006 L) (l03007 L)


theorem branch02475 {P : Nat → Prop} (L : Laws P) : AtRow P 9769 20736 :=
  splitTwo (r:=9769) (h:=20736) (branch02473 L) (branch02474 L)


theorem branch02476 {P : Nat → Prop} (L : Laws P) : AtRow P 20137 41472 :=
  splitThree (r:=20137) (h:=41472) (l03008 L) (l03009 L) (l03010 L)


theorem branch02477 {P : Nat → Prop} (L : Laws P) : AtRow P 20137 20736 :=
  splitTwo (r:=20137) (h:=20736) (branch02476 L) (l00935 L)


theorem branch02478 {P : Nat → Prop} (L : Laws P) : AtRow P 9769 10368 :=
  splitTwo (r:=9769) (h:=10368) (branch02475 L) (branch02477 L)


theorem branch02479 {P : Nat → Prop} (L : Laws P) : AtRow P 2857 3456 :=
  splitThree (r:=2857) (h:=3456) (l00231 L) (branch02472 L) (branch02478 L)


theorem branch02480 {P : Nat → Prop} (L : Laws P) : AtRow P 553 1152 :=
  splitThree (r:=553) (h:=1152) (branch02451 L) (branch02466 L) (branch02479 L)


theorem branch02481 {P : Nat → Prop} (L : Laws P) : AtRow P 11497 41472 :=
  splitThree (r:=11497) (h:=41472) (l07386 L) (l07387 L) (l01354 L)


theorem branch02482 {P : Nat → Prop} (L : Laws P) : AtRow P 32233 41472 :=
  splitThree (r:=32233) (h:=41472) (l01355 L) (l07388 L) (l07389 L)


theorem branch02483 {P : Nat → Prop} (L : Laws P) : AtRow P 11497 20736 :=
  splitTwo (r:=11497) (h:=20736) (branch02481 L) (branch02482 L)


theorem branch02484 {P : Nat → Prop} (L : Laws P) : AtRow P 1129 10368 :=
  splitTwo (r:=1129) (h:=10368) (l00479 L) (branch02483 L)


theorem branch02485 {P : Nat → Prop} (L : Laws P) : AtRow P 4585 41472 :=
  splitThree (r:=4585) (h:=41472) (l02994 L) (l02995 L) (l02996 L)


theorem branch02486 {P : Nat → Prop} (L : Laws P) : AtRow P 25321 41472 :=
  splitThree (r:=25321) (h:=41472) (l02997 L) (l02998 L) (l02999 L)


theorem branch02487 {P : Nat → Prop} (L : Laws P) : AtRow P 4585 20736 :=
  splitTwo (r:=4585) (h:=20736) (branch02485 L) (branch02486 L)


theorem branch02488 {P : Nat → Prop} (L : Laws P) : AtRow P 4585 10368 :=
  splitTwo (r:=4585) (h:=10368) (branch02487 L) (l00480 L)


theorem branch02489 {P : Nat → Prop} (L : Laws P) : AtRow P 1129 3456 :=
  splitThree (r:=1129) (h:=3456) (branch02484 L) (branch02488 L) (l00230 L)


theorem branch02490 {P : Nat → Prop} (L : Laws P) : AtRow P 2281 41472 :=
  splitThree (r:=2281) (h:=41472) (l03016 L) (l03017 L) (l03018 L)


theorem branch02491 {P : Nat → Prop} (L : Laws P) : AtRow P 16105 41472 :=
  splitThree (r:=16105) (h:=41472) (l07413 L) (l03022 L) (l03023 L)


theorem branch02492 {P : Nat → Prop} (L : Laws P) : AtRow P 29929 41472 :=
  splitThree (r:=29929) (h:=41472) (l03028 L) (l03029 L) (l01357 L)


theorem branch02493 {P : Nat → Prop} (L : Laws P) : AtRow P 2281 13824 :=
  splitThree (r:=2281) (h:=13824) (branch02490 L) (branch02491 L) (branch02492 L)


theorem branch02494 {P : Nat → Prop} (L : Laws P) : AtRow P 9193 41472 :=
  splitThree (r:=9193) (h:=41472) (l03026 L) (l01356 L) (l03027 L)


theorem branch02495 {P : Nat → Prop} (L : Laws P) : AtRow P 23017 41472 :=
  splitThree (r:=23017) (h:=41472) (l03019 L) (l03020 L) (l03021 L)


theorem branch02496 {P : Nat → Prop} (L : Laws P) : AtRow P 36841 41472 :=
  splitThree (r:=36841) (h:=41472) (l03024 L) (l07414 L) (l03025 L)


theorem branch02497 {P : Nat → Prop} (L : Laws P) : AtRow P 9193 13824 :=
  splitThree (r:=9193) (h:=13824) (branch02494 L) (branch02495 L) (branch02496 L)


theorem branch02498 {P : Nat → Prop} (L : Laws P) : AtRow P 2281 6912 :=
  splitTwo (r:=2281) (h:=6912) (branch02493 L) (branch02497 L)


theorem branch02499 {P : Nat → Prop} (L : Laws P) : AtRow P 5737 6912 :=
  splitThree (r:=5737) (h:=6912) (l00483 L) (l00482 L) (l00484 L)


theorem branch02500 {P : Nat → Prop} (L : Laws P) : AtRow P 2281 3456 :=
  splitTwo (r:=2281) (h:=3456) (branch02498 L) (branch02499 L)


theorem branch02501 {P : Nat → Prop} (L : Laws P) : AtRow P 3433 6912 :=
  splitThree (r:=3433) (h:=6912) (l00485 L) (l00488 L) (l00487 L)


theorem branch02502 {P : Nat → Prop} (L : Laws P) : AtRow P 13801 41472 :=
  splitThree (r:=13801) (h:=41472) (l03050 L) (l01362 L) (l03051 L)


theorem branch02503 {P : Nat → Prop} (L : Laws P) : AtRow P 34537 41472 :=
  splitThree (r:=34537) (h:=41472) (l03052 L) (l03053 L) (l01363 L)


theorem branch02504 {P : Nat → Prop} (L : Laws P) : AtRow P 13801 20736 :=
  splitTwo (r:=13801) (h:=20736) (branch02502 L) (branch02503 L)


theorem branch02505 {P : Nat → Prop} (L : Laws P) : AtRow P 20713 41472 :=
  splitThree (r:=20713) (h:=41472) (l03054 L) (l03055 L) (l03056 L)


theorem branch02506 {P : Nat → Prop} (L : Laws P) : AtRow P 41449 41472 :=
  splitThree (r:=41449) (h:=41472) (l03057 L) (l03058 L) (l03059 L)


theorem branch02507 {P : Nat → Prop} (L : Laws P) : AtRow P 20713 20736 :=
  splitTwo (r:=20713) (h:=20736) (branch02505 L) (branch02506 L)


theorem branch02508 {P : Nat → Prop} (L : Laws P) : AtRow P 6889 6912 :=
  splitThree (r:=6889) (h:=6912) (l00486 L) (branch02504 L) (branch02507 L)


theorem branch02509 {P : Nat → Prop} (L : Laws P) : AtRow P 3433 3456 :=
  splitTwo (r:=3433) (h:=3456) (branch02501 L) (branch02508 L)


theorem branch02510 {P : Nat → Prop} (L : Laws P) : AtRow P 1129 1152 :=
  splitThree (r:=1129) (h:=1152) (branch02489 L) (branch02500 L) (branch02509 L)


theorem branch02511 {P : Nat → Prop} (L : Laws P) : AtRow P 553 576 :=
  splitTwo (r:=553) (h:=576) (branch02480 L) (branch02510 L)


theorem branch02512 {P : Nat → Prop} (L : Laws P) : AtRow P 265 288 :=
  splitTwo (r:=265) (h:=288) (branch02437 L) (branch02511 L)


theorem branch02513 {P : Nat → Prop} (L : Laws P) : AtRow P 121 144 :=
  splitTwo (r:=121) (h:=144) (branch02436 L) (branch02512 L)


theorem branch02514 {P : Nat → Prop} (L : Laws P) : AtRow P 49 72 :=
  splitTwo (r:=49) (h:=72) (branch02297 L) (branch02513 L)


theorem branch02515 {P : Nat → Prop} (L : Laws P) : AtRow P 1 24 :=
  splitThree (r:=1) (h:=24) (branch02190 L) (l00009 L) (branch02514 L)


theorem branch02516 {P : Nat → Prop} (L : Laws P) : AtRow P 1 12 :=
  splitTwo (r:=1) (h:=12) (branch02515 L) (l00006 L)


theorem branch02517 {P : Nat → Prop} (L : Laws P) : AtRow P 57 13824 :=
  splitThree (r:=57) (h:=13824) (l00988 L) (l00989 L) (l00991 L)


theorem branch02518 {P : Nat → Prop} (L : Laws P) : AtRow P 6969 41472 :=
  splitThree (r:=6969) (h:=41472) (l03279 L) (l03280 L) (l01386 L)


theorem branch02519 {P : Nat → Prop} (L : Laws P) : AtRow P 20793 41472 :=
  splitThree (r:=20793) (h:=41472) (l03264 L) (l03265 L) (l03266 L)


theorem branch02520 {P : Nat → Prop} (L : Laws P) : AtRow P 6969 13824 :=
  splitThree (r:=6969) (h:=13824) (branch02518 L) (branch02519 L) (l00990 L)


theorem branch02521 {P : Nat → Prop} (L : Laws P) : AtRow P 57 6912 :=
  splitTwo (r:=57) (h:=6912) (branch02517 L) (branch02520 L)


theorem branch02522 {P : Nat → Prop} (L : Laws P) : AtRow P 3513 41472 :=
  splitThree (r:=3513) (h:=41472) (l03273 L) (l03274 L) (l03275 L)


theorem branch02523 {P : Nat → Prop} (L : Laws P) : AtRow P 17337 41472 :=
  splitThree (r:=17337) (h:=41472) (l03281 L) (l01387 L) (l03282 L)


theorem branch02524 {P : Nat → Prop} (L : Laws P) : AtRow P 31161 41472 :=
  splitThree (r:=31161) (h:=41472) (l03270 L) (l03271 L) (l03272 L)


theorem branch02525 {P : Nat → Prop} (L : Laws P) : AtRow P 3513 13824 :=
  splitThree (r:=3513) (h:=13824) (branch02522 L) (branch02523 L) (branch02524 L)


theorem branch02526 {P : Nat → Prop} (L : Laws P) : AtRow P 10425 41472 :=
  splitThree (r:=10425) (h:=41472) (l03267 L) (l03268 L) (l03269 L)


theorem branch02527 {P : Nat → Prop} (L : Laws P) : AtRow P 24249 41472 :=
  splitThree (r:=24249) (h:=41472) (l03276 L) (l03277 L) (l03278 L)


theorem branch02528 {P : Nat → Prop} (L : Laws P) : AtRow P 38073 41472 :=
  splitThree (r:=38073) (h:=41472) (l03283 L) (l03284 L) (l01388 L)


theorem branch02529 {P : Nat → Prop} (L : Laws P) : AtRow P 10425 13824 :=
  splitThree (r:=10425) (h:=13824) (branch02526 L) (branch02527 L) (branch02528 L)


theorem branch02530 {P : Nat → Prop} (L : Laws P) : AtRow P 3513 6912 :=
  splitTwo (r:=3513) (h:=6912) (branch02525 L) (branch02529 L)


theorem branch02531 {P : Nat → Prop} (L : Laws P) : AtRow P 57 3456 :=
  splitTwo (r:=57) (h:=3456) (branch02521 L) (branch02530 L)


theorem branch02532 {P : Nat → Prop} (L : Laws P) : AtRow P 25401 41472 :=
  splitThree (r:=25401) (h:=41472) (l01394 L) (l03355 L) (l01395 L)


theorem branch02533 {P : Nat → Prop} (L : Laws P) : AtRow P 4665 20736 :=
  splitTwo (r:=4665) (h:=20736) (l00997 L) (branch02532 L)


theorem branch02534 {P : Nat → Prop} (L : Laws P) : AtRow P 15033 41472 :=
  splitThree (r:=15033) (h:=41472) (l01396 L) (l01397 L) (l03356 L)


theorem branch02535 {P : Nat → Prop} (L : Laws P) : AtRow P 35769 41472 :=
  splitThree (r:=35769) (h:=41472) (l03357 L) (l01398 L) (l01399 L)


theorem branch02536 {P : Nat → Prop} (L : Laws P) : AtRow P 15033 20736 :=
  splitTwo (r:=15033) (h:=20736) (branch02534 L) (branch02535 L)


theorem branch02537 {P : Nat → Prop} (L : Laws P) : AtRow P 4665 10368 :=
  splitTwo (r:=4665) (h:=10368) (branch02533 L) (branch02536 L)


theorem branch02538 {P : Nat → Prop} (L : Laws P) : AtRow P 8121 41472 :=
  splitThree (r:=8121) (h:=41472) (l03358 L) (l03359 L) (l03360 L)


theorem branch02539 {P : Nat → Prop} (L : Laws P) : AtRow P 28857 41472 :=
  splitThree (r:=28857) (h:=41472) (l03361 L) (l03362 L) (l03363 L)


theorem branch02540 {P : Nat → Prop} (L : Laws P) : AtRow P 8121 20736 :=
  splitTwo (r:=8121) (h:=20736) (branch02538 L) (branch02539 L)


theorem branch02541 {P : Nat → Prop} (L : Laws P) : AtRow P 39225 41472 :=
  splitThree (r:=39225) (h:=41472) (l03364 L) (l03365 L) (l03366 L)


theorem branch02542 {P : Nat → Prop} (L : Laws P) : AtRow P 18489 20736 :=
  splitTwo (r:=18489) (h:=20736) (l00998 L) (branch02541 L)


theorem branch02543 {P : Nat → Prop} (L : Laws P) : AtRow P 8121 10368 :=
  splitTwo (r:=8121) (h:=10368) (branch02540 L) (branch02542 L)


theorem branch02544 {P : Nat → Prop} (L : Laws P) : AtRow P 1209 3456 :=
  splitThree (r:=1209) (h:=3456) (l00242 L) (branch02537 L) (branch02543 L)


theorem branch02545 {P : Nat → Prop} (L : Laws P) : AtRow P 2361 41472 :=
  splitThree (r:=2361) (h:=41472) (l03367 L) (l03368 L) (l03369 L)


theorem branch02546 {P : Nat → Prop} (L : Laws P) : AtRow P 16185 41472 :=
  splitThree (r:=16185) (h:=41472) (l03382 L) (l03383 L) (l03384 L)


theorem branch02547 {P : Nat → Prop} (L : Laws P) : AtRow P 30009 41472 :=
  splitThree (r:=30009) (h:=41472) (l03385 L) (l03386 L) (l03387 L)


theorem branch02548 {P : Nat → Prop} (L : Laws P) : AtRow P 2361 13824 :=
  splitThree (r:=2361) (h:=13824) (branch02545 L) (branch02546 L) (branch02547 L)


theorem branch02549 {P : Nat → Prop} (L : Laws P) : AtRow P 9273 13824 :=
  splitThree (r:=9273) (h:=13824) (l01001 L) (l00999 L) (l01000 L)


theorem branch02550 {P : Nat → Prop} (L : Laws P) : AtRow P 2361 6912 :=
  splitTwo (r:=2361) (h:=6912) (branch02548 L) (branch02549 L)


theorem branch02551 {P : Nat → Prop} (L : Laws P) : AtRow P 5817 41472 :=
  splitThree (r:=5817) (h:=41472) (l03376 L) (l03377 L) (l03378 L)


theorem branch02552 {P : Nat → Prop} (L : Laws P) : AtRow P 19641 41472 :=
  splitThree (r:=19641) (h:=41472) (l03388 L) (l03389 L) (l03390 L)


theorem branch02553 {P : Nat → Prop} (L : Laws P) : AtRow P 33465 41472 :=
  splitThree (r:=33465) (h:=41472) (l03373 L) (l03374 L) (l03375 L)


theorem branch02554 {P : Nat → Prop} (L : Laws P) : AtRow P 5817 13824 :=
  splitThree (r:=5817) (h:=13824) (branch02551 L) (branch02552 L) (branch02553 L)


theorem branch02555 {P : Nat → Prop} (L : Laws P) : AtRow P 12729 41472 :=
  splitThree (r:=12729) (h:=41472) (l03370 L) (l03371 L) (l03372 L)


theorem branch02556 {P : Nat → Prop} (L : Laws P) : AtRow P 26553 41472 :=
  splitThree (r:=26553) (h:=41472) (l03379 L) (l03380 L) (l03381 L)


theorem branch02557 {P : Nat → Prop} (L : Laws P) : AtRow P 40377 41472 :=
  splitThree (r:=40377) (h:=41472) (l03391 L) (l03392 L) (l03393 L)


theorem branch02558 {P : Nat → Prop} (L : Laws P) : AtRow P 12729 13824 :=
  splitThree (r:=12729) (h:=13824) (branch02555 L) (branch02556 L) (branch02557 L)


theorem branch02559 {P : Nat → Prop} (L : Laws P) : AtRow P 5817 6912 :=
  splitTwo (r:=5817) (h:=6912) (branch02554 L) (branch02558 L)


theorem branch02560 {P : Nat → Prop} (L : Laws P) : AtRow P 2361 3456 :=
  splitTwo (r:=2361) (h:=3456) (branch02550 L) (branch02559 L)


theorem branch02561 {P : Nat → Prop} (L : Laws P) : AtRow P 57 1152 :=
  splitThree (r:=57) (h:=1152) (branch02531 L) (branch02544 L) (branch02560 L)


theorem branch02562 {P : Nat → Prop} (L : Laws P) : AtRow P 633 1152 :=
  splitThree (r:=633) (h:=1152) (l00149 L) (l00147 L) (l00148 L)


theorem branch02563 {P : Nat → Prop} (L : Laws P) : AtRow P 57 576 :=
  splitTwo (r:=57) (h:=576) (branch02561 L) (branch02562 L)


theorem branch02564 {P : Nat → Prop} (L : Laws P) : AtRow P 345 41472 :=
  splitThree (r:=345) (h:=41472) (l03330 L) (l03331 L) (l03332 L)


theorem branch02565 {P : Nat → Prop} (L : Laws P) : AtRow P 345 20736 :=
  splitTwo (r:=345) (h:=20736) (branch02564 L) (l00995 L)


theorem branch02566 {P : Nat → Prop} (L : Laws P) : AtRow P 10713 41472 :=
  splitThree (r:=10713) (h:=41472) (l03333 L) (l03334 L) (l03335 L)


theorem branch02567 {P : Nat → Prop} (L : Laws P) : AtRow P 31449 41472 :=
  splitThree (r:=31449) (h:=41472) (l03336 L) (l03337 L) (l03338 L)


theorem branch02568 {P : Nat → Prop} (L : Laws P) : AtRow P 10713 20736 :=
  splitTwo (r:=10713) (h:=20736) (branch02566 L) (branch02567 L)


theorem branch02569 {P : Nat → Prop} (L : Laws P) : AtRow P 345 10368 :=
  splitTwo (r:=345) (h:=10368) (branch02565 L) (branch02568 L)


theorem branch02570 {P : Nat → Prop} (L : Laws P) : AtRow P 27993 41472 :=
  splitThree (r:=27993) (h:=41472) (l03339 L) (l03340 L) (l01389 L)


theorem branch02571 {P : Nat → Prop} (L : Laws P) : AtRow P 7257 20736 :=
  splitTwo (r:=7257) (h:=20736) (l00996 L) (branch02570 L)


theorem branch02572 {P : Nat → Prop} (L : Laws P) : AtRow P 17625 41472 :=
  splitThree (r:=17625) (h:=41472) (l01390 L) (l03341 L) (l03342 L)


theorem branch02573 {P : Nat → Prop} (L : Laws P) : AtRow P 38361 41472 :=
  splitThree (r:=38361) (h:=41472) (l03343 L) (l01391 L) (l03344 L)


theorem branch02574 {P : Nat → Prop} (L : Laws P) : AtRow P 17625 20736 :=
  splitTwo (r:=17625) (h:=20736) (branch02572 L) (branch02573 L)


theorem branch02575 {P : Nat → Prop} (L : Laws P) : AtRow P 7257 10368 :=
  splitTwo (r:=7257) (h:=10368) (branch02571 L) (branch02574 L)


theorem branch02576 {P : Nat → Prop} (L : Laws P) : AtRow P 345 3456 :=
  splitThree (r:=345) (h:=3456) (branch02569 L) (l00240 L) (branch02575 L)


theorem branch02577 {P : Nat → Prop} (L : Laws P) : AtRow P 1497 41472 :=
  splitThree (r:=1497) (h:=41472) (l03394 L) (l03395 L) (l03396 L)


theorem branch02578 {P : Nat → Prop} (L : Laws P) : AtRow P 15321 41472 :=
  splitThree (r:=15321) (h:=41472) (l03406 L) (l03407 L) (l03408 L)


theorem branch02579 {P : Nat → Prop} (L : Laws P) : AtRow P 29145 41472 :=
  splitThree (r:=29145) (h:=41472) (l03415 L) (l03416 L) (l03417 L)


theorem branch02580 {P : Nat → Prop} (L : Laws P) : AtRow P 1497 13824 :=
  splitThree (r:=1497) (h:=13824) (branch02577 L) (branch02578 L) (branch02579 L)


theorem branch02581 {P : Nat → Prop} (L : Laws P) : AtRow P 8409 41472 :=
  splitThree (r:=8409) (h:=41472) (l03412 L) (l03413 L) (l03414 L)


theorem branch02582 {P : Nat → Prop} (L : Laws P) : AtRow P 22233 41472 :=
  splitThree (r:=22233) (h:=41472) (l03397 L) (l03398 L) (l03399 L)


theorem branch02583 {P : Nat → Prop} (L : Laws P) : AtRow P 36057 41472 :=
  splitThree (r:=36057) (h:=41472) (l03409 L) (l03410 L) (l03411 L)


theorem branch02584 {P : Nat → Prop} (L : Laws P) : AtRow P 8409 13824 :=
  splitThree (r:=8409) (h:=13824) (branch02581 L) (branch02582 L) (branch02583 L)


theorem branch02585 {P : Nat → Prop} (L : Laws P) : AtRow P 1497 6912 :=
  splitTwo (r:=1497) (h:=6912) (branch02580 L) (branch02584 L)


theorem branch02586 {P : Nat → Prop} (L : Laws P) : AtRow P 4953 41472 :=
  splitThree (r:=4953) (h:=41472) (l03403 L) (l03404 L) (l03405 L)


theorem branch02587 {P : Nat → Prop} (L : Laws P) : AtRow P 18777 41472 :=
  splitThree (r:=18777) (h:=41472) (l03418 L) (l03419 L) (l03420 L)


theorem branch02588 {P : Nat → Prop} (L : Laws P) : AtRow P 32601 41472 :=
  splitThree (r:=32601) (h:=41472) (l03400 L) (l03401 L) (l03402 L)


theorem branch02589 {P : Nat → Prop} (L : Laws P) : AtRow P 4953 13824 :=
  splitThree (r:=4953) (h:=13824) (branch02586 L) (branch02587 L) (branch02588 L)


theorem branch02590 {P : Nat → Prop} (L : Laws P) : AtRow P 11865 13824 :=
  splitThree (r:=11865) (h:=13824) (l01002 L) (l01003 L) (l01004 L)


theorem branch02591 {P : Nat → Prop} (L : Laws P) : AtRow P 4953 6912 :=
  splitTwo (r:=4953) (h:=6912) (branch02589 L) (branch02590 L)


theorem branch02592 {P : Nat → Prop} (L : Laws P) : AtRow P 1497 3456 :=
  splitTwo (r:=1497) (h:=3456) (branch02585 L) (branch02591 L)


theorem branch02593 {P : Nat → Prop} (L : Laws P) : AtRow P 2649 13824 :=
  splitThree (r:=2649) (h:=13824) (l00992 L) (l00993 L) (l00994 L)


theorem branch02594 {P : Nat → Prop} (L : Laws P) : AtRow P 9561 41472 :=
  splitThree (r:=9561) (h:=41472) (l03321 L) (l03322 L) (l03323 L)


theorem branch02595 {P : Nat → Prop} (L : Laws P) : AtRow P 23385 41472 :=
  splitThree (r:=23385) (h:=41472) (l03303 L) (l03304 L) (l03305 L)


theorem branch02596 {P : Nat → Prop} (L : Laws P) : AtRow P 37209 41472 :=
  splitThree (r:=37209) (h:=41472) (l03318 L) (l03319 L) (l03320 L)


theorem branch02597 {P : Nat → Prop} (L : Laws P) : AtRow P 9561 13824 :=
  splitThree (r:=9561) (h:=13824) (branch02594 L) (branch02595 L) (branch02596 L)


theorem branch02598 {P : Nat → Prop} (L : Laws P) : AtRow P 2649 6912 :=
  splitTwo (r:=2649) (h:=6912) (branch02593 L) (branch02597 L)


theorem branch02599 {P : Nat → Prop} (L : Laws P) : AtRow P 6105 41472 :=
  splitThree (r:=6105) (h:=41472) (l03312 L) (l03313 L) (l03314 L)


theorem branch02600 {P : Nat → Prop} (L : Laws P) : AtRow P 19929 41472 :=
  splitThree (r:=19929) (h:=41472) (l03324 L) (l03325 L) (l03326 L)


theorem branch02601 {P : Nat → Prop} (L : Laws P) : AtRow P 33753 41472 :=
  splitThree (r:=33753) (h:=41472) (l03309 L) (l03310 L) (l03311 L)


theorem branch02602 {P : Nat → Prop} (L : Laws P) : AtRow P 6105 13824 :=
  splitThree (r:=6105) (h:=13824) (branch02599 L) (branch02600 L) (branch02601 L)


theorem branch02603 {P : Nat → Prop} (L : Laws P) : AtRow P 13017 41472 :=
  splitThree (r:=13017) (h:=41472) (l03306 L) (l03307 L) (l03308 L)


theorem branch02604 {P : Nat → Prop} (L : Laws P) : AtRow P 26841 41472 :=
  splitThree (r:=26841) (h:=41472) (l03315 L) (l03316 L) (l03317 L)


theorem branch02605 {P : Nat → Prop} (L : Laws P) : AtRow P 40665 41472 :=
  splitThree (r:=40665) (h:=41472) (l03327 L) (l03328 L) (l03329 L)


theorem branch02606 {P : Nat → Prop} (L : Laws P) : AtRow P 13017 13824 :=
  splitThree (r:=13017) (h:=13824) (branch02603 L) (branch02604 L) (branch02605 L)


theorem branch02607 {P : Nat → Prop} (L : Laws P) : AtRow P 6105 6912 :=
  splitTwo (r:=6105) (h:=6912) (branch02602 L) (branch02606 L)


theorem branch02608 {P : Nat → Prop} (L : Laws P) : AtRow P 2649 3456 :=
  splitTwo (r:=2649) (h:=3456) (branch02598 L) (branch02607 L)


theorem branch02609 {P : Nat → Prop} (L : Laws P) : AtRow P 345 1152 :=
  splitThree (r:=345) (h:=1152) (branch02576 L) (branch02592 L) (branch02608 L)


theorem branch02610 {P : Nat → Prop} (L : Laws P) : AtRow P 921 6912 :=
  splitThree (r:=921) (h:=6912) (l00522 L) (l00524 L) (l00523 L)


theorem branch02611 {P : Nat → Prop} (L : Laws P) : AtRow P 4377 41472 :=
  splitThree (r:=4377) (h:=41472) (l03291 L) (l03292 L) (l03293 L)


theorem branch02612 {P : Nat → Prop} (L : Laws P) : AtRow P 18201 41472 :=
  splitThree (r:=18201) (h:=41472) (l03297 L) (l03298 L) (l03299 L)


theorem branch02613 {P : Nat → Prop} (L : Laws P) : AtRow P 32025 41472 :=
  splitThree (r:=32025) (h:=41472) (l03288 L) (l03289 L) (l03290 L)


theorem branch02614 {P : Nat → Prop} (L : Laws P) : AtRow P 4377 13824 :=
  splitThree (r:=4377) (h:=13824) (branch02611 L) (branch02612 L) (branch02613 L)


theorem branch02615 {P : Nat → Prop} (L : Laws P) : AtRow P 11289 41472 :=
  splitThree (r:=11289) (h:=41472) (l03285 L) (l03286 L) (l03287 L)


theorem branch02616 {P : Nat → Prop} (L : Laws P) : AtRow P 25113 41472 :=
  splitThree (r:=25113) (h:=41472) (l03294 L) (l03295 L) (l03296 L)


theorem branch02617 {P : Nat → Prop} (L : Laws P) : AtRow P 38937 41472 :=
  splitThree (r:=38937) (h:=41472) (l03300 L) (l03301 L) (l03302 L)


theorem branch02618 {P : Nat → Prop} (L : Laws P) : AtRow P 11289 13824 :=
  splitThree (r:=11289) (h:=13824) (branch02615 L) (branch02616 L) (branch02617 L)


theorem branch02619 {P : Nat → Prop} (L : Laws P) : AtRow P 4377 6912 :=
  splitTwo (r:=4377) (h:=6912) (branch02614 L) (branch02618 L)


theorem branch02620 {P : Nat → Prop} (L : Laws P) : AtRow P 921 3456 :=
  splitTwo (r:=921) (h:=3456) (branch02610 L) (branch02619 L)


theorem branch02621 {P : Nat → Prop} (L : Laws P) : AtRow P 2073 41472 :=
  splitThree (r:=2073) (h:=41472) (l01392 L) (l03345 L) (l03346 L)


theorem branch02622 {P : Nat → Prop} (L : Laws P) : AtRow P 22809 41472 :=
  splitThree (r:=22809) (h:=41472) (l03347 L) (l01393 L) (l03348 L)


theorem branch02623 {P : Nat → Prop} (L : Laws P) : AtRow P 2073 20736 :=
  splitTwo (r:=2073) (h:=20736) (branch02621 L) (branch02622 L)


theorem branch02624 {P : Nat → Prop} (L : Laws P) : AtRow P 2073 10368 :=
  splitTwo (r:=2073) (h:=10368) (branch02623 L) (l00525 L)


theorem branch02625 {P : Nat → Prop} (L : Laws P) : AtRow P 15897 41472 :=
  splitThree (r:=15897) (h:=41472) (l03349 L) (l03350 L) (l03351 L)


theorem branch02626 {P : Nat → Prop} (L : Laws P) : AtRow P 36633 41472 :=
  splitThree (r:=36633) (h:=41472) (l03352 L) (l03353 L) (l03354 L)


theorem branch02627 {P : Nat → Prop} (L : Laws P) : AtRow P 15897 20736 :=
  splitTwo (r:=15897) (h:=20736) (branch02625 L) (branch02626 L)


theorem branch02628 {P : Nat → Prop} (L : Laws P) : AtRow P 5529 10368 :=
  splitTwo (r:=5529) (h:=10368) (l00526 L) (branch02627 L)


theorem branch02629 {P : Nat → Prop} (L : Laws P) : AtRow P 2073 3456 :=
  splitThree (r:=2073) (h:=3456) (branch02624 L) (branch02628 L) (l00241 L)


theorem branch02630 {P : Nat → Prop} (L : Laws P) : AtRow P 3225 6912 :=
  splitThree (r:=3225) (h:=6912) (l00527 L) (l00529 L) (l00528 L)


theorem branch02631 {P : Nat → Prop} (L : Laws P) : AtRow P 6681 41472 :=
  splitThree (r:=6681) (h:=41472) (l03427 L) (l03428 L) (l03429 L)


theorem branch02632 {P : Nat → Prop} (L : Laws P) : AtRow P 20505 41472 :=
  splitThree (r:=20505) (h:=41472) (l03433 L) (l03434 L) (l03435 L)


theorem branch02633 {P : Nat → Prop} (L : Laws P) : AtRow P 34329 41472 :=
  splitThree (r:=34329) (h:=41472) (l03424 L) (l03425 L) (l03426 L)


theorem branch02634 {P : Nat → Prop} (L : Laws P) : AtRow P 6681 13824 :=
  splitThree (r:=6681) (h:=13824) (branch02631 L) (branch02632 L) (branch02633 L)


theorem branch02635 {P : Nat → Prop} (L : Laws P) : AtRow P 13593 41472 :=
  splitThree (r:=13593) (h:=41472) (l03421 L) (l03422 L) (l03423 L)


theorem branch02636 {P : Nat → Prop} (L : Laws P) : AtRow P 27417 41472 :=
  splitThree (r:=27417) (h:=41472) (l03430 L) (l03431 L) (l03432 L)


theorem branch02637 {P : Nat → Prop} (L : Laws P) : AtRow P 41241 41472 :=
  splitThree (r:=41241) (h:=41472) (l03436 L) (l03437 L) (l03438 L)


theorem branch02638 {P : Nat → Prop} (L : Laws P) : AtRow P 13593 13824 :=
  splitThree (r:=13593) (h:=13824) (branch02635 L) (branch02636 L) (branch02637 L)


theorem branch02639 {P : Nat → Prop} (L : Laws P) : AtRow P 6681 6912 :=
  splitTwo (r:=6681) (h:=6912) (branch02634 L) (branch02638 L)


theorem branch02640 {P : Nat → Prop} (L : Laws P) : AtRow P 3225 3456 :=
  splitTwo (r:=3225) (h:=3456) (branch02630 L) (branch02639 L)


theorem branch02641 {P : Nat → Prop} (L : Laws P) : AtRow P 921 1152 :=
  splitThree (r:=921) (h:=1152) (branch02620 L) (branch02629 L) (branch02640 L)


theorem branch02642 {P : Nat → Prop} (L : Laws P) : AtRow P 345 576 :=
  splitTwo (r:=345) (h:=576) (branch02609 L) (branch02641 L)


theorem branch02643 {P : Nat → Prop} (L : Laws P) : AtRow P 57 288 :=
  splitTwo (r:=57) (h:=288) (branch02563 L) (branch02642 L)


theorem branch02644 {P : Nat → Prop} (L : Laws P) : AtRow P 201 576 :=
  splitThree (r:=201) (h:=576) (l00084 L) (l00086 L) (l00085 L)


theorem branch02645 {P : Nat → Prop} (L : Laws P) : AtRow P 489 41472 :=
  splitThree (r:=489) (h:=41472) (l03478 L) (l03479 L) (l03480 L)


theorem branch02646 {P : Nat → Prop} (L : Laws P) : AtRow P 14313 41472 :=
  splitThree (r:=14313) (h:=41472) (l03482 L) (l03483 L) (l03484 L)


theorem branch02647 {P : Nat → Prop} (L : Laws P) : AtRow P 28137 41472 :=
  splitThree (r:=28137) (h:=41472) (l03488 L) (l03489 L) (l03490 L)


theorem branch02648 {P : Nat → Prop} (L : Laws P) : AtRow P 489 13824 :=
  splitThree (r:=489) (h:=13824) (branch02645 L) (branch02646 L) (branch02647 L)


theorem branch02649 {P : Nat → Prop} (L : Laws P) : AtRow P 7401 41472 :=
  splitThree (r:=7401) (h:=41472) (l03485 L) (l03486 L) (l03487 L)


theorem branch02650 {P : Nat → Prop} (L : Laws P) : AtRow P 21225 41472 :=
  splitThree (r:=21225) (h:=41472) (l07606 L) (l03481 L) (l07607 L)


theorem branch02651 {P : Nat → Prop} (L : Laws P) : AtRow P 35049 41472 :=
  splitThree (r:=35049) (h:=41472) (l07608 L) (l07609 L) (l07610 L)


theorem branch02652 {P : Nat → Prop} (L : Laws P) : AtRow P 7401 13824 :=
  splitThree (r:=7401) (h:=13824) (branch02649 L) (branch02650 L) (branch02651 L)


theorem branch02653 {P : Nat → Prop} (L : Laws P) : AtRow P 489 6912 :=
  splitTwo (r:=489) (h:=6912) (branch02648 L) (branch02652 L)


theorem branch02654 {P : Nat → Prop} (L : Laws P) : AtRow P 3945 6912 :=
  splitThree (r:=3945) (h:=6912) (l00534 L) (l00533 L) (l00535 L)


theorem branch02655 {P : Nat → Prop} (L : Laws P) : AtRow P 489 3456 :=
  splitTwo (r:=489) (h:=3456) (branch02653 L) (branch02654 L)


theorem branch02656 {P : Nat → Prop} (L : Laws P) : AtRow P 12009 41472 :=
  splitThree (r:=12009) (h:=41472) (l03518 L) (l03519 L) (l03520 L)


theorem branch02657 {P : Nat → Prop} (L : Laws P) : AtRow P 32745 41472 :=
  splitThree (r:=32745) (h:=41472) (l03521 L) (l03522 L) (l03523 L)


theorem branch02658 {P : Nat → Prop} (L : Laws P) : AtRow P 12009 20736 :=
  splitTwo (r:=12009) (h:=20736) (branch02656 L) (branch02657 L)


theorem branch02659 {P : Nat → Prop} (L : Laws P) : AtRow P 1641 10368 :=
  splitTwo (r:=1641) (h:=10368) (l00536 L) (branch02658 L)


theorem branch02660 {P : Nat → Prop} (L : Laws P) : AtRow P 18921 41472 :=
  splitThree (r:=18921) (h:=41472) (l03524 L) (l01401 L) (l03525 L)


theorem branch02661 {P : Nat → Prop} (L : Laws P) : AtRow P 81129 124416 :=
  splitTwo (r:=81129) (h:=124416) (l09528 L) (l09529 L)


theorem branch02662 {P : Nat → Prop} (L : Laws P) : AtRow P 39657 41472 :=
  splitThree (r:=39657) (h:=41472) (l03526 L) (branch02661 L) (l01402 L)


theorem branch02663 {P : Nat → Prop} (L : Laws P) : AtRow P 18921 20736 :=
  splitTwo (r:=18921) (h:=20736) (branch02660 L) (branch02662 L)


theorem branch02664 {P : Nat → Prop} (L : Laws P) : AtRow P 8553 10368 :=
  splitTwo (r:=8553) (h:=10368) (l00537 L) (branch02663 L)


theorem branch02665 {P : Nat → Prop} (L : Laws P) : AtRow P 1641 3456 :=
  splitThree (r:=1641) (h:=3456) (branch02659 L) (l00243 L) (branch02664 L)


theorem branch02666 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 124416 :=
  splitTwo (r:=2793) (h:=124416) (l09524 L) (l09525 L)


theorem branch02667 {P : Nat → Prop} (L : Laws P) : AtRow P 85737 124416 :=
  splitTwo (r:=85737) (h:=124416) (l09526 L) (l09527 L)


theorem branch02668 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 41472 :=
  splitThree (r:=2793) (h:=41472) (branch02666 L) (l07603 L) (branch02667 L)


theorem branch02669 {P : Nat → Prop} (L : Laws P) : AtRow P 16617 41472 :=
  splitThree (r:=16617) (h:=41472) (l03469 L) (l07604 L) (l07605 L)


theorem branch02670 {P : Nat → Prop} (L : Laws P) : AtRow P 30441 41472 :=
  splitThree (r:=30441) (h:=41472) (l03475 L) (l03476 L) (l03477 L)


theorem branch02671 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 13824 :=
  splitThree (r:=2793) (h:=13824) (branch02668 L) (branch02669 L) (branch02670 L)


theorem branch02672 {P : Nat → Prop} (L : Laws P) : AtRow P 9705 41472 :=
  splitThree (r:=9705) (h:=41472) (l03473 L) (l01400 L) (l03474 L)


theorem branch02673 {P : Nat → Prop} (L : Laws P) : AtRow P 23529 41472 :=
  splitThree (r:=23529) (h:=41472) (l03466 L) (l03467 L) (l03468 L)


theorem branch02674 {P : Nat → Prop} (L : Laws P) : AtRow P 37353 41472 :=
  splitThree (r:=37353) (h:=41472) (l03470 L) (l03471 L) (l03472 L)


theorem branch02675 {P : Nat → Prop} (L : Laws P) : AtRow P 9705 13824 :=
  splitThree (r:=9705) (h:=13824) (branch02672 L) (branch02673 L) (branch02674 L)


theorem branch02676 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 6912 :=
  splitTwo (r:=2793) (h:=6912) (branch02671 L) (branch02675 L)


theorem branch02677 {P : Nat → Prop} (L : Laws P) : AtRow P 6249 6912 :=
  splitThree (r:=6249) (h:=6912) (l00531 L) (l00530 L) (l00532 L)


theorem branch02678 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 3456 :=
  splitTwo (r:=2793) (h:=3456) (branch02676 L) (branch02677 L)


theorem branch02679 {P : Nat → Prop} (L : Laws P) : AtRow P 489 1152 :=
  splitThree (r:=489) (h:=1152) (branch02655 L) (branch02665 L) (branch02678 L)


theorem branch02680 {P : Nat → Prop} (L : Laws P) : AtRow P 1065 41472 :=
  splitThree (r:=1065) (h:=41472) (l03439 L) (l03440 L) (l03441 L)


theorem branch02681 {P : Nat → Prop} (L : Laws P) : AtRow P 14889 41472 :=
  splitThree (r:=14889) (h:=41472) (l03451 L) (l03452 L) (l03453 L)


theorem branch02682 {P : Nat → Prop} (L : Laws P) : AtRow P 28713 41472 :=
  splitThree (r:=28713) (h:=41472) (l03460 L) (l03461 L) (l03462 L)


theorem branch02683 {P : Nat → Prop} (L : Laws P) : AtRow P 1065 13824 :=
  splitThree (r:=1065) (h:=13824) (branch02680 L) (branch02681 L) (branch02682 L)


theorem branch02684 {P : Nat → Prop} (L : Laws P) : AtRow P 7977 41472 :=
  splitThree (r:=7977) (h:=41472) (l03457 L) (l03458 L) (l03459 L)


theorem branch02685 {P : Nat → Prop} (L : Laws P) : AtRow P 21801 41472 :=
  splitThree (r:=21801) (h:=41472) (l03442 L) (l03443 L) (l03444 L)


theorem branch02686 {P : Nat → Prop} (L : Laws P) : AtRow P 35625 41472 :=
  splitThree (r:=35625) (h:=41472) (l03454 L) (l03455 L) (l03456 L)


theorem branch02687 {P : Nat → Prop} (L : Laws P) : AtRow P 7977 13824 :=
  splitThree (r:=7977) (h:=13824) (branch02684 L) (branch02685 L) (branch02686 L)


theorem branch02688 {P : Nat → Prop} (L : Laws P) : AtRow P 1065 6912 :=
  splitTwo (r:=1065) (h:=6912) (branch02683 L) (branch02687 L)


theorem branch02689 {P : Nat → Prop} (L : Laws P) : AtRow P 4521 13824 :=
  splitThree (r:=4521) (h:=13824) (l01006 L) (l01007 L) (l01005 L)


theorem branch02690 {P : Nat → Prop} (L : Laws P) : AtRow P 11433 41472 :=
  splitThree (r:=11433) (h:=41472) (l03445 L) (l03446 L) (l03447 L)


theorem branch02691 {P : Nat → Prop} (L : Laws P) : AtRow P 25257 41472 :=
  splitThree (r:=25257) (h:=41472) (l03448 L) (l03449 L) (l03450 L)


theorem branch02692 {P : Nat → Prop} (L : Laws P) : AtRow P 39081 41472 :=
  splitThree (r:=39081) (h:=41472) (l03463 L) (l03464 L) (l03465 L)


theorem branch02693 {P : Nat → Prop} (L : Laws P) : AtRow P 11433 13824 :=
  splitThree (r:=11433) (h:=13824) (branch02690 L) (branch02691 L) (branch02692 L)


theorem branch02694 {P : Nat → Prop} (L : Laws P) : AtRow P 4521 6912 :=
  splitTwo (r:=4521) (h:=6912) (branch02689 L) (branch02693 L)


theorem branch02695 {P : Nat → Prop} (L : Laws P) : AtRow P 1065 3456 :=
  splitTwo (r:=1065) (h:=3456) (branch02688 L) (branch02694 L)


theorem branch02696 {P : Nat → Prop} (L : Laws P) : AtRow P 2217 41472 :=
  splitThree (r:=2217) (h:=41472) (l03491 L) (l03492 L) (l03493 L)


theorem branch02697 {P : Nat → Prop} (L : Laws P) : AtRow P 16041 41472 :=
  splitThree (r:=16041) (h:=41472) (l03506 L) (l03507 L) (l03508 L)


theorem branch02698 {P : Nat → Prop} (L : Laws P) : AtRow P 29865 41472 :=
  splitThree (r:=29865) (h:=41472) (l03509 L) (l03510 L) (l03511 L)


theorem branch02699 {P : Nat → Prop} (L : Laws P) : AtRow P 2217 13824 :=
  splitThree (r:=2217) (h:=13824) (branch02696 L) (branch02697 L) (branch02698 L)


theorem branch02700 {P : Nat → Prop} (L : Laws P) : AtRow P 9129 13824 :=
  splitThree (r:=9129) (h:=13824) (l01010 L) (l01008 L) (l01009 L)


theorem branch02701 {P : Nat → Prop} (L : Laws P) : AtRow P 2217 6912 :=
  splitTwo (r:=2217) (h:=6912) (branch02699 L) (branch02700 L)


theorem branch02702 {P : Nat → Prop} (L : Laws P) : AtRow P 5673 41472 :=
  splitThree (r:=5673) (h:=41472) (l03500 L) (l03501 L) (l03502 L)


theorem branch02703 {P : Nat → Prop} (L : Laws P) : AtRow P 19497 41472 :=
  splitThree (r:=19497) (h:=41472) (l03512 L) (l03513 L) (l03514 L)


theorem branch02704 {P : Nat → Prop} (L : Laws P) : AtRow P 33321 41472 :=
  splitThree (r:=33321) (h:=41472) (l03497 L) (l03498 L) (l03499 L)


theorem branch02705 {P : Nat → Prop} (L : Laws P) : AtRow P 5673 13824 :=
  splitThree (r:=5673) (h:=13824) (branch02702 L) (branch02703 L) (branch02704 L)


theorem branch02706 {P : Nat → Prop} (L : Laws P) : AtRow P 12585 41472 :=
  splitThree (r:=12585) (h:=41472) (l03494 L) (l03495 L) (l03496 L)


theorem branch02707 {P : Nat → Prop} (L : Laws P) : AtRow P 26409 41472 :=
  splitThree (r:=26409) (h:=41472) (l03503 L) (l03504 L) (l03505 L)


theorem branch02708 {P : Nat → Prop} (L : Laws P) : AtRow P 40233 41472 :=
  splitThree (r:=40233) (h:=41472) (l03515 L) (l03516 L) (l03517 L)


theorem branch02709 {P : Nat → Prop} (L : Laws P) : AtRow P 12585 13824 :=
  splitThree (r:=12585) (h:=13824) (branch02706 L) (branch02707 L) (branch02708 L)


theorem branch02710 {P : Nat → Prop} (L : Laws P) : AtRow P 5673 6912 :=
  splitTwo (r:=5673) (h:=6912) (branch02705 L) (branch02709 L)


theorem branch02711 {P : Nat → Prop} (L : Laws P) : AtRow P 2217 3456 :=
  splitTwo (r:=2217) (h:=3456) (branch02701 L) (branch02710 L)


theorem branch02712 {P : Nat → Prop} (L : Laws P) : AtRow P 3369 41472 :=
  splitThree (r:=3369) (h:=41472) (l03527 L) (l01403 L) (l03528 L)


theorem branch02713 {P : Nat → Prop} (L : Laws P) : AtRow P 24105 41472 :=
  splitThree (r:=24105) (h:=41472) (l03529 L) (l03530 L) (l01404 L)


theorem branch02714 {P : Nat → Prop} (L : Laws P) : AtRow P 3369 20736 :=
  splitTwo (r:=3369) (h:=20736) (branch02712 L) (branch02713 L)


theorem branch02715 {P : Nat → Prop} (L : Laws P) : AtRow P 34473 41472 :=
  splitThree (r:=34473) (h:=41472) (l03531 L) (l01405 L) (l03532 L)


theorem branch02716 {P : Nat → Prop} (L : Laws P) : AtRow P 13737 20736 :=
  splitTwo (r:=13737) (h:=20736) (l01011 L) (branch02715 L)


theorem branch02717 {P : Nat → Prop} (L : Laws P) : AtRow P 3369 10368 :=
  splitTwo (r:=3369) (h:=10368) (branch02714 L) (branch02716 L)


theorem branch02718 {P : Nat → Prop} (L : Laws P) : AtRow P 6825 41472 :=
  splitThree (r:=6825) (h:=41472) (l03533 L) (l03534 L) (l03535 L)


theorem branch02719 {P : Nat → Prop} (L : Laws P) : AtRow P 6825 20736 :=
  splitTwo (r:=6825) (h:=20736) (branch02718 L) (l01012 L)


theorem branch02720 {P : Nat → Prop} (L : Laws P) : AtRow P 17193 41472 :=
  splitThree (r:=17193) (h:=41472) (l03536 L) (l03537 L) (l03538 L)


theorem branch02721 {P : Nat → Prop} (L : Laws P) : AtRow P 37929 41472 :=
  splitThree (r:=37929) (h:=41472) (l03539 L) (l03540 L) (l03541 L)


theorem branch02722 {P : Nat → Prop} (L : Laws P) : AtRow P 17193 20736 :=
  splitTwo (r:=17193) (h:=20736) (branch02720 L) (branch02721 L)


theorem branch02723 {P : Nat → Prop} (L : Laws P) : AtRow P 6825 10368 :=
  splitTwo (r:=6825) (h:=10368) (branch02719 L) (branch02722 L)


theorem branch02724 {P : Nat → Prop} (L : Laws P) : AtRow P 3369 3456 :=
  splitThree (r:=3369) (h:=3456) (branch02717 L) (branch02723 L) (l00244 L)


theorem branch02725 {P : Nat → Prop} (L : Laws P) : AtRow P 1065 1152 :=
  splitThree (r:=1065) (h:=1152) (branch02695 L) (branch02711 L) (branch02724 L)


theorem branch02726 {P : Nat → Prop} (L : Laws P) : AtRow P 489 576 :=
  splitTwo (r:=489) (h:=576) (branch02679 L) (branch02725 L)


theorem branch02727 {P : Nat → Prop} (L : Laws P) : AtRow P 201 288 :=
  splitTwo (r:=201) (h:=288) (branch02644 L) (branch02726 L)


theorem branch02728 {P : Nat → Prop} (L : Laws P) : AtRow P 57 144 :=
  splitTwo (r:=57) (h:=144) (branch02643 L) (branch02727 L)


theorem branch02729 {P : Nat → Prop} (L : Laws P) : AtRow P 105 6912 :=
  splitThree (r:=105) (h:=6912) (l00507 L) (l00509 L) (l00508 L)


theorem branch02730 {P : Nat → Prop} (L : Laws P) : AtRow P 3561 41472 :=
  splitThree (r:=3561) (h:=41472) (l07502 L) (l07503 L) (l07504 L)


theorem branch02731 {P : Nat → Prop} (L : Laws P) : AtRow P 100329 248832 :=
  splitThree (r:=100329) (h:=248832) (l10250 L) (l10251 L) (l10934 L)


theorem branch02732 {P : Nat → Prop} (L : Laws P) : AtRow P 224745 248832 :=
  splitThree (r:=224745) (h:=248832) (l10935 L) (l10252 L) (l10253 L)


theorem branch02733 {P : Nat → Prop} (L : Laws P) : AtRow P 100329 124416 :=
  splitTwo (r:=100329) (h:=124416) (branch02731 L) (branch02732 L)


theorem branch02734 {P : Nat → Prop} (L : Laws P) : AtRow P 17385 41472 :=
  splitThree (r:=17385) (h:=41472) (l01373 L) (l07505 L) (branch02733 L)


theorem branch02735 {P : Nat → Prop} (L : Laws P) : AtRow P 31209 41472 :=
  splitThree (r:=31209) (h:=41472) (l07499 L) (l07500 L) (l07501 L)


theorem branch02736 {P : Nat → Prop} (L : Laws P) : AtRow P 3561 13824 :=
  splitThree (r:=3561) (h:=13824) (branch02730 L) (branch02734 L) (branch02735 L)


theorem branch02737 {P : Nat → Prop} (L : Laws P) : AtRow P 51945 124416 :=
  splitTwo (r:=51945) (h:=124416) (l09492 L) (l09493 L)


theorem branch02738 {P : Nat → Prop} (L : Laws P) : AtRow P 93417 124416 :=
  splitTwo (r:=93417) (h:=124416) (l09494 L) (l09495 L)


theorem branch02739 {P : Nat → Prop} (L : Laws P) : AtRow P 10473 41472 :=
  splitThree (r:=10473) (h:=41472) (l07498 L) (branch02737 L) (branch02738 L)


theorem branch02740 {P : Nat → Prop} (L : Laws P) : AtRow P 24297 746496 :=
  splitTwo (r:=24297) (h:=746496) (l11229 L) (l11230 L)


theorem branch02741 {P : Nat → Prop} (L : Laws P) : AtRow P 24297 248832 :=
  splitThree (r:=24297) (h:=248832) (branch02740 L) (l10248 L) (l10933 L)


theorem branch02742 {P : Nat → Prop} (L : Laws P) : AtRow P 24297 124416 :=
  splitTwo (r:=24297) (h:=124416) (branch02741 L) (l09496 L)


theorem branch02743 {P : Nat → Prop} (L : Laws P) : AtRow P 936681 1492992 :=
  splitThree (r:=936681) (h:=1492992) (l11656 L) (l11657 L) (l11658 L)


theorem branch02744 {P : Nat → Prop} (L : Laws P) : AtRow P 190185 746496 :=
  splitTwo (r:=190185) (h:=746496) (l11231 L) (branch02743 L)


theorem branch02745 {P : Nat → Prop} (L : Laws P) : AtRow P 5913321 8957952 :=
  splitThree (r:=5913321) (h:=8957952) (l12002 L) (l12003 L) (l12004 L)


theorem branch02746 {P : Nat → Prop} (L : Laws P) : AtRow P 1434345 4478976 :=
  splitTwo (r:=1434345) (h:=4478976) (l11912 L) (branch02745 L)


theorem branch02747 {P : Nat → Prop} (L : Laws P) : AtRow P 8899305 8957952 :=
  splitThree (r:=8899305) (h:=8957952) (l12005 L) (l12006 L) (l12007 L)


theorem branch02748 {P : Nat → Prop} (L : Laws P) : AtRow P 4420329 4478976 :=
  splitTwo (r:=4420329) (h:=4478976) (l11913 L) (branch02747 L)


theorem branch02749 {P : Nat → Prop} (L : Laws P) : AtRow P 1434345 1492992 :=
  splitThree (r:=1434345) (h:=1492992) (branch02746 L) (l11659 L) (branch02748 L)


theorem branch02750 {P : Nat → Prop} (L : Laws P) : AtRow P 687849 746496 :=
  splitTwo (r:=687849) (h:=746496) (l11232 L) (branch02749 L)


theorem branch02751 {P : Nat → Prop} (L : Laws P) : AtRow P 190185 248832 :=
  splitThree (r:=190185) (h:=248832) (branch02744 L) (l10249 L) (branch02750 L)


theorem branch02752 {P : Nat → Prop} (L : Laws P) : AtRow P 65769 124416 :=
  splitTwo (r:=65769) (h:=124416) (l09497 L) (branch02751 L)


theorem branch02753 {P : Nat → Prop} (L : Laws P) : AtRow P 24297 41472 :=
  splitThree (r:=24297) (h:=41472) (branch02742 L) (branch02752 L) (l03160 L)


theorem branch02754 {P : Nat → Prop} (L : Laws P) : AtRow P 162537 248832 :=
  splitThree (r:=162537) (h:=248832) (l10254 L) (l10936 L) (l10255 L)


theorem branch02755 {P : Nat → Prop} (L : Laws P) : AtRow P 38121 124416 :=
  splitTwo (r:=38121) (h:=124416) (l09498 L) (branch02754 L)


theorem branch02756 {P : Nat → Prop} (L : Laws P) : AtRow P 1489641 1492992 :=
  splitThree (r:=1489641) (h:=1492992) (l11660 L) (l11661 L) (l11662 L)


theorem branch02757 {P : Nat → Prop} (L : Laws P) : AtRow P 743145 746496 :=
  splitTwo (r:=743145) (h:=746496) (l11233 L) (branch02756 L)


theorem branch02758 {P : Nat → Prop} (L : Laws P) : AtRow P 245481 248832 :=
  splitThree (r:=245481) (h:=248832) (l10256 L) (l10257 L) (branch02757 L)


theorem branch02759 {P : Nat → Prop} (L : Laws P) : AtRow P 121065 124416 :=
  splitTwo (r:=121065) (h:=124416) (l09499 L) (branch02758 L)


theorem branch02760 {P : Nat → Prop} (L : Laws P) : AtRow P 38121 41472 :=
  splitThree (r:=38121) (h:=41472) (branch02755 L) (l01374 L) (branch02759 L)


theorem branch02761 {P : Nat → Prop} (L : Laws P) : AtRow P 10473 13824 :=
  splitThree (r:=10473) (h:=13824) (branch02739 L) (branch02753 L) (branch02760 L)


theorem branch02762 {P : Nat → Prop} (L : Laws P) : AtRow P 3561 6912 :=
  splitTwo (r:=3561) (h:=6912) (branch02736 L) (branch02761 L)


theorem branch02763 {P : Nat → Prop} (L : Laws P) : AtRow P 105 3456 :=
  splitTwo (r:=105) (h:=3456) (branch02729 L) (branch02762 L)


theorem branch02764 {P : Nat → Prop} (L : Laws P) : AtRow P 42729 124416 :=
  splitTwo (r:=42729) (h:=124416) (l09500 L) (l09501 L)


theorem branch02765 {P : Nat → Prop} (L : Laws P) : AtRow P 208617 248832 :=
  splitThree (r:=208617) (h:=248832) (l10262 L) (l10939 L) (l10263 L)


theorem branch02766 {P : Nat → Prop} (L : Laws P) : AtRow P 84201 124416 :=
  splitTwo (r:=84201) (h:=124416) (l09502 L) (branch02765 L)


theorem branch02767 {P : Nat → Prop} (L : Laws P) : AtRow P 1257 41472 :=
  splitThree (r:=1257) (h:=41472) (l03162 L) (branch02764 L) (branch02766 L)


theorem branch02768 {P : Nat → Prop} (L : Laws P) : AtRow P 15081 124416 :=
  splitTwo (r:=15081) (h:=124416) (l09503 L) (l09504 L)


theorem branch02769 {P : Nat → Prop} (L : Laws P) : AtRow P 56553 124416 :=
  splitTwo (r:=56553) (h:=124416) (l09505 L) (l09506 L)


theorem branch02770 {P : Nat → Prop} (L : Laws P) : AtRow P 15081 41472 :=
  splitThree (r:=15081) (h:=41472) (branch02768 L) (branch02769 L) (l07528 L)


theorem branch02771 {P : Nat → Prop} (L : Laws P) : AtRow P 28905 41472 :=
  splitThree (r:=28905) (h:=41472) (l03168 L) (l03169 L) (l03170 L)


theorem branch02772 {P : Nat → Prop} (L : Laws P) : AtRow P 1257 13824 :=
  splitThree (r:=1257) (h:=13824) (branch02767 L) (branch02770 L) (branch02771 L)


theorem branch02773 {P : Nat → Prop} (L : Laws P) : AtRow P 8169 41472 :=
  splitThree (r:=8169) (h:=41472) (l03165 L) (l03166 L) (l03167 L)


theorem branch02774 {P : Nat → Prop} (L : Laws P) : AtRow P 21993 248832 :=
  splitThree (r:=21993) (h:=248832) (l10264 L) (l10940 L) (l10265 L)


theorem branch02775 {P : Nat → Prop} (L : Laws P) : AtRow P 146409 248832 :=
  splitThree (r:=146409) (h:=248832) (l10266 L) (l10267 L) (l10941 L)


theorem branch02776 {P : Nat → Prop} (L : Laws P) : AtRow P 21993 124416 :=
  splitTwo (r:=21993) (h:=124416) (branch02774 L) (branch02775 L)


theorem branch02777 {P : Nat → Prop} (L : Laws P) : AtRow P 104937 248832 :=
  splitThree (r:=104937) (h:=248832) (l10942 L) (l10943 L) (l10944 L)


theorem branch02778 {P : Nat → Prop} (L : Laws P) : AtRow P 229353 248832 :=
  splitThree (r:=229353) (h:=248832) (l10268 L) (l10945 L) (l10946 L)


theorem branch02779 {P : Nat → Prop} (L : Laws P) : AtRow P 104937 124416 :=
  splitTwo (r:=104937) (h:=124416) (branch02777 L) (branch02778 L)


theorem branch02780 {P : Nat → Prop} (L : Laws P) : AtRow P 21993 41472 :=
  splitThree (r:=21993) (h:=41472) (branch02776 L) (l03163 L) (branch02779 L)


theorem branch02781 {P : Nat → Prop} (L : Laws P) : AtRow P 118761 497664 :=
  splitThree (r:=118761) (h:=497664) (l11234 L) (l11238 L) (l11237 L)


theorem branch02782 {P : Nat → Prop} (L : Laws P) : AtRow P 367593 497664 :=
  splitThree (r:=367593) (h:=497664) (l11236 L) (l11235 L) (l11239 L)


theorem branch02783 {P : Nat → Prop} (L : Laws P) : AtRow P 118761 248832 :=
  splitTwo (r:=118761) (h:=248832) (branch02781 L) (branch02782 L)


theorem branch02784 {P : Nat → Prop} (L : Laws P) : AtRow P 243177 248832 :=
  splitThree (r:=243177) (h:=248832) (l10947 L) (l10948 L) (l10949 L)


theorem branch02785 {P : Nat → Prop} (L : Laws P) : AtRow P 118761 124416 :=
  splitTwo (r:=118761) (h:=124416) (branch02783 L) (branch02784 L)


theorem branch02786 {P : Nat → Prop} (L : Laws P) : AtRow P 35817 41472 :=
  splitThree (r:=35817) (h:=41472) (l07529 L) (l03164 L) (branch02785 L)


theorem branch02787 {P : Nat → Prop} (L : Laws P) : AtRow P 8169 13824 :=
  splitThree (r:=8169) (h:=13824) (branch02773 L) (branch02780 L) (branch02786 L)


theorem branch02788 {P : Nat → Prop} (L : Laws P) : AtRow P 1257 6912 :=
  splitTwo (r:=1257) (h:=6912) (branch02772 L) (branch02787 L)


theorem branch02789 {P : Nat → Prop} (L : Laws P) : AtRow P 4713 6912 :=
  splitThree (r:=4713) (h:=6912) (l00511 L) (l00510 L) (l00512 L)


theorem branch02790 {P : Nat → Prop} (L : Laws P) : AtRow P 1257 3456 :=
  splitTwo (r:=1257) (h:=3456) (branch02788 L) (branch02789 L)


theorem branch02791 {P : Nat → Prop} (L : Laws P) : AtRow P 5865 41472 :=
  splitThree (r:=5865) (h:=41472) (l07537 L) (l07538 L) (l07539 L)


theorem branch02792 {P : Nat → Prop} (L : Laws P) : AtRow P 26601 41472 :=
  splitThree (r:=26601) (h:=41472) (l07540 L) (l07541 L) (l07542 L)


theorem branch02793 {P : Nat → Prop} (L : Laws P) : AtRow P 5865 20736 :=
  splitTwo (r:=5865) (h:=20736) (branch02791 L) (branch02792 L)


theorem branch02794 {P : Nat → Prop} (L : Laws P) : AtRow P 5865 10368 :=
  splitTwo (r:=5865) (h:=10368) (branch02793 L) (l00513 L)


theorem branch02795 {P : Nat → Prop} (L : Laws P) : AtRow P 19689 41472 :=
  splitThree (r:=19689) (h:=41472) (l07543 L) (l01378 L) (l03206 L)


theorem branch02796 {P : Nat → Prop} (L : Laws P) : AtRow P 40425 41472 :=
  splitThree (r:=40425) (h:=41472) (l03207 L) (l07544 L) (l01379 L)


theorem branch02797 {P : Nat → Prop} (L : Laws P) : AtRow P 19689 20736 :=
  splitTwo (r:=19689) (h:=20736) (branch02795 L) (branch02796 L)


theorem branch02798 {P : Nat → Prop} (L : Laws P) : AtRow P 9321 10368 :=
  splitTwo (r:=9321) (h:=10368) (l00514 L) (branch02797 L)


theorem branch02799 {P : Nat → Prop} (L : Laws P) : AtRow P 2409 3456 :=
  splitThree (r:=2409) (h:=3456) (l00237 L) (branch02794 L) (branch02798 L)


theorem branch02800 {P : Nat → Prop} (L : Laws P) : AtRow P 105 1152 :=
  splitThree (r:=105) (h:=1152) (branch02763 L) (branch02790 L) (branch02799 L)


theorem branch02801 {P : Nat → Prop} (L : Laws P) : AtRow P 681 41472 :=
  splitThree (r:=681) (h:=41472) (l03191 L) (l07534 L) (l03192 L)


theorem branch02802 {P : Nat → Prop} (L : Laws P) : AtRow P 681 20736 :=
  splitTwo (r:=681) (h:=20736) (branch02801 L) (l00974 L)


theorem branch02803 {P : Nat → Prop} (L : Laws P) : AtRow P 11049 41472 :=
  splitThree (r:=11049) (h:=41472) (l03193 L) (l03194 L) (l03195 L)


theorem branch02804 {P : Nat → Prop} (L : Laws P) : AtRow P 31785 41472 :=
  splitThree (r:=31785) (h:=41472) (l03196 L) (l03197 L) (l03198 L)


theorem branch02805 {P : Nat → Prop} (L : Laws P) : AtRow P 11049 20736 :=
  splitTwo (r:=11049) (h:=20736) (branch02803 L) (branch02804 L)


theorem branch02806 {P : Nat → Prop} (L : Laws P) : AtRow P 681 10368 :=
  splitTwo (r:=681) (h:=10368) (branch02802 L) (branch02805 L)


theorem branch02807 {P : Nat → Prop} (L : Laws P) : AtRow P 4137 41472 :=
  splitThree (r:=4137) (h:=41472) (l03199 L) (l03200 L) (l03201 L)


theorem branch02808 {P : Nat → Prop} (L : Laws P) : AtRow P 24873 41472 :=
  splitThree (r:=24873) (h:=41472) (l03202 L) (l03203 L) (l03204 L)


theorem branch02809 {P : Nat → Prop} (L : Laws P) : AtRow P 4137 20736 :=
  splitTwo (r:=4137) (h:=20736) (branch02807 L) (branch02808 L)


theorem branch02810 {P : Nat → Prop} (L : Laws P) : AtRow P 14505 41472 :=
  splitThree (r:=14505) (h:=41472) (l03205 L) (l07535 L) (l07536 L)


theorem branch02811 {P : Nat → Prop} (L : Laws P) : AtRow P 14505 20736 :=
  splitTwo (r:=14505) (h:=20736) (branch02810 L) (l00975 L)


theorem branch02812 {P : Nat → Prop} (L : Laws P) : AtRow P 4137 10368 :=
  splitTwo (r:=4137) (h:=10368) (branch02809 L) (branch02811 L)


theorem branch02813 {P : Nat → Prop} (L : Laws P) : AtRow P 681 3456 :=
  splitThree (r:=681) (h:=3456) (branch02806 L) (branch02812 L) (l00236 L)


theorem branch02814 {P : Nat → Prop} (L : Laws P) : AtRow P 1833 41472 :=
  splitThree (r:=1833) (h:=41472) (l01375 L) (l07506 L) (l07507 L)


theorem branch02815 {P : Nat → Prop} (L : Laws P) : AtRow P 15657 41472 :=
  splitThree (r:=15657) (h:=41472) (l03161 L) (l07514 L) (l07515 L)


theorem branch02816 {P : Nat → Prop} (L : Laws P) : AtRow P 29481 41472 :=
  splitThree (r:=29481) (h:=41472) (l07522 L) (l07523 L) (l07524 L)


theorem branch02817 {P : Nat → Prop} (L : Laws P) : AtRow P 1833 13824 :=
  splitThree (r:=1833) (h:=13824) (branch02814 L) (branch02815 L) (branch02816 L)


theorem branch02818 {P : Nat → Prop} (L : Laws P) : AtRow P 8745 41472 :=
  splitThree (r:=8745) (h:=41472) (l07519 L) (l07520 L) (l07521 L)


theorem branch02819 {P : Nat → Prop} (L : Laws P) : AtRow P 22569 41472 :=
  splitThree (r:=22569) (h:=41472) (l07508 L) (l01376 L) (l07509 L)


theorem branch02820 {P : Nat → Prop} (L : Laws P) : AtRow P 36393 41472 :=
  splitThree (r:=36393) (h:=41472) (l07516 L) (l07517 L) (l07518 L)


theorem branch02821 {P : Nat → Prop} (L : Laws P) : AtRow P 8745 13824 :=
  splitThree (r:=8745) (h:=13824) (branch02818 L) (branch02819 L) (branch02820 L)


theorem branch02822 {P : Nat → Prop} (L : Laws P) : AtRow P 1833 6912 :=
  splitTwo (r:=1833) (h:=6912) (branch02817 L) (branch02821 L)


theorem branch02823 {P : Nat → Prop} (L : Laws P) : AtRow P 5289 41472 :=
  splitThree (r:=5289) (h:=41472) (l07511 L) (l07512 L) (l07513 L)


theorem branch02824 {P : Nat → Prop} (L : Laws P) : AtRow P 19113 41472 :=
  splitThree (r:=19113) (h:=41472) (l07525 L) (l07526 L) (l07527 L)


theorem branch02825 {P : Nat → Prop} (L : Laws P) : AtRow P 115881 248832 :=
  splitThree (r:=115881) (h:=248832) (l10258 L) (l10937 L) (l10259 L)


theorem branch02826 {P : Nat → Prop} (L : Laws P) : AtRow P 240297 248832 :=
  splitThree (r:=240297) (h:=248832) (l10260 L) (l10261 L) (l10938 L)


theorem branch02827 {P : Nat → Prop} (L : Laws P) : AtRow P 115881 124416 :=
  splitTwo (r:=115881) (h:=124416) (branch02825 L) (branch02826 L)


theorem branch02828 {P : Nat → Prop} (L : Laws P) : AtRow P 32937 41472 :=
  splitThree (r:=32937) (h:=41472) (l01377 L) (l07510 L) (branch02827 L)


theorem branch02829 {P : Nat → Prop} (L : Laws P) : AtRow P 5289 13824 :=
  splitThree (r:=5289) (h:=13824) (branch02823 L) (branch02824 L) (branch02828 L)


theorem branch02830 {P : Nat → Prop} (L : Laws P) : AtRow P 12201 13824 :=
  splitThree (r:=12201) (h:=13824) (l00967 L) (l00968 L) (l00969 L)


theorem branch02831 {P : Nat → Prop} (L : Laws P) : AtRow P 5289 6912 :=
  splitTwo (r:=5289) (h:=6912) (branch02829 L) (branch02830 L)


theorem branch02832 {P : Nat → Prop} (L : Laws P) : AtRow P 1833 3456 :=
  splitTwo (r:=1833) (h:=3456) (branch02822 L) (branch02831 L)


theorem branch02833 {P : Nat → Prop} (L : Laws P) : AtRow P 2985 13824 :=
  splitThree (r:=2985) (h:=13824) (l00970 L) (l00971 L) (l00973 L)


theorem branch02834 {P : Nat → Prop} (L : Laws P) : AtRow P 9897 41472 :=
  splitThree (r:=9897) (h:=41472) (l03184 L) (l03185 L) (l03186 L)


theorem branch02835 {P : Nat → Prop} (L : Laws P) : AtRow P 23721 41472 :=
  splitThree (r:=23721) (h:=41472) (l03171 L) (l03172 L) (l03173 L)


theorem branch02836 {P : Nat → Prop} (L : Laws P) : AtRow P 9897 13824 :=
  splitThree (r:=9897) (h:=13824) (branch02834 L) (branch02835 L) (l00972 L)


theorem branch02837 {P : Nat → Prop} (L : Laws P) : AtRow P 2985 6912 :=
  splitTwo (r:=2985) (h:=6912) (branch02833 L) (branch02836 L)


theorem branch02838 {P : Nat → Prop} (L : Laws P) : AtRow P 6441 41472 :=
  splitThree (r:=6441) (h:=41472) (l03178 L) (l03179 L) (l03180 L)


theorem branch02839 {P : Nat → Prop} (L : Laws P) : AtRow P 20265 41472 :=
  splitThree (r:=20265) (h:=41472) (l07532 L) (l03187 L) (l07533 L)


theorem branch02840 {P : Nat → Prop} (L : Laws P) : AtRow P 34089 41472 :=
  splitThree (r:=34089) (h:=41472) (l03177 L) (l07530 L) (l07531 L)


theorem branch02841 {P : Nat → Prop} (L : Laws P) : AtRow P 6441 13824 :=
  splitThree (r:=6441) (h:=13824) (branch02838 L) (branch02839 L) (branch02840 L)


theorem branch02842 {P : Nat → Prop} (L : Laws P) : AtRow P 13353 41472 :=
  splitThree (r:=13353) (h:=41472) (l03174 L) (l03175 L) (l03176 L)


theorem branch02843 {P : Nat → Prop} (L : Laws P) : AtRow P 27177 41472 :=
  splitThree (r:=27177) (h:=41472) (l03181 L) (l03182 L) (l03183 L)


theorem branch02844 {P : Nat → Prop} (L : Laws P) : AtRow P 41001 41472 :=
  splitThree (r:=41001) (h:=41472) (l03188 L) (l03189 L) (l03190 L)


theorem branch02845 {P : Nat → Prop} (L : Laws P) : AtRow P 13353 13824 :=
  splitThree (r:=13353) (h:=13824) (branch02842 L) (branch02843 L) (branch02844 L)


theorem branch02846 {P : Nat → Prop} (L : Laws P) : AtRow P 6441 6912 :=
  splitTwo (r:=6441) (h:=6912) (branch02841 L) (branch02845 L)


theorem branch02847 {P : Nat → Prop} (L : Laws P) : AtRow P 2985 3456 :=
  splitTwo (r:=2985) (h:=3456) (branch02837 L) (branch02846 L)


theorem branch02848 {P : Nat → Prop} (L : Laws P) : AtRow P 681 1152 :=
  splitThree (r:=681) (h:=1152) (branch02813 L) (branch02832 L) (branch02847 L)


theorem branch02849 {P : Nat → Prop} (L : Laws P) : AtRow P 105 576 :=
  splitTwo (r:=105) (h:=576) (branch02800 L) (branch02848 L)


theorem branch02850 {P : Nat → Prop} (L : Laws P) : AtRow P 393 576 :=
  splitThree (r:=393) (h:=576) (l00082 L) (l00081 L) (l00083 L)


theorem branch02851 {P : Nat → Prop} (L : Laws P) : AtRow P 105 288 :=
  splitTwo (r:=105) (h:=288) (branch02849 L) (branch02850 L)


theorem branch02852 {P : Nat → Prop} (L : Laws P) : AtRow P 249 1152 :=
  splitThree (r:=249) (h:=1152) (l00143 L) (l00145 L) (l00146 L)


theorem branch02853 {P : Nat → Prop} (L : Laws P) : AtRow P 825 41472 :=
  splitThree (r:=825) (h:=41472) (l03236 L) (l03237 L) (l03238 L)


theorem branch02854 {P : Nat → Prop} (L : Laws P) : AtRow P 14649 41472 :=
  splitThree (r:=14649) (h:=41472) (l03243 L) (l03244 L) (l03245 L)


theorem branch02855 {P : Nat → Prop} (L : Laws P) : AtRow P 28473 41472 :=
  splitThree (r:=28473) (h:=41472) (l03246 L) (l03247 L) (l03248 L)


theorem branch02856 {P : Nat → Prop} (L : Laws P) : AtRow P 825 13824 :=
  splitThree (r:=825) (h:=13824) (branch02853 L) (branch02854 L) (branch02855 L)


theorem branch02857 {P : Nat → Prop} (L : Laws P) : AtRow P 7737 13824 :=
  splitThree (r:=7737) (h:=13824) (l00984 L) (l00982 L) (l00983 L)


theorem branch02858 {P : Nat → Prop} (L : Laws P) : AtRow P 825 6912 :=
  splitTwo (r:=825) (h:=6912) (branch02856 L) (branch02857 L)


theorem branch02859 {P : Nat → Prop} (L : Laws P) : AtRow P 45753 124416 :=
  splitTwo (r:=45753) (h:=124416) (l09518 L) (l09519 L)


theorem branch02860 {P : Nat → Prop} (L : Laws P) : AtRow P 4281 41472 :=
  splitThree (r:=4281) (h:=41472) (l07573 L) (branch02859 L) (l07574 L)


theorem branch02861 {P : Nat → Prop} (L : Laws P) : AtRow P 25017 41472 :=
  splitThree (r:=25017) (h:=41472) (l07575 L) (l07576 L) (l03242 L)


theorem branch02862 {P : Nat → Prop} (L : Laws P) : AtRow P 4281 20736 :=
  splitTwo (r:=4281) (h:=20736) (branch02860 L) (branch02861 L)


theorem branch02863 {P : Nat → Prop} (L : Laws P) : AtRow P 94137 746496 :=
  splitTwo (r:=94137) (h:=746496) (l11248 L) (l11249 L)


theorem branch02864 {P : Nat → Prop} (L : Laws P) : AtRow P 94137 248832 :=
  splitThree (r:=94137) (h:=248832) (branch02863 L) (l10295 L) (l10296 L)


theorem branch02865 {P : Nat → Prop} (L : Laws P) : AtRow P 94137 124416 :=
  splitTwo (r:=94137) (h:=124416) (branch02864 L) (l09517 L)


theorem branch02866 {P : Nat → Prop} (L : Laws P) : AtRow P 11193 41472 :=
  splitThree (r:=11193) (h:=41472) (l07571 L) (l03239 L) (branch02865 L)


theorem branch02867 {P : Nat → Prop} (L : Laws P) : AtRow P 31929 41472 :=
  splitThree (r:=31929) (h:=41472) (l03240 L) (l07572 L) (l03241 L)


theorem branch02868 {P : Nat → Prop} (L : Laws P) : AtRow P 11193 20736 :=
  splitTwo (r:=11193) (h:=20736) (branch02866 L) (branch02867 L)


theorem branch02869 {P : Nat → Prop} (L : Laws P) : AtRow P 4281 6912 :=
  splitThree (r:=4281) (h:=6912) (branch02862 L) (branch02868 L) (l00518 L)


theorem branch02870 {P : Nat → Prop} (L : Laws P) : AtRow P 825 3456 :=
  splitTwo (r:=825) (h:=3456) (branch02858 L) (branch02869 L)


theorem branch02871 {P : Nat → Prop} (L : Laws P) : AtRow P 3129 13824 :=
  splitThree (r:=3129) (h:=13824) (l00979 L) (l00980 L) (l00981 L)


theorem branch02872 {P : Nat → Prop} (L : Laws P) : AtRow P 7557945 8957952 :=
  splitThree (r:=7557945) (h:=8957952) (l12008 L) (l12009 L) (l12010 L)


theorem branch02873 {P : Nat → Prop} (L : Laws P) : AtRow P 3078969 4478976 :=
  splitTwo (r:=3078969) (h:=4478976) (l11916 L) (branch02872 L)


theorem branch02874 {P : Nat → Prop} (L : Laws P) : AtRow P 92985 1492992 :=
  splitThree (r:=92985) (h:=1492992) (l11665 L) (l11857 L) (branch02873 L)


theorem branch02875 {P : Nat → Prop} (L : Laws P) : AtRow P 92985 746496 :=
  splitTwo (r:=92985) (h:=746496) (branch02874 L) (l11241 L)


theorem branch02876 {P : Nat → Prop} (L : Laws P) : AtRow P 1088313 1492992 :=
  splitThree (r:=1088313) (h:=1492992) (l11666 L) (l11667 L) (l11858 L)


theorem branch02877 {P : Nat → Prop} (L : Laws P) : AtRow P 341817 746496 :=
  splitTwo (r:=341817) (h:=746496) (l11242 L) (branch02876 L)


theorem branch02878 {P : Nat → Prop} (L : Laws P) : AtRow P 92985 248832 :=
  splitThree (r:=92985) (h:=248832) (branch02875 L) (branch02877 L) (l10288 L)


theorem branch02879 {P : Nat → Prop} (L : Laws P) : AtRow P 92985 124416 :=
  splitTwo (r:=92985) (h:=124416) (branch02878 L) (l09514 L)


theorem branch02880 {P : Nat → Prop} (L : Laws P) : AtRow P 10041 41472 :=
  splitThree (r:=10041) (h:=41472) (l03233 L) (l07569 L) (branch02879 L)


theorem branch02881 {P : Nat → Prop} (L : Laws P) : AtRow P 65337 248832 :=
  splitThree (r:=65337) (h:=248832) (l10277 L) (l10278 L) (l10954 L)


theorem branch02882 {P : Nat → Prop} (L : Laws P) : AtRow P 189753 248832 :=
  splitThree (r:=189753) (h:=248832) (l10279 L) (l10280 L) (l10281 L)


theorem branch02883 {P : Nat → Prop} (L : Laws P) : AtRow P 65337 124416 :=
  splitTwo (r:=65337) (h:=124416) (branch02881 L) (branch02882 L)


theorem branch02884 {P : Nat → Prop} (L : Laws P) : AtRow P 23865 41472 :=
  splitThree (r:=23865) (h:=41472) (l07563 L) (branch02883 L) (l01383 L)


theorem branch02885 {P : Nat → Prop} (L : Laws P) : AtRow P 4350777 4478976 :=
  splitTwo (r:=4350777) (h:=4478976) (l11914 L) (l11915 L)


theorem branch02886 {P : Nat → Prop} (L : Laws P) : AtRow P 1364793 1492992 :=
  splitThree (r:=1364793) (h:=1492992) (l11663 L) (l11664 L) (branch02885 L)


theorem branch02887 {P : Nat → Prop} (L : Laws P) : AtRow P 618297 746496 :=
  splitTwo (r:=618297) (h:=746496) (l11240 L) (branch02886 L)


theorem branch02888 {P : Nat → Prop} (L : Laws P) : AtRow P 120633 248832 :=
  splitThree (r:=120633) (h:=248832) (l10286 L) (l10287 L) (branch02887 L)


theorem branch02889 {P : Nat → Prop} (L : Laws P) : AtRow P 120633 124416 :=
  splitTwo (r:=120633) (h:=124416) (branch02888 L) (l09513 L)


theorem branch02890 {P : Nat → Prop} (L : Laws P) : AtRow P 37689 41472 :=
  splitThree (r:=37689) (h:=41472) (l07568 L) (l03232 L) (branch02889 L)


theorem branch02891 {P : Nat → Prop} (L : Laws P) : AtRow P 10041 13824 :=
  splitThree (r:=10041) (h:=13824) (branch02880 L) (branch02884 L) (branch02890 L)


theorem branch02892 {P : Nat → Prop} (L : Laws P) : AtRow P 3129 6912 :=
  splitTwo (r:=3129) (h:=6912) (branch02871 L) (branch02891 L)


theorem branch02893 {P : Nat → Prop} (L : Laws P) : AtRow P 6585 41472 :=
  splitThree (r:=6585) (h:=41472) (l07566 L) (l03228 L) (l03229 L)


theorem branch02894 {P : Nat → Prop} (L : Laws P) : AtRow P 61881 1492992 :=
  splitThree (r:=61881) (h:=1492992) (l11668 L) (l11859 L) (l11669 L)


theorem branch02895 {P : Nat → Prop} (L : Laws P) : AtRow P 61881 746496 :=
  splitTwo (r:=61881) (h:=746496) (branch02894 L) (l11243 L)


theorem branch02896 {P : Nat → Prop} (L : Laws P) : AtRow P 61881 248832 :=
  splitThree (r:=61881) (h:=248832) (branch02895 L) (l10289 L) (l10957 L)


theorem branch02897 {P : Nat → Prop} (L : Laws P) : AtRow P 61881 124416 :=
  splitTwo (r:=61881) (h:=124416) (branch02896 L) (l09515 L)


theorem branch02898 {P : Nat → Prop} (L : Laws P) : AtRow P 103353 746496 :=
  splitTwo (r:=103353) (h:=746496) (l11244 L) (l11245 L)


theorem branch02899 {P : Nat → Prop} (L : Laws P) : AtRow P 103353 248832 :=
  splitThree (r:=103353) (h:=248832) (branch02898 L) (l10290 L) (l10291 L)


theorem branch02900 {P : Nat → Prop} (L : Laws P) : AtRow P 1223097 1492992 :=
  splitThree (r:=1223097) (h:=1492992) (l11670 L) (l11671 L) (l11672 L)


theorem branch02901 {P : Nat → Prop} (L : Laws P) : AtRow P 476601 746496 :=
  splitTwo (r:=476601) (h:=746496) (l11246 L) (branch02900 L)


theorem branch02902 {P : Nat → Prop} (L : Laws P) : AtRow P 227769 248832 :=
  splitThree (r:=227769) (h:=248832) (l10292 L) (branch02901 L) (l10293 L)


theorem branch02903 {P : Nat → Prop} (L : Laws P) : AtRow P 103353 124416 :=
  splitTwo (r:=103353) (h:=124416) (branch02899 L) (branch02902 L)


theorem branch02904 {P : Nat → Prop} (L : Laws P) : AtRow P 20409 41472 :=
  splitThree (r:=20409) (h:=41472) (l07570 L) (branch02897 L) (branch02903 L)


theorem branch02905 {P : Nat → Prop} (L : Laws P) : AtRow P 34233 248832 :=
  splitThree (r:=34233) (h:=248832) (l10282 L) (l10955 L) (l10283 L)


theorem branch02906 {P : Nat → Prop} (L : Laws P) : AtRow P 158649 248832 :=
  splitThree (r:=158649) (h:=248832) (l10284 L) (l10285 L) (l10956 L)


theorem branch02907 {P : Nat → Prop} (L : Laws P) : AtRow P 34233 124416 :=
  splitTwo (r:=34233) (h:=124416) (branch02905 L) (branch02906 L)


theorem branch02908 {P : Nat → Prop} (L : Laws P) : AtRow P 34233 41472 :=
  splitThree (r:=34233) (h:=41472) (branch02907 L) (l01385 L) (l07565 L)


theorem branch02909 {P : Nat → Prop} (L : Laws P) : AtRow P 6585 13824 :=
  splitThree (r:=6585) (h:=13824) (branch02893 L) (branch02904 L) (branch02908 L)


theorem branch02910 {P : Nat → Prop} (L : Laws P) : AtRow P 13497 41472 :=
  splitThree (r:=13497) (h:=41472) (l01384 L) (l07564 L) (l03227 L)


theorem branch02911 {P : Nat → Prop} (L : Laws P) : AtRow P 27321 41472 :=
  splitThree (r:=27321) (h:=41472) (l03230 L) (l07567 L) (l03231 L)


theorem branch02912 {P : Nat → Prop} (L : Laws P) : AtRow P 248505 1492992 :=
  splitThree (r:=248505) (h:=1492992) (l11673 L) (l11674 L) (l11860 L)


theorem branch02913 {P : Nat → Prop} (L : Laws P) : AtRow P 248505 746496 :=
  splitTwo (r:=248505) (h:=746496) (branch02912 L) (l11247 L)


theorem branch02914 {P : Nat → Prop} (L : Laws P) : AtRow P 248505 248832 :=
  splitThree (r:=248505) (h:=248832) (branch02913 L) (l10294 L) (l10958 L)


theorem branch02915 {P : Nat → Prop} (L : Laws P) : AtRow P 124089 124416 :=
  splitTwo (r:=124089) (h:=124416) (l09516 L) (branch02914 L)


theorem branch02916 {P : Nat → Prop} (L : Laws P) : AtRow P 41145 41472 :=
  splitThree (r:=41145) (h:=41472) (l03234 L) (l03235 L) (branch02915 L)


theorem branch02917 {P : Nat → Prop} (L : Laws P) : AtRow P 13497 13824 :=
  splitThree (r:=13497) (h:=13824) (branch02910 L) (branch02911 L) (branch02916 L)


theorem branch02918 {P : Nat → Prop} (L : Laws P) : AtRow P 6585 6912 :=
  splitTwo (r:=6585) (h:=6912) (branch02909 L) (branch02917 L)


theorem branch02919 {P : Nat → Prop} (L : Laws P) : AtRow P 3129 3456 :=
  splitTwo (r:=3129) (h:=3456) (branch02892 L) (branch02918 L)


theorem branch02920 {P : Nat → Prop} (L : Laws P) : AtRow P 825 1152 :=
  splitThree (r:=825) (h:=1152) (branch02870 L) (l00144 L) (branch02919 L)


theorem branch02921 {P : Nat → Prop} (L : Laws P) : AtRow P 249 576 :=
  splitTwo (r:=249) (h:=576) (branch02852 L) (branch02920 L)


theorem branch02922 {P : Nat → Prop} (L : Laws P) : AtRow P 537 41472 :=
  splitThree (r:=537) (h:=41472) (l07545 L) (l03208 L) (l01380 L)


theorem branch02923 {P : Nat → Prop} (L : Laws P) : AtRow P 97305 124416 :=
  splitTwo (r:=97305) (h:=124416) (l09507 L) (l09508 L)


theorem branch02924 {P : Nat → Prop} (L : Laws P) : AtRow P 14361 41472 :=
  splitThree (r:=14361) (h:=41472) (l07547 L) (l03210 L) (branch02923 L)


theorem branch02925 {P : Nat → Prop} (L : Laws P) : AtRow P 152601 248832 :=
  splitThree (r:=152601) (h:=248832) (l10273 L) (l10274 L) (l10952 L)


theorem branch02926 {P : Nat → Prop} (L : Laws P) : AtRow P 28185 124416 :=
  splitTwo (r:=28185) (h:=124416) (l09511 L) (branch02925 L)


theorem branch02927 {P : Nat → Prop} (L : Laws P) : AtRow P 28185 41472 :=
  splitThree (r:=28185) (h:=41472) (branch02926 L) (l07550 L) (l03213 L)


theorem branch02928 {P : Nat → Prop} (L : Laws P) : AtRow P 537 13824 :=
  splitThree (r:=537) (h:=13824) (branch02922 L) (branch02924 L) (branch02927 L)


theorem branch02929 {P : Nat → Prop} (L : Laws P) : AtRow P 214809 248832 :=
  splitThree (r:=214809) (h:=248832) (l10271 L) (l10951 L) (l10272 L)


theorem branch02930 {P : Nat → Prop} (L : Laws P) : AtRow P 90393 124416 :=
  splitTwo (r:=90393) (h:=124416) (l09510 L) (branch02929 L)


theorem branch02931 {P : Nat → Prop} (L : Laws P) : AtRow P 7449 41472 :=
  splitThree (r:=7449) (h:=41472) (l07549 L) (l03212 L) (branch02930 L)


theorem branch02932 {P : Nat → Prop} (L : Laws P) : AtRow P 21273 41472 :=
  splitThree (r:=21273) (h:=41472) (l01381 L) (l07546 L) (l03209 L)


theorem branch02933 {P : Nat → Prop} (L : Laws P) : AtRow P 159513 248832 :=
  splitThree (r:=159513) (h:=248832) (l10269 L) (l10950 L) (l10270 L)


theorem branch02934 {P : Nat → Prop} (L : Laws P) : AtRow P 35097 124416 :=
  splitTwo (r:=35097) (h:=124416) (l09509 L) (branch02933 L)


theorem branch02935 {P : Nat → Prop} (L : Laws P) : AtRow P 35097 41472 :=
  splitThree (r:=35097) (h:=41472) (branch02934 L) (l07548 L) (l03211 L)


theorem branch02936 {P : Nat → Prop} (L : Laws P) : AtRow P 7449 13824 :=
  splitThree (r:=7449) (h:=13824) (branch02931 L) (branch02932 L) (branch02935 L)


theorem branch02937 {P : Nat → Prop} (L : Laws P) : AtRow P 537 6912 :=
  splitTwo (r:=537) (h:=6912) (branch02928 L) (branch02936 L)


theorem branch02938 {P : Nat → Prop} (L : Laws P) : AtRow P 3993 6912 :=
  splitThree (r:=3993) (h:=6912) (l00516 L) (l00515 L) (l00517 L)


theorem branch02939 {P : Nat → Prop} (L : Laws P) : AtRow P 537 3456 :=
  splitTwo (r:=537) (h:=3456) (branch02937 L) (branch02938 L)


theorem branch02940 {P : Nat → Prop} (L : Laws P) : AtRow P 1689 6912 :=
  splitThree (r:=1689) (h:=6912) (l00519 L) (l00521 L) (l00520 L)


theorem branch02941 {P : Nat → Prop} (L : Laws P) : AtRow P 5145 41472 :=
  splitThree (r:=5145) (h:=41472) (l03250 L) (l03251 L) (l03252 L)


theorem branch02942 {P : Nat → Prop} (L : Laws P) : AtRow P 18969 41472 :=
  splitThree (r:=18969) (h:=41472) (l07583 L) (l07584 L) (l07585 L)


theorem branch02943 {P : Nat → Prop} (L : Laws P) : AtRow P 32793 41472 :=
  splitThree (r:=32793) (h:=41472) (l07580 L) (l07581 L) (l03249 L)


theorem branch02944 {P : Nat → Prop} (L : Laws P) : AtRow P 5145 13824 :=
  splitThree (r:=5145) (h:=13824) (branch02941 L) (branch02942 L) (branch02943 L)


theorem branch02945 {P : Nat → Prop} (L : Laws P) : AtRow P 12057 41472 :=
  splitThree (r:=12057) (h:=41472) (l07577 L) (l07578 L) (l07579 L)


theorem branch02946 {P : Nat → Prop} (L : Laws P) : AtRow P 25881 41472 :=
  splitThree (r:=25881) (h:=41472) (l03253 L) (l07582 L) (l03254 L)


theorem branch02947 {P : Nat → Prop} (L : Laws P) : AtRow P 39705 41472 :=
  splitThree (r:=39705) (h:=41472) (l07586 L) (l07587 L) (l07588 L)


theorem branch02948 {P : Nat → Prop} (L : Laws P) : AtRow P 12057 13824 :=
  splitThree (r:=12057) (h:=13824) (branch02945 L) (branch02946 L) (branch02947 L)


theorem branch02949 {P : Nat → Prop} (L : Laws P) : AtRow P 5145 6912 :=
  splitTwo (r:=5145) (h:=6912) (branch02944 L) (branch02948 L)


theorem branch02950 {P : Nat → Prop} (L : Laws P) : AtRow P 1689 3456 :=
  splitTwo (r:=1689) (h:=3456) (branch02940 L) (branch02949 L)


theorem branch02951 {P : Nat → Prop} (L : Laws P) : AtRow P 2841 3456 :=
  splitThree (r:=2841) (h:=3456) (l00289 L) (l00239 L) (l00290 L)


theorem branch02952 {P : Nat → Prop} (L : Laws P) : AtRow P 537 1152 :=
  splitThree (r:=537) (h:=1152) (branch02939 L) (branch02950 L) (branch02951 L)


theorem branch02953 {P : Nat → Prop} (L : Laws P) : AtRow P 1113 3456 :=
  splitThree (r:=1113) (h:=3456) (l00238 L) (l00287 L) (l00288 L)


theorem branch02954 {P : Nat → Prop} (L : Laws P) : AtRow P 2265 41472 :=
  splitThree (r:=2265) (h:=41472) (l07551 L) (l07552 L) (l07553 L)


theorem branch02955 {P : Nat → Prop} (L : Laws P) : AtRow P 16089 41472 :=
  splitThree (r:=16089) (h:=41472) (l03215 L) (l03216 L) (l03217 L)


theorem branch02956 {P : Nat → Prop} (L : Laws P) : AtRow P 29913 41472 :=
  splitThree (r:=29913) (h:=41472) (l07561 L) (l03223 L) (l03224 L)


theorem branch02957 {P : Nat → Prop} (L : Laws P) : AtRow P 2265 13824 :=
  splitThree (r:=2265) (h:=13824) (branch02954 L) (branch02955 L) (branch02956 L)


theorem branch02958 {P : Nat → Prop} (L : Laws P) : AtRow P 9177 41472 :=
  splitThree (r:=9177) (h:=41472) (l03221 L) (l03222 L) (l07560 L)


theorem branch02959 {P : Nat → Prop} (L : Laws P) : AtRow P 23001 41472 :=
  splitThree (r:=23001) (h:=41472) (l07554 L) (l07555 L) (l07556 L)


theorem branch02960 {P : Nat → Prop} (L : Laws P) : AtRow P 36825 41472 :=
  splitThree (r:=36825) (h:=41472) (l03218 L) (l03219 L) (l03220 L)


theorem branch02961 {P : Nat → Prop} (L : Laws P) : AtRow P 9177 13824 :=
  splitThree (r:=9177) (h:=13824) (branch02958 L) (branch02959 L) (branch02960 L)


theorem branch02962 {P : Nat → Prop} (L : Laws P) : AtRow P 2265 6912 :=
  splitTwo (r:=2265) (h:=6912) (branch02957 L) (branch02961 L)


theorem branch02963 {P : Nat → Prop} (L : Laws P) : AtRow P 5721 13824 :=
  splitThree (r:=5721) (h:=13824) (l00977 L) (l00978 L) (l00976 L)


theorem branch02964 {P : Nat → Prop} (L : Laws P) : AtRow P 12633 41472 :=
  splitThree (r:=12633) (h:=41472) (l07557 L) (l07558 L) (l03214 L)


theorem branch02965 {P : Nat → Prop} (L : Laws P) : AtRow P 26457 248832 :=
  splitThree (r:=26457) (h:=248832) (l10953 L) (l10275 L) (l10276 L)


theorem branch02966 {P : Nat → Prop} (L : Laws P) : AtRow P 26457 124416 :=
  splitTwo (r:=26457) (h:=124416) (branch02965 L) (l09512 L)


theorem branch02967 {P : Nat → Prop} (L : Laws P) : AtRow P 26457 41472 :=
  splitThree (r:=26457) (h:=41472) (branch02966 L) (l01382 L) (l07559 L)


theorem branch02968 {P : Nat → Prop} (L : Laws P) : AtRow P 40281 41472 :=
  splitThree (r:=40281) (h:=41472) (l03225 L) (l03226 L) (l07562 L)


theorem branch02969 {P : Nat → Prop} (L : Laws P) : AtRow P 12633 13824 :=
  splitThree (r:=12633) (h:=13824) (branch02964 L) (branch02967 L) (branch02968 L)


theorem branch02970 {P : Nat → Prop} (L : Laws P) : AtRow P 5721 6912 :=
  splitTwo (r:=5721) (h:=6912) (branch02963 L) (branch02969 L)


theorem branch02971 {P : Nat → Prop} (L : Laws P) : AtRow P 2265 3456 :=
  splitTwo (r:=2265) (h:=3456) (branch02962 L) (branch02970 L)


theorem branch02972 {P : Nat → Prop} (L : Laws P) : AtRow P 127833 248832 :=
  splitThree (r:=127833) (h:=248832) (l10297 L) (l10298 L) (l10299 L)


theorem branch02973 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 124416 :=
  splitTwo (r:=3417) (h:=124416) (l09520 L) (branch02972 L)


theorem branch02974 {P : Nat → Prop} (L : Laws P) : AtRow P 44889 248832 :=
  splitThree (r:=44889) (h:=248832) (l10300 L) (l10301 L) (l10302 L)


theorem branch02975 {P : Nat → Prop} (L : Laws P) : AtRow P 44889 124416 :=
  splitTwo (r:=44889) (h:=124416) (branch02974 L) (l09521 L)


theorem branch02976 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 41472 :=
  splitThree (r:=3417) (h:=41472) (branch02973 L) (branch02975 L) (l07589 L)


theorem branch02977 {P : Nat → Prop} (L : Laws P) : AtRow P 17241 41472 :=
  splitThree (r:=17241) (h:=41472) (l07595 L) (l07596 L) (l07597 L)


theorem branch02978 {P : Nat → Prop} (L : Laws P) : AtRow P 31065 41472 :=
  splitThree (r:=31065) (h:=41472) (l07598 L) (l07599 L) (l07600 L)


theorem branch02979 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 13824 :=
  splitThree (r:=3417) (h:=13824) (branch02976 L) (branch02977 L) (branch02978 L)


theorem branch02980 {P : Nat → Prop} (L : Laws P) : AtRow P 10329 13824 :=
  splitThree (r:=10329) (h:=13824) (l00987 L) (l00985 L) (l00986 L)


theorem branch02981 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 6912 :=
  splitTwo (r:=3417) (h:=6912) (branch02979 L) (branch02980 L)


theorem branch02982 {P : Nat → Prop} (L : Laws P) : AtRow P 6873 41472 :=
  splitThree (r:=6873) (h:=41472) (l07591 L) (l07592 L) (l03258 L)


theorem branch02983 {P : Nat → Prop} (L : Laws P) : AtRow P 20697 41472 :=
  splitThree (r:=20697) (h:=41472) (l03260 L) (l07601 L) (l03261 L)


theorem branch02984 {P : Nat → Prop} (L : Laws P) : AtRow P 158937 248832 :=
  splitThree (r:=158937) (h:=248832) (l10306 L) (l10307 L) (l10308 L)


theorem branch02985 {P : Nat → Prop} (L : Laws P) : AtRow P 34521 124416 :=
  splitTwo (r:=34521) (h:=124416) (l09523 L) (branch02984 L)


theorem branch02986 {P : Nat → Prop} (L : Laws P) : AtRow P 34521 41472 :=
  splitThree (r:=34521) (h:=41472) (branch02985 L) (l03257 L) (l07590 L)


theorem branch02987 {P : Nat → Prop} (L : Laws P) : AtRow P 6873 13824 :=
  splitThree (r:=6873) (h:=13824) (branch02982 L) (branch02983 L) (branch02986 L)


theorem branch02988 {P : Nat → Prop} (L : Laws P) : AtRow P 221145 248832 :=
  splitThree (r:=221145) (h:=248832) (l10303 L) (l10304 L) (l10305 L)


theorem branch02989 {P : Nat → Prop} (L : Laws P) : AtRow P 96729 124416 :=
  splitTwo (r:=96729) (h:=124416) (l09522 L) (branch02988 L)


theorem branch02990 {P : Nat → Prop} (L : Laws P) : AtRow P 13785 41472 :=
  splitThree (r:=13785) (h:=41472) (l03255 L) (l03256 L) (branch02989 L)


theorem branch02991 {P : Nat → Prop} (L : Laws P) : AtRow P 27609 41472 :=
  splitThree (r:=27609) (h:=41472) (l07593 L) (l03259 L) (l07594 L)


theorem branch02992 {P : Nat → Prop} (L : Laws P) : AtRow P 41433 41472 :=
  splitThree (r:=41433) (h:=41472) (l03262 L) (l03263 L) (l07602 L)


theorem branch02993 {P : Nat → Prop} (L : Laws P) : AtRow P 13785 13824 :=
  splitThree (r:=13785) (h:=13824) (branch02990 L) (branch02991 L) (branch02992 L)


theorem branch02994 {P : Nat → Prop} (L : Laws P) : AtRow P 6873 6912 :=
  splitTwo (r:=6873) (h:=6912) (branch02987 L) (branch02993 L)


theorem branch02995 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 3456 :=
  splitTwo (r:=3417) (h:=3456) (branch02981 L) (branch02994 L)


theorem branch02996 {P : Nat → Prop} (L : Laws P) : AtRow P 1113 1152 :=
  splitThree (r:=1113) (h:=1152) (branch02953 L) (branch02971 L) (branch02995 L)


theorem branch02997 {P : Nat → Prop} (L : Laws P) : AtRow P 537 576 :=
  splitTwo (r:=537) (h:=576) (branch02952 L) (branch02996 L)


theorem branch02998 {P : Nat → Prop} (L : Laws P) : AtRow P 249 288 :=
  splitTwo (r:=249) (h:=288) (branch02921 L) (branch02997 L)


theorem branch02999 {P : Nat → Prop} (L : Laws P) : AtRow P 105 144 :=
  splitTwo (r:=105) (h:=144) (branch02851 L) (branch02998 L)


theorem branch03000 {P : Nat → Prop} (L : Laws P) : AtRow P 9 48 :=
  splitThree (r:=9) (h:=48) (l00012 L) (branch02728 L) (branch02999 L)


theorem branch03001 {P : Nat → Prop} (L : Laws P) : AtRow P 33 96 :=
  splitThree (r:=33) (h:=96) (l00026 L) (l00027 L) (l00025 L)


theorem branch03002 {P : Nat → Prop} (L : Laws P) : AtRow P 81 41472 :=
  splitThree (r:=81) (h:=41472) (l07415 L) (l07416 L) (l03060 L)


theorem branch03003 {P : Nat → Prop} (L : Laws P) : AtRow P 20817 41472 :=
  splitThree (r:=20817) (h:=41472) (l03061 L) (l07417 L) (l07418 L)


theorem branch03004 {P : Nat → Prop} (L : Laws P) : AtRow P 81 20736 :=
  splitTwo (r:=81) (h:=20736) (branch03002 L) (branch03003 L)


theorem branch03005 {P : Nat → Prop} (L : Laws P) : AtRow P 10449 41472 :=
  splitThree (r:=10449) (h:=41472) (l03062 L) (l03063 L) (l03064 L)


theorem branch03006 {P : Nat → Prop} (L : Laws P) : AtRow P 10449 20736 :=
  splitTwo (r:=10449) (h:=20736) (branch03005 L) (l00943 L)


theorem branch03007 {P : Nat → Prop} (L : Laws P) : AtRow P 81 10368 :=
  splitTwo (r:=81) (h:=10368) (branch03004 L) (branch03006 L)


theorem branch03008 {P : Nat → Prop} (L : Laws P) : AtRow P 24273 41472 :=
  splitThree (r:=24273) (h:=41472) (l03065 L) (l03066 L) (l03067 L)


theorem branch03009 {P : Nat → Prop} (L : Laws P) : AtRow P 3537 20736 :=
  splitTwo (r:=3537) (h:=20736) (l00944 L) (branch03008 L)


theorem branch03010 {P : Nat → Prop} (L : Laws P) : AtRow P 13905 41472 :=
  splitThree (r:=13905) (h:=41472) (l03068 L) (l03069 L) (l03070 L)


theorem branch03011 {P : Nat → Prop} (L : Laws P) : AtRow P 34641 41472 :=
  splitThree (r:=34641) (h:=41472) (l03071 L) (l03072 L) (l03073 L)


theorem branch03012 {P : Nat → Prop} (L : Laws P) : AtRow P 13905 20736 :=
  splitTwo (r:=13905) (h:=20736) (branch03010 L) (branch03011 L)


theorem branch03013 {P : Nat → Prop} (L : Laws P) : AtRow P 3537 10368 :=
  splitTwo (r:=3537) (h:=10368) (branch03009 L) (branch03012 L)


theorem branch03014 {P : Nat → Prop} (L : Laws P) : AtRow P 81 3456 :=
  splitThree (r:=81) (h:=3456) (branch03007 L) (branch03013 L) (l00232 L)


theorem branch03015 {P : Nat → Prop} (L : Laws P) : AtRow P 1233 41472 :=
  splitThree (r:=1233) (h:=41472) (l03082 L) (l03083 L) (l03084 L)


theorem branch03016 {P : Nat → Prop} (L : Laws P) : AtRow P 15057 41472 :=
  splitThree (r:=15057) (h:=41472) (l07424 L) (l07425 L) (l07426 L)


theorem branch03017 {P : Nat → Prop} (L : Laws P) : AtRow P 28881 41472 :=
  splitThree (r:=28881) (h:=41472) (l07427 L) (l07428 L) (l01364 L)


theorem branch03018 {P : Nat → Prop} (L : Laws P) : AtRow P 1233 13824 :=
  splitThree (r:=1233) (h:=13824) (branch03015 L) (branch03016 L) (branch03017 L)


theorem branch03019 {P : Nat → Prop} (L : Laws P) : AtRow P 8145 13824 :=
  splitThree (r:=8145) (h:=13824) (l00947 L) (l00945 L) (l00946 L)


theorem branch03020 {P : Nat → Prop} (L : Laws P) : AtRow P 1233 6912 :=
  splitTwo (r:=1233) (h:=6912) (branch03018 L) (branch03019 L)


theorem branch03021 {P : Nat → Prop} (L : Laws P) : AtRow P 4689 41472 :=
  splitThree (r:=4689) (h:=41472) (l07422 L) (l03091 L) (l03092 L)


theorem branch03022 {P : Nat → Prop} (L : Laws P) : AtRow P 18513 41472 :=
  splitThree (r:=18513) (h:=41472) (l03095 L) (l07429 L) (l07430 L)


theorem branch03023 {P : Nat → Prop} (L : Laws P) : AtRow P 32337 41472 :=
  splitThree (r:=32337) (h:=41472) (l03088 L) (l03089 L) (l03090 L)


theorem branch03024 {P : Nat → Prop} (L : Laws P) : AtRow P 4689 13824 :=
  splitThree (r:=4689) (h:=13824) (branch03021 L) (branch03022 L) (branch03023 L)


theorem branch03025 {P : Nat → Prop} (L : Laws P) : AtRow P 11601 41472 :=
  splitThree (r:=11601) (h:=41472) (l03085 L) (l03086 L) (l03087 L)


theorem branch03026 {P : Nat → Prop} (L : Laws P) : AtRow P 25425 41472 :=
  splitThree (r:=25425) (h:=41472) (l03093 L) (l07423 L) (l03094 L)


theorem branch03027 {P : Nat → Prop} (L : Laws P) : AtRow P 39249 41472 :=
  splitThree (r:=39249) (h:=41472) (l07431 L) (l03096 L) (l07432 L)


theorem branch03028 {P : Nat → Prop} (L : Laws P) : AtRow P 11601 13824 :=
  splitThree (r:=11601) (h:=13824) (branch03025 L) (branch03026 L) (branch03027 L)


theorem branch03029 {P : Nat → Prop} (L : Laws P) : AtRow P 4689 6912 :=
  splitTwo (r:=4689) (h:=6912) (branch03024 L) (branch03028 L)


theorem branch03030 {P : Nat → Prop} (L : Laws P) : AtRow P 1233 3456 :=
  splitTwo (r:=1233) (h:=3456) (branch03020 L) (branch03029 L)


theorem branch03031 {P : Nat → Prop} (L : Laws P) : AtRow P 2385 41472 :=
  splitThree (r:=2385) (h:=41472) (l03112 L) (l03113 L) (l03114 L)


theorem branch03032 {P : Nat → Prop} (L : Laws P) : AtRow P 16209 41472 :=
  splitThree (r:=16209) (h:=41472) (l03120 L) (l03121 L) (l03122 L)


theorem branch03033 {P : Nat → Prop} (L : Laws P) : AtRow P 30033 41472 :=
  splitThree (r:=30033) (h:=41472) (l03129 L) (l03130 L) (l03131 L)


theorem branch03034 {P : Nat → Prop} (L : Laws P) : AtRow P 2385 13824 :=
  splitThree (r:=2385) (h:=13824) (branch03031 L) (branch03032 L) (branch03033 L)


theorem branch03035 {P : Nat → Prop} (L : Laws P) : AtRow P 9297 41472 :=
  splitThree (r:=9297) (h:=41472) (l03126 L) (l03127 L) (l03128 L)


theorem branch03036 {P : Nat → Prop} (L : Laws P) : AtRow P 23121 41472 :=
  splitThree (r:=23121) (h:=41472) (l03115 L) (l03116 L) (l03117 L)


theorem branch03037 {P : Nat → Prop} (L : Laws P) : AtRow P 36945 41472 :=
  splitThree (r:=36945) (h:=41472) (l03123 L) (l03124 L) (l03125 L)


theorem branch03038 {P : Nat → Prop} (L : Laws P) : AtRow P 9297 13824 :=
  splitThree (r:=9297) (h:=13824) (branch03035 L) (branch03036 L) (branch03037 L)


theorem branch03039 {P : Nat → Prop} (L : Laws P) : AtRow P 2385 6912 :=
  splitTwo (r:=2385) (h:=6912) (branch03034 L) (branch03038 L)


theorem branch03040 {P : Nat → Prop} (L : Laws P) : AtRow P 171729 248832 :=
  splitThree (r:=171729) (h:=248832) (l10225 L) (l10226 L) (l10227 L)


theorem branch03041 {P : Nat → Prop} (L : Laws P) : AtRow P 47313 124416 :=
  splitTwo (r:=47313) (h:=124416) (l09488 L) (branch03040 L)


theorem branch03042 {P : Nat → Prop} (L : Laws P) : AtRow P 337617 746496 :=
  splitTwo (r:=337617) (h:=746496) (l11223 L) (l11224 L)


theorem branch03043 {P : Nat → Prop} (L : Laws P) : AtRow P 88785 248832 :=
  splitThree (r:=88785) (h:=248832) (l10228 L) (branch03042 L) (l10229 L)


theorem branch03044 {P : Nat → Prop} (L : Laws P) : AtRow P 88785 124416 :=
  splitTwo (r:=88785) (h:=124416) (branch03043 L) (l09489 L)


theorem branch03045 {P : Nat → Prop} (L : Laws P) : AtRow P 5841 41472 :=
  splitThree (r:=5841) (h:=41472) (l03119 L) (branch03041 L) (branch03044 L)


theorem branch03046 {P : Nat → Prop} (L : Laws P) : AtRow P 19665 41472 :=
  splitThree (r:=19665) (h:=41472) (l07450 L) (l03132 L) (l03133 L)


theorem branch03047 {P : Nat → Prop} (L : Laws P) : AtRow P 33489 41472 :=
  splitThree (r:=33489) (h:=41472) (l03118 L) (l07448 L) (l07449 L)


theorem branch03048 {P : Nat → Prop} (L : Laws P) : AtRow P 5841 13824 :=
  splitThree (r:=5841) (h:=13824) (branch03045 L) (branch03046 L) (branch03047 L)


theorem branch03049 {P : Nat → Prop} (L : Laws P) : AtRow P 12753 13824 :=
  splitThree (r:=12753) (h:=13824) (l00948 L) (l00949 L) (l00950 L)


theorem branch03050 {P : Nat → Prop} (L : Laws P) : AtRow P 5841 6912 :=
  splitTwo (r:=5841) (h:=6912) (branch03048 L) (branch03049 L)


theorem branch03051 {P : Nat → Prop} (L : Laws P) : AtRow P 2385 3456 :=
  splitTwo (r:=2385) (h:=3456) (branch03039 L) (branch03050 L)


theorem branch03052 {P : Nat → Prop} (L : Laws P) : AtRow P 81 1152 :=
  splitThree (r:=81) (h:=1152) (branch03014 L) (branch03030 L) (branch03051 L)


theorem branch03053 {P : Nat → Prop} (L : Laws P) : AtRow P 35025 41472 :=
  splitThree (r:=35025) (h:=41472) (l03142 L) (l03143 L) (l03144 L)


theorem branch03054 {P : Nat → Prop} (L : Laws P) : AtRow P 14289 20736 :=
  splitTwo (r:=14289) (h:=20736) (l00957 L) (branch03053 L)


theorem branch03055 {P : Nat → Prop} (L : Laws P) : AtRow P 3921 10368 :=
  splitTwo (r:=3921) (h:=10368) (l00500 L) (branch03054 L)


theorem branch03056 {P : Nat → Prop} (L : Laws P) : AtRow P 7377 41472 :=
  splitThree (r:=7377) (h:=41472) (l03145 L) (l03146 L) (l03147 L)


theorem branch03057 {P : Nat → Prop} (L : Laws P) : AtRow P 7377 20736 :=
  splitTwo (r:=7377) (h:=20736) (branch03056 L) (l00958 L)


theorem branch03058 {P : Nat → Prop} (L : Laws P) : AtRow P 7377 10368 :=
  splitTwo (r:=7377) (h:=10368) (branch03057 L) (l00501 L)


theorem branch03059 {P : Nat → Prop} (L : Laws P) : AtRow P 465 3456 :=
  splitThree (r:=465) (h:=3456) (l00234 L) (branch03055 L) (branch03058 L)


theorem branch03060 {P : Nat → Prop} (L : Laws P) : AtRow P 1617 41472 :=
  splitThree (r:=1617) (h:=41472) (l03149 L) (l03150 L) (l03151 L)


theorem branch03061 {P : Nat → Prop} (L : Laws P) : AtRow P 15441 41472 :=
  splitThree (r:=15441) (h:=41472) (l01370 L) (l07484 L) (l03155 L)


theorem branch03062 {P : Nat → Prop} (L : Laws P) : AtRow P 29265 41472 :=
  splitThree (r:=29265) (h:=41472) (l07489 L) (l07490 L) (l03157 L)


theorem branch03063 {P : Nat → Prop} (L : Laws P) : AtRow P 1617 13824 :=
  splitThree (r:=1617) (h:=13824) (branch03060 L) (branch03061 L) (branch03062 L)


theorem branch03064 {P : Nat → Prop} (L : Laws P) : AtRow P 8529 41472 :=
  splitThree (r:=8529) (h:=41472) (l07487 L) (l03156 L) (l07488 L)


theorem branch03065 {P : Nat → Prop} (L : Laws P) : AtRow P 22353 41472 :=
  splitThree (r:=22353) (h:=41472) (l03152 L) (l07480 L) (l03153 L)


theorem branch03066 {P : Nat → Prop} (L : Laws P) : AtRow P 36177 41472 :=
  splitThree (r:=36177) (h:=41472) (l07485 L) (l01371 L) (l07486 L)


theorem branch03067 {P : Nat → Prop} (L : Laws P) : AtRow P 8529 13824 :=
  splitThree (r:=8529) (h:=13824) (branch03064 L) (branch03065 L) (branch03066 L)


theorem branch03068 {P : Nat → Prop} (L : Laws P) : AtRow P 1617 6912 :=
  splitTwo (r:=1617) (h:=6912) (branch03063 L) (branch03067 L)


theorem branch03069 {P : Nat → Prop} (L : Laws P) : AtRow P 5073 13824 :=
  splitThree (r:=5073) (h:=13824) (l00962 L) (l00963 L) (l00961 L)


theorem branch03070 {P : Nat → Prop} (L : Laws P) : AtRow P 11985 248832 :=
  splitThree (r:=11985) (h:=248832) (l10234 L) (l10235 L) (l10236 L)


theorem branch03071 {P : Nat → Prop} (L : Laws P) : AtRow P 136401 248832 :=
  splitThree (r:=136401) (h:=248832) (l10237 L) (l10238 L) (l10239 L)


theorem branch03072 {P : Nat → Prop} (L : Laws P) : AtRow P 11985 124416 :=
  splitTwo (r:=11985) (h:=124416) (branch03070 L) (branch03071 L)


theorem branch03073 {P : Nat → Prop} (L : Laws P) : AtRow P 11985 41472 :=
  splitThree (r:=11985) (h:=41472) (branch03072 L) (l03154 L) (l07481 L)


theorem branch03074 {P : Nat → Prop} (L : Laws P) : AtRow P 25809 41472 :=
  splitThree (r:=25809) (h:=41472) (l07482 L) (l07483 L) (l01369 L)


theorem branch03075 {P : Nat → Prop} (L : Laws P) : AtRow P 39633 41472 :=
  splitThree (r:=39633) (h:=41472) (l07491 L) (l03158 L) (l07492 L)


theorem branch03076 {P : Nat → Prop} (L : Laws P) : AtRow P 11985 13824 :=
  splitThree (r:=11985) (h:=13824) (branch03073 L) (branch03074 L) (branch03075 L)


theorem branch03077 {P : Nat → Prop} (L : Laws P) : AtRow P 5073 6912 :=
  splitTwo (r:=5073) (h:=6912) (branch03069 L) (branch03076 L)


theorem branch03078 {P : Nat → Prop} (L : Laws P) : AtRow P 1617 3456 :=
  splitTwo (r:=1617) (h:=3456) (branch03068 L) (branch03077 L)


theorem branch03079 {P : Nat → Prop} (L : Laws P) : AtRow P 2769 41472 :=
  splitThree (r:=2769) (h:=41472) (l07456 L) (l07457 L) (l07458 L)


theorem branch03080 {P : Nat → Prop} (L : Laws P) : AtRow P 16593 41472 :=
  splitThree (r:=16593) (h:=41472) (l07468 L) (l07469 L) (l07470 L)


theorem branch03081 {P : Nat → Prop} (L : Laws P) : AtRow P 30417 41472 :=
  splitThree (r:=30417) (h:=41472) (l07471 L) (l01368 L) (l07472 L)


theorem branch03082 {P : Nat → Prop} (L : Laws P) : AtRow P 2769 13824 :=
  splitThree (r:=2769) (h:=13824) (branch03079 L) (branch03080 L) (branch03081 L)


theorem branch03083 {P : Nat → Prop} (L : Laws P) : AtRow P 9681 13824 :=
  splitThree (r:=9681) (h:=13824) (l00956 L) (l00954 L) (l00955 L)


theorem branch03084 {P : Nat → Prop} (L : Laws P) : AtRow P 2769 6912 :=
  splitTwo (r:=2769) (h:=6912) (branch03082 L) (branch03083 L)


theorem branch03085 {P : Nat → Prop} (L : Laws P) : AtRow P 6225 41472 :=
  splitThree (r:=6225) (h:=41472) (l07464 L) (l03138 L) (l07465 L)


theorem branch03086 {P : Nat → Prop} (L : Laws P) : AtRow P 20049 41472 :=
  splitThree (r:=20049) (h:=41472) (l07473 L) (l07474 L) (l03140 L)


theorem branch03087 {P : Nat → Prop} (L : Laws P) : AtRow P 33873 41472 :=
  splitThree (r:=33873) (h:=41472) (l07462 L) (l03137 L) (l07463 L)


theorem branch03088 {P : Nat → Prop} (L : Laws P) : AtRow P 6225 13824 :=
  splitThree (r:=6225) (h:=13824) (branch03085 L) (branch03086 L) (branch03087 L)


theorem branch03089 {P : Nat → Prop} (L : Laws P) : AtRow P 13137 41472 :=
  splitThree (r:=13137) (h:=41472) (l07459 L) (l07460 L) (l07461 L)


theorem branch03090 {P : Nat → Prop} (L : Laws P) : AtRow P 26961 41472 :=
  splitThree (r:=26961) (h:=41472) (l07466 L) (l07467 L) (l03139 L)


theorem branch03091 {P : Nat → Prop} (L : Laws P) : AtRow P 40785 41472 :=
  splitThree (r:=40785) (h:=41472) (l03141 L) (l07475 L) (l07476 L)


theorem branch03092 {P : Nat → Prop} (L : Laws P) : AtRow P 13137 13824 :=
  splitThree (r:=13137) (h:=13824) (branch03089 L) (branch03090 L) (branch03091 L)


theorem branch03093 {P : Nat → Prop} (L : Laws P) : AtRow P 6225 6912 :=
  splitTwo (r:=6225) (h:=6912) (branch03088 L) (branch03092 L)


theorem branch03094 {P : Nat → Prop} (L : Laws P) : AtRow P 2769 3456 :=
  splitTwo (r:=2769) (h:=3456) (branch03084 L) (branch03093 L)


theorem branch03095 {P : Nat → Prop} (L : Laws P) : AtRow P 465 1152 :=
  splitThree (r:=465) (h:=1152) (branch03059 L) (branch03078 L) (branch03094 L)


theorem branch03096 {P : Nat → Prop} (L : Laws P) : AtRow P 849 41472 :=
  splitThree (r:=849) (h:=41472) (l03593 L) (l03594 L) (l03595 L)


theorem branch03097 {P : Nat → Prop} (L : Laws P) : AtRow P 14673 41472 :=
  splitThree (r:=14673) (h:=41472) (l03605 L) (l03606 L) (l03607 L)


theorem branch03098 {P : Nat → Prop} (L : Laws P) : AtRow P 28497 41472 :=
  splitThree (r:=28497) (h:=41472) (l03614 L) (l03615 L) (l03616 L)


theorem branch03099 {P : Nat → Prop} (L : Laws P) : AtRow P 849 13824 :=
  splitThree (r:=849) (h:=13824) (branch03096 L) (branch03097 L) (branch03098 L)


theorem branch03100 {P : Nat → Prop} (L : Laws P) : AtRow P 7761 41472 :=
  splitThree (r:=7761) (h:=41472) (l03611 L) (l03612 L) (l03613 L)


theorem branch03101 {P : Nat → Prop} (L : Laws P) : AtRow P 21585 41472 :=
  splitThree (r:=21585) (h:=41472) (l03596 L) (l03597 L) (l03598 L)


theorem branch03102 {P : Nat → Prop} (L : Laws P) : AtRow P 35409 41472 :=
  splitThree (r:=35409) (h:=41472) (l03608 L) (l03609 L) (l03610 L)


theorem branch03103 {P : Nat → Prop} (L : Laws P) : AtRow P 7761 13824 :=
  splitThree (r:=7761) (h:=13824) (branch03100 L) (branch03101 L) (branch03102 L)


theorem branch03104 {P : Nat → Prop} (L : Laws P) : AtRow P 849 6912 :=
  splitTwo (r:=849) (h:=6912) (branch03099 L) (branch03103 L)


theorem branch03105 {P : Nat → Prop} (L : Laws P) : AtRow P 4305 41472 :=
  splitThree (r:=4305) (h:=41472) (l03602 L) (l03603 L) (l03604 L)


theorem branch03106 {P : Nat → Prop} (L : Laws P) : AtRow P 18129 41472 :=
  splitThree (r:=18129) (h:=41472) (l03617 L) (l03618 L) (l03619 L)


theorem branch03107 {P : Nat → Prop} (L : Laws P) : AtRow P 31953 41472 :=
  splitThree (r:=31953) (h:=41472) (l03599 L) (l03600 L) (l03601 L)


theorem branch03108 {P : Nat → Prop} (L : Laws P) : AtRow P 4305 13824 :=
  splitThree (r:=4305) (h:=13824) (branch03105 L) (branch03106 L) (branch03107 L)


theorem branch03109 {P : Nat → Prop} (L : Laws P) : AtRow P 11217 13824 :=
  splitThree (r:=11217) (h:=13824) (l01017 L) (l01018 L) (l01019 L)


theorem branch03110 {P : Nat → Prop} (L : Laws P) : AtRow P 4305 6912 :=
  splitTwo (r:=4305) (h:=6912) (branch03108 L) (branch03109 L)


theorem branch03111 {P : Nat → Prop} (L : Laws P) : AtRow P 849 3456 :=
  splitTwo (r:=849) (h:=3456) (branch03104 L) (branch03110 L)


theorem branch03112 {P : Nat → Prop} (L : Laws P) : AtRow P 22737 41472 :=
  splitThree (r:=22737) (h:=41472) (l03550 L) (l03551 L) (l03552 L)


theorem branch03113 {P : Nat → Prop} (L : Laws P) : AtRow P 2001 20736 :=
  splitTwo (r:=2001) (h:=20736) (l01013 L) (branch03112 L)


theorem branch03114 {P : Nat → Prop} (L : Laws P) : AtRow P 12369 41472 :=
  splitThree (r:=12369) (h:=41472) (l03553 L) (l03554 L) (l03555 L)


theorem branch03115 {P : Nat → Prop} (L : Laws P) : AtRow P 33105 41472 :=
  splitThree (r:=33105) (h:=41472) (l03556 L) (l03557 L) (l03558 L)


theorem branch03116 {P : Nat → Prop} (L : Laws P) : AtRow P 12369 20736 :=
  splitTwo (r:=12369) (h:=20736) (branch03114 L) (branch03115 L)


theorem branch03117 {P : Nat → Prop} (L : Laws P) : AtRow P 2001 10368 :=
  splitTwo (r:=2001) (h:=10368) (branch03113 L) (branch03116 L)


theorem branch03118 {P : Nat → Prop} (L : Laws P) : AtRow P 8913 41472 :=
  splitThree (r:=8913) (h:=41472) (l03559 L) (l03560 L) (l03561 L)


theorem branch03119 {P : Nat → Prop} (L : Laws P) : AtRow P 8913 20736 :=
  splitTwo (r:=8913) (h:=20736) (branch03118 L) (l01014 L)


theorem branch03120 {P : Nat → Prop} (L : Laws P) : AtRow P 19281 41472 :=
  splitThree (r:=19281) (h:=41472) (l03562 L) (l03563 L) (l03564 L)


theorem branch03121 {P : Nat → Prop} (L : Laws P) : AtRow P 40017 41472 :=
  splitThree (r:=40017) (h:=41472) (l03565 L) (l03566 L) (l03567 L)


theorem branch03122 {P : Nat → Prop} (L : Laws P) : AtRow P 19281 20736 :=
  splitTwo (r:=19281) (h:=20736) (branch03120 L) (branch03121 L)


theorem branch03123 {P : Nat → Prop} (L : Laws P) : AtRow P 8913 10368 :=
  splitTwo (r:=8913) (h:=10368) (branch03119 L) (branch03122 L)


theorem branch03124 {P : Nat → Prop} (L : Laws P) : AtRow P 2001 3456 :=
  splitThree (r:=2001) (h:=3456) (branch03117 L) (l00246 L) (branch03123 L)


theorem branch03125 {P : Nat → Prop} (L : Laws P) : AtRow P 27345 41472 :=
  splitThree (r:=27345) (h:=41472) (l01408 L) (l03578 L) (l03579 L)


theorem branch03126 {P : Nat → Prop} (L : Laws P) : AtRow P 6609 20736 :=
  splitTwo (r:=6609) (h:=20736) (l01015 L) (branch03125 L)


theorem branch03127 {P : Nat → Prop} (L : Laws P) : AtRow P 16977 41472 :=
  splitThree (r:=16977) (h:=41472) (l03580 L) (l01409 L) (l03581 L)


theorem branch03128 {P : Nat → Prop} (L : Laws P) : AtRow P 37713 41472 :=
  splitThree (r:=37713) (h:=41472) (l03582 L) (l03583 L) (l01410 L)


theorem branch03129 {P : Nat → Prop} (L : Laws P) : AtRow P 16977 20736 :=
  splitTwo (r:=16977) (h:=20736) (branch03127 L) (branch03128 L)


theorem branch03130 {P : Nat → Prop} (L : Laws P) : AtRow P 6609 10368 :=
  splitTwo (r:=6609) (h:=10368) (branch03126 L) (branch03129 L)


theorem branch03131 {P : Nat → Prop} (L : Laws P) : AtRow P 10065 41472 :=
  splitThree (r:=10065) (h:=41472) (l03584 L) (l03585 L) (l03586 L)


theorem branch03132 {P : Nat → Prop} (L : Laws P) : AtRow P 30801 41472 :=
  splitThree (r:=30801) (h:=41472) (l03587 L) (l03588 L) (l03589 L)


theorem branch03133 {P : Nat → Prop} (L : Laws P) : AtRow P 10065 20736 :=
  splitTwo (r:=10065) (h:=20736) (branch03131 L) (branch03132 L)


theorem branch03134 {P : Nat → Prop} (L : Laws P) : AtRow P 41169 41472 :=
  splitThree (r:=41169) (h:=41472) (l03590 L) (l03591 L) (l03592 L)


theorem branch03135 {P : Nat → Prop} (L : Laws P) : AtRow P 20433 20736 :=
  splitTwo (r:=20433) (h:=20736) (l01016 L) (branch03134 L)


theorem branch03136 {P : Nat → Prop} (L : Laws P) : AtRow P 10065 10368 :=
  splitTwo (r:=10065) (h:=10368) (branch03133 L) (branch03135 L)


theorem branch03137 {P : Nat → Prop} (L : Laws P) : AtRow P 3153 3456 :=
  splitThree (r:=3153) (h:=3456) (l00248 L) (branch03130 L) (branch03136 L)


theorem branch03138 {P : Nat → Prop} (L : Laws P) : AtRow P 849 1152 :=
  splitThree (r:=849) (h:=1152) (branch03111 L) (branch03124 L) (branch03137 L)


theorem branch03139 {P : Nat → Prop} (L : Laws P) : AtRow P 81 384 :=
  splitThree (r:=81) (h:=384) (branch03052 L) (branch03095 L) (branch03138 L)


theorem branch03140 {P : Nat → Prop} (L : Laws P) : AtRow P 14097 41472 :=
  splitThree (r:=14097) (h:=41472) (l07611 L) (l07612 L) (l03542 L)


theorem branch03141 {P : Nat → Prop} (L : Laws P) : AtRow P 34833 41472 :=
  splitThree (r:=34833) (h:=41472) (l03543 L) (l03544 L) (l03545 L)


theorem branch03142 {P : Nat → Prop} (L : Laws P) : AtRow P 14097 20736 :=
  splitTwo (r:=14097) (h:=20736) (branch03140 L) (branch03141 L)


theorem branch03143 {P : Nat → Prop} (L : Laws P) : AtRow P 3729 10368 :=
  splitTwo (r:=3729) (h:=10368) (l00538 L) (branch03142 L)


theorem branch03144 {P : Nat → Prop} (L : Laws P) : AtRow P 7185 41472 :=
  splitThree (r:=7185) (h:=41472) (l03546 L) (l03547 L) (l03548 L)


theorem branch03145 {P : Nat → Prop} (L : Laws P) : AtRow P 27921 124416 :=
  splitTwo (r:=27921) (h:=124416) (l09530 L) (l09531 L)


theorem branch03146 {P : Nat → Prop} (L : Laws P) : AtRow P 110865 124416 :=
  splitTwo (r:=110865) (h:=124416) (l09532 L) (l09533 L)


theorem branch03147 {P : Nat → Prop} (L : Laws P) : AtRow P 27921 41472 :=
  splitThree (r:=27921) (h:=41472) (branch03145 L) (l03549 L) (branch03146 L)


theorem branch03148 {P : Nat → Prop} (L : Laws P) : AtRow P 7185 20736 :=
  splitTwo (r:=7185) (h:=20736) (branch03144 L) (branch03147 L)


theorem branch03149 {P : Nat → Prop} (L : Laws P) : AtRow P 7185 10368 :=
  splitTwo (r:=7185) (h:=10368) (branch03148 L) (l00539 L)


theorem branch03150 {P : Nat → Prop} (L : Laws P) : AtRow P 273 3456 :=
  splitThree (r:=273) (h:=3456) (l00245 L) (branch03143 L) (branch03149 L)


theorem branch03151 {P : Nat → Prop} (L : Laws P) : AtRow P 11793 41472 :=
  splitThree (r:=11793) (h:=41472) (l01406 L) (l03568 L) (l03569 L)


theorem branch03152 {P : Nat → Prop} (L : Laws P) : AtRow P 32529 41472 :=
  splitThree (r:=32529) (h:=41472) (l03570 L) (l01407 L) (l03571 L)


theorem branch03153 {P : Nat → Prop} (L : Laws P) : AtRow P 11793 20736 :=
  splitTwo (r:=11793) (h:=20736) (branch03151 L) (branch03152 L)


theorem branch03154 {P : Nat → Prop} (L : Laws P) : AtRow P 1425 10368 :=
  splitTwo (r:=1425) (h:=10368) (l00540 L) (branch03153 L)


theorem branch03155 {P : Nat → Prop} (L : Laws P) : AtRow P 4881 41472 :=
  splitThree (r:=4881) (h:=41472) (l03572 L) (l03573 L) (l03574 L)


theorem branch03156 {P : Nat → Prop} (L : Laws P) : AtRow P 25617 41472 :=
  splitThree (r:=25617) (h:=41472) (l03575 L) (l03576 L) (l03577 L)


theorem branch03157 {P : Nat → Prop} (L : Laws P) : AtRow P 4881 20736 :=
  splitTwo (r:=4881) (h:=20736) (branch03155 L) (branch03156 L)


theorem branch03158 {P : Nat → Prop} (L : Laws P) : AtRow P 4881 10368 :=
  splitTwo (r:=4881) (h:=10368) (branch03157 L) (l00541 L)


theorem branch03159 {P : Nat → Prop} (L : Laws P) : AtRow P 1425 3456 :=
  splitThree (r:=1425) (h:=3456) (branch03154 L) (branch03158 L) (l00247 L)


theorem branch03160 {P : Nat → Prop} (L : Laws P) : AtRow P 2577 41472 :=
  splitThree (r:=2577) (h:=41472) (l03620 L) (l03621 L) (l03622 L)


theorem branch03161 {P : Nat → Prop} (L : Laws P) : AtRow P 16401 41472 :=
  splitThree (r:=16401) (h:=41472) (l03626 L) (l03627 L) (l03628 L)


theorem branch03162 {P : Nat → Prop} (L : Laws P) : AtRow P 30225 41472 :=
  splitThree (r:=30225) (h:=41472) (l03635 L) (l03636 L) (l03637 L)


theorem branch03163 {P : Nat → Prop} (L : Laws P) : AtRow P 2577 13824 :=
  splitThree (r:=2577) (h:=13824) (branch03160 L) (branch03161 L) (branch03162 L)


theorem branch03164 {P : Nat → Prop} (L : Laws P) : AtRow P 9489 41472 :=
  splitThree (r:=9489) (h:=41472) (l03632 L) (l03633 L) (l03634 L)


theorem branch03165 {P : Nat → Prop} (L : Laws P) : AtRow P 23313 41472 :=
  splitThree (r:=23313) (h:=41472) (l03623 L) (l03624 L) (l03625 L)


theorem branch03166 {P : Nat → Prop} (L : Laws P) : AtRow P 37137 41472 :=
  splitThree (r:=37137) (h:=41472) (l03629 L) (l03630 L) (l03631 L)


theorem branch03167 {P : Nat → Prop} (L : Laws P) : AtRow P 9489 13824 :=
  splitThree (r:=9489) (h:=13824) (branch03164 L) (branch03165 L) (branch03166 L)


theorem branch03168 {P : Nat → Prop} (L : Laws P) : AtRow P 2577 6912 :=
  splitTwo (r:=2577) (h:=6912) (branch03163 L) (branch03167 L)


theorem branch03169 {P : Nat → Prop} (L : Laws P) : AtRow P 6033 6912 :=
  splitThree (r:=6033) (h:=6912) (l00543 L) (l00542 L) (l00544 L)


theorem branch03170 {P : Nat → Prop} (L : Laws P) : AtRow P 2577 3456 :=
  splitTwo (r:=2577) (h:=3456) (branch03168 L) (branch03169 L)


theorem branch03171 {P : Nat → Prop} (L : Laws P) : AtRow P 273 1152 :=
  splitThree (r:=273) (h:=1152) (branch03150 L) (branch03159 L) (branch03170 L)


theorem branch03172 {P : Nat → Prop} (L : Laws P) : AtRow P 657 6912 :=
  splitThree (r:=657) (h:=6912) (l00494 L) (l00496 L) (l00495 L)


theorem branch03173 {P : Nat → Prop} (L : Laws P) : AtRow P 4113 41472 :=
  splitThree (r:=4113) (h:=41472) (l07445 L) (l07446 L) (l03104 L)


theorem branch03174 {P : Nat → Prop} (L : Laws P) : AtRow P 17937 41472 :=
  splitThree (r:=17937) (h:=41472) (l03106 L) (l03107 L) (l03108 L)


theorem branch03175 {P : Nat → Prop} (L : Laws P) : AtRow P 31761 41472 :=
  splitThree (r:=31761) (h:=41472) (l07443 L) (l07444 L) (l03103 L)


theorem branch03176 {P : Nat → Prop} (L : Laws P) : AtRow P 4113 13824 :=
  splitThree (r:=4113) (h:=13824) (branch03173 L) (branch03174 L) (branch03175 L)


theorem branch03177 {P : Nat → Prop} (L : Laws P) : AtRow P 11025 124416 :=
  splitTwo (r:=11025) (h:=124416) (l09484 L) (l09485 L)


theorem branch03178 {P : Nat → Prop} (L : Laws P) : AtRow P 11025 41472 :=
  splitThree (r:=11025) (h:=41472) (branch03177 L) (l03102 L) (l07442 L)


theorem branch03179 {P : Nat → Prop} (L : Laws P) : AtRow P 107793 124416 :=
  splitTwo (r:=107793) (h:=124416) (l09486 L) (l09487 L)


theorem branch03180 {P : Nat → Prop} (L : Laws P) : AtRow P 24849 41472 :=
  splitThree (r:=24849) (h:=41472) (l03105 L) (l07447 L) (branch03179 L)


theorem branch03181 {P : Nat → Prop} (L : Laws P) : AtRow P 38673 41472 :=
  splitThree (r:=38673) (h:=41472) (l03109 L) (l03110 L) (l03111 L)


theorem branch03182 {P : Nat → Prop} (L : Laws P) : AtRow P 11025 13824 :=
  splitThree (r:=11025) (h:=13824) (branch03178 L) (branch03180 L) (branch03181 L)


theorem branch03183 {P : Nat → Prop} (L : Laws P) : AtRow P 4113 6912 :=
  splitTwo (r:=4113) (h:=6912) (branch03176 L) (branch03182 L)


theorem branch03184 {P : Nat → Prop} (L : Laws P) : AtRow P 657 3456 :=
  splitTwo (r:=657) (h:=3456) (branch03172 L) (branch03183 L)


theorem branch03185 {P : Nat → Prop} (L : Laws P) : AtRow P 57105 124416 :=
  splitTwo (r:=57105) (h:=124416) (l09479 L) (l09480 L)


theorem branch03186 {P : Nat → Prop} (L : Laws P) : AtRow P 15633 41472 :=
  splitThree (r:=15633) (h:=41472) (l03074 L) (branch03185 L) (l07419 L)


theorem branch03187 {P : Nat → Prop} (L : Laws P) : AtRow P 36369 41472 :=
  splitThree (r:=36369) (h:=41472) (l07420 L) (l03075 L) (l07421 L)


theorem branch03188 {P : Nat → Prop} (L : Laws P) : AtRow P 15633 20736 :=
  splitTwo (r:=15633) (h:=20736) (branch03186 L) (branch03187 L)


theorem branch03189 {P : Nat → Prop} (L : Laws P) : AtRow P 5265 10368 :=
  splitTwo (r:=5265) (h:=10368) (l00489 L) (branch03188 L)


theorem branch03190 {P : Nat → Prop} (L : Laws P) : AtRow P 8721 41472 :=
  splitThree (r:=8721) (h:=41472) (l03076 L) (l03077 L) (l03078 L)


theorem branch03191 {P : Nat → Prop} (L : Laws P) : AtRow P 29457 41472 :=
  splitThree (r:=29457) (h:=41472) (l03079 L) (l03080 L) (l03081 L)


theorem branch03192 {P : Nat → Prop} (L : Laws P) : AtRow P 8721 20736 :=
  splitTwo (r:=8721) (h:=20736) (branch03190 L) (branch03191 L)


theorem branch03193 {P : Nat → Prop} (L : Laws P) : AtRow P 8721 10368 :=
  splitTwo (r:=8721) (h:=10368) (branch03192 L) (l00490 L)


theorem branch03194 {P : Nat → Prop} (L : Laws P) : AtRow P 1809 3456 :=
  splitThree (r:=1809) (h:=3456) (l00233 L) (branch03189 L) (branch03193 L)


theorem branch03195 {P : Nat → Prop} (L : Laws P) : AtRow P 2961 6912 :=
  splitThree (r:=2961) (h:=6912) (l00491 L) (l00493 L) (l00492 L)


theorem branch03196 {P : Nat → Prop} (L : Laws P) : AtRow P 6417 41472 :=
  splitThree (r:=6417) (h:=41472) (l07436 L) (l03097 L) (l07437 L)


theorem branch03197 {P : Nat → Prop} (L : Laws P) : AtRow P 20241 41472 :=
  splitThree (r:=20241) (h:=41472) (l07438 L) (l07439 L) (l03100 L)


theorem branch03198 {P : Nat → Prop} (L : Laws P) : AtRow P 75537 124416 :=
  splitTwo (r:=75537) (h:=124416) (l09481 L) (l09482 L)


theorem branch03199 {P : Nat → Prop} (L : Laws P) : AtRow P 34065 41472 :=
  splitThree (r:=34065) (h:=41472) (l01366 L) (branch03198 L) (l07435 L)


theorem branch03200 {P : Nat → Prop} (L : Laws P) : AtRow P 6417 13824 :=
  splitThree (r:=6417) (h:=13824) (branch03196 L) (branch03197 L) (branch03199 L)


theorem branch03201 {P : Nat → Prop} (L : Laws P) : AtRow P 13329 41472 :=
  splitThree (r:=13329) (h:=41472) (l07433 L) (l07434 L) (l01365 L)


theorem branch03202 {P : Nat → Prop} (L : Laws P) : AtRow P 151569 1492992 :=
  splitThree (r:=151569) (h:=1492992) (l11628 L) (l11629 L) (l11630 L)


theorem branch03203 {P : Nat → Prop} (L : Laws P) : AtRow P 898065 1492992 :=
  splitThree (r:=898065) (h:=1492992) (l11631 L) (l11632 L) (l11633 L)


theorem branch03204 {P : Nat → Prop} (L : Laws P) : AtRow P 151569 746496 :=
  splitTwo (r:=151569) (h:=746496) (branch03202 L) (branch03203 L)


theorem branch03205 {P : Nat → Prop} (L : Laws P) : AtRow P 151569 248832 :=
  splitThree (r:=151569) (h:=248832) (branch03204 L) (l10224 L) (l10932 L)


theorem branch03206 {P : Nat → Prop} (L : Laws P) : AtRow P 27153 124416 :=
  splitTwo (r:=27153) (h:=124416) (l09483 L) (branch03205 L)


theorem branch03207 {P : Nat → Prop} (L : Laws P) : AtRow P 27153 41472 :=
  splitThree (r:=27153) (h:=41472) (branch03206 L) (l03098 L) (l03099 L)


theorem branch03208 {P : Nat → Prop} (L : Laws P) : AtRow P 40977 41472 :=
  splitThree (r:=40977) (h:=41472) (l03101 L) (l07440 L) (l07441 L)


theorem branch03209 {P : Nat → Prop} (L : Laws P) : AtRow P 13329 13824 :=
  splitThree (r:=13329) (h:=13824) (branch03201 L) (branch03207 L) (branch03208 L)


theorem branch03210 {P : Nat → Prop} (L : Laws P) : AtRow P 6417 6912 :=
  splitTwo (r:=6417) (h:=6912) (branch03200 L) (branch03209 L)


theorem branch03211 {P : Nat → Prop} (L : Laws P) : AtRow P 2961 3456 :=
  splitTwo (r:=2961) (h:=3456) (branch03195 L) (branch03210 L)


theorem branch03212 {P : Nat → Prop} (L : Laws P) : AtRow P 657 1152 :=
  splitThree (r:=657) (h:=1152) (branch03184 L) (branch03194 L) (branch03211 L)


theorem branch03213 {P : Nat → Prop} (L : Laws P) : AtRow P 1041 41472 :=
  splitThree (r:=1041) (h:=41472) (l07451 L) (l07452 L) (l03134 L)


theorem branch03214 {P : Nat → Prop} (L : Laws P) : AtRow P 14865 41472 :=
  splitThree (r:=14865) (h:=41472) (l03135 L) (l01367 L) (l07453 L)


theorem branch03215 {P : Nat → Prop} (L : Laws P) : AtRow P 28689 41472 :=
  splitThree (r:=28689) (h:=41472) (l03136 L) (l07454 L) (l07455 L)


theorem branch03216 {P : Nat → Prop} (L : Laws P) : AtRow P 1041 13824 :=
  splitThree (r:=1041) (h:=13824) (branch03213 L) (branch03214 L) (branch03215 L)


theorem branch03217 {P : Nat → Prop} (L : Laws P) : AtRow P 7953 13824 :=
  splitThree (r:=7953) (h:=13824) (l00953 L) (l00951 L) (l00952 L)


theorem branch03218 {P : Nat → Prop} (L : Laws P) : AtRow P 1041 6912 :=
  splitTwo (r:=1041) (h:=6912) (branch03216 L) (branch03217 L)


theorem branch03219 {P : Nat → Prop} (L : Laws P) : AtRow P 4497 6912 :=
  splitThree (r:=4497) (h:=6912) (l00498 L) (l00497 L) (l00499 L)


theorem branch03220 {P : Nat → Prop} (L : Laws P) : AtRow P 1041 3456 :=
  splitTwo (r:=1041) (h:=3456) (branch03218 L) (branch03219 L)


theorem branch03221 {P : Nat → Prop} (L : Laws P) : AtRow P 74769 248832 :=
  splitThree (r:=74769) (h:=248832) (l10230 L) (l10231 L) (l10232 L)


theorem branch03222 {P : Nat → Prop} (L : Laws P) : AtRow P 74769 124416 :=
  splitTwo (r:=74769) (h:=124416) (branch03221 L) (l09490 L)


theorem branch03223 {P : Nat → Prop} (L : Laws P) : AtRow P 1235985 1492992 :=
  splitThree (r:=1235985) (h:=1492992) (l11634 L) (l11635 L) (l11636 L)


theorem branch03224 {P : Nat → Prop} (L : Laws P) : AtRow P 489489 746496 :=
  splitTwo (r:=489489) (h:=746496) (l11225 L) (branch03223 L)


theorem branch03225 {P : Nat → Prop} (L : Laws P) : AtRow P 29105169 53747712 :=
  splitTwo (r:=29105169) (h:=53747712) (l12129 L) (l12130 L)


theorem branch03226 {P : Nat → Prop} (L : Laws P) : AtRow P 2231313 26873856 :=
  splitTwo (r:=2231313) (h:=26873856) (l12083 L) (branch03225 L)


theorem branch03227 {P : Nat → Prop} (L : Laws P) : AtRow P 2231313 8957952 :=
  splitThree (r:=2231313) (h:=8957952) (branch03226 L) (l11998 L) (l11999 L)


theorem branch03228 {P : Nat → Prop} (L : Laws P) : AtRow P 15668241 26873856 :=
  splitTwo (r:=15668241) (h:=26873856) (l12084 L) (l12085 L)


theorem branch03229 {P : Nat → Prop} (L : Laws P) : AtRow P 6710289 8957952 :=
  splitThree (r:=6710289) (h:=8957952) (l12000 L) (branch03228 L) (l12001 L)


theorem branch03230 {P : Nat → Prop} (L : Laws P) : AtRow P 2231313 4478976 :=
  splitTwo (r:=2231313) (h:=4478976) (branch03227 L) (branch03229 L)


theorem branch03231 {P : Nat → Prop} (L : Laws P) : AtRow P 738321 1492992 :=
  splitThree (r:=738321) (h:=1492992) (l11637 L) (branch03230 L) (l11856 L)


theorem branch03232 {P : Nat → Prop} (L : Laws P) : AtRow P 738321 746496 :=
  splitTwo (r:=738321) (h:=746496) (branch03231 L) (l11226 L)


theorem branch03233 {P : Nat → Prop} (L : Laws P) : AtRow P 240657 248832 :=
  splitThree (r:=240657) (h:=248832) (l10233 L) (branch03224 L) (branch03232 L)


theorem branch03234 {P : Nat → Prop} (L : Laws P) : AtRow P 116241 124416 :=
  splitTwo (r:=116241) (h:=124416) (l09491 L) (branch03233 L)


theorem branch03235 {P : Nat → Prop} (L : Laws P) : AtRow P 33297 41472 :=
  splitThree (r:=33297) (h:=41472) (l03148 L) (branch03222 L) (branch03234 L)


theorem branch03236 {P : Nat → Prop} (L : Laws P) : AtRow P 12561 20736 :=
  splitTwo (r:=12561) (h:=20736) (l00959 L) (branch03235 L)


theorem branch03237 {P : Nat → Prop} (L : Laws P) : AtRow P 2193 10368 :=
  splitTwo (r:=2193) (h:=10368) (l00502 L) (branch03236 L)


theorem branch03238 {P : Nat → Prop} (L : Laws P) : AtRow P 19473 41472 :=
  splitThree (r:=19473) (h:=41472) (l07477 L) (l07478 L) (l07479 L)


theorem branch03239 {P : Nat → Prop} (L : Laws P) : AtRow P 19473 20736 :=
  splitTwo (r:=19473) (h:=20736) (branch03238 L) (l00960 L)


theorem branch03240 {P : Nat → Prop} (L : Laws P) : AtRow P 9105 10368 :=
  splitTwo (r:=9105) (h:=10368) (l00503 L) (branch03239 L)


theorem branch03241 {P : Nat → Prop} (L : Laws P) : AtRow P 2193 3456 :=
  splitThree (r:=2193) (h:=3456) (branch03237 L) (l00235 L) (branch03240 L)


theorem branch03242 {P : Nat → Prop} (L : Laws P) : AtRow P 3345 13824 :=
  splitThree (r:=3345) (h:=13824) (l00964 L) (l00965 L) (l00966 L)


theorem branch03243 {P : Nat → Prop} (L : Laws P) : AtRow P 10257 41472 :=
  splitThree (r:=10257) (h:=41472) (l07496 L) (l07497 L) (l01372 L)


theorem branch03244 {P : Nat → Prop} (L : Laws P) : AtRow P 24081 41472 :=
  splitThree (r:=24081) (h:=41472) (l07493 L) (l03159 L) (l07494 L)


theorem branch03245 {P : Nat → Prop} (L : Laws P) : AtRow P 37905 1492992 :=
  splitThree (r:=37905) (h:=1492992) (l11638 L) (l11639 L) (l11640 L)


theorem branch03246 {P : Nat → Prop} (L : Laws P) : AtRow P 784401 1492992 :=
  splitThree (r:=784401) (h:=1492992) (l11641 L) (l11642 L) (l11643 L)


theorem branch03247 {P : Nat → Prop} (L : Laws P) : AtRow P 37905 746496 :=
  splitTwo (r:=37905) (h:=746496) (branch03245 L) (branch03246 L)


theorem branch03248 {P : Nat → Prop} (L : Laws P) : AtRow P 286737 1492992 :=
  splitThree (r:=286737) (h:=1492992) (l11644 L) (l11645 L) (l11646 L)


theorem branch03249 {P : Nat → Prop} (L : Laws P) : AtRow P 1033233 1492992 :=
  splitThree (r:=1033233) (h:=1492992) (l11647 L) (l11648 L) (l11649 L)


theorem branch03250 {P : Nat → Prop} (L : Laws P) : AtRow P 286737 746496 :=
  splitTwo (r:=286737) (h:=746496) (branch03248 L) (branch03249 L)


theorem branch03251 {P : Nat → Prop} (L : Laws P) : AtRow P 37905 248832 :=
  splitThree (r:=37905) (h:=248832) (branch03247 L) (branch03250 L) (l10240 L)


theorem branch03252 {P : Nat → Prop} (L : Laws P) : AtRow P 1157649 1492992 :=
  splitThree (r:=1157649) (h:=1492992) (l11650 L) (l11651 L) (l11652 L)


theorem branch03253 {P : Nat → Prop} (L : Laws P) : AtRow P 411153 746496 :=
  splitTwo (r:=411153) (h:=746496) (l11227 L) (branch03252 L)


theorem branch03254 {P : Nat → Prop} (L : Laws P) : AtRow P 659985 1492992 :=
  splitThree (r:=659985) (h:=1492992) (l11653 L) (l11654 L) (l11655 L)


theorem branch03255 {P : Nat → Prop} (L : Laws P) : AtRow P 659985 746496 :=
  splitTwo (r:=659985) (h:=746496) (branch03254 L) (l11228 L)


theorem branch03256 {P : Nat → Prop} (L : Laws P) : AtRow P 162321 248832 :=
  splitThree (r:=162321) (h:=248832) (l10241 L) (branch03253 L) (branch03255 L)


theorem branch03257 {P : Nat → Prop} (L : Laws P) : AtRow P 37905 124416 :=
  splitTwo (r:=37905) (h:=124416) (branch03251 L) (branch03256 L)


theorem branch03258 {P : Nat → Prop} (L : Laws P) : AtRow P 79377 248832 :=
  splitThree (r:=79377) (h:=248832) (l10242 L) (l10243 L) (l10244 L)


theorem branch03259 {P : Nat → Prop} (L : Laws P) : AtRow P 203793 248832 :=
  splitThree (r:=203793) (h:=248832) (l10245 L) (l10246 L) (l10247 L)


theorem branch03260 {P : Nat → Prop} (L : Laws P) : AtRow P 79377 124416 :=
  splitTwo (r:=79377) (h:=124416) (branch03258 L) (branch03259 L)


theorem branch03261 {P : Nat → Prop} (L : Laws P) : AtRow P 37905 41472 :=
  splitThree (r:=37905) (h:=41472) (branch03257 L) (branch03260 L) (l07495 L)


theorem branch03262 {P : Nat → Prop} (L : Laws P) : AtRow P 10257 13824 :=
  splitThree (r:=10257) (h:=13824) (branch03243 L) (branch03244 L) (branch03261 L)


theorem branch03263 {P : Nat → Prop} (L : Laws P) : AtRow P 3345 6912 :=
  splitTwo (r:=3345) (h:=6912) (branch03242 L) (branch03262 L)


theorem branch03264 {P : Nat → Prop} (L : Laws P) : AtRow P 6801 6912 :=
  splitThree (r:=6801) (h:=6912) (l00505 L) (l00504 L) (l00506 L)


theorem branch03265 {P : Nat → Prop} (L : Laws P) : AtRow P 3345 3456 :=
  splitTwo (r:=3345) (h:=3456) (branch03263 L) (branch03264 L)


theorem branch03266 {P : Nat → Prop} (L : Laws P) : AtRow P 1041 1152 :=
  splitThree (r:=1041) (h:=1152) (branch03220 L) (branch03241 L) (branch03265 L)


theorem branch03267 {P : Nat → Prop} (L : Laws P) : AtRow P 273 384 :=
  splitThree (r:=273) (h:=384) (branch03171 L) (branch03212 L) (branch03266 L)


theorem branch03268 {P : Nat → Prop} (L : Laws P) : AtRow P 81 192 :=
  splitTwo (r:=81) (h:=192) (branch03139 L) (branch03267 L)


theorem branch03269 {P : Nat → Prop} (L : Laws P) : AtRow P 177 576 :=
  splitThree (r:=177) (h:=576) (l00078 L) (l00080 L) (l00079 L)


theorem branch03270 {P : Nat → Prop} (L : Laws P) : AtRow P 369 576 :=
  splitThree (r:=369) (h:=576) (l00076 L) (l00075 L) (l00077 L)


theorem branch03271 {P : Nat → Prop} (L : Laws P) : AtRow P 561 576 :=
  splitThree (r:=561) (h:=576) (l00088 L) (l00087 L) (l00089 L)


theorem branch03272 {P : Nat → Prop} (L : Laws P) : AtRow P 177 192 :=
  splitThree (r:=177) (h:=192) (branch03269 L) (branch03270 L) (branch03271 L)


theorem branch03273 {P : Nat → Prop} (L : Laws P) : AtRow P 81 96 :=
  splitTwo (r:=81) (h:=96) (branch03268 L) (branch03272 L)


theorem branch03274 {P : Nat → Prop} (L : Laws P) : AtRow P 33 48 :=
  splitTwo (r:=33) (h:=48) (branch03001 L) (branch03273 L)


theorem branch03275 {P : Nat → Prop} (L : Laws P) : AtRow P 9 24 :=
  splitTwo (r:=9) (h:=24) (branch03000 L) (branch03274 L)


theorem branch03276 {P : Nat → Prop} (L : Laws P) : AtRow P 9 12 :=
  splitTwo (r:=9) (h:=12) (branch03275 L) (l00007 L)


theorem branch03277 {P : Nat → Prop} (L : Laws P) : AtRow P 1 4 :=
  splitThree (r:=1) (h:=4) (branch02516 L) (l00002 L) (branch03276 L)


theorem branch03278 {P : Nat → Prop} (L : Laws P) : AtRow P 3 48 :=
  splitThree (r:=3) (h:=48) (l00013 L) (l00015 L) (l00014 L)


theorem branch03279 {P : Nat → Prop} (L : Laws P) : AtRow P 27 41472 :=
  splitThree (r:=27) (h:=41472) (l03879 L) (l03880 L) (l03881 L)


theorem branch03280 {P : Nat → Prop} (L : Laws P) : AtRow P 13851 41472 :=
  splitThree (r:=13851) (h:=41472) (l03891 L) (l03892 L) (l03893 L)


theorem branch03281 {P : Nat → Prop} (L : Laws P) : AtRow P 27675 41472 :=
  splitThree (r:=27675) (h:=41472) (l03900 L) (l03901 L) (l03902 L)


theorem branch03282 {P : Nat → Prop} (L : Laws P) : AtRow P 27 13824 :=
  splitThree (r:=27) (h:=13824) (branch03279 L) (branch03280 L) (branch03281 L)


theorem branch03283 {P : Nat → Prop} (L : Laws P) : AtRow P 4635 41472 :=
  splitThree (r:=4635) (h:=41472) (l04015 L) (l04016 L) (l04017 L)


theorem branch03284 {P : Nat → Prop} (L : Laws P) : AtRow P 18459 41472 :=
  splitThree (r:=18459) (h:=41472) (l04024 L) (l04025 L) (l04026 L)


theorem branch03285 {P : Nat → Prop} (L : Laws P) : AtRow P 32283 41472 :=
  splitThree (r:=32283) (h:=41472) (l04012 L) (l04013 L) (l04014 L)


theorem branch03286 {P : Nat → Prop} (L : Laws P) : AtRow P 4635 13824 :=
  splitThree (r:=4635) (h:=13824) (branch03283 L) (branch03284 L) (branch03285 L)


theorem branch03287 {P : Nat → Prop} (L : Laws P) : AtRow P 9243 41472 :=
  splitThree (r:=9243) (h:=41472) (l04048 L) (l04049 L) (l04050 L)


theorem branch03288 {P : Nat → Prop} (L : Laws P) : AtRow P 23067 41472 :=
  splitThree (r:=23067) (h:=41472) (l04033 L) (l04034 L) (l04035 L)


theorem branch03289 {P : Nat → Prop} (L : Laws P) : AtRow P 36891 41472 :=
  splitThree (r:=36891) (h:=41472) (l04045 L) (l04046 L) (l04047 L)


theorem branch03290 {P : Nat → Prop} (L : Laws P) : AtRow P 9243 13824 :=
  splitThree (r:=9243) (h:=13824) (branch03287 L) (branch03288 L) (branch03289 L)


theorem branch03291 {P : Nat → Prop} (L : Laws P) : AtRow P 27 4608 :=
  splitThree (r:=27) (h:=4608) (branch03282 L) (branch03286 L) (branch03290 L)


theorem branch03292 {P : Nat → Prop} (L : Laws P) : AtRow P 2331 41472 :=
  splitThree (r:=2331) (h:=41472) (l04030 L) (l04031 L) (l04032 L)


theorem branch03293 {P : Nat → Prop} (L : Laws P) : AtRow P 16155 41472 :=
  splitThree (r:=16155) (h:=41472) (l04042 L) (l04043 L) (l04044 L)


theorem branch03294 {P : Nat → Prop} (L : Laws P) : AtRow P 29979 41472 :=
  splitThree (r:=29979) (h:=41472) (l04051 L) (l04052 L) (l04053 L)


theorem branch03295 {P : Nat → Prop} (L : Laws P) : AtRow P 2331 13824 :=
  splitThree (r:=2331) (h:=13824) (branch03292 L) (branch03293 L) (branch03294 L)


theorem branch03296 {P : Nat → Prop} (L : Laws P) : AtRow P 6939 41472 :=
  splitThree (r:=6939) (h:=41472) (l03897 L) (l03898 L) (l03899 L)


theorem branch03297 {P : Nat → Prop} (L : Laws P) : AtRow P 20763 41472 :=
  splitThree (r:=20763) (h:=41472) (l03882 L) (l03883 L) (l03884 L)


theorem branch03298 {P : Nat → Prop} (L : Laws P) : AtRow P 34587 41472 :=
  splitThree (r:=34587) (h:=41472) (l03894 L) (l03895 L) (l03896 L)


theorem branch03299 {P : Nat → Prop} (L : Laws P) : AtRow P 6939 13824 :=
  splitThree (r:=6939) (h:=13824) (branch03296 L) (branch03297 L) (branch03298 L)


theorem branch03300 {P : Nat → Prop} (L : Laws P) : AtRow P 11547 41472 :=
  splitThree (r:=11547) (h:=41472) (l04009 L) (l04010 L) (l04011 L)


theorem branch03301 {P : Nat → Prop} (L : Laws P) : AtRow P 25371 41472 :=
  splitThree (r:=25371) (h:=41472) (l04018 L) (l04019 L) (l04020 L)


theorem branch03302 {P : Nat → Prop} (L : Laws P) : AtRow P 39195 41472 :=
  splitThree (r:=39195) (h:=41472) (l04027 L) (l04028 L) (l04029 L)


theorem branch03303 {P : Nat → Prop} (L : Laws P) : AtRow P 11547 13824 :=
  splitThree (r:=11547) (h:=13824) (branch03300 L) (branch03301 L) (branch03302 L)


theorem branch03304 {P : Nat → Prop} (L : Laws P) : AtRow P 2331 4608 :=
  splitThree (r:=2331) (h:=4608) (branch03295 L) (branch03299 L) (branch03303 L)


theorem branch03305 {P : Nat → Prop} (L : Laws P) : AtRow P 27 2304 :=
  splitTwo (r:=27) (h:=2304) (branch03291 L) (branch03304 L)


theorem branch03306 {P : Nat → Prop} (L : Laws P) : AtRow P 1179 41472 :=
  splitThree (r:=1179) (h:=41472) (l04006 L) (l04007 L) (l04008 L)


theorem branch03307 {P : Nat → Prop} (L : Laws P) : AtRow P 28827 41472 :=
  splitThree (r:=28827) (h:=41472) (l04021 L) (l04022 L) (l04023 L)


theorem branch03308 {P : Nat → Prop} (L : Laws P) : AtRow P 1179 13824 :=
  splitThree (r:=1179) (h:=13824) (branch03306 L) (l01040 L) (branch03307 L)


theorem branch03309 {P : Nat → Prop} (L : Laws P) : AtRow P 5787 41472 :=
  splitThree (r:=5787) (h:=41472) (l04039 L) (l04040 L) (l04041 L)


theorem branch03310 {P : Nat → Prop} (L : Laws P) : AtRow P 19611 41472 :=
  splitThree (r:=19611) (h:=41472) (l04054 L) (l04055 L) (l04056 L)


theorem branch03311 {P : Nat → Prop} (L : Laws P) : AtRow P 33435 41472 :=
  splitThree (r:=33435) (h:=41472) (l04036 L) (l04037 L) (l04038 L)


theorem branch03312 {P : Nat → Prop} (L : Laws P) : AtRow P 5787 13824 :=
  splitThree (r:=5787) (h:=13824) (branch03309 L) (branch03310 L) (branch03311 L)


theorem branch03313 {P : Nat → Prop} (L : Laws P) : AtRow P 10395 41472 :=
  splitThree (r:=10395) (h:=41472) (l03885 L) (l03886 L) (l03887 L)


theorem branch03314 {P : Nat → Prop} (L : Laws P) : AtRow P 24219 41472 :=
  splitThree (r:=24219) (h:=41472) (l03888 L) (l03889 L) (l03890 L)


theorem branch03315 {P : Nat → Prop} (L : Laws P) : AtRow P 38043 41472 :=
  splitThree (r:=38043) (h:=41472) (l03903 L) (l03904 L) (l03905 L)


theorem branch03316 {P : Nat → Prop} (L : Laws P) : AtRow P 10395 13824 :=
  splitThree (r:=10395) (h:=13824) (branch03313 L) (branch03314 L) (branch03315 L)


theorem branch03317 {P : Nat → Prop} (L : Laws P) : AtRow P 1179 4608 :=
  splitThree (r:=1179) (h:=4608) (branch03308 L) (branch03312 L) (branch03316 L)


theorem branch03318 {P : Nat → Prop} (L : Laws P) : AtRow P 3483 13824 :=
  splitThree (r:=3483) (h:=13824) (l01037 L) (l01038 L) (l01036 L)


theorem branch03319 {P : Nat → Prop} (L : Laws P) : AtRow P 8091 13824 :=
  splitThree (r:=8091) (h:=13824) (l01042 L) (l01039 L) (l01041 L)


theorem branch03320 {P : Nat → Prop} (L : Laws P) : AtRow P 12699 13824 :=
  splitThree (r:=12699) (h:=13824) (l01043 L) (l01044 L) (l01045 L)


theorem branch03321 {P : Nat → Prop} (L : Laws P) : AtRow P 3483 4608 :=
  splitThree (r:=3483) (h:=4608) (branch03318 L) (branch03319 L) (branch03320 L)


theorem branch03322 {P : Nat → Prop} (L : Laws P) : AtRow P 1179 2304 :=
  splitTwo (r:=1179) (h:=2304) (branch03317 L) (branch03321 L)


theorem branch03323 {P : Nat → Prop} (L : Laws P) : AtRow P 27 1152 :=
  splitTwo (r:=27) (h:=1152) (branch03305 L) (branch03322 L)


theorem branch03324 {P : Nat → Prop} (L : Laws P) : AtRow P 21147 41472 :=
  splitThree (r:=21147) (h:=41472) (l04179 L) (l04180 L) (l04181 L)


theorem branch03325 {P : Nat → Prop} (L : Laws P) : AtRow P 411 20736 :=
  splitTwo (r:=411) (h:=20736) (l01058 L) (branch03324 L)


theorem branch03326 {P : Nat → Prop} (L : Laws P) : AtRow P 10779 41472 :=
  splitThree (r:=10779) (h:=41472) (l04182 L) (l04183 L) (l04184 L)


theorem branch03327 {P : Nat → Prop} (L : Laws P) : AtRow P 31515 41472 :=
  splitThree (r:=31515) (h:=41472) (l04185 L) (l04186 L) (l04187 L)


theorem branch03328 {P : Nat → Prop} (L : Laws P) : AtRow P 10779 20736 :=
  splitTwo (r:=10779) (h:=20736) (branch03326 L) (branch03327 L)


theorem branch03329 {P : Nat → Prop} (L : Laws P) : AtRow P 411 10368 :=
  splitTwo (r:=411) (h:=10368) (branch03325 L) (branch03328 L)


theorem branch03330 {P : Nat → Prop} (L : Laws P) : AtRow P 7323 41472 :=
  splitThree (r:=7323) (h:=41472) (l04188 L) (l04189 L) (l04190 L)


theorem branch03331 {P : Nat → Prop} (L : Laws P) : AtRow P 7323 20736 :=
  splitTwo (r:=7323) (h:=20736) (branch03330 L) (l01059 L)


theorem branch03332 {P : Nat → Prop} (L : Laws P) : AtRow P 17691 41472 :=
  splitThree (r:=17691) (h:=41472) (l04191 L) (l04192 L) (l04193 L)


theorem branch03333 {P : Nat → Prop} (L : Laws P) : AtRow P 38427 41472 :=
  splitThree (r:=38427) (h:=41472) (l04194 L) (l04195 L) (l04196 L)


theorem branch03334 {P : Nat → Prop} (L : Laws P) : AtRow P 17691 20736 :=
  splitTwo (r:=17691) (h:=20736) (branch03332 L) (branch03333 L)


theorem branch03335 {P : Nat → Prop} (L : Laws P) : AtRow P 7323 10368 :=
  splitTwo (r:=7323) (h:=10368) (branch03331 L) (branch03334 L)


theorem branch03336 {P : Nat → Prop} (L : Laws P) : AtRow P 411 3456 :=
  splitThree (r:=411) (h:=3456) (branch03329 L) (l00254 L) (branch03335 L)


theorem branch03337 {P : Nat → Prop} (L : Laws P) : AtRow P 1563 41472 :=
  splitThree (r:=1563) (h:=41472) (l04233 L) (l04234 L) (l04235 L)


theorem branch03338 {P : Nat → Prop} (L : Laws P) : AtRow P 15387 41472 :=
  splitThree (r:=15387) (h:=41472) (l04245 L) (l04246 L) (l04247 L)


theorem branch03339 {P : Nat → Prop} (L : Laws P) : AtRow P 29211 41472 :=
  splitThree (r:=29211) (h:=41472) (l04254 L) (l04255 L) (l04256 L)


theorem branch03340 {P : Nat → Prop} (L : Laws P) : AtRow P 1563 13824 :=
  splitThree (r:=1563) (h:=13824) (branch03337 L) (branch03338 L) (branch03339 L)


theorem branch03341 {P : Nat → Prop} (L : Laws P) : AtRow P 8475 41472 :=
  splitThree (r:=8475) (h:=41472) (l04251 L) (l04252 L) (l04253 L)


theorem branch03342 {P : Nat → Prop} (L : Laws P) : AtRow P 22299 41472 :=
  splitThree (r:=22299) (h:=41472) (l04236 L) (l04237 L) (l04238 L)


theorem branch03343 {P : Nat → Prop} (L : Laws P) : AtRow P 36123 41472 :=
  splitThree (r:=36123) (h:=41472) (l04248 L) (l04249 L) (l04250 L)


theorem branch03344 {P : Nat → Prop} (L : Laws P) : AtRow P 8475 13824 :=
  splitThree (r:=8475) (h:=13824) (branch03341 L) (branch03342 L) (branch03343 L)


theorem branch03345 {P : Nat → Prop} (L : Laws P) : AtRow P 1563 6912 :=
  splitTwo (r:=1563) (h:=6912) (branch03340 L) (branch03344 L)


theorem branch03346 {P : Nat → Prop} (L : Laws P) : AtRow P 5019 13824 :=
  splitThree (r:=5019) (h:=13824) (l01063 L) (l01064 L) (l01062 L)


theorem branch03347 {P : Nat → Prop} (L : Laws P) : AtRow P 11931 41472 :=
  splitThree (r:=11931) (h:=41472) (l04239 L) (l04240 L) (l04241 L)


theorem branch03348 {P : Nat → Prop} (L : Laws P) : AtRow P 25755 41472 :=
  splitThree (r:=25755) (h:=41472) (l04242 L) (l04243 L) (l04244 L)


theorem branch03349 {P : Nat → Prop} (L : Laws P) : AtRow P 39579 41472 :=
  splitThree (r:=39579) (h:=41472) (l04257 L) (l04258 L) (l04259 L)


theorem branch03350 {P : Nat → Prop} (L : Laws P) : AtRow P 11931 13824 :=
  splitThree (r:=11931) (h:=13824) (branch03347 L) (branch03348 L) (branch03349 L)


theorem branch03351 {P : Nat → Prop} (L : Laws P) : AtRow P 5019 6912 :=
  splitTwo (r:=5019) (h:=6912) (branch03346 L) (branch03350 L)


theorem branch03352 {P : Nat → Prop} (L : Laws P) : AtRow P 1563 3456 :=
  splitTwo (r:=1563) (h:=3456) (branch03345 L) (branch03351 L)


theorem branch03353 {P : Nat → Prop} (L : Laws P) : AtRow P 2715 41472 :=
  splitThree (r:=2715) (h:=41472) (l04152 L) (l04153 L) (l04154 L)


theorem branch03354 {P : Nat → Prop} (L : Laws P) : AtRow P 16539 41472 :=
  splitThree (r:=16539) (h:=41472) (l04167 L) (l04168 L) (l04169 L)


theorem branch03355 {P : Nat → Prop} (L : Laws P) : AtRow P 30363 41472 :=
  splitThree (r:=30363) (h:=41472) (l04170 L) (l04171 L) (l04172 L)


theorem branch03356 {P : Nat → Prop} (L : Laws P) : AtRow P 2715 13824 :=
  splitThree (r:=2715) (h:=13824) (branch03353 L) (branch03354 L) (branch03355 L)


theorem branch03357 {P : Nat → Prop} (L : Laws P) : AtRow P 9627 13824 :=
  splitThree (r:=9627) (h:=13824) (l01057 L) (l01055 L) (l01056 L)


theorem branch03358 {P : Nat → Prop} (L : Laws P) : AtRow P 2715 6912 :=
  splitTwo (r:=2715) (h:=6912) (branch03356 L) (branch03357 L)


theorem branch03359 {P : Nat → Prop} (L : Laws P) : AtRow P 6171 41472 :=
  splitThree (r:=6171) (h:=41472) (l04161 L) (l04162 L) (l04163 L)


theorem branch03360 {P : Nat → Prop} (L : Laws P) : AtRow P 19995 41472 :=
  splitThree (r:=19995) (h:=41472) (l04173 L) (l04174 L) (l04175 L)


theorem branch03361 {P : Nat → Prop} (L : Laws P) : AtRow P 33819 41472 :=
  splitThree (r:=33819) (h:=41472) (l04158 L) (l04159 L) (l04160 L)


theorem branch03362 {P : Nat → Prop} (L : Laws P) : AtRow P 6171 13824 :=
  splitThree (r:=6171) (h:=13824) (branch03359 L) (branch03360 L) (branch03361 L)


theorem branch03363 {P : Nat → Prop} (L : Laws P) : AtRow P 13083 41472 :=
  splitThree (r:=13083) (h:=41472) (l04155 L) (l04156 L) (l04157 L)


theorem branch03364 {P : Nat → Prop} (L : Laws P) : AtRow P 26907 41472 :=
  splitThree (r:=26907) (h:=41472) (l04164 L) (l04165 L) (l04166 L)


theorem branch03365 {P : Nat → Prop} (L : Laws P) : AtRow P 40731 41472 :=
  splitThree (r:=40731) (h:=41472) (l04176 L) (l04177 L) (l04178 L)


theorem branch03366 {P : Nat → Prop} (L : Laws P) : AtRow P 13083 13824 :=
  splitThree (r:=13083) (h:=13824) (branch03363 L) (branch03364 L) (branch03365 L)


theorem branch03367 {P : Nat → Prop} (L : Laws P) : AtRow P 6171 6912 :=
  splitTwo (r:=6171) (h:=6912) (branch03362 L) (branch03366 L)


theorem branch03368 {P : Nat → Prop} (L : Laws P) : AtRow P 2715 3456 :=
  splitTwo (r:=2715) (h:=3456) (branch03358 L) (branch03367 L)


theorem branch03369 {P : Nat → Prop} (L : Laws P) : AtRow P 411 1152 :=
  splitThree (r:=411) (h:=1152) (branch03336 L) (branch03352 L) (branch03368 L)


theorem branch03370 {P : Nat → Prop} (L : Laws P) : AtRow P 795 41472 :=
  splitThree (r:=795) (h:=41472) (l03803 L) (l03804 L) (l03805 L)


theorem branch03371 {P : Nat → Prop} (L : Laws P) : AtRow P 14619 41472 :=
  splitThree (r:=14619) (h:=41472) (l03815 L) (l03816 L) (l03817 L)


theorem branch03372 {P : Nat → Prop} (L : Laws P) : AtRow P 28443 41472 :=
  splitThree (r:=28443) (h:=41472) (l03824 L) (l03825 L) (l03826 L)


theorem branch03373 {P : Nat → Prop} (L : Laws P) : AtRow P 795 13824 :=
  splitThree (r:=795) (h:=13824) (branch03370 L) (branch03371 L) (branch03372 L)


theorem branch03374 {P : Nat → Prop} (L : Laws P) : AtRow P 7707 41472 :=
  splitThree (r:=7707) (h:=41472) (l03821 L) (l03822 L) (l03823 L)


theorem branch03375 {P : Nat → Prop} (L : Laws P) : AtRow P 21531 41472 :=
  splitThree (r:=21531) (h:=41472) (l03806 L) (l03807 L) (l03808 L)


theorem branch03376 {P : Nat → Prop} (L : Laws P) : AtRow P 35355 41472 :=
  splitThree (r:=35355) (h:=41472) (l03818 L) (l03819 L) (l03820 L)


theorem branch03377 {P : Nat → Prop} (L : Laws P) : AtRow P 7707 13824 :=
  splitThree (r:=7707) (h:=13824) (branch03374 L) (branch03375 L) (branch03376 L)


theorem branch03378 {P : Nat → Prop} (L : Laws P) : AtRow P 795 6912 :=
  splitTwo (r:=795) (h:=6912) (branch03373 L) (branch03377 L)


theorem branch03379 {P : Nat → Prop} (L : Laws P) : AtRow P 4251 41472 :=
  splitThree (r:=4251) (h:=41472) (l03812 L) (l03813 L) (l03814 L)


theorem branch03380 {P : Nat → Prop} (L : Laws P) : AtRow P 18075 41472 :=
  splitThree (r:=18075) (h:=41472) (l03827 L) (l03828 L) (l01438 L)


theorem branch03381 {P : Nat → Prop} (L : Laws P) : AtRow P 31899 41472 :=
  splitThree (r:=31899) (h:=41472) (l03809 L) (l03810 L) (l03811 L)


theorem branch03382 {P : Nat → Prop} (L : Laws P) : AtRow P 4251 13824 :=
  splitThree (r:=4251) (h:=13824) (branch03379 L) (branch03380 L) (branch03381 L)


theorem branch03383 {P : Nat → Prop} (L : Laws P) : AtRow P 11163 13824 :=
  splitThree (r:=11163) (h:=13824) (l01033 L) (l01034 L) (l01035 L)


theorem branch03384 {P : Nat → Prop} (L : Laws P) : AtRow P 4251 6912 :=
  splitTwo (r:=4251) (h:=6912) (branch03382 L) (branch03383 L)


theorem branch03385 {P : Nat → Prop} (L : Laws P) : AtRow P 795 3456 :=
  splitTwo (r:=795) (h:=3456) (branch03378 L) (branch03384 L)


theorem branch03386 {P : Nat → Prop} (L : Laws P) : AtRow P 1947 13824 :=
  splitThree (r:=1947) (h:=13824) (l01028 L) (l01029 L) (l01030 L)


theorem branch03387 {P : Nat → Prop} (L : Laws P) : AtRow P 8859 41472 :=
  splitThree (r:=8859) (h:=41472) (l03699 L) (l03700 L) (l03701 L)


theorem branch03388 {P : Nat → Prop} (L : Laws P) : AtRow P 22683 41472 :=
  splitThree (r:=22683) (h:=41472) (l03682 L) (l03683 L) (l03684 L)


theorem branch03389 {P : Nat → Prop} (L : Laws P) : AtRow P 36507 41472 :=
  splitThree (r:=36507) (h:=41472) (l03696 L) (l03697 L) (l03698 L)


theorem branch03390 {P : Nat → Prop} (L : Laws P) : AtRow P 8859 13824 :=
  splitThree (r:=8859) (h:=13824) (branch03387 L) (branch03388 L) (branch03389 L)


theorem branch03391 {P : Nat → Prop} (L : Laws P) : AtRow P 1947 6912 :=
  splitTwo (r:=1947) (h:=6912) (branch03386 L) (branch03390 L)


theorem branch03392 {P : Nat → Prop} (L : Laws P) : AtRow P 5403 41472 :=
  splitThree (r:=5403) (h:=41472) (l03690 L) (l03691 L) (l03692 L)


theorem branch03393 {P : Nat → Prop} (L : Laws P) : AtRow P 19227 41472 :=
  splitThree (r:=19227) (h:=41472) (l03702 L) (l03703 L) (l03704 L)


theorem branch03394 {P : Nat → Prop} (L : Laws P) : AtRow P 33051 41472 :=
  splitThree (r:=33051) (h:=41472) (l01416 L) (l03688 L) (l03689 L)


theorem branch03395 {P : Nat → Prop} (L : Laws P) : AtRow P 5403 13824 :=
  splitThree (r:=5403) (h:=13824) (branch03392 L) (branch03393 L) (branch03394 L)


theorem branch03396 {P : Nat → Prop} (L : Laws P) : AtRow P 12315 41472 :=
  splitThree (r:=12315) (h:=41472) (l03685 L) (l03686 L) (l03687 L)


theorem branch03397 {P : Nat → Prop} (L : Laws P) : AtRow P 26139 41472 :=
  splitThree (r:=26139) (h:=41472) (l03693 L) (l03694 L) (l03695 L)


theorem branch03398 {P : Nat → Prop} (L : Laws P) : AtRow P 39963 41472 :=
  splitThree (r:=39963) (h:=41472) (l03705 L) (l03706 L) (l03707 L)


theorem branch03399 {P : Nat → Prop} (L : Laws P) : AtRow P 12315 13824 :=
  splitThree (r:=12315) (h:=13824) (branch03396 L) (branch03397 L) (branch03398 L)


theorem branch03400 {P : Nat → Prop} (L : Laws P) : AtRow P 5403 6912 :=
  splitTwo (r:=5403) (h:=6912) (branch03395 L) (branch03399 L)


theorem branch03401 {P : Nat → Prop} (L : Laws P) : AtRow P 1947 3456 :=
  splitTwo (r:=1947) (h:=3456) (branch03391 L) (branch03400 L)


theorem branch03402 {P : Nat → Prop} (L : Laws P) : AtRow P 3099 41472 :=
  splitThree (r:=3099) (h:=41472) (l03789 L) (l03790 L) (l03791 L)


theorem branch03403 {P : Nat → Prop} (L : Laws P) : AtRow P 23835 41472 :=
  splitThree (r:=23835) (h:=41472) (l03792 L) (l03793 L) (l03794 L)


theorem branch03404 {P : Nat → Prop} (L : Laws P) : AtRow P 3099 20736 :=
  splitTwo (r:=3099) (h:=20736) (branch03402 L) (branch03403 L)


theorem branch03405 {P : Nat → Prop} (L : Laws P) : AtRow P 13467 41472 :=
  splitThree (r:=13467) (h:=41472) (l03795 L) (l03796 L) (l03797 L)


theorem branch03406 {P : Nat → Prop} (L : Laws P) : AtRow P 13467 20736 :=
  splitTwo (r:=13467) (h:=20736) (branch03405 L) (l01031 L)


theorem branch03407 {P : Nat → Prop} (L : Laws P) : AtRow P 3099 10368 :=
  splitTwo (r:=3099) (h:=10368) (branch03404 L) (branch03406 L)


theorem branch03408 {P : Nat → Prop} (L : Laws P) : AtRow P 10011 41472 :=
  splitThree (r:=10011) (h:=41472) (l03798 L) (l03799 L) (l01434 L)


theorem branch03409 {P : Nat → Prop} (L : Laws P) : AtRow P 30747 41472 :=
  splitThree (r:=30747) (h:=41472) (l01435 L) (l03800 L) (l03801 L)


theorem branch03410 {P : Nat → Prop} (L : Laws P) : AtRow P 10011 20736 :=
  splitTwo (r:=10011) (h:=20736) (branch03408 L) (branch03409 L)


theorem branch03411 {P : Nat → Prop} (L : Laws P) : AtRow P 41115 41472 :=
  splitThree (r:=41115) (h:=41472) (l03802 L) (l01436 L) (l01437 L)


theorem branch03412 {P : Nat → Prop} (L : Laws P) : AtRow P 20379 20736 :=
  splitTwo (r:=20379) (h:=20736) (l01032 L) (branch03411 L)


theorem branch03413 {P : Nat → Prop} (L : Laws P) : AtRow P 10011 10368 :=
  splitTwo (r:=10011) (h:=10368) (branch03410 L) (branch03412 L)


theorem branch03414 {P : Nat → Prop} (L : Laws P) : AtRow P 3099 3456 :=
  splitThree (r:=3099) (h:=3456) (branch03407 L) (l00253 L) (branch03413 L)


theorem branch03415 {P : Nat → Prop} (L : Laws P) : AtRow P 795 1152 :=
  splitThree (r:=795) (h:=1152) (branch03385 L) (branch03401 L) (branch03414 L)


theorem branch03416 {P : Nat → Prop} (L : Laws P) : AtRow P 27 384 :=
  splitThree (r:=27) (h:=384) (branch03323 L) (branch03369 L) (branch03415 L)


theorem branch03417 {P : Nat → Prop} (L : Laws P) : AtRow P 219 1152 :=
  splitThree (r:=219) (h:=1152) (l00150 L) (l00151 L) (l00152 L)


theorem branch03418 {P : Nat → Prop} (L : Laws P) : AtRow P 603 1152 :=
  splitThree (r:=603) (h:=1152) (l00155 L) (l00153 L) (l00154 L)


theorem branch03419 {P : Nat → Prop} (L : Laws P) : AtRow P 987 1152 :=
  splitThree (r:=987) (h:=1152) (l00156 L) (l00157 L) (l00159 L)


theorem branch03420 {P : Nat → Prop} (L : Laws P) : AtRow P 219 384 :=
  splitThree (r:=219) (h:=384) (branch03417 L) (branch03418 L) (branch03419 L)


theorem branch03421 {P : Nat → Prop} (L : Laws P) : AtRow P 27 192 :=
  splitTwo (r:=27) (h:=192) (branch03416 L) (branch03420 L)


theorem branch03422 {P : Nat → Prop} (L : Laws P) : AtRow P 123 6912 :=
  splitThree (r:=123) (h:=6912) (l00579 L) (l00581 L) (l00580 L)


theorem branch03423 {P : Nat → Prop} (L : Laws P) : AtRow P 3579 41472 :=
  splitThree (r:=3579) (h:=41472) (l07768 L) (l07769 L) (l07770 L)


theorem branch03424 {P : Nat → Prop} (L : Laws P) : AtRow P 17403 41472 :=
  splitThree (r:=17403) (h:=41472) (l07773 L) (l07774 L) (l07775 L)


theorem branch03425 {P : Nat → Prop} (L : Laws P) : AtRow P 31227 41472 :=
  splitThree (r:=31227) (h:=41472) (l07765 L) (l07766 L) (l07767 L)


theorem branch03426 {P : Nat → Prop} (L : Laws P) : AtRow P 3579 13824 :=
  splitThree (r:=3579) (h:=13824) (branch03423 L) (branch03424 L) (branch03425 L)


theorem branch03427 {P : Nat → Prop} (L : Laws P) : AtRow P 10491 41472 :=
  splitThree (r:=10491) (h:=41472) (l04132 L) (l04133 L) (l04134 L)


theorem branch03428 {P : Nat → Prop} (L : Laws P) : AtRow P 24315 41472 :=
  splitThree (r:=24315) (h:=41472) (l07771 L) (l04135 L) (l07772 L)


theorem branch03429 {P : Nat → Prop} (L : Laws P) : AtRow P 38139 41472 :=
  splitThree (r:=38139) (h:=41472) (l07776 L) (l07777 L) (l07778 L)


theorem branch03430 {P : Nat → Prop} (L : Laws P) : AtRow P 10491 13824 :=
  splitThree (r:=10491) (h:=13824) (branch03427 L) (branch03428 L) (branch03429 L)


theorem branch03431 {P : Nat → Prop} (L : Laws P) : AtRow P 3579 6912 :=
  splitTwo (r:=3579) (h:=6912) (branch03426 L) (branch03430 L)


theorem branch03432 {P : Nat → Prop} (L : Laws P) : AtRow P 123 3456 :=
  splitTwo (r:=123) (h:=3456) (branch03422 L) (branch03431 L)


theorem branch03433 {P : Nat → Prop} (L : Laws P) : AtRow P 450555 746496 :=
  splitTwo (r:=450555) (h:=746496) (l11267 L) (l11268 L)


theorem branch03434 {P : Nat → Prop} (L : Laws P) : AtRow P 201723 248832 :=
  splitThree (r:=201723) (h:=248832) (l10327 L) (branch03433 L) (l10328 L)


theorem branch03435 {P : Nat → Prop} (L : Laws P) : AtRow P 77307 124416 :=
  splitTwo (r:=77307) (h:=124416) (l09584 L) (branch03434 L)


theorem branch03436 {P : Nat → Prop} (L : Laws P) : AtRow P 35835 41472 :=
  splitThree (r:=35835) (h:=41472) (l07799 L) (branch03435 L) (l04197 L)


theorem branch03437 {P : Nat → Prop} (L : Laws P) : AtRow P 15099 20736 :=
  splitTwo (r:=15099) (h:=20736) (l01060 L) (branch03436 L)


theorem branch03438 {P : Nat → Prop} (L : Laws P) : AtRow P 4731 10368 :=
  splitTwo (r:=4731) (h:=10368) (l00582 L) (branch03437 L)


theorem branch03439 {P : Nat → Prop} (L : Laws P) : AtRow P 8187 41472 :=
  splitThree (r:=8187) (h:=41472) (l04198 L) (l04199 L) (l04200 L)


theorem branch03440 {P : Nat → Prop} (L : Laws P) : AtRow P 8187 20736 :=
  splitTwo (r:=8187) (h:=20736) (branch03439 L) (l01061 L)


theorem branch03441 {P : Nat → Prop} (L : Laws P) : AtRow P 8187 10368 :=
  splitTwo (r:=8187) (h:=10368) (branch03440 L) (l00583 L)


theorem branch03442 {P : Nat → Prop} (L : Laws P) : AtRow P 1275 3456 :=
  splitThree (r:=1275) (h:=3456) (l00255 L) (branch03438 L) (branch03441 L)


theorem branch03443 {P : Nat → Prop} (L : Laws P) : AtRow P 2427 6912 :=
  splitThree (r:=2427) (h:=6912) (l00584 L) (l00586 L) (l00585 L)


theorem branch03444 {P : Nat → Prop} (L : Laws P) : AtRow P 5883 41472 :=
  splitThree (r:=5883) (h:=41472) (l04223 L) (l04224 L) (l04225 L)


theorem branch03445 {P : Nat → Prop} (L : Laws P) : AtRow P 19707 41472 :=
  splitThree (r:=19707) (h:=41472) (l04227 L) (l04228 L) (l04229 L)


theorem branch03446 {P : Nat → Prop} (L : Laws P) : AtRow P 33531 41472 :=
  splitThree (r:=33531) (h:=41472) (l07808 L) (l07809 L) (l07810 L)


theorem branch03447 {P : Nat → Prop} (L : Laws P) : AtRow P 5883 13824 :=
  splitThree (r:=5883) (h:=13824) (branch03444 L) (branch03445 L) (branch03446 L)


theorem branch03448 {P : Nat → Prop} (L : Laws P) : AtRow P 12795 82944 :=
  splitThree (r:=12795) (h:=82944) (l09591 L) (l09595 L) (l09594 L)


theorem branch03449 {P : Nat → Prop} (L : Laws P) : AtRow P 54267 82944 :=
  splitThree (r:=54267) (h:=82944) (l09593 L) (l09592 L) (l09596 L)


theorem branch03450 {P : Nat → Prop} (L : Laws P) : AtRow P 12795 41472 :=
  splitTwo (r:=12795) (h:=41472) (branch03448 L) (branch03449 L)


theorem branch03451 {P : Nat → Prop} (L : Laws P) : AtRow P 68091 124416 :=
  splitTwo (r:=68091) (h:=124416) (l09597 L) (l09598 L)


theorem branch03452 {P : Nat → Prop} (L : Laws P) : AtRow P 26619 41472 :=
  splitThree (r:=26619) (h:=41472) (l04226 L) (branch03451 L) (l07811 L)


theorem branch03453 {P : Nat → Prop} (L : Laws P) : AtRow P 40443 41472 :=
  splitThree (r:=40443) (h:=41472) (l04230 L) (l04231 L) (l04232 L)


theorem branch03454 {P : Nat → Prop} (L : Laws P) : AtRow P 12795 13824 :=
  splitThree (r:=12795) (h:=13824) (branch03450 L) (branch03452 L) (branch03453 L)


theorem branch03455 {P : Nat → Prop} (L : Laws P) : AtRow P 5883 6912 :=
  splitTwo (r:=5883) (h:=6912) (branch03447 L) (branch03454 L)


theorem branch03456 {P : Nat → Prop} (L : Laws P) : AtRow P 2427 3456 :=
  splitTwo (r:=2427) (h:=3456) (branch03443 L) (branch03455 L)


theorem branch03457 {P : Nat → Prop} (L : Laws P) : AtRow P 123 1152 :=
  splitThree (r:=123) (h:=1152) (branch03432 L) (branch03442 L) (branch03456 L)


theorem branch03458 {P : Nat → Prop} (L : Laws P) : AtRow P 507 41472 :=
  splitThree (r:=507) (h:=41472) (l03754 L) (l03755 L) (l03756 L)


theorem branch03459 {P : Nat → Prop} (L : Laws P) : AtRow P 21243 41472 :=
  splitThree (r:=21243) (h:=41472) (l03757 L) (l03758 L) (l03759 L)


theorem branch03460 {P : Nat → Prop} (L : Laws P) : AtRow P 507 20736 :=
  splitTwo (r:=507) (h:=20736) (branch03458 L) (branch03459 L)


theorem branch03461 {P : Nat → Prop} (L : Laws P) : AtRow P 10875 41472 :=
  splitThree (r:=10875) (h:=41472) (l03760 L) (l03761 L) (l03762 L)


theorem branch03462 {P : Nat → Prop} (L : Laws P) : AtRow P 31611 41472 :=
  splitThree (r:=31611) (h:=41472) (l03763 L) (l03764 L) (l03765 L)


theorem branch03463 {P : Nat → Prop} (L : Laws P) : AtRow P 10875 20736 :=
  splitTwo (r:=10875) (h:=20736) (branch03461 L) (branch03462 L)


theorem branch03464 {P : Nat → Prop} (L : Laws P) : AtRow P 507 10368 :=
  splitTwo (r:=507) (h:=10368) (branch03460 L) (branch03463 L)


theorem branch03465 {P : Nat → Prop} (L : Laws P) : AtRow P 7419 41472 :=
  splitThree (r:=7419) (h:=41472) (l01426 L) (l03766 L) (l03767 L)


theorem branch03466 {P : Nat → Prop} (L : Laws P) : AtRow P 28155 41472 :=
  splitThree (r:=28155) (h:=41472) (l07644 L) (l01427 L) (l07645 L)


theorem branch03467 {P : Nat → Prop} (L : Laws P) : AtRow P 7419 20736 :=
  splitTwo (r:=7419) (h:=20736) (branch03465 L) (branch03466 L)


theorem branch03468 {P : Nat → Prop} (L : Laws P) : AtRow P 17787 41472 :=
  splitThree (r:=17787) (h:=41472) (l03768 L) (l03769 L) (l01428 L)


theorem branch03469 {P : Nat → Prop} (L : Laws P) : AtRow P 38523 41472 :=
  splitThree (r:=38523) (h:=41472) (l01429 L) (l03770 L) (l03771 L)


theorem branch03470 {P : Nat → Prop} (L : Laws P) : AtRow P 17787 20736 :=
  splitTwo (r:=17787) (h:=20736) (branch03468 L) (branch03469 L)


theorem branch03471 {P : Nat → Prop} (L : Laws P) : AtRow P 7419 10368 :=
  splitTwo (r:=7419) (h:=10368) (branch03467 L) (branch03470 L)


theorem branch03472 {P : Nat → Prop} (L : Laws P) : AtRow P 507 3456 :=
  splitThree (r:=507) (h:=3456) (branch03464 L) (l00251 L) (branch03471 L)


theorem branch03473 {P : Nat → Prop} (L : Laws P) : AtRow P 1659 41472 :=
  splitThree (r:=1659) (h:=41472) (l03829 L) (l03830 L) (l03831 L)


theorem branch03474 {P : Nat → Prop} (L : Laws P) : AtRow P 15483 41472 :=
  splitThree (r:=15483) (h:=41472) (l03839 L) (l03840 L) (l03841 L)


theorem branch03475 {P : Nat → Prop} (L : Laws P) : AtRow P 29307 41472 :=
  splitThree (r:=29307) (h:=41472) (l03848 L) (l03849 L) (l03850 L)


theorem branch03476 {P : Nat → Prop} (L : Laws P) : AtRow P 1659 13824 :=
  splitThree (r:=1659) (h:=13824) (branch03473 L) (branch03474 L) (branch03475 L)


theorem branch03477 {P : Nat → Prop} (L : Laws P) : AtRow P 8571 41472 :=
  splitThree (r:=8571) (h:=41472) (l03845 L) (l03846 L) (l03847 L)


theorem branch03478 {P : Nat → Prop} (L : Laws P) : AtRow P 22395 41472 :=
  splitThree (r:=22395) (h:=41472) (l03832 L) (l03833 L) (l03834 L)


theorem branch03479 {P : Nat → Prop} (L : Laws P) : AtRow P 36219 41472 :=
  splitThree (r:=36219) (h:=41472) (l03842 L) (l03843 L) (l03844 L)


theorem branch03480 {P : Nat → Prop} (L : Laws P) : AtRow P 8571 13824 :=
  splitThree (r:=8571) (h:=13824) (branch03477 L) (branch03478 L) (branch03479 L)


theorem branch03481 {P : Nat → Prop} (L : Laws P) : AtRow P 1659 6912 :=
  splitTwo (r:=1659) (h:=6912) (branch03476 L) (branch03480 L)


theorem branch03482 {P : Nat → Prop} (L : Laws P) : AtRow P 5115 124416 :=
  splitTwo (r:=5115) (h:=124416) (l09551 L) (l09552 L)


theorem branch03483 {P : Nat → Prop} (L : Laws P) : AtRow P 46587 124416 :=
  splitTwo (r:=46587) (h:=124416) (l09553 L) (l09554 L)


theorem branch03484 {P : Nat → Prop} (L : Laws P) : AtRow P 5115 41472 :=
  splitThree (r:=5115) (h:=41472) (branch03482 L) (branch03483 L) (l07649 L)


theorem branch03485 {P : Nat → Prop} (L : Laws P) : AtRow P 101883 124416 :=
  splitTwo (r:=101883) (h:=124416) (l09555 L) (l09556 L)


theorem branch03486 {P : Nat → Prop} (L : Laws P) : AtRow P 18939 41472 :=
  splitThree (r:=18939) (h:=41472) (l03851 L) (l07653 L) (branch03485 L)


theorem branch03487 {P : Nat → Prop} (L : Laws P) : AtRow P 32763 124416 :=
  splitTwo (r:=32763) (h:=124416) (l09547 L) (l09548 L)


theorem branch03488 {P : Nat → Prop} (L : Laws P) : AtRow P 74235 124416 :=
  splitTwo (r:=74235) (h:=124416) (l09549 L) (l09550 L)


theorem branch03489 {P : Nat → Prop} (L : Laws P) : AtRow P 32763 41472 :=
  splitThree (r:=32763) (h:=41472) (branch03487 L) (branch03488 L) (l03838 L)


theorem branch03490 {P : Nat → Prop} (L : Laws P) : AtRow P 5115 13824 :=
  splitThree (r:=5115) (h:=13824) (branch03484 L) (branch03486 L) (branch03489 L)


theorem branch03491 {P : Nat → Prop} (L : Laws P) : AtRow P 12027 41472 :=
  splitThree (r:=12027) (h:=41472) (l03835 L) (l03836 L) (l03837 L)


theorem branch03492 {P : Nat → Prop} (L : Laws P) : AtRow P 25851 41472 :=
  splitThree (r:=25851) (h:=41472) (l07650 L) (l07651 L) (l07652 L)


theorem branch03493 {P : Nat → Prop} (L : Laws P) : AtRow P 39675 41472 :=
  splitThree (r:=39675) (h:=41472) (l07654 L) (l03852 L) (l07655 L)


theorem branch03494 {P : Nat → Prop} (L : Laws P) : AtRow P 12027 13824 :=
  splitThree (r:=12027) (h:=13824) (branch03491 L) (branch03492 L) (branch03493 L)


theorem branch03495 {P : Nat → Prop} (L : Laws P) : AtRow P 5115 6912 :=
  splitTwo (r:=5115) (h:=6912) (branch03490 L) (branch03494 L)


theorem branch03496 {P : Nat → Prop} (L : Laws P) : AtRow P 1659 3456 :=
  splitTwo (r:=1659) (h:=3456) (branch03481 L) (branch03495 L)


theorem branch03497 {P : Nat → Prop} (L : Laws P) : AtRow P 2811 41472 :=
  splitThree (r:=2811) (h:=41472) (l07639 L) (l07640 L) (l07641 L)


theorem branch03498 {P : Nat → Prop} (L : Laws P) : AtRow P 16635 41472 :=
  splitThree (r:=16635) (h:=41472) (l03741 L) (l01422 L) (l03742 L)


theorem branch03499 {P : Nat → Prop} (L : Laws P) : AtRow P 30459 41472 :=
  splitThree (r:=30459) (h:=41472) (l03746 L) (l01425 L) (l03747 L)


theorem branch03500 {P : Nat → Prop} (L : Laws P) : AtRow P 2811 13824 :=
  splitThree (r:=2811) (h:=13824) (branch03497 L) (branch03498 L) (branch03499 L)


theorem branch03501 {P : Nat → Prop} (L : Laws P) : AtRow P 92667 124416 :=
  splitTwo (r:=92667) (h:=124416) (l09545 L) (l09546 L)


theorem branch03502 {P : Nat → Prop} (L : Laws P) : AtRow P 9723 41472 :=
  splitThree (r:=9723) (h:=41472) (l01424 L) (l03745 L) (branch03501 L)


theorem branch03503 {P : Nat → Prop} (L : Laws P) : AtRow P 23547 746496 :=
  splitTwo (r:=23547) (h:=746496) (l11251 L) (l11252 L)


theorem branch03504 {P : Nat → Prop} (L : Laws P) : AtRow P 272379 746496 :=
  splitTwo (r:=272379) (h:=746496) (l11253 L) (l11254 L)


theorem branch03505 {P : Nat → Prop} (L : Laws P) : AtRow P 23547 248832 :=
  splitThree (r:=23547) (h:=248832) (branch03503 L) (branch03504 L) (l10319 L)


theorem branch03506 {P : Nat → Prop} (L : Laws P) : AtRow P 23547 124416 :=
  splitTwo (r:=23547) (h:=124416) (branch03505 L) (l09544 L)


theorem branch03507 {P : Nat → Prop} (L : Laws P) : AtRow P 23547 41472 :=
  splitThree (r:=23547) (h:=41472) (branch03506 L) (l07642 L) (l07643 L)


theorem branch03508 {P : Nat → Prop} (L : Laws P) : AtRow P 37371 41472 :=
  splitThree (r:=37371) (h:=41472) (l03743 L) (l03744 L) (l01423 L)


theorem branch03509 {P : Nat → Prop} (L : Laws P) : AtRow P 9723 13824 :=
  splitThree (r:=9723) (h:=13824) (branch03502 L) (branch03507 L) (branch03508 L)


theorem branch03510 {P : Nat → Prop} (L : Laws P) : AtRow P 2811 6912 :=
  splitTwo (r:=2811) (h:=6912) (branch03500 L) (branch03509 L)


theorem branch03511 {P : Nat → Prop} (L : Laws P) : AtRow P 6267 41472 :=
  splitThree (r:=6267) (h:=41472) (l03735 L) (l03736 L) (l03737 L)


theorem branch03512 {P : Nat → Prop} (L : Laws P) : AtRow P 20091 41472 :=
  splitThree (r:=20091) (h:=41472) (l03748 L) (l03749 L) (l03750 L)


theorem branch03513 {P : Nat → Prop} (L : Laws P) : AtRow P 33915 41472 :=
  splitThree (r:=33915) (h:=41472) (l03732 L) (l03733 L) (l03734 L)


theorem branch03514 {P : Nat → Prop} (L : Laws P) : AtRow P 6267 13824 :=
  splitThree (r:=6267) (h:=13824) (branch03511 L) (branch03512 L) (branch03513 L)


theorem branch03515 {P : Nat → Prop} (L : Laws P) : AtRow P 13179 41472 :=
  splitThree (r:=13179) (h:=41472) (l03729 L) (l03730 L) (l03731 L)


theorem branch03516 {P : Nat → Prop} (L : Laws P) : AtRow P 27003 41472 :=
  splitThree (r:=27003) (h:=41472) (l03738 L) (l03739 L) (l03740 L)


theorem branch03517 {P : Nat → Prop} (L : Laws P) : AtRow P 40827 41472 :=
  splitThree (r:=40827) (h:=41472) (l03751 L) (l03752 L) (l03753 L)


theorem branch03518 {P : Nat → Prop} (L : Laws P) : AtRow P 13179 13824 :=
  splitThree (r:=13179) (h:=13824) (branch03515 L) (branch03516 L) (branch03517 L)


theorem branch03519 {P : Nat → Prop} (L : Laws P) : AtRow P 6267 6912 :=
  splitTwo (r:=6267) (h:=6912) (branch03514 L) (branch03518 L)


theorem branch03520 {P : Nat → Prop} (L : Laws P) : AtRow P 2811 3456 :=
  splitTwo (r:=2811) (h:=3456) (branch03510 L) (branch03519 L)


theorem branch03521 {P : Nat → Prop} (L : Laws P) : AtRow P 507 1152 :=
  splitThree (r:=507) (h:=1152) (branch03472 L) (branch03496 L) (branch03520 L)


theorem branch03522 {P : Nat → Prop} (L : Laws P) : AtRow P 891 41472 :=
  splitThree (r:=891) (h:=41472) (l03906 L) (l03907 L) (l03908 L)


theorem branch03523 {P : Nat → Prop} (L : Laws P) : AtRow P 14715 41472 :=
  splitThree (r:=14715) (h:=41472) (l03920 L) (l03921 L) (l03922 L)


theorem branch03524 {P : Nat → Prop} (L : Laws P) : AtRow P 28539 41472 :=
  splitThree (r:=28539) (h:=41472) (l03929 L) (l03930 L) (l03931 L)


theorem branch03525 {P : Nat → Prop} (L : Laws P) : AtRow P 891 13824 :=
  splitThree (r:=891) (h:=13824) (branch03522 L) (branch03523 L) (branch03524 L)


theorem branch03526 {P : Nat → Prop} (L : Laws P) : AtRow P 5499 41472 :=
  splitThree (r:=5499) (h:=41472) (l03992 L) (l03993 L) (l03994 L)


theorem branch03527 {P : Nat → Prop} (L : Laws P) : AtRow P 19323 41472 :=
  splitThree (r:=19323) (h:=41472) (l04000 L) (l04001 L) (l04002 L)


theorem branch03528 {P : Nat → Prop} (L : Laws P) : AtRow P 33147 41472 :=
  splitThree (r:=33147) (h:=41472) (l03989 L) (l03990 L) (l03991 L)


theorem branch03529 {P : Nat → Prop} (L : Laws P) : AtRow P 5499 13824 :=
  splitThree (r:=5499) (h:=13824) (branch03526 L) (branch03527 L) (branch03528 L)


theorem branch03530 {P : Nat → Prop} (L : Laws P) : AtRow P 10107 41472 :=
  splitThree (r:=10107) (h:=41472) (l04094 L) (l04095 L) (l04096 L)


theorem branch03531 {P : Nat → Prop} (L : Laws P) : AtRow P 23931 41472 :=
  splitThree (r:=23931) (h:=41472) (l04079 L) (l04080 L) (l04081 L)


theorem branch03532 {P : Nat → Prop} (L : Laws P) : AtRow P 37755 41472 :=
  splitThree (r:=37755) (h:=41472) (l04091 L) (l04092 L) (l04093 L)


theorem branch03533 {P : Nat → Prop} (L : Laws P) : AtRow P 10107 13824 :=
  splitThree (r:=10107) (h:=13824) (branch03530 L) (branch03531 L) (branch03532 L)


theorem branch03534 {P : Nat → Prop} (L : Laws P) : AtRow P 891 4608 :=
  splitThree (r:=891) (h:=4608) (branch03525 L) (branch03529 L) (branch03533 L)


theorem branch03535 {P : Nat → Prop} (L : Laws P) : AtRow P 3195 41472 :=
  splitThree (r:=3195) (h:=41472) (l04076 L) (l04077 L) (l04078 L)


theorem branch03536 {P : Nat → Prop} (L : Laws P) : AtRow P 17019 41472 :=
  splitThree (r:=17019) (h:=41472) (l04088 L) (l04089 L) (l04090 L)


theorem branch03537 {P : Nat → Prop} (L : Laws P) : AtRow P 30843 41472 :=
  splitThree (r:=30843) (h:=41472) (l04097 L) (l04098 L) (l04099 L)


theorem branch03538 {P : Nat → Prop} (L : Laws P) : AtRow P 3195 13824 :=
  splitThree (r:=3195) (h:=13824) (branch03535 L) (branch03536 L) (branch03537 L)


theorem branch03539 {P : Nat → Prop} (L : Laws P) : AtRow P 7803 41472 :=
  splitThree (r:=7803) (h:=41472) (l03926 L) (l03927 L) (l03928 L)


theorem branch03540 {P : Nat → Prop} (L : Laws P) : AtRow P 21627 41472 :=
  splitThree (r:=21627) (h:=41472) (l03909 L) (l03910 L) (l03911 L)


theorem branch03541 {P : Nat → Prop} (L : Laws P) : AtRow P 35451 41472 :=
  splitThree (r:=35451) (h:=41472) (l03923 L) (l03924 L) (l03925 L)


theorem branch03542 {P : Nat → Prop} (L : Laws P) : AtRow P 7803 13824 :=
  splitThree (r:=7803) (h:=13824) (branch03539 L) (branch03540 L) (branch03541 L)


theorem branch03543 {P : Nat → Prop} (L : Laws P) : AtRow P 12411 41472 :=
  splitThree (r:=12411) (h:=41472) (l03986 L) (l03987 L) (l03988 L)


theorem branch03544 {P : Nat → Prop} (L : Laws P) : AtRow P 26235 41472 :=
  splitThree (r:=26235) (h:=41472) (l03995 L) (l03996 L) (l03997 L)


theorem branch03545 {P : Nat → Prop} (L : Laws P) : AtRow P 40059 41472 :=
  splitThree (r:=40059) (h:=41472) (l04003 L) (l04004 L) (l04005 L)


theorem branch03546 {P : Nat → Prop} (L : Laws P) : AtRow P 12411 13824 :=
  splitThree (r:=12411) (h:=13824) (branch03543 L) (branch03544 L) (branch03545 L)


theorem branch03547 {P : Nat → Prop} (L : Laws P) : AtRow P 3195 4608 :=
  splitThree (r:=3195) (h:=4608) (branch03538 L) (branch03542 L) (branch03546 L)


theorem branch03548 {P : Nat → Prop} (L : Laws P) : AtRow P 891 2304 :=
  splitTwo (r:=891) (h:=2304) (branch03534 L) (branch03547 L)


theorem branch03549 {P : Nat → Prop} (L : Laws P) : AtRow P 84987 124416 :=
  splitTwo (r:=84987) (h:=124416) (l09561 L) (l09562 L)


theorem branch03550 {P : Nat → Prop} (L : Laws P) : AtRow P 2043 41472 :=
  splitThree (r:=2043) (h:=41472) (l03983 L) (l03984 L) (branch03549 L)


theorem branch03551 {P : Nat → Prop} (L : Laws P) : AtRow P 306171 746496 :=
  splitTwo (r:=306171) (h:=746496) (l11255 L) (l11256 L)


theorem branch03552 {P : Nat → Prop} (L : Laws P) : AtRow P 57339 248832 :=
  splitThree (r:=57339) (h:=248832) (l10320 L) (branch03551 L) (l10959 L)


theorem branch03553 {P : Nat → Prop} (L : Laws P) : AtRow P 57339 124416 :=
  splitTwo (r:=57339) (h:=124416) (branch03552 L) (l09563 L)


theorem branch03554 {P : Nat → Prop} (L : Laws P) : AtRow P 720891 746496 :=
  splitTwo (r:=720891) (h:=746496) (l11257 L) (l11258 L)


theorem branch03555 {P : Nat → Prop} (L : Laws P) : AtRow P 223227 248832 :=
  splitThree (r:=223227) (h:=248832) (l10321 L) (l10322 L) (branch03554 L)


theorem branch03556 {P : Nat → Prop} (L : Laws P) : AtRow P 98811 124416 :=
  splitTwo (r:=98811) (h:=124416) (l09564 L) (branch03555 L)


theorem branch03557 {P : Nat → Prop} (L : Laws P) : AtRow P 15867 41472 :=
  splitThree (r:=15867) (h:=41472) (l07693 L) (branch03553 L) (branch03556 L)


theorem branch03558 {P : Nat → Prop} (L : Laws P) : AtRow P 29691 41472 :=
  splitThree (r:=29691) (h:=41472) (l07699 L) (l03999 L) (l07700 L)


theorem branch03559 {P : Nat → Prop} (L : Laws P) : AtRow P 2043 13824 :=
  splitThree (r:=2043) (h:=13824) (branch03550 L) (branch03557 L) (branch03558 L)


theorem branch03560 {P : Nat → Prop} (L : Laws P) : AtRow P 628731 746496 :=
  splitTwo (r:=628731) (h:=746496) (l11265 L) (l11266 L)


theorem branch03561 {P : Nat → Prop} (L : Laws P) : AtRow P 131067 248832 :=
  splitThree (r:=131067) (h:=248832) (l10325 L) (l10326 L) (branch03560 L)


theorem branch03562 {P : Nat → Prop} (L : Laws P) : AtRow P 6651 124416 :=
  splitTwo (r:=6651) (h:=124416) (l09569 L) (branch03561 L)


theorem branch03563 {P : Nat → Prop} (L : Laws P) : AtRow P 89595 124416 :=
  splitTwo (r:=89595) (h:=124416) (l09570 L) (l09571 L)


theorem branch03564 {P : Nat → Prop} (L : Laws P) : AtRow P 6651 41472 :=
  splitThree (r:=6651) (h:=41472) (branch03562 L) (l04085 L) (branch03563 L)


theorem branch03565 {P : Nat → Prop} (L : Laws P) : AtRow P 20475 124416 :=
  splitTwo (r:=20475) (h:=124416) (l09572 L) (l09573 L)


theorem branch03566 {P : Nat → Prop} (L : Laws P) : AtRow P 20475 41472 :=
  splitThree (r:=20475) (h:=41472) (branch03565 L) (l07719 L) (l04100 L)


theorem branch03567 {P : Nat → Prop} (L : Laws P) : AtRow P 158715 497664 :=
  splitThree (r:=158715) (h:=497664) (l11259 L) (l11263 L) (l11262 L)


theorem branch03568 {P : Nat → Prop} (L : Laws P) : AtRow P 407547 497664 :=
  splitThree (r:=407547) (h:=497664) (l11261 L) (l11260 L) (l11264 L)


theorem branch03569 {P : Nat → Prop} (L : Laws P) : AtRow P 158715 248832 :=
  splitTwo (r:=158715) (h:=248832) (branch03567 L) (branch03568 L)


theorem branch03570 {P : Nat → Prop} (L : Laws P) : AtRow P 34299 124416 :=
  splitTwo (r:=34299) (h:=124416) (l09566 L) (branch03569 L)


theorem branch03571 {P : Nat → Prop} (L : Laws P) : AtRow P 75771 124416 :=
  splitTwo (r:=75771) (h:=124416) (l09567 L) (l09568 L)


theorem branch03572 {P : Nat → Prop} (L : Laws P) : AtRow P 34299 41472 :=
  splitThree (r:=34299) (h:=41472) (branch03570 L) (branch03571 L) (l04084 L)


theorem branch03573 {P : Nat → Prop} (L : Laws P) : AtRow P 6651 13824 :=
  splitThree (r:=6651) (h:=13824) (branch03564 L) (branch03566 L) (branch03572 L)


theorem branch03574 {P : Nat → Prop} (L : Laws P) : AtRow P 11259 41472 :=
  splitThree (r:=11259) (h:=41472) (l07665 L) (l07666 L) (l07667 L)


theorem branch03575 {P : Nat → Prop} (L : Laws P) : AtRow P 25083 41472 :=
  splitThree (r:=25083) (h:=41472) (l07668 L) (l03918 L) (l03919 L)


theorem branch03576 {P : Nat → Prop} (L : Laws P) : AtRow P 38907 41472 :=
  splitThree (r:=38907) (h:=41472) (l07669 L) (l01440 L) (l03934 L)


theorem branch03577 {P : Nat → Prop} (L : Laws P) : AtRow P 11259 13824 :=
  splitThree (r:=11259) (h:=13824) (branch03574 L) (branch03575 L) (branch03576 L)


theorem branch03578 {P : Nat → Prop} (L : Laws P) : AtRow P 2043 4608 :=
  splitThree (r:=2043) (h:=4608) (branch03559 L) (branch03573 L) (branch03577 L)


theorem branch03579 {P : Nat → Prop} (L : Laws P) : AtRow P 4347 41472 :=
  splitThree (r:=4347) (h:=41472) (l03915 L) (l03916 L) (l03917 L)


theorem branch03580 {P : Nat → Prop} (L : Laws P) : AtRow P 18171 41472 :=
  splitThree (r:=18171) (h:=41472) (l01439 L) (l03932 L) (l03933 L)


theorem branch03581 {P : Nat → Prop} (L : Laws P) : AtRow P 31995 41472 :=
  splitThree (r:=31995) (h:=41472) (l03912 L) (l03913 L) (l03914 L)


theorem branch03582 {P : Nat → Prop} (L : Laws P) : AtRow P 4347 13824 :=
  splitThree (r:=4347) (h:=13824) (branch03579 L) (branch03580 L) (branch03581 L)


theorem branch03583 {P : Nat → Prop} (L : Laws P) : AtRow P 8955 41472 :=
  splitThree (r:=8955) (h:=41472) (l03998 L) (l07697 L) (l07698 L)


theorem branch03584 {P : Nat → Prop} (L : Laws P) : AtRow P 22779 41472 :=
  splitThree (r:=22779) (h:=41472) (l07692 L) (l03985 L) (l01442 L)


theorem branch03585 {P : Nat → Prop} (L : Laws P) : AtRow P 36603 41472 :=
  splitThree (r:=36603) (h:=41472) (l07694 L) (l07695 L) (l07696 L)


theorem branch03586 {P : Nat → Prop} (L : Laws P) : AtRow P 8955 13824 :=
  splitThree (r:=8955) (h:=13824) (branch03583 L) (branch03584 L) (branch03585 L)


theorem branch03587 {P : Nat → Prop} (L : Laws P) : AtRow P 13563 41472 :=
  splitThree (r:=13563) (h:=41472) (l04082 L) (l04083 L) (l07717 L)


theorem branch03588 {P : Nat → Prop} (L : Laws P) : AtRow P 27387 41472 :=
  splitThree (r:=27387) (h:=41472) (l04086 L) (l07718 L) (l04087 L)


theorem branch03589 {P : Nat → Prop} (L : Laws P) : AtRow P 41211 41472 :=
  splitThree (r:=41211) (h:=41472) (l04101 L) (l07720 L) (l07721 L)


theorem branch03590 {P : Nat → Prop} (L : Laws P) : AtRow P 13563 13824 :=
  splitThree (r:=13563) (h:=13824) (branch03587 L) (branch03588 L) (branch03589 L)


theorem branch03591 {P : Nat → Prop} (L : Laws P) : AtRow P 4347 4608 :=
  splitThree (r:=4347) (h:=4608) (branch03582 L) (branch03586 L) (branch03590 L)


theorem branch03592 {P : Nat → Prop} (L : Laws P) : AtRow P 2043 2304 :=
  splitTwo (r:=2043) (h:=2304) (branch03578 L) (branch03591 L)


theorem branch03593 {P : Nat → Prop} (L : Laws P) : AtRow P 891 1152 :=
  splitTwo (r:=891) (h:=1152) (branch03548 L) (branch03592 L)


theorem branch03594 {P : Nat → Prop} (L : Laws P) : AtRow P 123 384 :=
  splitThree (r:=123) (h:=384) (branch03457 L) (branch03521 L) (branch03593 L)


theorem branch03595 {P : Nat → Prop} (L : Laws P) : AtRow P 315 41472 :=
  splitThree (r:=315) (h:=41472) (l07679 L) (l07680 L) (l03961 L)


theorem branch03596 {P : Nat → Prop} (L : Laws P) : AtRow P 14139 41472 :=
  splitThree (r:=14139) (h:=41472) (l07686 L) (l07687 L) (l07688 L)


theorem branch03597 {P : Nat → Prop} (L : Laws P) : AtRow P 27963 41472 :=
  splitThree (r:=27963) (h:=41472) (l03974 L) (l03975 L) (l03976 L)


theorem branch03598 {P : Nat → Prop} (L : Laws P) : AtRow P 315 13824 :=
  splitThree (r:=315) (h:=13824) (branch03595 L) (branch03596 L) (branch03597 L)


theorem branch03599 {P : Nat → Prop} (L : Laws P) : AtRow P 4923 41472 :=
  splitThree (r:=4923) (h:=41472) (l07706 L) (l07707 L) (l07708 L)


theorem branch03600 {P : Nat → Prop} (L : Laws P) : AtRow P 18747 41472 :=
  splitThree (r:=18747) (h:=41472) (l07715 L) (l04072 L) (l04073 L)


theorem branch03601 {P : Nat → Prop} (L : Laws P) : AtRow P 32571 41472 :=
  splitThree (r:=32571) (h:=41472) (l04062 L) (l07704 L) (l07705 L)


theorem branch03602 {P : Nat → Prop} (L : Laws P) : AtRow P 4923 13824 :=
  splitThree (r:=4923) (h:=13824) (branch03599 L) (branch03600 L) (branch03601 L)


theorem branch03603 {P : Nat → Prop} (L : Laws P) : AtRow P 9531 41472 :=
  splitThree (r:=9531) (h:=41472) (l07676 L) (l03952 L) (l03953 L)


theorem branch03604 {P : Nat → Prop} (L : Laws P) : AtRow P 23355 41472 :=
  splitThree (r:=23355) (h:=41472) (l03938 L) (l03939 L) (l03940 L)


theorem branch03605 {P : Nat → Prop} (L : Laws P) : AtRow P 37179 41472 :=
  splitThree (r:=37179) (h:=41472) (l07674 L) (l07675 L) (l03951 L)


theorem branch03606 {P : Nat → Prop} (L : Laws P) : AtRow P 9531 13824 :=
  splitThree (r:=9531) (h:=13824) (branch03603 L) (branch03604 L) (branch03605 L)


theorem branch03607 {P : Nat → Prop} (L : Laws P) : AtRow P 315 4608 :=
  splitThree (r:=315) (h:=4608) (branch03598 L) (branch03602 L) (branch03606 L)


theorem branch03608 {P : Nat → Prop} (L : Laws P) : AtRow P 2619 41472 :=
  splitThree (r:=2619) (h:=41472) (l03935 L) (l03936 L) (l03937 L)


theorem branch03609 {P : Nat → Prop} (L : Laws P) : AtRow P 16443 41472 :=
  splitThree (r:=16443) (h:=41472) (l07672 L) (l03950 L) (l07673 L)


theorem branch03610 {P : Nat → Prop} (L : Laws P) : AtRow P 30267 41472 :=
  splitThree (r:=30267) (h:=41472) (l03954 L) (l07677 L) (l03955 L)


theorem branch03611 {P : Nat → Prop} (L : Laws P) : AtRow P 2619 13824 :=
  splitThree (r:=2619) (h:=13824) (branch03608 L) (branch03609 L) (branch03610 L)


theorem branch03612 {P : Nat → Prop} (L : Laws P) : AtRow P 7227 41472 :=
  splitThree (r:=7227) (h:=41472) (l03971 L) (l03972 L) (l03973 L)


theorem branch03613 {P : Nat → Prop} (L : Laws P) : AtRow P 21051 41472 :=
  splitThree (r:=21051) (h:=41472) (l03962 L) (l07681 L) (l07682 L)


theorem branch03614 {P : Nat → Prop} (L : Laws P) : AtRow P 34875 41472 :=
  splitThree (r:=34875) (h:=41472) (l07689 L) (l07690 L) (l07691 L)


theorem branch03615 {P : Nat → Prop} (L : Laws P) : AtRow P 7227 13824 :=
  splitThree (r:=7227) (h:=13824) (branch03612 L) (branch03613 L) (branch03614 L)


theorem branch03616 {P : Nat → Prop} (L : Laws P) : AtRow P 11835 41472 :=
  splitThree (r:=11835) (h:=41472) (l07702 L) (l07703 L) (l04061 L)


theorem branch03617 {P : Nat → Prop} (L : Laws P) : AtRow P 25659 41472 :=
  splitThree (r:=25659) (h:=41472) (l07709 L) (l07710 L) (l07711 L)


theorem branch03618 {P : Nat → Prop} (L : Laws P) : AtRow P 39483 41472 :=
  splitThree (r:=39483) (h:=41472) (l04074 L) (l07716 L) (l04075 L)


theorem branch03619 {P : Nat → Prop} (L : Laws P) : AtRow P 11835 13824 :=
  splitThree (r:=11835) (h:=13824) (branch03616 L) (branch03617 L) (branch03618 L)


theorem branch03620 {P : Nat → Prop} (L : Laws P) : AtRow P 2619 4608 :=
  splitThree (r:=2619) (h:=4608) (branch03611 L) (branch03615 L) (branch03619 L)


theorem branch03621 {P : Nat → Prop} (L : Laws P) : AtRow P 315 2304 :=
  splitTwo (r:=315) (h:=2304) (branch03607 L) (branch03620 L)


theorem branch03622 {P : Nat → Prop} (L : Laws P) : AtRow P 208827 248832 :=
  splitThree (r:=208827) (h:=248832) (l10323 L) (l10324 L) (l10960 L)


theorem branch03623 {P : Nat → Prop} (L : Laws P) : AtRow P 84411 124416 :=
  splitTwo (r:=84411) (h:=124416) (l09565 L) (branch03622 L)


theorem branch03624 {P : Nat → Prop} (L : Laws P) : AtRow P 1467 41472 :=
  splitThree (r:=1467) (h:=41472) (l04057 L) (l07701 L) (branch03623 L)


theorem branch03625 {P : Nat → Prop} (L : Laws P) : AtRow P 15291 41472 :=
  splitThree (r:=15291) (h:=41472) (l07712 L) (l07713 L) (l07714 L)


theorem branch03626 {P : Nat → Prop} (L : Laws P) : AtRow P 29115 41472 :=
  splitThree (r:=29115) (h:=41472) (l04069 L) (l04070 L) (l04071 L)


theorem branch03627 {P : Nat → Prop} (L : Laws P) : AtRow P 1467 13824 :=
  splitThree (r:=1467) (h:=13824) (branch03624 L) (branch03625 L) (branch03626 L)


theorem branch03628 {P : Nat → Prop} (L : Laws P) : AtRow P 6075 41472 :=
  splitThree (r:=6075) (h:=41472) (l07670 L) (l07671 L) (l03946 L)


theorem branch03629 {P : Nat → Prop} (L : Laws P) : AtRow P 19899 41472 :=
  splitThree (r:=19899) (h:=41472) (l03956 L) (l03957 L) (l07678 L)


theorem branch03630 {P : Nat → Prop} (L : Laws P) : AtRow P 33723 41472 :=
  splitThree (r:=33723) (h:=41472) (l01441 L) (l03944 L) (l03945 L)


theorem branch03631 {P : Nat → Prop} (L : Laws P) : AtRow P 6075 13824 :=
  splitThree (r:=6075) (h:=13824) (branch03628 L) (branch03629 L) (branch03630 L)


theorem branch03632 {P : Nat → Prop} (L : Laws P) : AtRow P 93627 124416 :=
  splitTwo (r:=93627) (h:=124416) (l09559 L) (l09560 L)


theorem branch03633 {P : Nat → Prop} (L : Laws P) : AtRow P 10683 41472 :=
  splitThree (r:=10683) (h:=41472) (l07683 L) (l03963 L) (branch03632 L)


theorem branch03634 {P : Nat → Prop} (L : Laws P) : AtRow P 24507 41472 :=
  splitThree (r:=24507) (h:=41472) (l03970 L) (l07684 L) (l07685 L)


theorem branch03635 {P : Nat → Prop} (L : Laws P) : AtRow P 38331 41472 :=
  splitThree (r:=38331) (h:=41472) (l03980 L) (l03981 L) (l03982 L)


theorem branch03636 {P : Nat → Prop} (L : Laws P) : AtRow P 10683 13824 :=
  splitThree (r:=10683) (h:=13824) (branch03633 L) (branch03634 L) (branch03635 L)


theorem branch03637 {P : Nat → Prop} (L : Laws P) : AtRow P 1467 4608 :=
  splitThree (r:=1467) (h:=4608) (branch03627 L) (branch03631 L) (branch03636 L)


theorem branch03638 {P : Nat → Prop} (L : Laws P) : AtRow P 3771 41472 :=
  splitThree (r:=3771) (h:=41472) (l03967 L) (l03968 L) (l03969 L)


theorem branch03639 {P : Nat → Prop} (L : Laws P) : AtRow P 17595 41472 :=
  splitThree (r:=17595) (h:=41472) (l03977 L) (l03978 L) (l03979 L)


theorem branch03640 {P : Nat → Prop} (L : Laws P) : AtRow P 31419 41472 :=
  splitThree (r:=31419) (h:=41472) (l03964 L) (l03965 L) (l03966 L)


theorem branch03641 {P : Nat → Prop} (L : Laws P) : AtRow P 3771 13824 :=
  splitThree (r:=3771) (h:=13824) (branch03638 L) (branch03639 L) (branch03640 L)


theorem branch03642 {P : Nat → Prop} (L : Laws P) : AtRow P 8379 41472 :=
  splitThree (r:=8379) (h:=41472) (l04066 L) (l04067 L) (l04068 L)


theorem branch03643 {P : Nat → Prop} (L : Laws P) : AtRow P 22203 41472 :=
  splitThree (r:=22203) (h:=41472) (l04058 L) (l04059 L) (l04060 L)


theorem branch03644 {P : Nat → Prop} (L : Laws P) : AtRow P 36027 41472 :=
  splitThree (r:=36027) (h:=41472) (l04063 L) (l04064 L) (l04065 L)


theorem branch03645 {P : Nat → Prop} (L : Laws P) : AtRow P 8379 13824 :=
  splitThree (r:=8379) (h:=13824) (branch03642 L) (branch03643 L) (branch03644 L)


theorem branch03646 {P : Nat → Prop} (L : Laws P) : AtRow P 12987 41472 :=
  splitThree (r:=12987) (h:=41472) (l03941 L) (l03942 L) (l03943 L)


theorem branch03647 {P : Nat → Prop} (L : Laws P) : AtRow P 26811 41472 :=
  splitThree (r:=26811) (h:=41472) (l03947 L) (l03948 L) (l03949 L)


theorem branch03648 {P : Nat → Prop} (L : Laws P) : AtRow P 40635 41472 :=
  splitThree (r:=40635) (h:=41472) (l03958 L) (l03959 L) (l03960 L)


theorem branch03649 {P : Nat → Prop} (L : Laws P) : AtRow P 12987 13824 :=
  splitThree (r:=12987) (h:=13824) (branch03646 L) (branch03647 L) (branch03648 L)


theorem branch03650 {P : Nat → Prop} (L : Laws P) : AtRow P 3771 4608 :=
  splitThree (r:=3771) (h:=4608) (branch03641 L) (branch03645 L) (branch03649 L)


theorem branch03651 {P : Nat → Prop} (L : Laws P) : AtRow P 1467 2304 :=
  splitTwo (r:=1467) (h:=2304) (branch03637 L) (branch03650 L)


theorem branch03652 {P : Nat → Prop} (L : Laws P) : AtRow P 315 1152 :=
  splitTwo (r:=315) (h:=1152) (branch03621 L) (branch03651 L)


theorem branch03653 {P : Nat → Prop} (L : Laws P) : AtRow P 699 41472 :=
  splitThree (r:=699) (h:=41472) (l04201 L) (l04202 L) (l04203 L)


theorem branch03654 {P : Nat → Prop} (L : Laws P) : AtRow P 14523 41472 :=
  splitThree (r:=14523) (h:=41472) (l04213 L) (l04214 L) (l04215 L)


theorem branch03655 {P : Nat → Prop} (L : Laws P) : AtRow P 28347 41472 :=
  splitThree (r:=28347) (h:=41472) (l04219 L) (l04220 L) (l04221 L)


theorem branch03656 {P : Nat → Prop} (L : Laws P) : AtRow P 699 13824 :=
  splitThree (r:=699) (h:=13824) (branch03653 L) (branch03654 L) (branch03655 L)


theorem branch03657 {P : Nat → Prop} (L : Laws P) : AtRow P 5108667 8957952 :=
  splitThree (r:=5108667) (h:=8957952) (l12013 L) (l12014 L) (l12015 L)


theorem branch03658 {P : Nat → Prop} (L : Laws P) : AtRow P 629691 4478976 :=
  splitTwo (r:=629691) (h:=4478976) (l11921 L) (branch03657 L)


theorem branch03659 {P : Nat → Prop} (L : Laws P) : AtRow P 629691 1492992 :=
  splitThree (r:=629691) (h:=1492992) (branch03658 L) (l11681 L) (l11682 L)


theorem branch03660 {P : Nat → Prop} (L : Laws P) : AtRow P 629691 746496 :=
  splitTwo (r:=629691) (h:=746496) (branch03659 L) (l11269 L)


theorem branch03661 {P : Nat → Prop} (L : Laws P) : AtRow P 132027 248832 :=
  splitThree (r:=132027) (h:=248832) (l10335 L) (l10961 L) (branch03660 L)


theorem branch03662 {P : Nat → Prop} (L : Laws P) : AtRow P 7611 124416 :=
  splitTwo (r:=7611) (h:=124416) (l09587 L) (branch03661 L)


theorem branch03663 {P : Nat → Prop} (L : Laws P) : AtRow P 214971 248832 :=
  splitThree (r:=214971) (h:=248832) (l10336 L) (l10337 L) (l10338 L)


theorem branch03664 {P : Nat → Prop} (L : Laws P) : AtRow P 90555 124416 :=
  splitTwo (r:=90555) (h:=124416) (l09588 L) (branch03663 L)


theorem branch03665 {P : Nat → Prop} (L : Laws P) : AtRow P 7611 41472 :=
  splitThree (r:=7611) (h:=41472) (branch03662 L) (l07804 L) (branch03664 L)


theorem branch03666 {P : Nat → Prop} (L : Laws P) : AtRow P 21435 248832 :=
  splitThree (r:=21435) (h:=248832) (l10329 L) (l10330 L) (l10331 L)


theorem branch03667 {P : Nat → Prop} (L : Laws P) : AtRow P 21435 124416 :=
  splitTwo (r:=21435) (h:=124416) (branch03666 L) (l09585 L)


theorem branch03668 {P : Nat → Prop} (L : Laws P) : AtRow P 21435 41472 :=
  splitThree (r:=21435) (h:=41472) (branch03667 L) (l07800 L) (l04204 L)


theorem branch03669 {P : Nat → Prop} (L : Laws P) : AtRow P 35259 41472 :=
  splitThree (r:=35259) (h:=41472) (l04216 L) (l04217 L) (l04218 L)


theorem branch03670 {P : Nat → Prop} (L : Laws P) : AtRow P 7611 13824 :=
  splitThree (r:=7611) (h:=13824) (branch03665 L) (branch03668 L) (branch03669 L)


theorem branch03671 {P : Nat → Prop} (L : Laws P) : AtRow P 699 6912 :=
  splitTwo (r:=699) (h:=6912) (branch03656 L) (branch03670 L)


theorem branch03672 {P : Nat → Prop} (L : Laws P) : AtRow P 4155 41472 :=
  splitThree (r:=4155) (h:=41472) (l04207 L) (l04208 L) (l04209 L)


theorem branch03673 {P : Nat → Prop} (L : Laws P) : AtRow P 59451 746496 :=
  splitTwo (r:=59451) (h:=746496) (l11270 L) (l11271 L)


theorem branch03674 {P : Nat → Prop} (L : Laws P) : AtRow P 59451 248832 :=
  splitThree (r:=59451) (h:=248832) (branch03673 L) (l10339 L) (l10340 L)


theorem branch03675 {P : Nat → Prop} (L : Laws P) : AtRow P 59451 124416 :=
  splitTwo (r:=59451) (h:=124416) (branch03674 L) (l09589 L)


theorem branch03676 {P : Nat → Prop} (L : Laws P) : AtRow P 723003 746496 :=
  splitTwo (r:=723003) (h:=746496) (l11272 L) (l11273 L)


theorem branch03677 {P : Nat → Prop} (L : Laws P) : AtRow P 225339 248832 :=
  splitThree (r:=225339) (h:=248832) (l10341 L) (l10962 L) (branch03676 L)


theorem branch03678 {P : Nat → Prop} (L : Laws P) : AtRow P 100923 124416 :=
  splitTwo (r:=100923) (h:=124416) (l09590 L) (branch03677 L)


theorem branch03679 {P : Nat → Prop} (L : Laws P) : AtRow P 17979 41472 :=
  splitThree (r:=17979) (h:=41472) (l07805 L) (branch03675 L) (branch03678 L)


theorem branch03680 {P : Nat → Prop} (L : Laws P) : AtRow P 114747 248832 :=
  splitThree (r:=114747) (h:=248832) (l10332 L) (l10333 L) (l10334 L)


theorem branch03681 {P : Nat → Prop} (L : Laws P) : AtRow P 114747 124416 :=
  splitTwo (r:=114747) (h:=124416) (branch03680 L) (l09586 L)


theorem branch03682 {P : Nat → Prop} (L : Laws P) : AtRow P 31803 41472 :=
  splitThree (r:=31803) (h:=41472) (l07803 L) (l04206 L) (branch03681 L)


theorem branch03683 {P : Nat → Prop} (L : Laws P) : AtRow P 4155 13824 :=
  splitThree (r:=4155) (h:=13824) (branch03672 L) (branch03679 L) (branch03682 L)


theorem branch03684 {P : Nat → Prop} (L : Laws P) : AtRow P 11067 41472 :=
  splitThree (r:=11067) (h:=41472) (l04205 L) (l07801 L) (l07802 L)


theorem branch03685 {P : Nat → Prop} (L : Laws P) : AtRow P 24891 41472 :=
  splitThree (r:=24891) (h:=41472) (l04210 L) (l04211 L) (l04212 L)


theorem branch03686 {P : Nat → Prop} (L : Laws P) : AtRow P 38715 41472 :=
  splitThree (r:=38715) (h:=41472) (l04222 L) (l07806 L) (l07807 L)


theorem branch03687 {P : Nat → Prop} (L : Laws P) : AtRow P 11067 13824 :=
  splitThree (r:=11067) (h:=13824) (branch03684 L) (branch03685 L) (branch03686 L)


theorem branch03688 {P : Nat → Prop} (L : Laws P) : AtRow P 4155 6912 :=
  splitTwo (r:=4155) (h:=6912) (branch03683 L) (branch03687 L)


theorem branch03689 {P : Nat → Prop} (L : Laws P) : AtRow P 699 3456 :=
  splitTwo (r:=699) (h:=3456) (branch03671 L) (branch03688 L)


theorem branch03690 {P : Nat → Prop} (L : Laws P) : AtRow P 1851 41472 :=
  splitThree (r:=1851) (h:=41472) (l07779 L) (l07780 L) (l04136 L)


theorem branch03691 {P : Nat → Prop} (L : Laws P) : AtRow P 15675 41472 :=
  splitThree (r:=15675) (h:=41472) (l04144 L) (l07789 L) (l07790 L)


theorem branch03692 {P : Nat → Prop} (L : Laws P) : AtRow P 29499 41472 :=
  splitThree (r:=29499) (h:=41472) (l07795 L) (l07796 L) (l04147 L)


theorem branch03693 {P : Nat → Prop} (L : Laws P) : AtRow P 1851 13824 :=
  splitThree (r:=1851) (h:=13824) (branch03690 L) (branch03691 L) (branch03692 L)


theorem branch03694 {P : Nat → Prop} (L : Laws P) : AtRow P 8763 41472 :=
  splitThree (r:=8763) (h:=41472) (l07793 L) (l04146 L) (l07794 L)


theorem branch03695 {P : Nat → Prop} (L : Laws P) : AtRow P 22587 41472 :=
  splitThree (r:=22587) (h:=41472) (l07781 L) (l07782 L) (l07783 L)


theorem branch03696 {P : Nat → Prop} (L : Laws P) : AtRow P 36411 41472 :=
  splitThree (r:=36411) (h:=41472) (l07791 L) (l04145 L) (l07792 L)


theorem branch03697 {P : Nat → Prop} (L : Laws P) : AtRow P 8763 13824 :=
  splitThree (r:=8763) (h:=13824) (branch03694 L) (branch03695 L) (branch03696 L)


theorem branch03698 {P : Nat → Prop} (L : Laws P) : AtRow P 1851 6912 :=
  splitTwo (r:=1851) (h:=6912) (branch03693 L) (branch03697 L)


theorem branch03699 {P : Nat → Prop} (L : Laws P) : AtRow P 5307 41472 :=
  splitThree (r:=5307) (h:=41472) (l04140 L) (l04141 L) (l04142 L)


theorem branch03700 {P : Nat → Prop} (L : Laws P) : AtRow P 19131 41472 :=
  splitThree (r:=19131) (h:=41472) (l04148 L) (l04149 L) (l04150 L)


theorem branch03701 {P : Nat → Prop} (L : Laws P) : AtRow P 32955 41472 :=
  splitThree (r:=32955) (h:=41472) (l04137 L) (l04138 L) (l04139 L)


theorem branch03702 {P : Nat → Prop} (L : Laws P) : AtRow P 5307 13824 :=
  splitThree (r:=5307) (h:=13824) (branch03699 L) (branch03700 L) (branch03701 L)


theorem branch03703 {P : Nat → Prop} (L : Laws P) : AtRow P 12219 41472 :=
  splitThree (r:=12219) (h:=41472) (l07784 L) (l07785 L) (l07786 L)


theorem branch03704 {P : Nat → Prop} (L : Laws P) : AtRow P 26043 41472 :=
  splitThree (r:=26043) (h:=41472) (l07787 L) (l07788 L) (l04143 L)


theorem branch03705 {P : Nat → Prop} (L : Laws P) : AtRow P 39867 41472 :=
  splitThree (r:=39867) (h:=41472) (l07797 L) (l04151 L) (l07798 L)


theorem branch03706 {P : Nat → Prop} (L : Laws P) : AtRow P 12219 13824 :=
  splitThree (r:=12219) (h:=13824) (branch03703 L) (branch03704 L) (branch03705 L)


theorem branch03707 {P : Nat → Prop} (L : Laws P) : AtRow P 5307 6912 :=
  splitTwo (r:=5307) (h:=6912) (branch03702 L) (branch03706 L)


theorem branch03708 {P : Nat → Prop} (L : Laws P) : AtRow P 1851 3456 :=
  splitTwo (r:=1851) (h:=3456) (branch03698 L) (branch03707 L)


theorem branch03709 {P : Nat → Prop} (L : Laws P) : AtRow P 699 1152 :=
  splitThree (r:=699) (h:=1152) (branch03689 L) (branch03708 L) (l00158 L)


theorem branch03710 {P : Nat → Prop} (L : Laws P) : AtRow P 1083 41472 :=
  splitThree (r:=1083) (h:=41472) (l03708 L) (l03709 L) (l03710 L)


theorem branch03711 {P : Nat → Prop} (L : Laws P) : AtRow P 40698939 53747712 :=
  splitTwo (r:=40698939) (h:=53747712) (l12135 L) (l12136 L)


theorem branch03712 {P : Nat → Prop} (L : Laws P) : AtRow P 13825083 26873856 :=
  splitTwo (r:=13825083) (h:=26873856) (l12088 L) (branch03711 L)


theorem branch03713 {P : Nat → Prop} (L : Laws P) : AtRow P 22783035 53747712 :=
  splitTwo (r:=22783035) (h:=53747712) (l12137 L) (l12138 L)


theorem branch03714 {P : Nat → Prop} (L : Laws P) : AtRow P 22783035 26873856 :=
  splitTwo (r:=22783035) (h:=26873856) (branch03713 L) (l12089 L)


theorem branch03715 {P : Nat → Prop} (L : Laws P) : AtRow P 4867131 8957952 :=
  splitThree (r:=4867131) (h:=8957952) (l12012 L) (branch03712 L) (branch03714 L)


theorem branch03716 {P : Nat → Prop} (L : Laws P) : AtRow P 388155 4478976 :=
  splitTwo (r:=388155) (h:=4478976) (l11918 L) (branch03715 L)


theorem branch03717 {P : Nat → Prop} (L : Laws P) : AtRow P 388155 1492992 :=
  splitThree (r:=388155) (h:=1492992) (branch03716 L) (l11677 L) (l11678 L)


theorem branch03718 {P : Nat → Prop} (L : Laws P) : AtRow P 2627643 4478976 :=
  splitTwo (r:=2627643) (h:=4478976) (l11919 L) (l11920 L)


theorem branch03719 {P : Nat → Prop} (L : Laws P) : AtRow P 1134651 1492992 :=
  splitThree (r:=1134651) (h:=1492992) (l11679 L) (branch03718 L) (l11680 L)


theorem branch03720 {P : Nat → Prop} (L : Laws P) : AtRow P 388155 746496 :=
  splitTwo (r:=388155) (h:=746496) (branch03717 L) (branch03719 L)


theorem branch03721 {P : Nat → Prop} (L : Laws P) : AtRow P 139323 248832 :=
  splitThree (r:=139323) (h:=248832) (l10311 L) (branch03720 L) (l10312 L)


theorem branch03722 {P : Nat → Prop} (L : Laws P) : AtRow P 14907 124416 :=
  splitTwo (r:=14907) (h:=124416) (l09541 L) (branch03721 L)


theorem branch03723 {P : Nat → Prop} (L : Laws P) : AtRow P 14907 41472 :=
  splitThree (r:=14907) (h:=41472) (branch03722 L) (l01420 L) (l03722 L)


theorem branch03724 {P : Nat → Prop} (L : Laws P) : AtRow P 194619 248832 :=
  splitThree (r:=194619) (h:=248832) (l10313 L) (l10314 L) (l10315 L)


theorem branch03725 {P : Nat → Prop} (L : Laws P) : AtRow P 70203 124416 :=
  splitTwo (r:=70203) (h:=124416) (l09542 L) (branch03724 L)


theorem branch03726 {P : Nat → Prop} (L : Laws P) : AtRow P 28731 41472 :=
  splitThree (r:=28731) (h:=41472) (l07636 L) (branch03725 L) (l07637 L)


theorem branch03727 {P : Nat → Prop} (L : Laws P) : AtRow P 1083 13824 :=
  splitThree (r:=1083) (h:=13824) (branch03710 L) (branch03723 L) (branch03726 L)


theorem branch03728 {P : Nat → Prop} (L : Laws P) : AtRow P 7995 41472 :=
  splitThree (r:=7995) (h:=41472) (l07633 L) (l07634 L) (l07635 L)


theorem branch03729 {P : Nat → Prop} (L : Laws P) : AtRow P 21819 41472 :=
  splitThree (r:=21819) (h:=41472) (l03711 L) (l03712 L) (l03713 L)


theorem branch03730 {P : Nat → Prop} (L : Laws P) : AtRow P 35643 41472 :=
  splitThree (r:=35643) (h:=41472) (l03723 L) (l03724 L) (l01421 L)


theorem branch03731 {P : Nat → Prop} (L : Laws P) : AtRow P 7995 13824 :=
  splitThree (r:=7995) (h:=13824) (branch03728 L) (branch03729 L) (branch03730 L)


theorem branch03732 {P : Nat → Prop} (L : Laws P) : AtRow P 1083 6912 :=
  splitTwo (r:=1083) (h:=6912) (branch03727 L) (branch03731 L)


theorem branch03733 {P : Nat → Prop} (L : Laws P) : AtRow P 39859131 53747712 :=
  splitTwo (r:=39859131) (h:=53747712) (l12131 L) (l12132 L)


theorem branch03734 {P : Nat → Prop} (L : Laws P) : AtRow P 12985275 26873856 :=
  splitTwo (r:=12985275) (h:=26873856) (l12086 L) (branch03733 L)


theorem branch03735 {P : Nat → Prop} (L : Laws P) : AtRow P 21943227 53747712 :=
  splitTwo (r:=21943227) (h:=53747712) (l12133 L) (l12134 L)


theorem branch03736 {P : Nat → Prop} (L : Laws P) : AtRow P 21943227 26873856 :=
  splitTwo (r:=21943227) (h:=26873856) (branch03735 L) (l12087 L)


theorem branch03737 {P : Nat → Prop} (L : Laws P) : AtRow P 4027323 8957952 :=
  splitThree (r:=4027323) (h:=8957952) (l12011 L) (branch03734 L) (branch03736 L)


theorem branch03738 {P : Nat → Prop} (L : Laws P) : AtRow P 4027323 4478976 :=
  splitTwo (r:=4027323) (h:=4478976) (branch03737 L) (l11917 L)


theorem branch03739 {P : Nat → Prop} (L : Laws P) : AtRow P 1041339 1492992 :=
  splitThree (r:=1041339) (h:=1492992) (l11675 L) (l11676 L) (branch03738 L)


theorem branch03740 {P : Nat → Prop} (L : Laws P) : AtRow P 294843 746496 :=
  splitTwo (r:=294843) (h:=746496) (l11250 L) (branch03739 L)


theorem branch03741 {P : Nat → Prop} (L : Laws P) : AtRow P 46011 248832 :=
  splitThree (r:=46011) (h:=248832) (l10309 L) (branch03740 L) (l10310 L)


theorem branch03742 {P : Nat → Prop} (L : Laws P) : AtRow P 46011 124416 :=
  splitTwo (r:=46011) (h:=124416) (branch03741 L) (l09540 L)


theorem branch03743 {P : Nat → Prop} (L : Laws P) : AtRow P 4539 41472 :=
  splitThree (r:=4539) (h:=41472) (l03719 L) (branch03742 L) (l01418 L)


theorem branch03744 {P : Nat → Prop} (L : Laws P) : AtRow P 101307 248832 :=
  splitThree (r:=101307) (h:=248832) (l10316 L) (l10317 L) (l10318 L)


theorem branch03745 {P : Nat → Prop} (L : Laws P) : AtRow P 101307 124416 :=
  splitTwo (r:=101307) (h:=124416) (branch03744 L) (l09543 L)


theorem branch03746 {P : Nat → Prop} (L : Laws P) : AtRow P 18363 41472 :=
  splitThree (r:=18363) (h:=41472) (l07638 L) (l03725 L) (branch03745 L)


theorem branch03747 {P : Nat → Prop} (L : Laws P) : AtRow P 32187 41472 :=
  splitThree (r:=32187) (h:=41472) (l03717 L) (l01417 L) (l03718 L)


theorem branch03748 {P : Nat → Prop} (L : Laws P) : AtRow P 4539 13824 :=
  splitThree (r:=4539) (h:=13824) (branch03743 L) (branch03746 L) (branch03747 L)


theorem branch03749 {P : Nat → Prop} (L : Laws P) : AtRow P 11451 41472 :=
  splitThree (r:=11451) (h:=41472) (l03714 L) (l03715 L) (l03716 L)


theorem branch03750 {P : Nat → Prop} (L : Laws P) : AtRow P 25275 41472 :=
  splitThree (r:=25275) (h:=41472) (l01419 L) (l03720 L) (l03721 L)


theorem branch03751 {P : Nat → Prop} (L : Laws P) : AtRow P 39099 41472 :=
  splitThree (r:=39099) (h:=41472) (l03726 L) (l03727 L) (l03728 L)


theorem branch03752 {P : Nat → Prop} (L : Laws P) : AtRow P 11451 13824 :=
  splitThree (r:=11451) (h:=13824) (branch03749 L) (branch03750 L) (branch03751 L)


theorem branch03753 {P : Nat → Prop} (L : Laws P) : AtRow P 4539 6912 :=
  splitTwo (r:=4539) (h:=6912) (branch03748 L) (branch03752 L)


theorem branch03754 {P : Nat → Prop} (L : Laws P) : AtRow P 1083 3456 :=
  splitTwo (r:=1083) (h:=3456) (branch03732 L) (branch03753 L)


theorem branch03755 {P : Nat → Prop} (L : Laws P) : AtRow P 2235 41472 :=
  splitThree (r:=2235) (h:=41472) (l03772 L) (l03773 L) (l01430 L)


theorem branch03756 {P : Nat → Prop} (L : Laws P) : AtRow P 22971 41472 :=
  splitThree (r:=22971) (h:=41472) (l01431 L) (l07646 L) (l07647 L)


theorem branch03757 {P : Nat → Prop} (L : Laws P) : AtRow P 2235 20736 :=
  splitTwo (r:=2235) (h:=20736) (branch03755 L) (branch03756 L)


theorem branch03758 {P : Nat → Prop} (L : Laws P) : AtRow P 12603 41472 :=
  splitThree (r:=12603) (h:=41472) (l03774 L) (l01432 L) (l03775 L)


theorem branch03759 {P : Nat → Prop} (L : Laws P) : AtRow P 33339 41472 :=
  splitThree (r:=33339) (h:=41472) (l03776 L) (l07648 L) (l01433 L)


theorem branch03760 {P : Nat → Prop} (L : Laws P) : AtRow P 12603 20736 :=
  splitTwo (r:=12603) (h:=20736) (branch03758 L) (branch03759 L)


theorem branch03761 {P : Nat → Prop} (L : Laws P) : AtRow P 2235 10368 :=
  splitTwo (r:=2235) (h:=10368) (branch03757 L) (branch03760 L)


theorem branch03762 {P : Nat → Prop} (L : Laws P) : AtRow P 5691 41472 :=
  splitThree (r:=5691) (h:=41472) (l03777 L) (l03778 L) (l03779 L)


theorem branch03763 {P : Nat → Prop} (L : Laws P) : AtRow P 26427 41472 :=
  splitThree (r:=26427) (h:=41472) (l03780 L) (l03781 L) (l03782 L)


theorem branch03764 {P : Nat → Prop} (L : Laws P) : AtRow P 5691 20736 :=
  splitTwo (r:=5691) (h:=20736) (branch03762 L) (branch03763 L)


theorem branch03765 {P : Nat → Prop} (L : Laws P) : AtRow P 16059 41472 :=
  splitThree (r:=16059) (h:=41472) (l03783 L) (l03784 L) (l03785 L)


theorem branch03766 {P : Nat → Prop} (L : Laws P) : AtRow P 36795 41472 :=
  splitThree (r:=36795) (h:=41472) (l03786 L) (l03787 L) (l03788 L)


theorem branch03767 {P : Nat → Prop} (L : Laws P) : AtRow P 16059 20736 :=
  splitTwo (r:=16059) (h:=20736) (branch03765 L) (branch03766 L)


theorem branch03768 {P : Nat → Prop} (L : Laws P) : AtRow P 5691 10368 :=
  splitTwo (r:=5691) (h:=10368) (branch03764 L) (branch03767 L)


theorem branch03769 {P : Nat → Prop} (L : Laws P) : AtRow P 2235 3456 :=
  splitThree (r:=2235) (h:=3456) (branch03761 L) (branch03768 L) (l00252 L)


theorem branch03770 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 124416 :=
  splitTwo (r:=3387) (h:=124416) (l09557 L) (l09558 L)


theorem branch03771 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 41472 :=
  splitThree (r:=3387) (h:=41472) (branch03770 L) (l07656 L) (l07657 L)


theorem branch03772 {P : Nat → Prop} (L : Laws P) : AtRow P 17211 41472 :=
  splitThree (r:=17211) (h:=41472) (l03865 L) (l03866 L) (l03867 L)


theorem branch03773 {P : Nat → Prop} (L : Laws P) : AtRow P 31035 41472 :=
  splitThree (r:=31035) (h:=41472) (l07663 L) (l03872 L) (l07664 L)


theorem branch03774 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 13824 :=
  splitThree (r:=3387) (h:=13824) (branch03771 L) (branch03772 L) (branch03773 L)


theorem branch03775 {P : Nat → Prop} (L : Laws P) : AtRow P 10299 41472 :=
  splitThree (r:=10299) (h:=41472) (l03871 L) (l07661 L) (l07662 L)


theorem branch03776 {P : Nat → Prop} (L : Laws P) : AtRow P 24123 41472 :=
  splitThree (r:=24123) (h:=41472) (l07658 L) (l07659 L) (l07660 L)


theorem branch03777 {P : Nat → Prop} (L : Laws P) : AtRow P 37947 41472 :=
  splitThree (r:=37947) (h:=41472) (l03868 L) (l03869 L) (l03870 L)


theorem branch03778 {P : Nat → Prop} (L : Laws P) : AtRow P 10299 13824 :=
  splitThree (r:=10299) (h:=13824) (branch03775 L) (branch03776 L) (branch03777 L)


theorem branch03779 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 6912 :=
  splitTwo (r:=3387) (h:=6912) (branch03774 L) (branch03778 L)


theorem branch03780 {P : Nat → Prop} (L : Laws P) : AtRow P 6843 41472 :=
  splitThree (r:=6843) (h:=41472) (l03859 L) (l03860 L) (l03861 L)


theorem branch03781 {P : Nat → Prop} (L : Laws P) : AtRow P 20667 41472 :=
  splitThree (r:=20667) (h:=41472) (l03873 L) (l03874 L) (l03875 L)


theorem branch03782 {P : Nat → Prop} (L : Laws P) : AtRow P 34491 41472 :=
  splitThree (r:=34491) (h:=41472) (l03856 L) (l03857 L) (l03858 L)


theorem branch03783 {P : Nat → Prop} (L : Laws P) : AtRow P 6843 13824 :=
  splitThree (r:=6843) (h:=13824) (branch03780 L) (branch03781 L) (branch03782 L)


theorem branch03784 {P : Nat → Prop} (L : Laws P) : AtRow P 13755 41472 :=
  splitThree (r:=13755) (h:=41472) (l03853 L) (l03854 L) (l03855 L)


theorem branch03785 {P : Nat → Prop} (L : Laws P) : AtRow P 27579 41472 :=
  splitThree (r:=27579) (h:=41472) (l03862 L) (l03863 L) (l03864 L)


theorem branch03786 {P : Nat → Prop} (L : Laws P) : AtRow P 41403 41472 :=
  splitThree (r:=41403) (h:=41472) (l03876 L) (l03877 L) (l03878 L)


theorem branch03787 {P : Nat → Prop} (L : Laws P) : AtRow P 13755 13824 :=
  splitThree (r:=13755) (h:=13824) (branch03784 L) (branch03785 L) (branch03786 L)


theorem branch03788 {P : Nat → Prop} (L : Laws P) : AtRow P 6843 6912 :=
  splitTwo (r:=6843) (h:=6912) (branch03783 L) (branch03787 L)


theorem branch03789 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 3456 :=
  splitTwo (r:=3387) (h:=3456) (branch03779 L) (branch03788 L)


theorem branch03790 {P : Nat → Prop} (L : Laws P) : AtRow P 1083 1152 :=
  splitThree (r:=1083) (h:=1152) (branch03754 L) (branch03769 L) (branch03789 L)


theorem branch03791 {P : Nat → Prop} (L : Laws P) : AtRow P 315 384 :=
  splitThree (r:=315) (h:=384) (branch03652 L) (branch03709 L) (branch03790 L)


theorem branch03792 {P : Nat → Prop} (L : Laws P) : AtRow P 123 192 :=
  splitTwo (r:=123) (h:=192) (branch03594 L) (branch03791 L)


theorem branch03793 {P : Nat → Prop} (L : Laws P) : AtRow P 27 96 :=
  splitTwo (r:=27) (h:=96) (branch03421 L) (branch03792 L)


theorem branch03794 {P : Nat → Prop} (L : Laws P) : AtRow P 3531 10368 :=
  splitTwo (r:=3531) (h:=10368) (l00545 L) (l00546 L)


theorem branch03795 {P : Nat → Prop} (L : Laws P) : AtRow P 6987 10368 :=
  splitTwo (r:=6987) (h:=10368) (l00547 L) (l00548 L)


theorem branch03796 {P : Nat → Prop} (L : Laws P) : AtRow P 75 3456 :=
  splitThree (r:=75) (h:=3456) (l00249 L) (branch03794 L) (branch03795 L)


theorem branch03797 {P : Nat → Prop} (L : Laws P) : AtRow P 1227 6912 :=
  splitThree (r:=1227) (h:=6912) (l00549 L) (l00553 L) (l00552 L)


theorem branch03798 {P : Nat → Prop} (L : Laws P) : AtRow P 4683 6912 :=
  splitThree (r:=4683) (h:=6912) (l00551 L) (l00550 L) (l00554 L)


theorem branch03799 {P : Nat → Prop} (L : Laws P) : AtRow P 1227 3456 :=
  splitTwo (r:=1227) (h:=3456) (branch03797 L) (branch03798 L)


theorem branch03800 {P : Nat → Prop} (L : Laws P) : AtRow P 2379 6912 :=
  splitThree (r:=2379) (h:=6912) (l00555 L) (l00559 L) (l00558 L)


theorem branch03801 {P : Nat → Prop} (L : Laws P) : AtRow P 5835 6912 :=
  splitThree (r:=5835) (h:=6912) (l00557 L) (l00556 L) (l00560 L)


theorem branch03802 {P : Nat → Prop} (L : Laws P) : AtRow P 2379 3456 :=
  splitTwo (r:=2379) (h:=3456) (branch03800 L) (branch03801 L)


theorem branch03803 {P : Nat → Prop} (L : Laws P) : AtRow P 75 1152 :=
  splitThree (r:=75) (h:=1152) (branch03796 L) (branch03799 L) (branch03802 L)


theorem branch03804 {P : Nat → Prop} (L : Laws P) : AtRow P 459 6912 :=
  splitThree (r:=459) (h:=6912) (l00567 L) (l00571 L) (l00570 L)


theorem branch03805 {P : Nat → Prop} (L : Laws P) : AtRow P 2763 6912 :=
  splitThree (r:=2763) (h:=6912) (l00561 L) (l00565 L) (l00564 L)


theorem branch03806 {P : Nat → Prop} (L : Laws P) : AtRow P 5067 6912 :=
  splitThree (r:=5067) (h:=6912) (l00575 L) (l00574 L) (l00578 L)


theorem branch03807 {P : Nat → Prop} (L : Laws P) : AtRow P 459 2304 :=
  splitThree (r:=459) (h:=2304) (branch03804 L) (branch03805 L) (branch03806 L)


theorem branch03808 {P : Nat → Prop} (L : Laws P) : AtRow P 1611 6912 :=
  splitThree (r:=1611) (h:=6912) (l00573 L) (l00577 L) (l00576 L)


theorem branch03809 {P : Nat → Prop} (L : Laws P) : AtRow P 3915 6912 :=
  splitThree (r:=3915) (h:=6912) (l00569 L) (l00568 L) (l00572 L)


theorem branch03810 {P : Nat → Prop} (L : Laws P) : AtRow P 6219 6912 :=
  splitThree (r:=6219) (h:=6912) (l00563 L) (l00562 L) (l00566 L)


theorem branch03811 {P : Nat → Prop} (L : Laws P) : AtRow P 1611 2304 :=
  splitThree (r:=1611) (h:=2304) (branch03808 L) (branch03809 L) (branch03810 L)


theorem branch03812 {P : Nat → Prop} (L : Laws P) : AtRow P 459 1152 :=
  splitTwo (r:=459) (h:=1152) (branch03807 L) (branch03811 L)


theorem branch03813 {P : Nat → Prop} (L : Laws P) : AtRow P 843 10368 :=
  splitTwo (r:=843) (h:=10368) (l00599 L) (l00600 L)


theorem branch03814 {P : Nat → Prop} (L : Laws P) : AtRow P 4299 10368 :=
  splitTwo (r:=4299) (h:=10368) (l00601 L) (l00602 L)


theorem branch03815 {P : Nat → Prop} (L : Laws P) : AtRow P 843 3456 :=
  splitThree (r:=843) (h:=3456) (branch03813 L) (branch03814 L) (l00256 L)


theorem branch03816 {P : Nat → Prop} (L : Laws P) : AtRow P 1995 6912 :=
  splitThree (r:=1995) (h:=6912) (l00587 L) (l00591 L) (l00590 L)


theorem branch03817 {P : Nat → Prop} (L : Laws P) : AtRow P 5451 6912 :=
  splitThree (r:=5451) (h:=6912) (l00589 L) (l00588 L) (l00592 L)


theorem branch03818 {P : Nat → Prop} (L : Laws P) : AtRow P 1995 3456 :=
  splitTwo (r:=1995) (h:=3456) (branch03816 L) (branch03817 L)


theorem branch03819 {P : Nat → Prop} (L : Laws P) : AtRow P 3147 6912 :=
  splitThree (r:=3147) (h:=6912) (l00593 L) (l00597 L) (l00596 L)


theorem branch03820 {P : Nat → Prop} (L : Laws P) : AtRow P 6603 6912 :=
  splitThree (r:=6603) (h:=6912) (l00595 L) (l00594 L) (l00598 L)


theorem branch03821 {P : Nat → Prop} (L : Laws P) : AtRow P 3147 3456 :=
  splitTwo (r:=3147) (h:=3456) (branch03819 L) (branch03820 L)


theorem branch03822 {P : Nat → Prop} (L : Laws P) : AtRow P 843 1152 :=
  splitThree (r:=843) (h:=1152) (branch03815 L) (branch03818 L) (branch03821 L)


theorem branch03823 {P : Nat → Prop} (L : Laws P) : AtRow P 75 384 :=
  splitThree (r:=75) (h:=384) (branch03803 L) (branch03812 L) (branch03822 L)


theorem branch03824 {P : Nat → Prop} (L : Laws P) : AtRow P 267 13824 :=
  splitThree (r:=267) (h:=13824) (l01065 L) (l01066 L) (l01067 L)


theorem branch03825 {P : Nat → Prop} (L : Laws P) : AtRow P 7179 41472 :=
  splitThree (r:=7179) (h:=41472) (l04267 L) (l07823 L) (l04268 L)


theorem branch03826 {P : Nat → Prop} (L : Laws P) : AtRow P 21003 41472 :=
  splitThree (r:=21003) (h:=41472) (l04260 L) (l07812 L) (l04261 L)


theorem branch03827 {P : Nat → Prop} (L : Laws P) : AtRow P 34827 41472 :=
  splitThree (r:=34827) (h:=41472) (l07820 L) (l07821 L) (l07822 L)


theorem branch03828 {P : Nat → Prop} (L : Laws P) : AtRow P 7179 13824 :=
  splitThree (r:=7179) (h:=13824) (branch03825 L) (branch03826 L) (branch03827 L)


theorem branch03829 {P : Nat → Prop} (L : Laws P) : AtRow P 267 6912 :=
  splitTwo (r:=267) (h:=6912) (branch03824 L) (branch03828 L)


theorem branch03830 {P : Nat → Prop} (L : Laws P) : AtRow P 3723 41472 :=
  splitThree (r:=3723) (h:=41472) (l04266 L) (l07815 L) (l07816 L)


theorem branch03831 {P : Nat → Prop} (L : Laws P) : AtRow P 17547 41472 :=
  splitThree (r:=17547) (h:=41472) (l07824 L) (l04269 L) (l04270 L)


theorem branch03832 {P : Nat → Prop} (L : Laws P) : AtRow P 31371 41472 :=
  splitThree (r:=31371) (h:=41472) (l04263 L) (l04264 L) (l04265 L)


theorem branch03833 {P : Nat → Prop} (L : Laws P) : AtRow P 3723 13824 :=
  splitThree (r:=3723) (h:=13824) (branch03830 L) (branch03831 L) (branch03832 L)


theorem branch03834 {P : Nat → Prop} (L : Laws P) : AtRow P 10635 41472 :=
  splitThree (r:=10635) (h:=41472) (l04262 L) (l07813 L) (l07814 L)


theorem branch03835 {P : Nat → Prop} (L : Laws P) : AtRow P 24459 41472 :=
  splitThree (r:=24459) (h:=41472) (l07817 L) (l07818 L) (l07819 L)


theorem branch03836 {P : Nat → Prop} (L : Laws P) : AtRow P 38283 41472 :=
  splitThree (r:=38283) (h:=41472) (l04271 L) (l07825 L) (l04272 L)


theorem branch03837 {P : Nat → Prop} (L : Laws P) : AtRow P 10635 13824 :=
  splitThree (r:=10635) (h:=13824) (branch03834 L) (branch03835 L) (branch03836 L)


theorem branch03838 {P : Nat → Prop} (L : Laws P) : AtRow P 3723 6912 :=
  splitTwo (r:=3723) (h:=6912) (branch03833 L) (branch03837 L)


theorem branch03839 {P : Nat → Prop} (L : Laws P) : AtRow P 267 3456 :=
  splitTwo (r:=267) (h:=3456) (branch03829 L) (branch03838 L)


theorem branch03840 {P : Nat → Prop} (L : Laws P) : AtRow P 1419 41472 :=
  splitThree (r:=1419) (h:=41472) (l04273 L) (l04274 L) (l04275 L)


theorem branch03841 {P : Nat → Prop} (L : Laws P) : AtRow P 15243 41472 :=
  splitThree (r:=15243) (h:=41472) (l04283 L) (l07826 L) (l07827 L)


theorem branch03842 {P : Nat → Prop} (L : Laws P) : AtRow P 29067 41472 :=
  splitThree (r:=29067) (h:=41472) (l07833 L) (l07834 L) (l07835 L)


theorem branch03843 {P : Nat → Prop} (L : Laws P) : AtRow P 1419 13824 :=
  splitThree (r:=1419) (h:=13824) (branch03840 L) (branch03841 L) (branch03842 L)


theorem branch03844 {P : Nat → Prop} (L : Laws P) : AtRow P 8331 41472 :=
  splitThree (r:=8331) (h:=41472) (l07830 L) (l07831 L) (l07832 L)


theorem branch03845 {P : Nat → Prop} (L : Laws P) : AtRow P 22155 41472 :=
  splitThree (r:=22155) (h:=41472) (l04276 L) (l04277 L) (l04278 L)


theorem branch03846 {P : Nat → Prop} (L : Laws P) : AtRow P 35979 41472 :=
  splitThree (r:=35979) (h:=41472) (l07828 L) (l04284 L) (l07829 L)


theorem branch03847 {P : Nat → Prop} (L : Laws P) : AtRow P 8331 13824 :=
  splitThree (r:=8331) (h:=13824) (branch03844 L) (branch03845 L) (branch03846 L)


theorem branch03848 {P : Nat → Prop} (L : Laws P) : AtRow P 1419 6912 :=
  splitTwo (r:=1419) (h:=6912) (branch03843 L) (branch03847 L)


theorem branch03849 {P : Nat → Prop} (L : Laws P) : AtRow P 4875 13824 :=
  splitThree (r:=4875) (h:=13824) (l01069 L) (l01070 L) (l01068 L)


theorem branch03850 {P : Nat → Prop} (L : Laws P) : AtRow P 11787 41472 :=
  splitThree (r:=11787) (h:=41472) (l04279 L) (l04280 L) (l04281 L)


theorem branch03851 {P : Nat → Prop} (L : Laws P) : AtRow P 25611 746496 :=
  splitTwo (r:=25611) (h:=746496) (l11274 L) (l11275 L)


theorem branch03852 {P : Nat → Prop} (L : Laws P) : AtRow P 25611 248832 :=
  splitThree (r:=25611) (h:=248832) (branch03851 L) (l10342 L) (l10343 L)


theorem branch03853 {P : Nat → Prop} (L : Laws P) : AtRow P 25611 124416 :=
  splitTwo (r:=25611) (h:=124416) (branch03852 L) (l09599 L)


theorem branch03854 {P : Nat → Prop} (L : Laws P) : AtRow P 191499 248832 :=
  splitThree (r:=191499) (h:=248832) (l10344 L) (l10345 L) (l10346 L)


theorem branch03855 {P : Nat → Prop} (L : Laws P) : AtRow P 67083 124416 :=
  splitTwo (r:=67083) (h:=124416) (l09600 L) (branch03854 L)


theorem branch03856 {P : Nat → Prop} (L : Laws P) : AtRow P 25611 41472 :=
  splitThree (r:=25611) (h:=41472) (branch03853 L) (branch03855 L) (l04282 L)


theorem branch03857 {P : Nat → Prop} (L : Laws P) : AtRow P 39435 41472 :=
  splitThree (r:=39435) (h:=41472) (l07836 L) (l07837 L) (l07838 L)


theorem branch03858 {P : Nat → Prop} (L : Laws P) : AtRow P 11787 13824 :=
  splitThree (r:=11787) (h:=13824) (branch03850 L) (branch03856 L) (branch03857 L)


theorem branch03859 {P : Nat → Prop} (L : Laws P) : AtRow P 4875 6912 :=
  splitTwo (r:=4875) (h:=6912) (branch03849 L) (branch03858 L)


theorem branch03860 {P : Nat → Prop} (L : Laws P) : AtRow P 1419 3456 :=
  splitTwo (r:=1419) (h:=3456) (branch03848 L) (branch03859 L)


theorem branch03861 {P : Nat → Prop} (L : Laws P) : AtRow P 26763 41472 :=
  splitThree (r:=26763) (h:=41472) (l07839 L) (l07840 L) (l07841 L)


theorem branch03862 {P : Nat → Prop} (L : Laws P) : AtRow P 6027 20736 :=
  splitTwo (r:=6027) (h:=20736) (l01071 L) (branch03861 L)


theorem branch03863 {P : Nat → Prop} (L : Laws P) : AtRow P 16395 41472 :=
  splitThree (r:=16395) (h:=41472) (l04285 L) (l04286 L) (l04287 L)


theorem branch03864 {P : Nat → Prop} (L : Laws P) : AtRow P 16395 20736 :=
  splitTwo (r:=16395) (h:=20736) (branch03863 L) (l01072 L)


theorem branch03865 {P : Nat → Prop} (L : Laws P) : AtRow P 6027 10368 :=
  splitTwo (r:=6027) (h:=10368) (branch03862 L) (branch03864 L)


theorem branch03866 {P : Nat → Prop} (L : Laws P) : AtRow P 30219 41472 :=
  splitThree (r:=30219) (h:=41472) (l04288 L) (l04289 L) (l04290 L)


theorem branch03867 {P : Nat → Prop} (L : Laws P) : AtRow P 9483 20736 :=
  splitTwo (r:=9483) (h:=20736) (l01073 L) (branch03866 L)


theorem branch03868 {P : Nat → Prop} (L : Laws P) : AtRow P 40587 41472 :=
  splitThree (r:=40587) (h:=41472) (l04291 L) (l04292 L) (l04293 L)


theorem branch03869 {P : Nat → Prop} (L : Laws P) : AtRow P 19851 20736 :=
  splitTwo (r:=19851) (h:=20736) (l01074 L) (branch03868 L)


theorem branch03870 {P : Nat → Prop} (L : Laws P) : AtRow P 9483 10368 :=
  splitTwo (r:=9483) (h:=10368) (branch03867 L) (branch03869 L)


theorem branch03871 {P : Nat → Prop} (L : Laws P) : AtRow P 2571 3456 :=
  splitThree (r:=2571) (h:=3456) (l00257 L) (branch03865 L) (branch03870 L)


theorem branch03872 {P : Nat → Prop} (L : Laws P) : AtRow P 267 1152 :=
  splitThree (r:=267) (h:=1152) (branch03839 L) (branch03860 L) (branch03871 L)


theorem branch03873 {P : Nat → Prop} (L : Laws P) : AtRow P 651 41472 :=
  splitThree (r:=651) (h:=41472) (l03657 L) (l03658 L) (l03659 L)


theorem branch03874 {P : Nat → Prop} (L : Laws P) : AtRow P 14475 41472 :=
  splitThree (r:=14475) (h:=41472) (l03667 L) (l03668 L) (l03669 L)


theorem branch03875 {P : Nat → Prop} (L : Laws P) : AtRow P 28299 41472 :=
  splitThree (r:=28299) (h:=41472) (l03676 L) (l03677 L) (l03678 L)


theorem branch03876 {P : Nat → Prop} (L : Laws P) : AtRow P 651 13824 :=
  splitThree (r:=651) (h:=13824) (branch03873 L) (branch03874 L) (branch03875 L)


theorem branch03877 {P : Nat → Prop} (L : Laws P) : AtRow P 7563 41472 :=
  splitThree (r:=7563) (h:=41472) (l03673 L) (l03674 L) (l03675 L)


theorem branch03878 {P : Nat → Prop} (L : Laws P) : AtRow P 21387 41472 :=
  splitThree (r:=21387) (h:=41472) (l01414 L) (l03660 L) (l03661 L)


theorem branch03879 {P : Nat → Prop} (L : Laws P) : AtRow P 35211 41472 :=
  splitThree (r:=35211) (h:=41472) (l03670 L) (l03671 L) (l03672 L)


theorem branch03880 {P : Nat → Prop} (L : Laws P) : AtRow P 7563 13824 :=
  splitThree (r:=7563) (h:=13824) (branch03877 L) (branch03878 L) (branch03879 L)


theorem branch03881 {P : Nat → Prop} (L : Laws P) : AtRow P 651 6912 :=
  splitTwo (r:=651) (h:=6912) (branch03876 L) (branch03880 L)


theorem branch03882 {P : Nat → Prop} (L : Laws P) : AtRow P 4107 41472 :=
  splitThree (r:=4107) (h:=41472) (l03664 L) (l03665 L) (l03666 L)


theorem branch03883 {P : Nat → Prop} (L : Laws P) : AtRow P 17931 41472 :=
  splitThree (r:=17931) (h:=41472) (l03679 L) (l03680 L) (l03681 L)


theorem branch03884 {P : Nat → Prop} (L : Laws P) : AtRow P 31755 41472 :=
  splitThree (r:=31755) (h:=41472) (l03662 L) (l03663 L) (l01415 L)


theorem branch03885 {P : Nat → Prop} (L : Laws P) : AtRow P 4107 13824 :=
  splitThree (r:=4107) (h:=13824) (branch03882 L) (branch03883 L) (branch03884 L)


theorem branch03886 {P : Nat → Prop} (L : Laws P) : AtRow P 11019 13824 :=
  splitThree (r:=11019) (h:=13824) (l01025 L) (l01026 L) (l01027 L)


theorem branch03887 {P : Nat → Prop} (L : Laws P) : AtRow P 4107 6912 :=
  splitTwo (r:=4107) (h:=6912) (branch03885 L) (branch03886 L)


theorem branch03888 {P : Nat → Prop} (L : Laws P) : AtRow P 651 3456 :=
  splitTwo (r:=651) (h:=3456) (branch03881 L) (branch03887 L)


theorem branch03889 {P : Nat → Prop} (L : Laws P) : AtRow P 22539 41472 :=
  splitThree (r:=22539) (h:=41472) (l07613 L) (l07614 L) (l03638 L)


theorem branch03890 {P : Nat → Prop} (L : Laws P) : AtRow P 1803 20736 :=
  splitTwo (r:=1803) (h:=20736) (l01020 L) (branch03889 L)


theorem branch03891 {P : Nat → Prop} (L : Laws P) : AtRow P 12171 41472 :=
  splitThree (r:=12171) (h:=41472) (l03639 L) (l07615 L) (l07616 L)


theorem branch03892 {P : Nat → Prop} (L : Laws P) : AtRow P 32907 124416 :=
  splitTwo (r:=32907) (h:=124416) (l09534 L) (l09535 L)


theorem branch03893 {P : Nat → Prop} (L : Laws P) : AtRow P 32907 41472 :=
  splitThree (r:=32907) (h:=41472) (branch03892 L) (l03640 L) (l07617 L)


theorem branch03894 {P : Nat → Prop} (L : Laws P) : AtRow P 12171 20736 :=
  splitTwo (r:=12171) (h:=20736) (branch03891 L) (branch03893 L)


theorem branch03895 {P : Nat → Prop} (L : Laws P) : AtRow P 1803 10368 :=
  splitTwo (r:=1803) (h:=10368) (branch03890 L) (branch03894 L)


theorem branch03896 {P : Nat → Prop} (L : Laws P) : AtRow P 8715 41472 :=
  splitThree (r:=8715) (h:=41472) (l03641 L) (l01411 L) (l03642 L)


theorem branch03897 {P : Nat → Prop} (L : Laws P) : AtRow P 8715 20736 :=
  splitTwo (r:=8715) (h:=20736) (branch03896 L) (l01021 L)


theorem branch03898 {P : Nat → Prop} (L : Laws P) : AtRow P 19083 41472 :=
  splitThree (r:=19083) (h:=41472) (l01412 L) (l03643 L) (l03644 L)


theorem branch03899 {P : Nat → Prop} (L : Laws P) : AtRow P 39819 41472 :=
  splitThree (r:=39819) (h:=41472) (l03645 L) (l01413 L) (l03646 L)


theorem branch03900 {P : Nat → Prop} (L : Laws P) : AtRow P 19083 20736 :=
  splitTwo (r:=19083) (h:=20736) (branch03898 L) (branch03899 L)


theorem branch03901 {P : Nat → Prop} (L : Laws P) : AtRow P 8715 10368 :=
  splitTwo (r:=8715) (h:=10368) (branch03897 L) (branch03900 L)


theorem branch03902 {P : Nat → Prop} (L : Laws P) : AtRow P 1803 3456 :=
  splitThree (r:=1803) (h:=3456) (branch03895 L) (l00250 L) (branch03901 L)


theorem branch03903 {P : Nat → Prop} (L : Laws P) : AtRow P 2955 41472 :=
  splitThree (r:=2955) (h:=41472) (l03647 L) (l03648 L) (l03649 L)


theorem branch03904 {P : Nat → Prop} (L : Laws P) : AtRow P 16779 41472 :=
  splitThree (r:=16779) (h:=41472) (l07622 L) (l03653 L) (l07623 L)


theorem branch03905 {P : Nat → Prop} (L : Laws P) : AtRow P 30603 41472 :=
  splitThree (r:=30603) (h:=41472) (l07627 L) (l07628 L) (l07629 L)


theorem branch03906 {P : Nat → Prop} (L : Laws P) : AtRow P 2955 13824 :=
  splitThree (r:=2955) (h:=13824) (branch03903 L) (branch03904 L) (branch03905 L)


theorem branch03907 {P : Nat → Prop} (L : Laws P) : AtRow P 9867 41472 :=
  splitThree (r:=9867) (h:=41472) (l03655 L) (l07626 L) (l03656 L)


theorem branch03908 {P : Nat → Prop} (L : Laws P) : AtRow P 23691 124416 :=
  splitTwo (r:=23691) (h:=124416) (l09536 L) (l09537 L)


theorem branch03909 {P : Nat → Prop} (L : Laws P) : AtRow P 106635 124416 :=
  splitTwo (r:=106635) (h:=124416) (l09538 L) (l09539 L)


theorem branch03910 {P : Nat → Prop} (L : Laws P) : AtRow P 23691 41472 :=
  splitThree (r:=23691) (h:=41472) (branch03908 L) (l03650 L) (branch03909 L)


theorem branch03911 {P : Nat → Prop} (L : Laws P) : AtRow P 37515 41472 :=
  splitThree (r:=37515) (h:=41472) (l07624 L) (l07625 L) (l03654 L)


theorem branch03912 {P : Nat → Prop} (L : Laws P) : AtRow P 9867 13824 :=
  splitThree (r:=9867) (h:=13824) (branch03907 L) (branch03910 L) (branch03911 L)


theorem branch03913 {P : Nat → Prop} (L : Laws P) : AtRow P 2955 6912 :=
  splitTwo (r:=2955) (h:=6912) (branch03906 L) (branch03912 L)


theorem branch03914 {P : Nat → Prop} (L : Laws P) : AtRow P 6411 13824 :=
  splitThree (r:=6411) (h:=13824) (l01023 L) (l01024 L) (l01022 L)


theorem branch03915 {P : Nat → Prop} (L : Laws P) : AtRow P 13323 41472 :=
  splitThree (r:=13323) (h:=41472) (l07618 L) (l07619 L) (l03651 L)


theorem branch03916 {P : Nat → Prop} (L : Laws P) : AtRow P 27147 41472 :=
  splitThree (r:=27147) (h:=41472) (l03652 L) (l07620 L) (l07621 L)


theorem branch03917 {P : Nat → Prop} (L : Laws P) : AtRow P 40971 41472 :=
  splitThree (r:=40971) (h:=41472) (l07630 L) (l07631 L) (l07632 L)


theorem branch03918 {P : Nat → Prop} (L : Laws P) : AtRow P 13323 13824 :=
  splitThree (r:=13323) (h:=13824) (branch03915 L) (branch03916 L) (branch03917 L)


theorem branch03919 {P : Nat → Prop} (L : Laws P) : AtRow P 6411 6912 :=
  splitTwo (r:=6411) (h:=6912) (branch03914 L) (branch03918 L)


theorem branch03920 {P : Nat → Prop} (L : Laws P) : AtRow P 2955 3456 :=
  splitTwo (r:=2955) (h:=3456) (branch03913 L) (branch03919 L)


theorem branch03921 {P : Nat → Prop} (L : Laws P) : AtRow P 651 1152 :=
  splitThree (r:=651) (h:=1152) (branch03888 L) (branch03902 L) (branch03920 L)


theorem branch03922 {P : Nat → Prop} (L : Laws P) : AtRow P 1035 41472 :=
  splitThree (r:=1035) (h:=41472) (l07722 L) (l07723 L) (l04102 L)


theorem branch03923 {P : Nat → Prop} (L : Laws P) : AtRow P 14859 41472 :=
  splitThree (r:=14859) (h:=41472) (l07731 L) (l07732 L) (l04108 L)


theorem branch03924 {P : Nat → Prop} (L : Laws P) : AtRow P 28683 41472 :=
  splitThree (r:=28683) (h:=41472) (l04109 L) (l07733 L) (l07734 L)


theorem branch03925 {P : Nat → Prop} (L : Laws P) : AtRow P 1035 13824 :=
  splitThree (r:=1035) (h:=13824) (branch03922 L) (branch03923 L) (branch03924 L)


theorem branch03926 {P : Nat → Prop} (L : Laws P) : AtRow P 5643 41472 :=
  splitThree (r:=5643) (h:=41472) (l04118 L) (l04119 L) (l04120 L)


theorem branch03927 {P : Nat → Prop} (L : Laws P) : AtRow P 19467 41472 :=
  splitThree (r:=19467) (h:=41472) (l07748 L) (l04127 L) (l07749 L)


theorem branch03928 {P : Nat → Prop} (L : Laws P) : AtRow P 33291 41472 :=
  splitThree (r:=33291) (h:=41472) (l04116 L) (l07741 L) (l04117 L)


theorem branch03929 {P : Nat → Prop} (L : Laws P) : AtRow P 5643 13824 :=
  splitThree (r:=5643) (h:=13824) (branch03926 L) (branch03927 L) (branch03928 L)


theorem branch03930 {P : Nat → Prop} (L : Laws P) : AtRow P 51723 124416 :=
  splitTwo (r:=51723) (h:=124416) (l09580 L) (l09581 L)


theorem branch03931 {P : Nat → Prop} (L : Laws P) : AtRow P 10251 41472 :=
  splitThree (r:=10251) (h:=41472) (l07759 L) (branch03930 L) (l04131 L)


theorem branch03932 {P : Nat → Prop} (L : Laws P) : AtRow P 65547 124416 :=
  splitTwo (r:=65547) (h:=124416) (l09574 L) (l09575 L)


theorem branch03933 {P : Nat → Prop} (L : Laws P) : AtRow P 24075 41472 :=
  splitThree (r:=24075) (h:=41472) (l01443 L) (branch03932 L) (l07750 L)


theorem branch03934 {P : Nat → Prop} (L : Laws P) : AtRow P 37899 41472 :=
  splitThree (r:=37899) (h:=41472) (l07757 L) (l04130 L) (l07758 L)


theorem branch03935 {P : Nat → Prop} (L : Laws P) : AtRow P 10251 13824 :=
  splitThree (r:=10251) (h:=13824) (branch03931 L) (branch03933 L) (branch03934 L)


theorem branch03936 {P : Nat → Prop} (L : Laws P) : AtRow P 1035 4608 :=
  splitThree (r:=1035) (h:=4608) (branch03925 L) (branch03929 L) (branch03935 L)


theorem branch03937 {P : Nat → Prop} (L : Laws P) : AtRow P 3339 13824 :=
  splitThree (r:=3339) (h:=13824) (l01052 L) (l01053 L) (l01054 L)


theorem branch03938 {P : Nat → Prop} (L : Laws P) : AtRow P 7947 13824 :=
  splitThree (r:=7947) (h:=13824) (l01048 L) (l01046 L) (l01047 L)


theorem branch03939 {P : Nat → Prop} (L : Laws P) : AtRow P 12555 13824 :=
  splitThree (r:=12555) (h:=13824) (l01049 L) (l01050 L) (l01051 L)


theorem branch03940 {P : Nat → Prop} (L : Laws P) : AtRow P 3339 4608 :=
  splitThree (r:=3339) (h:=4608) (branch03937 L) (branch03938 L) (branch03939 L)


theorem branch03941 {P : Nat → Prop} (L : Laws P) : AtRow P 1035 2304 :=
  splitTwo (r:=1035) (h:=2304) (branch03936 L) (branch03940 L)


theorem branch03942 {P : Nat → Prop} (L : Laws P) : AtRow P 2187 41472 :=
  splitThree (r:=2187) (h:=41472) (l04112 L) (l04113 L) (l07739 L)


theorem branch03943 {P : Nat → Prop} (L : Laws P) : AtRow P 16011 41472 :=
  splitThree (r:=16011) (h:=41472) (l07742 L) (l04121 L) (l07743 L)


theorem branch03944 {P : Nat → Prop} (L : Laws P) : AtRow P 29835 41472 :=
  splitThree (r:=29835) (h:=41472) (l07746 L) (l07747 L) (l04126 L)


theorem branch03945 {P : Nat → Prop} (L : Laws P) : AtRow P 2187 13824 :=
  splitThree (r:=2187) (h:=13824) (branch03942 L) (branch03943 L) (branch03944 L)


theorem branch03946 {P : Nat → Prop} (L : Laws P) : AtRow P 6795 41472 :=
  splitThree (r:=6795) (h:=41472) (l07751 L) (l07752 L) (l07753 L)


theorem branch03947 {P : Nat → Prop} (L : Laws P) : AtRow P 20619 124416 :=
  splitTwo (r:=20619) (h:=124416) (l09582 L) (l09583 L)


theorem branch03948 {P : Nat → Prop} (L : Laws P) : AtRow P 20619 41472 :=
  splitThree (r:=20619) (h:=41472) (branch03947 L) (l07760 L) (l07761 L)


theorem branch03949 {P : Nat → Prop} (L : Laws P) : AtRow P 34443 41472 :=
  splitThree (r:=34443) (h:=41472) (l04128 L) (l04129 L) (l01445 L)


theorem branch03950 {P : Nat → Prop} (L : Laws P) : AtRow P 6795 13824 :=
  splitThree (r:=6795) (h:=13824) (branch03946 L) (branch03948 L) (branch03949 L)


theorem branch03951 {P : Nat → Prop} (L : Laws P) : AtRow P 11403 41472 :=
  splitThree (r:=11403) (h:=41472) (l07724 L) (l04103 L) (l07725 L)


theorem branch03952 {P : Nat → Prop} (L : Laws P) : AtRow P 25227 41472 :=
  splitThree (r:=25227) (h:=41472) (l07729 L) (l04107 L) (l07730 L)


theorem branch03953 {P : Nat → Prop} (L : Laws P) : AtRow P 39051 41472 :=
  splitThree (r:=39051) (h:=41472) (l07737 L) (l07738 L) (l04111 L)


theorem branch03954 {P : Nat → Prop} (L : Laws P) : AtRow P 11403 13824 :=
  splitThree (r:=11403) (h:=13824) (branch03951 L) (branch03952 L) (branch03953 L)


theorem branch03955 {P : Nat → Prop} (L : Laws P) : AtRow P 2187 4608 :=
  splitThree (r:=2187) (h:=4608) (branch03945 L) (branch03950 L) (branch03954 L)


theorem branch03956 {P : Nat → Prop} (L : Laws P) : AtRow P 4491 41472 :=
  splitThree (r:=4491) (h:=41472) (l04105 L) (l07728 L) (l04106 L)


theorem branch03957 {P : Nat → Prop} (L : Laws P) : AtRow P 18315 41472 :=
  splitThree (r:=18315) (h:=41472) (l07735 L) (l04110 L) (l07736 L)


theorem branch03958 {P : Nat → Prop} (L : Laws P) : AtRow P 32139 41472 :=
  splitThree (r:=32139) (h:=41472) (l07726 L) (l07727 L) (l04104 L)


theorem branch03959 {P : Nat → Prop} (L : Laws P) : AtRow P 4491 13824 :=
  splitThree (r:=4491) (h:=13824) (branch03956 L) (branch03957 L) (branch03958 L)


theorem branch03960 {P : Nat → Prop} (L : Laws P) : AtRow P 9099 41472 :=
  splitThree (r:=9099) (h:=41472) (l04123 L) (l04124 L) (l04125 L)


theorem branch03961 {P : Nat → Prop} (L : Laws P) : AtRow P 22923 41472 :=
  splitThree (r:=22923) (h:=41472) (l07740 L) (l04114 L) (l04115 L)


theorem branch03962 {P : Nat → Prop} (L : Laws P) : AtRow P 36747 41472 :=
  splitThree (r:=36747) (h:=41472) (l07744 L) (l07745 L) (l04122 L)


theorem branch03963 {P : Nat → Prop} (L : Laws P) : AtRow P 9099 13824 :=
  splitThree (r:=9099) (h:=13824) (branch03960 L) (branch03961 L) (branch03962 L)


theorem branch03964 {P : Nat → Prop} (L : Laws P) : AtRow P 13707 124416 :=
  splitTwo (r:=13707) (h:=124416) (l09576 L) (l09577 L)


theorem branch03965 {P : Nat → Prop} (L : Laws P) : AtRow P 96651 124416 :=
  splitTwo (r:=96651) (h:=124416) (l09578 L) (l09579 L)


theorem branch03966 {P : Nat → Prop} (L : Laws P) : AtRow P 13707 41472 :=
  splitThree (r:=13707) (h:=41472) (branch03964 L) (l01444 L) (branch03965 L)


theorem branch03967 {P : Nat → Prop} (L : Laws P) : AtRow P 27531 41472 :=
  splitThree (r:=27531) (h:=41472) (l07754 L) (l07755 L) (l07756 L)


theorem branch03968 {P : Nat → Prop} (L : Laws P) : AtRow P 41355 41472 :=
  splitThree (r:=41355) (h:=41472) (l07762 L) (l07763 L) (l07764 L)


theorem branch03969 {P : Nat → Prop} (L : Laws P) : AtRow P 13707 13824 :=
  splitThree (r:=13707) (h:=13824) (branch03966 L) (branch03967 L) (branch03968 L)


theorem branch03970 {P : Nat → Prop} (L : Laws P) : AtRow P 4491 4608 :=
  splitThree (r:=4491) (h:=4608) (branch03959 L) (branch03963 L) (branch03969 L)


theorem branch03971 {P : Nat → Prop} (L : Laws P) : AtRow P 2187 2304 :=
  splitTwo (r:=2187) (h:=2304) (branch03955 L) (branch03970 L)


theorem branch03972 {P : Nat → Prop} (L : Laws P) : AtRow P 1035 1152 :=
  splitTwo (r:=1035) (h:=1152) (branch03941 L) (branch03971 L)


theorem branch03973 {P : Nat → Prop} (L : Laws P) : AtRow P 267 384 :=
  splitThree (r:=267) (h:=384) (branch03872 L) (branch03921 L) (branch03972 L)


theorem branch03974 {P : Nat → Prop} (L : Laws P) : AtRow P 75 192 :=
  splitTwo (r:=75) (h:=192) (branch03823 L) (branch03973 L)


theorem branch03975 {P : Nat → Prop} (L : Laws P) : AtRow P 171 576 :=
  splitThree (r:=171) (h:=576) (l00093 L) (l00095 L) (l00094 L)


theorem branch03976 {P : Nat → Prop} (L : Laws P) : AtRow P 363 576 :=
  splitThree (r:=363) (h:=576) (l00091 L) (l00090 L) (l00092 L)


theorem branch03977 {P : Nat → Prop} (L : Laws P) : AtRow P 555 576 :=
  splitThree (r:=555) (h:=576) (l00097 L) (l00096 L) (l00098 L)


theorem branch03978 {P : Nat → Prop} (L : Laws P) : AtRow P 171 192 :=
  splitThree (r:=171) (h:=192) (branch03975 L) (branch03976 L) (branch03977 L)


theorem branch03979 {P : Nat → Prop} (L : Laws P) : AtRow P 75 96 :=
  splitTwo (r:=75) (h:=96) (branch03974 L) (branch03978 L)


theorem branch03980 {P : Nat → Prop} (L : Laws P) : AtRow P 27 48 :=
  splitTwo (r:=27) (h:=48) (branch03793 L) (branch03979 L)


theorem branch03981 {P : Nat → Prop} (L : Laws P) : AtRow P 3 24 :=
  splitTwo (r:=3) (h:=24) (branch03278 L) (branch03980 L)


theorem branch03982 {P : Nat → Prop} (L : Laws P) : AtRow P 15 576 :=
  splitThree (r:=15) (h:=576) (l00099 L) (l00101 L) (l00100 L)


theorem branch03983 {P : Nat → Prop} (L : Laws P) : AtRow P 207 576 :=
  splitThree (r:=207) (h:=576) (l00105 L) (l00107 L) (l00106 L)


theorem branch03984 {P : Nat → Prop} (L : Laws P) : AtRow P 399 576 :=
  splitThree (r:=399) (h:=576) (l00103 L) (l00102 L) (l00104 L)


theorem branch03985 {P : Nat → Prop} (L : Laws P) : AtRow P 15 192 :=
  splitThree (r:=15) (h:=192) (branch03982 L) (branch03983 L) (branch03984 L)


theorem branch03986 {P : Nat → Prop} (L : Laws P) : AtRow P 111 41472 :=
  splitThree (r:=111) (h:=41472) (l04742 L) (l04743 L) (l04744 L)


theorem branch03987 {P : Nat → Prop} (L : Laws P) : AtRow P 13935 41472 :=
  splitThree (r:=13935) (h:=41472) (l04757 L) (l04758 L) (l04759 L)


theorem branch03988 {P : Nat → Prop} (L : Laws P) : AtRow P 27759 41472 :=
  splitThree (r:=27759) (h:=41472) (l04766 L) (l04767 L) (l04768 L)


theorem branch03989 {P : Nat → Prop} (L : Laws P) : AtRow P 111 13824 :=
  splitThree (r:=111) (h:=13824) (branch03986 L) (branch03987 L) (branch03988 L)


theorem branch03990 {P : Nat → Prop} (L : Laws P) : AtRow P 7023 41472 :=
  splitThree (r:=7023) (h:=41472) (l04763 L) (l04764 L) (l04765 L)


theorem branch03991 {P : Nat → Prop} (L : Laws P) : AtRow P 20847 41472 :=
  splitThree (r:=20847) (h:=41472) (l04745 L) (l04746 L) (l04747 L)


theorem branch03992 {P : Nat → Prop} (L : Laws P) : AtRow P 34671 41472 :=
  splitThree (r:=34671) (h:=41472) (l04760 L) (l04761 L) (l04762 L)


theorem branch03993 {P : Nat → Prop} (L : Laws P) : AtRow P 7023 13824 :=
  splitThree (r:=7023) (h:=13824) (branch03990 L) (branch03991 L) (branch03992 L)


theorem branch03994 {P : Nat → Prop} (L : Laws P) : AtRow P 111 6912 :=
  splitTwo (r:=111) (h:=6912) (branch03989 L) (branch03993 L)


theorem branch03995 {P : Nat → Prop} (L : Laws P) : AtRow P 3567 41472 :=
  splitThree (r:=3567) (h:=41472) (l04751 L) (l04752 L) (l04753 L)


theorem branch03996 {P : Nat → Prop} (L : Laws P) : AtRow P 58863 248832 :=
  splitThree (r:=58863) (h:=248832) (l10497 L) (l10498 L) (l10992 L)


theorem branch03997 {P : Nat → Prop} (L : Laws P) : AtRow P 183279 248832 :=
  splitThree (r:=183279) (h:=248832) (l10993 L) (l10499 L) (l10500 L)


theorem branch03998 {P : Nat → Prop} (L : Laws P) : AtRow P 58863 124416 :=
  splitTwo (r:=58863) (h:=124416) (branch03996 L) (branch03997 L)


theorem branch03999 {P : Nat → Prop} (L : Laws P) : AtRow P 17391 41472 :=
  splitThree (r:=17391) (h:=41472) (l08149 L) (branch03998 L) (l08150 L)


theorem branch04000 {P : Nat → Prop} (L : Laws P) : AtRow P 31215 41472 :=
  splitThree (r:=31215) (h:=41472) (l08146 L) (l08147 L) (l08148 L)


theorem branch04001 {P : Nat → Prop} (L : Laws P) : AtRow P 3567 13824 :=
  splitThree (r:=3567) (h:=13824) (branch03995 L) (branch03999 L) (branch04000 L)


theorem branch04002 {P : Nat → Prop} (L : Laws P) : AtRow P 10479 41472 :=
  splitThree (r:=10479) (h:=41472) (l04748 L) (l04749 L) (l04750 L)


theorem branch04003 {P : Nat → Prop} (L : Laws P) : AtRow P 24303 41472 :=
  splitThree (r:=24303) (h:=41472) (l04754 L) (l04755 L) (l04756 L)


theorem branch04004 {P : Nat → Prop} (L : Laws P) : AtRow P 38127 41472 :=
  splitThree (r:=38127) (h:=41472) (l04769 L) (l04770 L) (l04771 L)


theorem branch04005 {P : Nat → Prop} (L : Laws P) : AtRow P 10479 13824 :=
  splitThree (r:=10479) (h:=13824) (branch04002 L) (branch04003 L) (branch04004 L)


theorem branch04006 {P : Nat → Prop} (L : Laws P) : AtRow P 3567 6912 :=
  splitTwo (r:=3567) (h:=6912) (branch04001 L) (branch04005 L)


theorem branch04007 {P : Nat → Prop} (L : Laws P) : AtRow P 111 3456 :=
  splitTwo (r:=111) (h:=3456) (branch03994 L) (branch04006 L)


theorem branch04008 {P : Nat → Prop} (L : Laws P) : AtRow P 1263 41472 :=
  splitThree (r:=1263) (h:=41472) (l04787 L) (l04788 L) (l01472 L)


theorem branch04009 {P : Nat → Prop} (L : Laws P) : AtRow P 21999 41472 :=
  splitThree (r:=21999) (h:=41472) (l01473 L) (l08166 L) (l08167 L)


theorem branch04010 {P : Nat → Prop} (L : Laws P) : AtRow P 1263 20736 :=
  splitTwo (r:=1263) (h:=20736) (branch04008 L) (branch04009 L)


theorem branch04011 {P : Nat → Prop} (L : Laws P) : AtRow P 11631 41472 :=
  splitThree (r:=11631) (h:=41472) (l04789 L) (l01474 L) (l04790 L)


theorem branch04012 {P : Nat → Prop} (L : Laws P) : AtRow P 32367 41472 :=
  splitThree (r:=32367) (h:=41472) (l04791 L) (l04792 L) (l01475 L)


theorem branch04013 {P : Nat → Prop} (L : Laws P) : AtRow P 11631 20736 :=
  splitTwo (r:=11631) (h:=20736) (branch04011 L) (branch04012 L)


theorem branch04014 {P : Nat → Prop} (L : Laws P) : AtRow P 1263 10368 :=
  splitTwo (r:=1263) (h:=10368) (branch04010 L) (branch04013 L)


theorem branch04015 {P : Nat → Prop} (L : Laws P) : AtRow P 4719 41472 :=
  splitThree (r:=4719) (h:=41472) (l04793 L) (l04794 L) (l04795 L)


theorem branch04016 {P : Nat → Prop} (L : Laws P) : AtRow P 25455 41472 :=
  splitThree (r:=25455) (h:=41472) (l04796 L) (l04797 L) (l04798 L)


theorem branch04017 {P : Nat → Prop} (L : Laws P) : AtRow P 4719 20736 :=
  splitTwo (r:=4719) (h:=20736) (branch04015 L) (branch04016 L)


theorem branch04018 {P : Nat → Prop} (L : Laws P) : AtRow P 15087 41472 :=
  splitThree (r:=15087) (h:=41472) (l04799 L) (l04800 L) (l04801 L)


theorem branch04019 {P : Nat → Prop} (L : Laws P) : AtRow P 35823 41472 :=
  splitThree (r:=35823) (h:=41472) (l04802 L) (l04803 L) (l04804 L)


theorem branch04020 {P : Nat → Prop} (L : Laws P) : AtRow P 15087 20736 :=
  splitTwo (r:=15087) (h:=20736) (branch04018 L) (branch04019 L)


theorem branch04021 {P : Nat → Prop} (L : Laws P) : AtRow P 4719 10368 :=
  splitTwo (r:=4719) (h:=10368) (branch04017 L) (branch04020 L)


theorem branch04022 {P : Nat → Prop} (L : Laws P) : AtRow P 1263 3456 :=
  splitThree (r:=1263) (h:=3456) (branch04014 L) (branch04021 L) (l00268 L)


theorem branch04023 {P : Nat → Prop} (L : Laws P) : AtRow P 2415 41472 :=
  splitThree (r:=2415) (h:=41472) (l04824 L) (l04825 L) (l04826 L)


theorem branch04024 {P : Nat → Prop} (L : Laws P) : AtRow P 16239 41472 :=
  splitThree (r:=16239) (h:=41472) (l04837 L) (l04838 L) (l04839 L)


theorem branch04025 {P : Nat → Prop} (L : Laws P) : AtRow P 30063 41472 :=
  splitThree (r:=30063) (h:=41472) (l04846 L) (l04847 L) (l04848 L)


theorem branch04026 {P : Nat → Prop} (L : Laws P) : AtRow P 2415 13824 :=
  splitThree (r:=2415) (h:=13824) (branch04023 L) (branch04024 L) (branch04025 L)


theorem branch04027 {P : Nat → Prop} (L : Laws P) : AtRow P 9327 41472 :=
  splitThree (r:=9327) (h:=41472) (l04843 L) (l04844 L) (l04845 L)


theorem branch04028 {P : Nat → Prop} (L : Laws P) : AtRow P 23151 41472 :=
  splitThree (r:=23151) (h:=41472) (l04827 L) (l04828 L) (l04829 L)


theorem branch04029 {P : Nat → Prop} (L : Laws P) : AtRow P 36975 41472 :=
  splitThree (r:=36975) (h:=41472) (l04840 L) (l04841 L) (l04842 L)


theorem branch04030 {P : Nat → Prop} (L : Laws P) : AtRow P 9327 13824 :=
  splitThree (r:=9327) (h:=13824) (branch04027 L) (branch04028 L) (branch04029 L)


theorem branch04031 {P : Nat → Prop} (L : Laws P) : AtRow P 2415 6912 :=
  splitTwo (r:=2415) (h:=6912) (branch04026 L) (branch04030 L)


theorem branch04032 {P : Nat → Prop} (L : Laws P) : AtRow P 5871 41472 :=
  splitThree (r:=5871) (h:=41472) (l04833 L) (l04834 L) (l04835 L)


theorem branch04033 {P : Nat → Prop} (L : Laws P) : AtRow P 19695 41472 :=
  splitThree (r:=19695) (h:=41472) (l04849 L) (l04850 L) (l04851 L)


theorem branch04034 {P : Nat → Prop} (L : Laws P) : AtRow P 33519 41472 :=
  splitThree (r:=33519) (h:=41472) (l04830 L) (l04831 L) (l04832 L)


theorem branch04035 {P : Nat → Prop} (L : Laws P) : AtRow P 5871 13824 :=
  splitThree (r:=5871) (h:=13824) (branch04032 L) (branch04033 L) (branch04034 L)


theorem branch04036 {P : Nat → Prop} (L : Laws P) : AtRow P 12783 41472 :=
  splitThree (r:=12783) (h:=41472) (l08192 L) (l08193 L) (l08194 L)


theorem branch04037 {P : Nat → Prop} (L : Laws P) : AtRow P 26607 41472 :=
  splitThree (r:=26607) (h:=41472) (l08195 L) (l04836 L) (l08196 L)


theorem branch04038 {P : Nat → Prop} (L : Laws P) : AtRow P 40431 41472 :=
  splitThree (r:=40431) (h:=41472) (l08197 L) (l08198 L) (l08199 L)


theorem branch04039 {P : Nat → Prop} (L : Laws P) : AtRow P 12783 13824 :=
  splitThree (r:=12783) (h:=13824) (branch04036 L) (branch04037 L) (branch04038 L)


theorem branch04040 {P : Nat → Prop} (L : Laws P) : AtRow P 5871 6912 :=
  splitTwo (r:=5871) (h:=6912) (branch04035 L) (branch04039 L)


theorem branch04041 {P : Nat → Prop} (L : Laws P) : AtRow P 2415 3456 :=
  splitTwo (r:=2415) (h:=3456) (branch04031 L) (branch04040 L)


theorem branch04042 {P : Nat → Prop} (L : Laws P) : AtRow P 111 1152 :=
  splitThree (r:=111) (h:=1152) (branch04007 L) (branch04022 L) (branch04041 L)


theorem branch04043 {P : Nat → Prop} (L : Laws P) : AtRow P 495 41472 :=
  splitThree (r:=495) (h:=41472) (l05078 L) (l08460 L) (l08461 L)


theorem branch04044 {P : Nat → Prop} (L : Laws P) : AtRow P 97263 248832 :=
  splitThree (r:=97263) (h:=248832) (l11007 L) (l10595 L) (l11008 L)


theorem branch04045 {P : Nat → Prop} (L : Laws P) : AtRow P 221679 248832 :=
  splitThree (r:=221679) (h:=248832) (l11009 L) (l11010 L) (l10596 L)


theorem branch04046 {P : Nat → Prop} (L : Laws P) : AtRow P 97263 124416 :=
  splitTwo (r:=97263) (h:=124416) (branch04044 L) (branch04045 L)


theorem branch04047 {P : Nat → Prop} (L : Laws P) : AtRow P 14319 41472 :=
  splitThree (r:=14319) (h:=41472) (l08462 L) (l08463 L) (branch04046 L)


theorem branch04048 {P : Nat → Prop} (L : Laws P) : AtRow P 28143 41472 :=
  splitThree (r:=28143) (h:=41472) (l08464 L) (l08465 L) (l08466 L)


theorem branch04049 {P : Nat → Prop} (L : Laws P) : AtRow P 495 13824 :=
  splitThree (r:=495) (h:=13824) (branch04043 L) (branch04047 L) (branch04048 L)


theorem branch04050 {P : Nat → Prop} (L : Laws P) : AtRow P 5103 41472 :=
  splitThree (r:=5103) (h:=41472) (l08492 L) (l05129 L) (l08493 L)


theorem branch04051 {P : Nat → Prop} (L : Laws P) : AtRow P 18927 41472 :=
  splitThree (r:=18927) (h:=41472) (l08494 L) (l05144 L) (l08495 L)


theorem branch04052 {P : Nat → Prop} (L : Laws P) : AtRow P 32751 41472 :=
  splitThree (r:=32751) (h:=41472) (l08489 L) (l08490 L) (l08491 L)


theorem branch04053 {P : Nat → Prop} (L : Laws P) : AtRow P 5103 13824 :=
  splitThree (r:=5103) (h:=13824) (branch04050 L) (branch04051 L) (branch04052 L)


theorem branch04054 {P : Nat → Prop} (L : Laws P) : AtRow P 9711 41472 :=
  splitThree (r:=9711) (h:=41472) (l08457 L) (l08458 L) (l08459 L)


theorem branch04055 {P : Nat → Prop} (L : Laws P) : AtRow P 23535 41472 :=
  splitThree (r:=23535) (h:=41472) (l08452 L) (l08453 L) (l08454 L)


theorem branch04056 {P : Nat → Prop} (L : Laws P) : AtRow P 37359 41472 :=
  splitThree (r:=37359) (h:=41472) (l08455 L) (l08456 L) (l05068 L)


theorem branch04057 {P : Nat → Prop} (L : Laws P) : AtRow P 9711 13824 :=
  splitThree (r:=9711) (h:=13824) (branch04054 L) (branch04055 L) (branch04056 L)


theorem branch04058 {P : Nat → Prop} (L : Laws P) : AtRow P 495 4608 :=
  splitThree (r:=495) (h:=4608) (branch04049 L) (branch04053 L) (branch04057 L)


theorem branch04059 {P : Nat → Prop} (L : Laws P) : AtRow P 2799 41472 :=
  splitThree (r:=2799) (h:=41472) (l05050 L) (l05051 L) (l05052 L)


theorem branch04060 {P : Nat → Prop} (L : Laws P) : AtRow P 16623 41472 :=
  splitThree (r:=16623) (h:=41472) (l05065 L) (l05066 L) (l05067 L)


theorem branch04061 {P : Nat → Prop} (L : Laws P) : AtRow P 30447 41472 :=
  splitThree (r:=30447) (h:=41472) (l05069 L) (l05070 L) (l05071 L)


theorem branch04062 {P : Nat → Prop} (L : Laws P) : AtRow P 2799 13824 :=
  splitThree (r:=2799) (h:=13824) (branch04059 L) (branch04060 L) (branch04061 L)


theorem branch04063 {P : Nat → Prop} (L : Laws P) : AtRow P 7407 41472 :=
  splitThree (r:=7407) (h:=41472) (l05097 L) (l05098 L) (l05099 L)


theorem branch04064 {P : Nat → Prop} (L : Laws P) : AtRow P 21231 41472 :=
  splitThree (r:=21231) (h:=41472) (l05079 L) (l05080 L) (l05081 L)


theorem branch04065 {P : Nat → Prop} (L : Laws P) : AtRow P 35055 41472 :=
  splitThree (r:=35055) (h:=41472) (l05094 L) (l05095 L) (l05096 L)


theorem branch04066 {P : Nat → Prop} (L : Laws P) : AtRow P 7407 13824 :=
  splitThree (r:=7407) (h:=13824) (branch04063 L) (branch04064 L) (branch04065 L)


theorem branch04067 {P : Nat → Prop} (L : Laws P) : AtRow P 12015 41472 :=
  splitThree (r:=12015) (h:=41472) (l05126 L) (l05127 L) (l05128 L)


theorem branch04068 {P : Nat → Prop} (L : Laws P) : AtRow P 25839 41472 :=
  splitThree (r:=25839) (h:=41472) (l05130 L) (l05131 L) (l05132 L)


theorem branch04069 {P : Nat → Prop} (L : Laws P) : AtRow P 39663 41472 :=
  splitThree (r:=39663) (h:=41472) (l05145 L) (l05146 L) (l05147 L)


theorem branch04070 {P : Nat → Prop} (L : Laws P) : AtRow P 12015 13824 :=
  splitThree (r:=12015) (h:=13824) (branch04067 L) (branch04068 L) (branch04069 L)


theorem branch04071 {P : Nat → Prop} (L : Laws P) : AtRow P 2799 4608 :=
  splitThree (r:=2799) (h:=4608) (branch04062 L) (branch04066 L) (branch04070 L)


theorem branch04072 {P : Nat → Prop} (L : Laws P) : AtRow P 495 2304 :=
  splitTwo (r:=495) (h:=2304) (branch04058 L) (branch04071 L)


theorem branch04073 {P : Nat → Prop} (L : Laws P) : AtRow P 1647 41472 :=
  splitThree (r:=1647) (h:=41472) (l05120 L) (l05121 L) (l05122 L)


theorem branch04074 {P : Nat → Prop} (L : Laws P) : AtRow P 15471 41472 :=
  splitThree (r:=15471) (h:=41472) (l05133 L) (l05134 L) (l05135 L)


theorem branch04075 {P : Nat → Prop} (L : Laws P) : AtRow P 29295 41472 :=
  splitThree (r:=29295) (h:=41472) (l05141 L) (l05142 L) (l05143 L)


theorem branch04076 {P : Nat → Prop} (L : Laws P) : AtRow P 1647 13824 :=
  splitThree (r:=1647) (h:=13824) (branch04073 L) (branch04074 L) (branch04075 L)


theorem branch04077 {P : Nat → Prop} (L : Laws P) : AtRow P 6255 41472 :=
  splitThree (r:=6255) (h:=41472) (l05059 L) (l05060 L) (l05061 L)


theorem branch04078 {P : Nat → Prop} (L : Laws P) : AtRow P 20079 41472 :=
  splitThree (r:=20079) (h:=41472) (l05072 L) (l05073 L) (l05074 L)


theorem branch04079 {P : Nat → Prop} (L : Laws P) : AtRow P 33903 41472 :=
  splitThree (r:=33903) (h:=41472) (l05056 L) (l05057 L) (l05058 L)


theorem branch04080 {P : Nat → Prop} (L : Laws P) : AtRow P 6255 13824 :=
  splitThree (r:=6255) (h:=13824) (branch04077 L) (branch04078 L) (branch04079 L)


theorem branch04081 {P : Nat → Prop} (L : Laws P) : AtRow P 10863 41472 :=
  splitThree (r:=10863) (h:=41472) (l05082 L) (l05083 L) (l05084 L)


theorem branch04082 {P : Nat → Prop} (L : Laws P) : AtRow P 24687 41472 :=
  splitThree (r:=24687) (h:=41472) (l05091 L) (l05092 L) (l05093 L)


theorem branch04083 {P : Nat → Prop} (L : Laws P) : AtRow P 38511 41472 :=
  splitThree (r:=38511) (h:=41472) (l05103 L) (l05104 L) (l05105 L)


theorem branch04084 {P : Nat → Prop} (L : Laws P) : AtRow P 10863 13824 :=
  splitThree (r:=10863) (h:=13824) (branch04081 L) (branch04082 L) (branch04083 L)


theorem branch04085 {P : Nat → Prop} (L : Laws P) : AtRow P 1647 4608 :=
  splitThree (r:=1647) (h:=4608) (branch04076 L) (branch04080 L) (branch04084 L)


theorem branch04086 {P : Nat → Prop} (L : Laws P) : AtRow P 3951 41472 :=
  splitThree (r:=3951) (h:=41472) (l05088 L) (l05089 L) (l05090 L)


theorem branch04087 {P : Nat → Prop} (L : Laws P) : AtRow P 17775 41472 :=
  splitThree (r:=17775) (h:=41472) (l05100 L) (l05101 L) (l05102 L)


theorem branch04088 {P : Nat → Prop} (L : Laws P) : AtRow P 31599 41472 :=
  splitThree (r:=31599) (h:=41472) (l05085 L) (l05086 L) (l05087 L)


theorem branch04089 {P : Nat → Prop} (L : Laws P) : AtRow P 3951 13824 :=
  splitThree (r:=3951) (h:=13824) (branch04086 L) (branch04087 L) (branch04088 L)


theorem branch04090 {P : Nat → Prop} (L : Laws P) : AtRow P 8559 41472 :=
  splitThree (r:=8559) (h:=41472) (l05138 L) (l05139 L) (l05140 L)


theorem branch04091 {P : Nat → Prop} (L : Laws P) : AtRow P 22383 41472 :=
  splitThree (r:=22383) (h:=41472) (l05123 L) (l05124 L) (l05125 L)


theorem branch04092 {P : Nat → Prop} (L : Laws P) : AtRow P 36207 41472 :=
  splitThree (r:=36207) (h:=41472) (l05136 L) (l05137 L) (l01496 L)


theorem branch04093 {P : Nat → Prop} (L : Laws P) : AtRow P 8559 13824 :=
  splitThree (r:=8559) (h:=13824) (branch04090 L) (branch04091 L) (branch04092 L)


theorem branch04094 {P : Nat → Prop} (L : Laws P) : AtRow P 13167 41472 :=
  splitThree (r:=13167) (h:=41472) (l05053 L) (l05054 L) (l05055 L)


theorem branch04095 {P : Nat → Prop} (L : Laws P) : AtRow P 26991 41472 :=
  splitThree (r:=26991) (h:=41472) (l05062 L) (l05063 L) (l05064 L)


theorem branch04096 {P : Nat → Prop} (L : Laws P) : AtRow P 40815 41472 :=
  splitThree (r:=40815) (h:=41472) (l05075 L) (l05076 L) (l05077 L)


theorem branch04097 {P : Nat → Prop} (L : Laws P) : AtRow P 13167 13824 :=
  splitThree (r:=13167) (h:=13824) (branch04094 L) (branch04095 L) (branch04096 L)


theorem branch04098 {P : Nat → Prop} (L : Laws P) : AtRow P 3951 4608 :=
  splitThree (r:=3951) (h:=4608) (branch04089 L) (branch04093 L) (branch04097 L)


theorem branch04099 {P : Nat → Prop} (L : Laws P) : AtRow P 1647 2304 :=
  splitTwo (r:=1647) (h:=2304) (branch04085 L) (branch04098 L)


theorem branch04100 {P : Nat → Prop} (L : Laws P) : AtRow P 495 1152 :=
  splitTwo (r:=495) (h:=1152) (branch04072 L) (branch04099 L)


theorem branch04101 {P : Nat → Prop} (L : Laws P) : AtRow P 879 41472 :=
  splitThree (r:=879) (h:=41472) (l04294 L) (l04295 L) (l04296 L)


theorem branch04102 {P : Nat → Prop} (L : Laws P) : AtRow P 14703 41472 :=
  splitThree (r:=14703) (h:=41472) (l04306 L) (l04307 L) (l04308 L)


theorem branch04103 {P : Nat → Prop} (L : Laws P) : AtRow P 28527 41472 :=
  splitThree (r:=28527) (h:=41472) (l04315 L) (l04316 L) (l04317 L)


theorem branch04104 {P : Nat → Prop} (L : Laws P) : AtRow P 879 13824 :=
  splitThree (r:=879) (h:=13824) (branch04101 L) (branch04102 L) (branch04103 L)


theorem branch04105 {P : Nat → Prop} (L : Laws P) : AtRow P 7791 41472 :=
  splitThree (r:=7791) (h:=41472) (l04312 L) (l04313 L) (l04314 L)


theorem branch04106 {P : Nat → Prop} (L : Laws P) : AtRow P 21615 41472 :=
  splitThree (r:=21615) (h:=41472) (l04297 L) (l04298 L) (l04299 L)


theorem branch04107 {P : Nat → Prop} (L : Laws P) : AtRow P 35439 41472 :=
  splitThree (r:=35439) (h:=41472) (l04309 L) (l04310 L) (l04311 L)


theorem branch04108 {P : Nat → Prop} (L : Laws P) : AtRow P 7791 13824 :=
  splitThree (r:=7791) (h:=13824) (branch04105 L) (branch04106 L) (branch04107 L)


theorem branch04109 {P : Nat → Prop} (L : Laws P) : AtRow P 879 6912 :=
  splitTwo (r:=879) (h:=6912) (branch04104 L) (branch04108 L)


theorem branch04110 {P : Nat → Prop} (L : Laws P) : AtRow P 4335 41472 :=
  splitThree (r:=4335) (h:=41472) (l04303 L) (l04304 L) (l04305 L)


theorem branch04111 {P : Nat → Prop} (L : Laws P) : AtRow P 18159 41472 :=
  splitThree (r:=18159) (h:=41472) (l04318 L) (l04319 L) (l04320 L)


theorem branch04112 {P : Nat → Prop} (L : Laws P) : AtRow P 31983 41472 :=
  splitThree (r:=31983) (h:=41472) (l04300 L) (l04301 L) (l04302 L)


theorem branch04113 {P : Nat → Prop} (L : Laws P) : AtRow P 4335 13824 :=
  splitThree (r:=4335) (h:=13824) (branch04110 L) (branch04111 L) (branch04112 L)


theorem branch04114 {P : Nat → Prop} (L : Laws P) : AtRow P 52719 248832 :=
  splitThree (r:=52719) (h:=248832) (l10347 L) (l10348 L) (l10349 L)


theorem branch04115 {P : Nat → Prop} (L : Laws P) : AtRow P 177135 248832 :=
  splitThree (r:=177135) (h:=248832) (l10350 L) (l10351 L) (l10352 L)


theorem branch04116 {P : Nat → Prop} (L : Laws P) : AtRow P 52719 124416 :=
  splitTwo (r:=52719) (h:=124416) (branch04114 L) (branch04115 L)


theorem branch04117 {P : Nat → Prop} (L : Laws P) : AtRow P 11247 41472 :=
  splitThree (r:=11247) (h:=41472) (l07842 L) (branch04116 L) (l07843 L)


theorem branch04118 {P : Nat → Prop} (L : Laws P) : AtRow P 25071 41472 :=
  splitThree (r:=25071) (h:=41472) (l07844 L) (l07845 L) (l07846 L)


theorem branch04119 {P : Nat → Prop} (L : Laws P) : AtRow P 38895 41472 :=
  splitThree (r:=38895) (h:=41472) (l07847 L) (l07848 L) (l04321 L)


theorem branch04120 {P : Nat → Prop} (L : Laws P) : AtRow P 11247 13824 :=
  splitThree (r:=11247) (h:=13824) (branch04117 L) (branch04118 L) (branch04119 L)


theorem branch04121 {P : Nat → Prop} (L : Laws P) : AtRow P 4335 6912 :=
  splitTwo (r:=4335) (h:=6912) (branch04113 L) (branch04120 L)


theorem branch04122 {P : Nat → Prop} (L : Laws P) : AtRow P 879 3456 :=
  splitTwo (r:=879) (h:=3456) (branch04109 L) (branch04121 L)


theorem branch04123 {P : Nat → Prop} (L : Laws P) : AtRow P 2031 41472 :=
  splitThree (r:=2031) (h:=41472) (l04336 L) (l04337 L) (l04338 L)


theorem branch04124 {P : Nat → Prop} (L : Laws P) : AtRow P 22767 41472 :=
  splitThree (r:=22767) (h:=41472) (l04339 L) (l04340 L) (l04341 L)


theorem branch04125 {P : Nat → Prop} (L : Laws P) : AtRow P 2031 20736 :=
  splitTwo (r:=2031) (h:=20736) (branch04123 L) (branch04124 L)


theorem branch04126 {P : Nat → Prop} (L : Laws P) : AtRow P 12399 41472 :=
  splitThree (r:=12399) (h:=41472) (l04342 L) (l04343 L) (l01446 L)


theorem branch04127 {P : Nat → Prop} (L : Laws P) : AtRow P 33135 41472 :=
  splitThree (r:=33135) (h:=41472) (l04344 L) (l04345 L) (l04346 L)


theorem branch04128 {P : Nat → Prop} (L : Laws P) : AtRow P 12399 20736 :=
  splitTwo (r:=12399) (h:=20736) (branch04126 L) (branch04127 L)


theorem branch04129 {P : Nat → Prop} (L : Laws P) : AtRow P 2031 10368 :=
  splitTwo (r:=2031) (h:=10368) (branch04125 L) (branch04128 L)


theorem branch04130 {P : Nat → Prop} (L : Laws P) : AtRow P 8943 41472 :=
  splitThree (r:=8943) (h:=41472) (l04347 L) (l04348 L) (l04349 L)


theorem branch04131 {P : Nat → Prop} (L : Laws P) : AtRow P 29679 41472 :=
  splitThree (r:=29679) (h:=41472) (l07877 L) (l07878 L) (l07879 L)


theorem branch04132 {P : Nat → Prop} (L : Laws P) : AtRow P 8943 20736 :=
  splitTwo (r:=8943) (h:=20736) (branch04130 L) (branch04131 L)


theorem branch04133 {P : Nat → Prop} (L : Laws P) : AtRow P 19311 41472 :=
  splitThree (r:=19311) (h:=41472) (l04350 L) (l04351 L) (l04352 L)


theorem branch04134 {P : Nat → Prop} (L : Laws P) : AtRow P 40047 41472 :=
  splitThree (r:=40047) (h:=41472) (l04353 L) (l04354 L) (l04355 L)


theorem branch04135 {P : Nat → Prop} (L : Laws P) : AtRow P 19311 20736 :=
  splitTwo (r:=19311) (h:=20736) (branch04133 L) (branch04134 L)


theorem branch04136 {P : Nat → Prop} (L : Laws P) : AtRow P 8943 10368 :=
  splitTwo (r:=8943) (h:=10368) (branch04132 L) (branch04135 L)


theorem branch04137 {P : Nat → Prop} (L : Laws P) : AtRow P 2031 3456 :=
  splitThree (r:=2031) (h:=3456) (branch04129 L) (l00259 L) (branch04136 L)


theorem branch04138 {P : Nat → Prop} (L : Laws P) : AtRow P 3183 41472 :=
  splitThree (r:=3183) (h:=41472) (l04365 L) (l04366 L) (l04367 L)


theorem branch04139 {P : Nat → Prop} (L : Laws P) : AtRow P 17007 41472 :=
  splitThree (r:=17007) (h:=41472) (l04381 L) (l04382 L) (l04383 L)


theorem branch04140 {P : Nat → Prop} (L : Laws P) : AtRow P 30831 41472 :=
  splitThree (r:=30831) (h:=41472) (l04390 L) (l04391 L) (l04392 L)


theorem branch04141 {P : Nat → Prop} (L : Laws P) : AtRow P 3183 13824 :=
  splitThree (r:=3183) (h:=13824) (branch04138 L) (branch04139 L) (branch04140 L)


theorem branch04142 {P : Nat → Prop} (L : Laws P) : AtRow P 10095 41472 :=
  splitThree (r:=10095) (h:=41472) (l04387 L) (l04388 L) (l04389 L)


theorem branch04143 {P : Nat → Prop} (L : Laws P) : AtRow P 23919 41472 :=
  splitThree (r:=23919) (h:=41472) (l04368 L) (l04369 L) (l04370 L)


theorem branch04144 {P : Nat → Prop} (L : Laws P) : AtRow P 37743 41472 :=
  splitThree (r:=37743) (h:=41472) (l04384 L) (l04385 L) (l04386 L)


theorem branch04145 {P : Nat → Prop} (L : Laws P) : AtRow P 10095 13824 :=
  splitThree (r:=10095) (h:=13824) (branch04142 L) (branch04143 L) (branch04144 L)


theorem branch04146 {P : Nat → Prop} (L : Laws P) : AtRow P 3183 6912 :=
  splitTwo (r:=3183) (h:=6912) (branch04141 L) (branch04145 L)


theorem branch04147 {P : Nat → Prop} (L : Laws P) : AtRow P 6639 41472 :=
  splitThree (r:=6639) (h:=41472) (l04377 L) (l07896 L) (l07897 L)


theorem branch04148 {P : Nat → Prop} (L : Laws P) : AtRow P 20463 41472 :=
  splitThree (r:=20463) (h:=41472) (l07898 L) (l07899 L) (l04393 L)


theorem branch04149 {P : Nat → Prop} (L : Laws P) : AtRow P 34287 41472 :=
  splitThree (r:=34287) (h:=41472) (l04374 L) (l04375 L) (l04376 L)


theorem branch04150 {P : Nat → Prop} (L : Laws P) : AtRow P 6639 13824 :=
  splitThree (r:=6639) (h:=13824) (branch04147 L) (branch04148 L) (branch04149 L)


theorem branch04151 {P : Nat → Prop} (L : Laws P) : AtRow P 13551 41472 :=
  splitThree (r:=13551) (h:=41472) (l04371 L) (l04372 L) (l04373 L)


theorem branch04152 {P : Nat → Prop} (L : Laws P) : AtRow P 27375 41472 :=
  splitThree (r:=27375) (h:=41472) (l04378 L) (l04379 L) (l04380 L)


theorem branch04153 {P : Nat → Prop} (L : Laws P) : AtRow P 41199 41472 :=
  splitThree (r:=41199) (h:=41472) (l04394 L) (l04395 L) (l04396 L)


theorem branch04154 {P : Nat → Prop} (L : Laws P) : AtRow P 13551 13824 :=
  splitThree (r:=13551) (h:=13824) (branch04151 L) (branch04152 L) (branch04153 L)


theorem branch04155 {P : Nat → Prop} (L : Laws P) : AtRow P 6639 6912 :=
  splitTwo (r:=6639) (h:=6912) (branch04150 L) (branch04154 L)


theorem branch04156 {P : Nat → Prop} (L : Laws P) : AtRow P 3183 3456 :=
  splitTwo (r:=3183) (h:=3456) (branch04146 L) (branch04155 L)


theorem branch04157 {P : Nat → Prop} (L : Laws P) : AtRow P 879 1152 :=
  splitThree (r:=879) (h:=1152) (branch04122 L) (branch04137 L) (branch04156 L)


theorem branch04158 {P : Nat → Prop} (L : Laws P) : AtRow P 111 384 :=
  splitThree (r:=111) (h:=384) (branch04042 L) (branch04100 L) (branch04157 L)


theorem branch04159 {P : Nat → Prop} (L : Laws P) : AtRow P 14127 41472 :=
  splitThree (r:=14127) (h:=41472) (l07874 L) (l04327 L) (l04328 L)


theorem branch04160 {P : Nat → Prop} (L : Laws P) : AtRow P 34863 41472 :=
  splitThree (r:=34863) (h:=41472) (l04329 L) (l07875 L) (l07876 L)


theorem branch04161 {P : Nat → Prop} (L : Laws P) : AtRow P 14127 20736 :=
  splitTwo (r:=14127) (h:=20736) (branch04159 L) (branch04160 L)


theorem branch04162 {P : Nat → Prop} (L : Laws P) : AtRow P 3759 10368 :=
  splitTwo (r:=3759) (h:=10368) (l00603 L) (branch04161 L)


theorem branch04163 {P : Nat → Prop} (L : Laws P) : AtRow P 7215 41472 :=
  splitThree (r:=7215) (h:=41472) (l04330 L) (l04331 L) (l04332 L)


theorem branch04164 {P : Nat → Prop} (L : Laws P) : AtRow P 27951 41472 :=
  splitThree (r:=27951) (h:=41472) (l04333 L) (l04334 L) (l04335 L)


theorem branch04165 {P : Nat → Prop} (L : Laws P) : AtRow P 7215 20736 :=
  splitTwo (r:=7215) (h:=20736) (branch04163 L) (branch04164 L)


theorem branch04166 {P : Nat → Prop} (L : Laws P) : AtRow P 7215 10368 :=
  splitTwo (r:=7215) (h:=10368) (branch04165 L) (l00604 L)


theorem branch04167 {P : Nat → Prop} (L : Laws P) : AtRow P 303 3456 :=
  splitThree (r:=303) (h:=3456) (l00258 L) (branch04162 L) (branch04166 L)


theorem branch04168 {P : Nat → Prop} (L : Laws P) : AtRow P 125871 248832 :=
  splitThree (r:=125871) (h:=248832) (l10360 L) (l10963 L) (l10361 L)


theorem branch04169 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 124416 :=
  splitTwo (r:=1455) (h:=124416) (l09610 L) (branch04168 L)


theorem branch04170 {P : Nat → Prop} (L : Laws P) : AtRow P 42927 248832 :=
  splitThree (r:=42927) (h:=248832) (l10362 L) (l10363 L) (l10364 L)


theorem branch04171 {P : Nat → Prop} (L : Laws P) : AtRow P 167343 248832 :=
  splitThree (r:=167343) (h:=248832) (l10365 L) (l10964 L) (l10366 L)


theorem branch04172 {P : Nat → Prop} (L : Laws P) : AtRow P 42927 124416 :=
  splitTwo (r:=42927) (h:=124416) (branch04170 L) (branch04171 L)


theorem branch04173 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 41472 :=
  splitThree (r:=1455) (h:=41472) (branch04169 L) (branch04172 L) (l04356 L)


theorem branch04174 {P : Nat → Prop} (L : Laws P) : AtRow P 15279 248832 :=
  splitThree (r:=15279) (h:=248832) (l10367 L) (l10368 L) (l10369 L)


theorem branch04175 {P : Nat → Prop} (L : Laws P) : AtRow P 139695 248832 :=
  splitThree (r:=139695) (h:=248832) (l10370 L) (l10371 L) (l10965 L)


theorem branch04176 {P : Nat → Prop} (L : Laws P) : AtRow P 15279 124416 :=
  splitTwo (r:=15279) (h:=124416) (branch04174 L) (branch04175 L)


theorem branch04177 {P : Nat → Prop} (L : Laws P) : AtRow P 15279 41472 :=
  splitThree (r:=15279) (h:=41472) (branch04176 L) (l04360 L) (l04361 L)


theorem branch04178 {P : Nat → Prop} (L : Laws P) : AtRow P 29103 124416 :=
  splitTwo (r:=29103) (h:=124416) (l09620 L) (l09621 L)


theorem branch04179 {P : Nat → Prop} (L : Laws P) : AtRow P 194991 248832 :=
  splitThree (r:=194991) (h:=248832) (l10375 L) (l10376 L) (l10377 L)


theorem branch04180 {P : Nat → Prop} (L : Laws P) : AtRow P 70575 124416 :=
  splitTwo (r:=70575) (h:=124416) (l09622 L) (branch04179 L)


theorem branch04181 {P : Nat → Prop} (L : Laws P) : AtRow P 29103 41472 :=
  splitThree (r:=29103) (h:=41472) (branch04178 L) (branch04180 L) (l07892 L)


theorem branch04182 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 13824 :=
  splitThree (r:=1455) (h:=13824) (branch04173 L) (branch04177 L) (branch04181 L)


theorem branch04183 {P : Nat → Prop} (L : Laws P) : AtRow P 8367 248832 :=
  splitThree (r:=8367) (h:=248832) (l10372 L) (l10373 L) (l10374 L)


theorem branch04184 {P : Nat → Prop} (L : Laws P) : AtRow P 8367 124416 :=
  splitTwo (r:=8367) (h:=124416) (branch04183 L) (l09619 L)


theorem branch04185 {P : Nat → Prop} (L : Laws P) : AtRow P 8367 41472 :=
  splitThree (r:=8367) (h:=41472) (branch04184 L) (l07890 L) (l07891 L)


theorem branch04186 {P : Nat → Prop} (L : Laws P) : AtRow P 105135 124416 :=
  splitTwo (r:=105135) (h:=124416) (l09611 L) (l09612 L)


theorem branch04187 {P : Nat → Prop} (L : Laws P) : AtRow P 22191 41472 :=
  splitThree (r:=22191) (h:=41472) (l07880 L) (l07881 L) (branch04186 L)


theorem branch04188 {P : Nat → Prop} (L : Laws P) : AtRow P 36015 41472 :=
  splitThree (r:=36015) (h:=41472) (l07888 L) (l07889 L) (l04362 L)


theorem branch04189 {P : Nat → Prop} (L : Laws P) : AtRow P 8367 13824 :=
  splitThree (r:=8367) (h:=13824) (branch04185 L) (branch04187 L) (branch04188 L)


theorem branch04190 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 6912 :=
  splitTwo (r:=1455) (h:=6912) (branch04182 L) (branch04189 L)


theorem branch04191 {P : Nat → Prop} (L : Laws P) : AtRow P 4911 41472 :=
  splitThree (r:=4911) (h:=41472) (l07884 L) (l07885 L) (l04358 L)


theorem branch04192 {P : Nat → Prop} (L : Laws P) : AtRow P 18735 41472 :=
  splitThree (r:=18735) (h:=41472) (l07893 L) (l04363 L) (l07894 L)


theorem branch04193 {P : Nat → Prop} (L : Laws P) : AtRow P 32559 124416 :=
  splitTwo (r:=32559) (h:=124416) (l09617 L) (l09618 L)


theorem branch04194 {P : Nat → Prop} (L : Laws P) : AtRow P 32559 41472 :=
  splitThree (r:=32559) (h:=41472) (branch04193 L) (l07883 L) (l04357 L)


theorem branch04195 {P : Nat → Prop} (L : Laws P) : AtRow P 4911 13824 :=
  splitThree (r:=4911) (h:=13824) (branch04191 L) (branch04192 L) (branch04194 L)


theorem branch04196 {P : Nat → Prop} (L : Laws P) : AtRow P 11823 124416 :=
  splitTwo (r:=11823) (h:=124416) (l09613 L) (l09614 L)


theorem branch04197 {P : Nat → Prop} (L : Laws P) : AtRow P 94767 124416 :=
  splitTwo (r:=94767) (h:=124416) (l09615 L) (l09616 L)


theorem branch04198 {P : Nat → Prop} (L : Laws P) : AtRow P 11823 41472 :=
  splitThree (r:=11823) (h:=41472) (branch04196 L) (l07882 L) (branch04197 L)


theorem branch04199 {P : Nat → Prop} (L : Laws P) : AtRow P 25647 41472 :=
  splitThree (r:=25647) (h:=41472) (l04359 L) (l07886 L) (l07887 L)


theorem branch04200 {P : Nat → Prop} (L : Laws P) : AtRow P 744495 746496 :=
  splitTwo (r:=744495) (h:=746496) (l11280 L) (l11281 L)


theorem branch04201 {P : Nat → Prop} (L : Laws P) : AtRow P 246831 248832 :=
  splitThree (r:=246831) (h:=248832) (l10378 L) (l10379 L) (branch04200 L)


theorem branch04202 {P : Nat → Prop} (L : Laws P) : AtRow P 122415 124416 :=
  splitTwo (r:=122415) (h:=124416) (l09623 L) (branch04201 L)


theorem branch04203 {P : Nat → Prop} (L : Laws P) : AtRow P 39471 41472 :=
  splitThree (r:=39471) (h:=41472) (l07895 L) (l04364 L) (branch04202 L)


theorem branch04204 {P : Nat → Prop} (L : Laws P) : AtRow P 11823 13824 :=
  splitThree (r:=11823) (h:=13824) (branch04198 L) (branch04199 L) (branch04203 L)


theorem branch04205 {P : Nat → Prop} (L : Laws P) : AtRow P 4911 6912 :=
  splitTwo (r:=4911) (h:=6912) (branch04195 L) (branch04204 L)


theorem branch04206 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 3456 :=
  splitTwo (r:=1455) (h:=3456) (branch04190 L) (branch04205 L)


theorem branch04207 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 124416 :=
  splitTwo (r:=2607) (h:=124416) (l09601 L) (l09602 L)


theorem branch04208 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 41472 :=
  splitThree (r:=2607) (h:=41472) (branch04207 L) (l07849 L) (l07850 L)


theorem branch04209 {P : Nat → Prop} (L : Laws P) : AtRow P 16431 124416 :=
  splitTwo (r:=16431) (h:=124416) (l09604 L) (l09605 L)


theorem branch04210 {P : Nat → Prop} (L : Laws P) : AtRow P 16431 41472 :=
  splitThree (r:=16431) (h:=41472) (branch04209 L) (l07859 L) (l07860 L)


theorem branch04211 {P : Nat → Prop} (L : Laws P) : AtRow P 30255 41472 :=
  splitThree (r:=30255) (h:=41472) (l07865 L) (l07866 L) (l07867 L)


theorem branch04212 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 13824 :=
  splitThree (r:=2607) (h:=13824) (branch04208 L) (branch04210 L) (branch04211 L)


theorem branch04213 {P : Nat → Prop} (L : Laws P) : AtRow P 9519 41472 :=
  splitThree (r:=9519) (h:=41472) (l07862 L) (l07863 L) (l07864 L)


theorem branch04214 {P : Nat → Prop} (L : Laws P) : AtRow P 23343 41472 :=
  splitThree (r:=23343) (h:=41472) (l07851 L) (l07852 L) (l04322 L)


theorem branch04215 {P : Nat → Prop} (L : Laws P) : AtRow P 37167 124416 :=
  splitTwo (r:=37167) (h:=124416) (l09606 L) (l09607 L)


theorem branch04216 {P : Nat → Prop} (L : Laws P) : AtRow P 120111 124416 :=
  splitTwo (r:=120111) (h:=124416) (l09608 L) (l09609 L)


theorem branch04217 {P : Nat → Prop} (L : Laws P) : AtRow P 37167 41472 :=
  splitThree (r:=37167) (h:=41472) (branch04215 L) (l07861 L) (branch04216 L)


theorem branch04218 {P : Nat → Prop} (L : Laws P) : AtRow P 9519 13824 :=
  splitThree (r:=9519) (h:=13824) (branch04213 L) (branch04214 L) (branch04217 L)


theorem branch04219 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 6912 :=
  splitTwo (r:=2607) (h:=6912) (branch04212 L) (branch04218 L)


theorem branch04220 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 746496 :=
  splitTwo (r:=6063) (h:=746496) (l11276 L) (l11277 L)


theorem branch04221 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 248832 :=
  splitThree (r:=6063) (h:=248832) (branch04220 L) (l10353 L) (l10354 L)


theorem branch04222 {P : Nat → Prop} (L : Laws P) : AtRow P 379311 746496 :=
  splitTwo (r:=379311) (h:=746496) (l11278 L) (l11279 L)


theorem branch04223 {P : Nat → Prop} (L : Laws P) : AtRow P 130479 248832 :=
  splitThree (r:=130479) (h:=248832) (l10355 L) (branch04222 L) (l10356 L)


theorem branch04224 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 124416 :=
  splitTwo (r:=6063) (h:=124416) (branch04221 L) (branch04223 L)


theorem branch04225 {P : Nat → Prop} (L : Laws P) : AtRow P 89007 248832 :=
  splitThree (r:=89007) (h:=248832) (l10357 L) (l10358 L) (l10359 L)


theorem branch04226 {P : Nat → Prop} (L : Laws P) : AtRow P 89007 124416 :=
  splitTwo (r:=89007) (h:=124416) (branch04225 L) (l09603 L)


theorem branch04227 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 41472 :=
  splitThree (r:=6063) (h:=41472) (branch04224 L) (l07858 L) (branch04226 L)


theorem branch04228 {P : Nat → Prop} (L : Laws P) : AtRow P 19887 41472 :=
  splitThree (r:=19887) (h:=41472) (l07868 L) (l07869 L) (l07870 L)


theorem branch04229 {P : Nat → Prop} (L : Laws P) : AtRow P 33711 41472 :=
  splitThree (r:=33711) (h:=41472) (l07856 L) (l04323 L) (l07857 L)


theorem branch04230 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 13824 :=
  splitThree (r:=6063) (h:=13824) (branch04227 L) (branch04228 L) (branch04229 L)


theorem branch04231 {P : Nat → Prop} (L : Laws P) : AtRow P 12975 41472 :=
  splitThree (r:=12975) (h:=41472) (l07853 L) (l07854 L) (l07855 L)


theorem branch04232 {P : Nat → Prop} (L : Laws P) : AtRow P 26799 41472 :=
  splitThree (r:=26799) (h:=41472) (l04324 L) (l04325 L) (l04326 L)


theorem branch04233 {P : Nat → Prop} (L : Laws P) : AtRow P 40623 41472 :=
  splitThree (r:=40623) (h:=41472) (l07871 L) (l07872 L) (l07873 L)


theorem branch04234 {P : Nat → Prop} (L : Laws P) : AtRow P 12975 13824 :=
  splitThree (r:=12975) (h:=13824) (branch04231 L) (branch04232 L) (branch04233 L)


theorem branch04235 {P : Nat → Prop} (L : Laws P) : AtRow P 6063 6912 :=
  splitTwo (r:=6063) (h:=6912) (branch04230 L) (branch04234 L)


theorem branch04236 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 3456 :=
  splitTwo (r:=2607) (h:=3456) (branch04219 L) (branch04235 L)


theorem branch04237 {P : Nat → Prop} (L : Laws P) : AtRow P 303 1152 :=
  splitThree (r:=303) (h:=1152) (branch04167 L) (branch04206 L) (branch04236 L)


theorem branch04238 {P : Nat → Prop} (L : Laws P) : AtRow P 42159 124416 :=
  splitTwo (r:=42159) (h:=124416) (l09723 L) (l09724 L)


theorem branch04239 {P : Nat → Prop} (L : Laws P) : AtRow P 687 41472 :=
  splitThree (r:=687) (h:=41472) (l08172 L) (branch04238 L) (l04817 L)


theorem branch04240 {P : Nat → Prop} (L : Laws P) : AtRow P 14511 41472 :=
  splitThree (r:=14511) (h:=41472) (l08179 L) (l08180 L) (l08181 L)


theorem branch04241 {P : Nat → Prop} (L : Laws P) : AtRow P 28335 41472 :=
  splitThree (r:=28335) (h:=41472) (l08185 L) (l08186 L) (l08187 L)


theorem branch04242 {P : Nat → Prop} (L : Laws P) : AtRow P 687 13824 :=
  splitThree (r:=687) (h:=13824) (branch04239 L) (branch04240 L) (branch04241 L)


theorem branch04243 {P : Nat → Prop} (L : Laws P) : AtRow P 49071 124416 :=
  splitTwo (r:=49071) (h:=124416) (l09730 L) (l09731 L)


theorem branch04244 {P : Nat → Prop} (L : Laws P) : AtRow P 214959 497664 :=
  splitThree (r:=214959) (h:=497664) (l11351 L) (l11353 L) (l11352 L)


theorem branch04245 {P : Nat → Prop} (L : Laws P) : AtRow P 463791 4478976 :=
  splitTwo (r:=463791) (h:=4478976) (l11922 L) (l11923 L)


theorem branch04246 {P : Nat → Prop} (L : Laws P) : AtRow P 463791 1492992 :=
  splitThree (r:=463791) (h:=1492992) (branch04245 L) (l11709 L) (l11710 L)


theorem branch04247 {P : Nat → Prop} (L : Laws P) : AtRow P 961455 1492992 :=
  splitThree (r:=961455) (h:=1492992) (l11863 L) (l11707 L) (l11708 L)


theorem branch04248 {P : Nat → Prop} (L : Laws P) : AtRow P 463791 497664 :=
  splitThree (r:=463791) (h:=497664) (branch04246 L) (branch04247 L) (l11354 L)


theorem branch04249 {P : Nat → Prop} (L : Laws P) : AtRow P 214959 248832 :=
  splitTwo (r:=214959) (h:=248832) (branch04244 L) (branch04248 L)


theorem branch04250 {P : Nat → Prop} (L : Laws P) : AtRow P 90543 124416 :=
  splitTwo (r:=90543) (h:=124416) (l09732 L) (branch04249 L)


theorem branch04251 {P : Nat → Prop} (L : Laws P) : AtRow P 7599 41472 :=
  splitThree (r:=7599) (h:=41472) (l08184 L) (branch04243 L) (branch04250 L)


theorem branch04252 {P : Nat → Prop} (L : Laws P) : AtRow P 62895 1492992 :=
  splitThree (r:=62895) (h:=1492992) (l11705 L) (l11862 L) (l11706 L)


theorem branch04253 {P : Nat → Prop} (L : Laws P) : AtRow P 62895 746496 :=
  splitTwo (r:=62895) (h:=746496) (branch04252 L) (l11348 L)


theorem branch04254 {P : Nat → Prop} (L : Laws P) : AtRow P 62895 248832 :=
  splitThree (r:=62895) (h:=248832) (branch04253 L) (l10508 L) (l10509 L)


theorem branch04255 {P : Nat → Prop} (L : Laws P) : AtRow P 436143 746496 :=
  splitTwo (r:=436143) (h:=746496) (l11349 L) (l11350 L)


theorem branch04256 {P : Nat → Prop} (L : Laws P) : AtRow P 187311 248832 :=
  splitThree (r:=187311) (h:=248832) (l10510 L) (branch04255 L) (l10996 L)


theorem branch04257 {P : Nat → Prop} (L : Laws P) : AtRow P 62895 124416 :=
  splitTwo (r:=62895) (h:=124416) (branch04254 L) (branch04256 L)


theorem branch04258 {P : Nat → Prop} (L : Laws P) : AtRow P 228783 248832 :=
  splitThree (r:=228783) (h:=248832) (l10511 L) (l10512 L) (l10513 L)


theorem branch04259 {P : Nat → Prop} (L : Laws P) : AtRow P 104367 124416 :=
  splitTwo (r:=104367) (h:=124416) (l09725 L) (branch04258 L)


theorem branch04260 {P : Nat → Prop} (L : Laws P) : AtRow P 21423 41472 :=
  splitThree (r:=21423) (h:=41472) (l04818 L) (branch04257 L) (branch04259 L)


theorem branch04261 {P : Nat → Prop} (L : Laws P) : AtRow P 35247 41472 :=
  splitThree (r:=35247) (h:=41472) (l08182 L) (l08183 L) (l04823 L)


theorem branch04262 {P : Nat → Prop} (L : Laws P) : AtRow P 7599 13824 :=
  splitThree (r:=7599) (h:=13824) (branch04251 L) (branch04260 L) (branch04261 L)


theorem branch04263 {P : Nat → Prop} (L : Laws P) : AtRow P 687 6912 :=
  splitTwo (r:=687) (h:=6912) (branch04242 L) (branch04262 L)


theorem branch04264 {P : Nat → Prop} (L : Laws P) : AtRow P 4143 41472 :=
  splitThree (r:=4143) (h:=41472) (l08173 L) (l08174 L) (l08175 L)


theorem branch04265 {P : Nat → Prop} (L : Laws P) : AtRow P 59439 124416 :=
  splitTwo (r:=59439) (h:=124416) (l09733 L) (l09734 L)


theorem branch04266 {P : Nat → Prop} (L : Laws P) : AtRow P 100911 124416 :=
  splitTwo (r:=100911) (h:=124416) (l09735 L) (l09736 L)


theorem branch04267 {P : Nat → Prop} (L : Laws P) : AtRow P 17967 41472 :=
  splitThree (r:=17967) (h:=41472) (l08188 L) (branch04265 L) (branch04266 L)


theorem branch04268 {P : Nat → Prop} (L : Laws P) : AtRow P 31791 124416 :=
  splitTwo (r:=31791) (h:=124416) (l09726 L) (l09727 L)


theorem branch04269 {P : Nat → Prop} (L : Laws P) : AtRow P 73263 124416 :=
  splitTwo (r:=73263) (h:=124416) (l09728 L) (l09729 L)


theorem branch04270 {P : Nat → Prop} (L : Laws P) : AtRow P 31791 41472 :=
  splitThree (r:=31791) (h:=41472) (branch04268 L) (branch04269 L) (l04822 L)


theorem branch04271 {P : Nat → Prop} (L : Laws P) : AtRow P 4143 13824 :=
  splitThree (r:=4143) (h:=13824) (branch04264 L) (branch04267 L) (branch04270 L)


theorem branch04272 {P : Nat → Prop} (L : Laws P) : AtRow P 11055 41472 :=
  splitThree (r:=11055) (h:=41472) (l04819 L) (l04820 L) (l04821 L)


theorem branch04273 {P : Nat → Prop} (L : Laws P) : AtRow P 24879 41472 :=
  splitThree (r:=24879) (h:=41472) (l08176 L) (l08177 L) (l08178 L)


theorem branch04274 {P : Nat → Prop} (L : Laws P) : AtRow P 38703 41472 :=
  splitThree (r:=38703) (h:=41472) (l08189 L) (l08190 L) (l08191 L)


theorem branch04275 {P : Nat → Prop} (L : Laws P) : AtRow P 11055 13824 :=
  splitThree (r:=11055) (h:=13824) (branch04272 L) (branch04273 L) (branch04274 L)


theorem branch04276 {P : Nat → Prop} (L : Laws P) : AtRow P 4143 6912 :=
  splitTwo (r:=4143) (h:=6912) (branch04271 L) (branch04275 L)


theorem branch04277 {P : Nat → Prop} (L : Laws P) : AtRow P 687 3456 :=
  splitTwo (r:=687) (h:=3456) (branch04263 L) (branch04276 L)


theorem branch04278 {P : Nat → Prop} (L : Laws P) : AtRow P 1839 41472 :=
  splitThree (r:=1839) (h:=41472) (l08151 L) (l08152 L) (l08153 L)


theorem branch04279 {P : Nat → Prop} (L : Laws P) : AtRow P 15663 41472 :=
  splitThree (r:=15663) (h:=41472) (l04774 L) (l08163 L) (l08164 L)


theorem branch04280 {P : Nat → Prop} (L : Laws P) : AtRow P 29487 41472 :=
  splitThree (r:=29487) (h:=41472) (l04778 L) (l04779 L) (l04780 L)


theorem branch04281 {P : Nat → Prop} (L : Laws P) : AtRow P 1839 13824 :=
  splitThree (r:=1839) (h:=13824) (branch04278 L) (branch04279 L) (branch04280 L)


theorem branch04282 {P : Nat → Prop} (L : Laws P) : AtRow P 8751 41472 :=
  splitThree (r:=8751) (h:=41472) (l04775 L) (l04776 L) (l04777 L)


theorem branch04283 {P : Nat → Prop} (L : Laws P) : AtRow P 22575 124416 :=
  splitTwo (r:=22575) (h:=124416) (l09706 L) (l09707 L)


theorem branch04284 {P : Nat → Prop} (L : Laws P) : AtRow P 64047 124416 :=
  splitTwo (r:=64047) (h:=124416) (l09708 L) (l09709 L)


theorem branch04285 {P : Nat → Prop} (L : Laws P) : AtRow P 22575 41472 :=
  splitThree (r:=22575) (h:=41472) (branch04283 L) (branch04284 L) (l08154 L)


theorem branch04286 {P : Nat → Prop} (L : Laws P) : AtRow P 77871 124416 :=
  splitTwo (r:=77871) (h:=124416) (l09713 L) (l09714 L)


theorem branch04287 {P : Nat → Prop} (L : Laws P) : AtRow P 119343 124416 :=
  splitTwo (r:=119343) (h:=124416) (l09715 L) (l09716 L)


theorem branch04288 {P : Nat → Prop} (L : Laws P) : AtRow P 36399 41472 :=
  splitThree (r:=36399) (h:=41472) (l08165 L) (branch04286 L) (branch04287 L)


theorem branch04289 {P : Nat → Prop} (L : Laws P) : AtRow P 8751 13824 :=
  splitThree (r:=8751) (h:=13824) (branch04282 L) (branch04285 L) (branch04288 L)


theorem branch04290 {P : Nat → Prop} (L : Laws P) : AtRow P 1839 6912 :=
  splitTwo (r:=1839) (h:=6912) (branch04281 L) (branch04289 L)


theorem branch04291 {P : Nat → Prop} (L : Laws P) : AtRow P 5295 41472 :=
  splitThree (r:=5295) (h:=41472) (l04772 L) (l08160 L) (l08161 L)


theorem branch04292 {P : Nat → Prop} (L : Laws P) : AtRow P 19119 41472 :=
  splitThree (r:=19119) (h:=41472) (l04781 L) (l04782 L) (l04783 L)


theorem branch04293 {P : Nat → Prop} (L : Laws P) : AtRow P 32943 41472 :=
  splitThree (r:=32943) (h:=41472) (l08157 L) (l08158 L) (l08159 L)


theorem branch04294 {P : Nat → Prop} (L : Laws P) : AtRow P 5295 13824 :=
  splitThree (r:=5295) (h:=13824) (branch04291 L) (branch04292 L) (branch04293 L)


theorem branch04295 {P : Nat → Prop} (L : Laws P) : AtRow P 178095 248832 :=
  splitThree (r:=178095) (h:=248832) (l10501 L) (l10994 L) (l10995 L)


theorem branch04296 {P : Nat → Prop} (L : Laws P) : AtRow P 53679 124416 :=
  splitTwo (r:=53679) (h:=124416) (l09710 L) (branch04295 L)


theorem branch04297 {P : Nat → Prop} (L : Laws P) : AtRow P 12207 41472 :=
  splitThree (r:=12207) (h:=41472) (l08155 L) (branch04296 L) (l08156 L)


theorem branch04298 {P : Nat → Prop} (L : Laws P) : AtRow P 108975 124416 :=
  splitTwo (r:=108975) (h:=124416) (l09711 L) (l09712 L)


theorem branch04299 {P : Nat → Prop} (L : Laws P) : AtRow P 26031 41472 :=
  splitThree (r:=26031) (h:=41472) (l04773 L) (l08162 L) (branch04298 L)


theorem branch04300 {P : Nat → Prop} (L : Laws P) : AtRow P 39855 41472 :=
  splitThree (r:=39855) (h:=41472) (l04784 L) (l04785 L) (l04786 L)


theorem branch04301 {P : Nat → Prop} (L : Laws P) : AtRow P 12207 13824 :=
  splitThree (r:=12207) (h:=13824) (branch04297 L) (branch04299 L) (branch04300 L)


theorem branch04302 {P : Nat → Prop} (L : Laws P) : AtRow P 5295 6912 :=
  splitTwo (r:=5295) (h:=6912) (branch04294 L) (branch04301 L)


theorem branch04303 {P : Nat → Prop} (L : Laws P) : AtRow P 1839 3456 :=
  splitTwo (r:=1839) (h:=3456) (branch04290 L) (branch04302 L)


theorem branch04304 {P : Nat → Prop} (L : Laws P) : AtRow P 89391 124416 :=
  splitTwo (r:=89391) (h:=124416) (l09717 L) (l09718 L)


theorem branch04305 {P : Nat → Prop} (L : Laws P) : AtRow P 6447 41472 :=
  splitThree (r:=6447) (h:=41472) (l01476 L) (l08168 L) (branch04304 L)


theorem branch04306 {P : Nat → Prop} (L : Laws P) : AtRow P 27183 124416 :=
  splitTwo (r:=27183) (h:=124416) (l09719 L) (l09720 L)


theorem branch04307 {P : Nat → Prop} (L : Laws P) : AtRow P 110127 124416 :=
  splitTwo (r:=110127) (h:=124416) (l09721 L) (l09722 L)


theorem branch04308 {P : Nat → Prop} (L : Laws P) : AtRow P 27183 41472 :=
  splitThree (r:=27183) (h:=41472) (branch04306 L) (l01477 L) (branch04307 L)


theorem branch04309 {P : Nat → Prop} (L : Laws P) : AtRow P 6447 20736 :=
  splitTwo (r:=6447) (h:=20736) (branch04305 L) (branch04308 L)


theorem branch04310 {P : Nat → Prop} (L : Laws P) : AtRow P 58287 248832 :=
  splitThree (r:=58287) (h:=248832) (l10502 L) (l10503 L) (l10504 L)


theorem branch04311 {P : Nat → Prop} (L : Laws P) : AtRow P 182703 248832 :=
  splitThree (r:=182703) (h:=248832) (l10505 L) (l10506 L) (l10507 L)


theorem branch04312 {P : Nat → Prop} (L : Laws P) : AtRow P 58287 124416 :=
  splitTwo (r:=58287) (h:=124416) (branch04310 L) (branch04311 L)


theorem branch04313 {P : Nat → Prop} (L : Laws P) : AtRow P 16815 41472 :=
  splitThree (r:=16815) (h:=41472) (l08169 L) (branch04312 L) (l01478 L)


theorem branch04314 {P : Nat → Prop} (L : Laws P) : AtRow P 37551 41472 :=
  splitThree (r:=37551) (h:=41472) (l01479 L) (l08170 L) (l08171 L)


theorem branch04315 {P : Nat → Prop} (L : Laws P) : AtRow P 16815 20736 :=
  splitTwo (r:=16815) (h:=20736) (branch04313 L) (branch04314 L)


theorem branch04316 {P : Nat → Prop} (L : Laws P) : AtRow P 6447 10368 :=
  splitTwo (r:=6447) (h:=10368) (branch04309 L) (branch04315 L)


theorem branch04317 {P : Nat → Prop} (L : Laws P) : AtRow P 9903 41472 :=
  splitThree (r:=9903) (h:=41472) (l04805 L) (l04806 L) (l04807 L)


theorem branch04318 {P : Nat → Prop} (L : Laws P) : AtRow P 30639 41472 :=
  splitThree (r:=30639) (h:=41472) (l04808 L) (l04809 L) (l04810 L)


theorem branch04319 {P : Nat → Prop} (L : Laws P) : AtRow P 9903 20736 :=
  splitTwo (r:=9903) (h:=20736) (branch04317 L) (branch04318 L)


theorem branch04320 {P : Nat → Prop} (L : Laws P) : AtRow P 20271 41472 :=
  splitThree (r:=20271) (h:=41472) (l04811 L) (l04812 L) (l04813 L)


theorem branch04321 {P : Nat → Prop} (L : Laws P) : AtRow P 41007 41472 :=
  splitThree (r:=41007) (h:=41472) (l04814 L) (l04815 L) (l04816 L)


theorem branch04322 {P : Nat → Prop} (L : Laws P) : AtRow P 20271 20736 :=
  splitTwo (r:=20271) (h:=20736) (branch04320 L) (branch04321 L)


theorem branch04323 {P : Nat → Prop} (L : Laws P) : AtRow P 9903 10368 :=
  splitTwo (r:=9903) (h:=10368) (branch04319 L) (branch04322 L)


theorem branch04324 {P : Nat → Prop} (L : Laws P) : AtRow P 2991 3456 :=
  splitThree (r:=2991) (h:=3456) (l00269 L) (branch04316 L) (branch04323 L)


theorem branch04325 {P : Nat → Prop} (L : Laws P) : AtRow P 687 1152 :=
  splitThree (r:=687) (h:=1152) (branch04277 L) (branch04303 L) (branch04324 L)


theorem branch04326 {P : Nat → Prop} (L : Laws P) : AtRow P 1071 41472 :=
  splitThree (r:=1071) (h:=41472) (l08428 L) (l05038 L) (l08429 L)


theorem branch04327 {P : Nat → Prop} (L : Laws P) : AtRow P 14895 41472 :=
  splitThree (r:=14895) (h:=41472) (l08435 L) (l08436 L) (l08437 L)


theorem branch04328 {P : Nat → Prop} (L : Laws P) : AtRow P 28719 41472 :=
  splitThree (r:=28719) (h:=41472) (l08443 L) (l08444 L) (l08445 L)


theorem branch04329 {P : Nat → Prop} (L : Laws P) : AtRow P 1071 13824 :=
  splitThree (r:=1071) (h:=13824) (branch04326 L) (branch04327 L) (branch04328 L)


theorem branch04330 {P : Nat → Prop} (L : Laws P) : AtRow P 5679 41472 :=
  splitThree (r:=5679) (h:=41472) (l08473 L) (l05112 L) (l08474 L)


theorem branch04331 {P : Nat → Prop} (L : Laws P) : AtRow P 19503 41472 :=
  splitThree (r:=19503) (h:=41472) (l08483 L) (l08484 L) (l08485 L)


theorem branch04332 {P : Nat → Prop} (L : Laws P) : AtRow P 33327 41472 :=
  splitThree (r:=33327) (h:=41472) (l08471 L) (l08472 L) (l05111 L)


theorem branch04333 {P : Nat → Prop} (L : Laws P) : AtRow P 5679 13824 :=
  splitThree (r:=5679) (h:=13824) (branch04330 L) (branch04331 L) (branch04332 L)


theorem branch04334 {P : Nat → Prop} (L : Laws P) : AtRow P 10287 41472 :=
  splitThree (r:=10287) (h:=41472) (l05151 L) (l08517 L) (l05152 L)


theorem branch04335 {P : Nat → Prop} (L : Laws P) : AtRow P 24111 41472 :=
  splitThree (r:=24111) (h:=41472) (l08499 L) (l08500 L) (l08501 L)


theorem branch04336 {P : Nat → Prop} (L : Laws P) : AtRow P 37935 41472 :=
  splitThree (r:=37935) (h:=41472) (l08514 L) (l08515 L) (l08516 L)


theorem branch04337 {P : Nat → Prop} (L : Laws P) : AtRow P 10287 13824 :=
  splitThree (r:=10287) (h:=13824) (branch04334 L) (branch04335 L) (branch04336 L)


theorem branch04338 {P : Nat → Prop} (L : Laws P) : AtRow P 1071 4608 :=
  splitThree (r:=1071) (h:=4608) (branch04329 L) (branch04333 L) (branch04337 L)


theorem branch04339 {P : Nat → Prop} (L : Laws P) : AtRow P 3375 41472 :=
  splitThree (r:=3375) (h:=41472) (l08496 L) (l08497 L) (l08498 L)


theorem branch04340 {P : Nat → Prop} (L : Laws P) : AtRow P 17199 41472 :=
  splitThree (r:=17199) (h:=41472) (l08511 L) (l08512 L) (l08513 L)


theorem branch04341 {P : Nat → Prop} (L : Laws P) : AtRow P 31023 41472 :=
  splitThree (r:=31023) (h:=41472) (l05153 L) (l08518 L) (l08519 L)


theorem branch04342 {P : Nat → Prop} (L : Laws P) : AtRow P 3375 13824 :=
  splitThree (r:=3375) (h:=13824) (branch04339 L) (branch04340 L) (branch04341 L)


theorem branch04343 {P : Nat → Prop} (L : Laws P) : AtRow P 7983 41472 :=
  splitThree (r:=7983) (h:=41472) (l08440 L) (l08441 L) (l08442 L)


theorem branch04344 {P : Nat → Prop} (L : Laws P) : AtRow P 21807 41472 :=
  splitThree (r:=21807) (h:=41472) (l05039 L) (l05040 L) (l05041 L)


theorem branch04345 {P : Nat → Prop} (L : Laws P) : AtRow P 35631 41472 :=
  splitThree (r:=35631) (h:=41472) (l05049 L) (l08438 L) (l08439 L)


theorem branch04346 {P : Nat → Prop} (L : Laws P) : AtRow P 7983 13824 :=
  splitThree (r:=7983) (h:=13824) (branch04343 L) (branch04344 L) (branch04345 L)


theorem branch04347 {P : Nat → Prop} (L : Laws P) : AtRow P 12591 41472 :=
  splitThree (r:=12591) (h:=41472) (l08469 L) (l05110 L) (l08470 L)


theorem branch04348 {P : Nat → Prop} (L : Laws P) : AtRow P 26415 41472 :=
  splitThree (r:=26415) (h:=41472) (l05113 L) (l08475 L) (l05114 L)


theorem branch04349 {P : Nat → Prop} (L : Laws P) : AtRow P 40239 41472 :=
  splitThree (r:=40239) (h:=41472) (l08486 L) (l08487 L) (l08488 L)


theorem branch04350 {P : Nat → Prop} (L : Laws P) : AtRow P 12591 13824 :=
  splitThree (r:=12591) (h:=13824) (branch04347 L) (branch04348 L) (branch04349 L)


theorem branch04351 {P : Nat → Prop} (L : Laws P) : AtRow P 3375 4608 :=
  splitThree (r:=3375) (h:=4608) (branch04342 L) (branch04346 L) (branch04350 L)


theorem branch04352 {P : Nat → Prop} (L : Laws P) : AtRow P 1071 2304 :=
  splitTwo (r:=1071) (h:=2304) (branch04338 L) (branch04351 L)


theorem branch04353 {P : Nat → Prop} (L : Laws P) : AtRow P 2223 41472 :=
  splitThree (r:=2223) (h:=41472) (l08467 L) (l05106 L) (l05107 L)


theorem branch04354 {P : Nat → Prop} (L : Laws P) : AtRow P 16047 41472 :=
  splitThree (r:=16047) (h:=41472) (l05115 L) (l08476 L) (l08477 L)


theorem branch04355 {P : Nat → Prop} (L : Laws P) : AtRow P 29871 41472 :=
  splitThree (r:=29871) (h:=41472) (l05117 L) (l05118 L) (l05119 L)


theorem branch04356 {P : Nat → Prop} (L : Laws P) : AtRow P 2223 13824 :=
  splitThree (r:=2223) (h:=13824) (branch04353 L) (branch04354 L) (branch04355 L)


theorem branch04357 {P : Nat → Prop} (L : Laws P) : AtRow P 6831 41472 :=
  splitThree (r:=6831) (h:=41472) (l08508 L) (l08509 L) (l08510 L)


theorem branch04358 {P : Nat → Prop} (L : Laws P) : AtRow P 20655 41472 :=
  splitThree (r:=20655) (h:=41472) (l05154 L) (l05155 L) (l08520 L)


theorem branch04359 {P : Nat → Prop} (L : Laws P) : AtRow P 34479 41472 :=
  splitThree (r:=34479) (h:=41472) (l08505 L) (l08506 L) (l08507 L)


theorem branch04360 {P : Nat → Prop} (L : Laws P) : AtRow P 6831 13824 :=
  splitThree (r:=6831) (h:=13824) (branch04357 L) (branch04358 L) (branch04359 L)


theorem branch04361 {P : Nat → Prop} (L : Laws P) : AtRow P 11439 41472 :=
  splitThree (r:=11439) (h:=41472) (l05042 L) (l05043 L) (l05044 L)


theorem branch04362 {P : Nat → Prop} (L : Laws P) : AtRow P 25263 41472 :=
  splitThree (r:=25263) (h:=41472) (l05048 L) (l08433 L) (l08434 L)


theorem branch04363 {P : Nat → Prop} (L : Laws P) : AtRow P 39087 41472 :=
  splitThree (r:=39087) (h:=41472) (l08449 L) (l08450 L) (l08451 L)


theorem branch04364 {P : Nat → Prop} (L : Laws P) : AtRow P 11439 13824 :=
  splitThree (r:=11439) (h:=13824) (branch04361 L) (branch04362 L) (branch04363 L)


theorem branch04365 {P : Nat → Prop} (L : Laws P) : AtRow P 2223 4608 :=
  splitThree (r:=2223) (h:=4608) (branch04356 L) (branch04360 L) (branch04364 L)


theorem branch04366 {P : Nat → Prop} (L : Laws P) : AtRow P 4527 41472 :=
  splitThree (r:=4527) (h:=41472) (l08430 L) (l08431 L) (l08432 L)


theorem branch04367 {P : Nat → Prop} (L : Laws P) : AtRow P 18351 41472 :=
  splitThree (r:=18351) (h:=41472) (l08446 L) (l08447 L) (l08448 L)


theorem branch04368 {P : Nat → Prop} (L : Laws P) : AtRow P 32175 41472 :=
  splitThree (r:=32175) (h:=41472) (l05045 L) (l05046 L) (l05047 L)


theorem branch04369 {P : Nat → Prop} (L : Laws P) : AtRow P 4527 13824 :=
  splitThree (r:=4527) (h:=13824) (branch04366 L) (branch04367 L) (branch04368 L)


theorem branch04370 {P : Nat → Prop} (L : Laws P) : AtRow P 9135 41472 :=
  splitThree (r:=9135) (h:=41472) (l08480 L) (l08481 L) (l08482 L)


theorem branch04371 {P : Nat → Prop} (L : Laws P) : AtRow P 22959 41472 :=
  splitThree (r:=22959) (h:=41472) (l05108 L) (l08468 L) (l05109 L)


theorem branch04372 {P : Nat → Prop} (L : Laws P) : AtRow P 36783 41472 :=
  splitThree (r:=36783) (h:=41472) (l08478 L) (l05116 L) (l08479 L)


theorem branch04373 {P : Nat → Prop} (L : Laws P) : AtRow P 9135 13824 :=
  splitThree (r:=9135) (h:=13824) (branch04370 L) (branch04371 L) (branch04372 L)


theorem branch04374 {P : Nat → Prop} (L : Laws P) : AtRow P 13743 41472 :=
  splitThree (r:=13743) (h:=41472) (l08502 L) (l08503 L) (l08504 L)


theorem branch04375 {P : Nat → Prop} (L : Laws P) : AtRow P 27567 41472 :=
  splitThree (r:=27567) (h:=41472) (l05148 L) (l05149 L) (l05150 L)


theorem branch04376 {P : Nat → Prop} (L : Laws P) : AtRow P 41391 41472 :=
  splitThree (r:=41391) (h:=41472) (l08521 L) (l05156 L) (l05157 L)


theorem branch04377 {P : Nat → Prop} (L : Laws P) : AtRow P 13743 13824 :=
  splitThree (r:=13743) (h:=13824) (branch04374 L) (branch04375 L) (branch04376 L)


theorem branch04378 {P : Nat → Prop} (L : Laws P) : AtRow P 4527 4608 :=
  splitThree (r:=4527) (h:=4608) (branch04369 L) (branch04373 L) (branch04377 L)


theorem branch04379 {P : Nat → Prop} (L : Laws P) : AtRow P 2223 2304 :=
  splitTwo (r:=2223) (h:=2304) (branch04365 L) (branch04378 L)


theorem branch04380 {P : Nat → Prop} (L : Laws P) : AtRow P 1071 1152 :=
  splitTwo (r:=1071) (h:=1152) (branch04352 L) (branch04379 L)


theorem branch04381 {P : Nat → Prop} (L : Laws P) : AtRow P 303 384 :=
  splitThree (r:=303) (h:=384) (branch04237 L) (branch04325 L) (branch04380 L)


theorem branch04382 {P : Nat → Prop} (L : Laws P) : AtRow P 111 192 :=
  splitTwo (r:=111) (h:=192) (branch04158 L) (branch04381 L)


theorem branch04383 {P : Nat → Prop} (L : Laws P) : AtRow P 15 96 :=
  splitTwo (r:=15) (h:=96) (branch03985 L) (branch04382 L)


theorem branch04384 {P : Nat → Prop} (L : Laws P) : AtRow P 63 6912 :=
  splitThree (r:=63) (h:=6912) (l00625 L) (l00627 L) (l00626 L)


theorem branch04385 {P : Nat → Prop} (L : Laws P) : AtRow P 2367 6912 :=
  splitThree (r:=2367) (h:=6912) (l00631 L) (l00633 L) (l00632 L)


theorem branch04386 {P : Nat → Prop} (L : Laws P) : AtRow P 4671 6912 :=
  splitThree (r:=4671) (h:=6912) (l00629 L) (l00628 L) (l00630 L)


theorem branch04387 {P : Nat → Prop} (L : Laws P) : AtRow P 63 2304 :=
  splitThree (r:=63) (h:=2304) (branch04384 L) (branch04385 L) (branch04386 L)


theorem branch04388 {P : Nat → Prop} (L : Laws P) : AtRow P 1215 41472 :=
  splitThree (r:=1215) (h:=41472) (l08349 L) (l04999 L) (l08350 L)


theorem branch04389 {P : Nat → Prop} (L : Laws P) : AtRow P 15039 41472 :=
  splitThree (r:=15039) (h:=41472) (l08353 L) (l08354 L) (l08355 L)


theorem branch04390 {P : Nat → Prop} (L : Laws P) : AtRow P 28863 41472 :=
  splitThree (r:=28863) (h:=41472) (l05004 L) (l05005 L) (l05006 L)


theorem branch04391 {P : Nat → Prop} (L : Laws P) : AtRow P 1215 13824 :=
  splitThree (r:=1215) (h:=13824) (branch04388 L) (branch04389 L) (branch04390 L)


theorem branch04392 {P : Nat → Prop} (L : Laws P) : AtRow P 5823 41472 :=
  splitThree (r:=5823) (h:=41472) (l08406 L) (l08407 L) (l08408 L)


theorem branch04393 {P : Nat → Prop} (L : Laws P) : AtRow P 19647 41472 :=
  splitThree (r:=19647) (h:=41472) (l08410 L) (l08411 L) (l08412 L)


theorem branch04394 {P : Nat → Prop} (L : Laws P) : AtRow P 33471 41472 :=
  splitThree (r:=33471) (h:=41472) (l08403 L) (l08404 L) (l08405 L)


theorem branch04395 {P : Nat → Prop} (L : Laws P) : AtRow P 5823 13824 :=
  splitThree (r:=5823) (h:=13824) (branch04392 L) (branch04393 L) (branch04394 L)


theorem branch04396 {P : Nat → Prop} (L : Laws P) : AtRow P 10431 41472 :=
  splitThree (r:=10431) (h:=41472) (l08291 L) (l08292 L) (l08293 L)


theorem branch04397 {P : Nat → Prop} (L : Laws P) : AtRow P 24255 41472 :=
  splitThree (r:=24255) (h:=41472) (l04945 L) (l04946 L) (l08298 L)


theorem branch04398 {P : Nat → Prop} (L : Laws P) : AtRow P 38079 41472 :=
  splitThree (r:=38079) (h:=41472) (l08300 L) (l08301 L) (l04949 L)


theorem branch04399 {P : Nat → Prop} (L : Laws P) : AtRow P 10431 13824 :=
  splitThree (r:=10431) (h:=13824) (branch04396 L) (branch04397 L) (branch04398 L)


theorem branch04400 {P : Nat → Prop} (L : Laws P) : AtRow P 1215 4608 :=
  splitThree (r:=1215) (h:=4608) (branch04391 L) (branch04395 L) (branch04399 L)


theorem branch04401 {P : Nat → Prop} (L : Laws P) : AtRow P 3519 41472 :=
  splitThree (r:=3519) (h:=41472) (l04943 L) (l08297 L) (l04944 L)


theorem branch04402 {P : Nat → Prop} (L : Laws P) : AtRow P 17343 41472 :=
  splitThree (r:=17343) (h:=41472) (l08299 L) (l04947 L) (l04948 L)


theorem branch04403 {P : Nat → Prop} (L : Laws P) : AtRow P 31167 41472 :=
  splitThree (r:=31167) (h:=41472) (l08294 L) (l08295 L) (l08296 L)


theorem branch04404 {P : Nat → Prop} (L : Laws P) : AtRow P 3519 13824 :=
  splitThree (r:=3519) (h:=13824) (branch04401 L) (branch04402 L) (branch04403 L)


theorem branch04405 {P : Nat → Prop} (L : Laws P) : AtRow P 8127 41472 :=
  splitThree (r:=8127) (h:=41472) (l05001 L) (l05002 L) (l05003 L)


theorem branch04406 {P : Nat → Prop} (L : Laws P) : AtRow P 21951 41472 :=
  splitThree (r:=21951) (h:=41472) (l08351 L) (l08352 L) (l05000 L)


theorem branch04407 {P : Nat → Prop} (L : Laws P) : AtRow P 35775 41472 :=
  splitThree (r:=35775) (h:=41472) (l08356 L) (l08357 L) (l08358 L)


theorem branch04408 {P : Nat → Prop} (L : Laws P) : AtRow P 8127 13824 :=
  splitThree (r:=8127) (h:=13824) (branch04405 L) (branch04406 L) (branch04407 L)


theorem branch04409 {P : Nat → Prop} (L : Laws P) : AtRow P 12735 41472 :=
  splitThree (r:=12735) (h:=41472) (l08400 L) (l08401 L) (l08402 L)


theorem branch04410 {P : Nat → Prop} (L : Laws P) : AtRow P 26559 41472 :=
  splitThree (r:=26559) (h:=41472) (l08409 L) (l05019 L) (l05020 L)


theorem branch04411 {P : Nat → Prop} (L : Laws P) : AtRow P 40383 41472 :=
  splitThree (r:=40383) (h:=41472) (l08413 L) (l05021 L) (l08414 L)


theorem branch04412 {P : Nat → Prop} (L : Laws P) : AtRow P 12735 13824 :=
  splitThree (r:=12735) (h:=13824) (branch04409 L) (branch04410 L) (branch04411 L)


theorem branch04413 {P : Nat → Prop} (L : Laws P) : AtRow P 3519 4608 :=
  splitThree (r:=3519) (h:=4608) (branch04404 L) (branch04408 L) (branch04412 L)


theorem branch04414 {P : Nat → Prop} (L : Laws P) : AtRow P 1215 2304 :=
  splitTwo (r:=1215) (h:=2304) (branch04400 L) (branch04413 L)


theorem branch04415 {P : Nat → Prop} (L : Laws P) : AtRow P 63 1152 :=
  splitTwo (r:=63) (h:=1152) (branch04387 L) (branch04414 L)


theorem branch04416 {P : Nat → Prop} (L : Laws P) : AtRow P 447 41472 :=
  splitThree (r:=447) (h:=41472) (l07945 L) (l04424 L) (l07946 L)


theorem branch04417 {P : Nat → Prop} (L : Laws P) : AtRow P 14271 41472 :=
  splitThree (r:=14271) (h:=41472) (l04425 L) (l04426 L) (l04427 L)


theorem branch04418 {P : Nat → Prop} (L : Laws P) : AtRow P 28095 41472 :=
  splitThree (r:=28095) (h:=41472) (l07955 L) (l04429 L) (l07956 L)


theorem branch04419 {P : Nat → Prop} (L : Laws P) : AtRow P 447 13824 :=
  splitThree (r:=447) (h:=13824) (branch04416 L) (branch04417 L) (branch04418 L)


theorem branch04420 {P : Nat → Prop} (L : Laws P) : AtRow P 7359 41472 :=
  splitThree (r:=7359) (h:=41472) (l07952 L) (l07953 L) (l07954 L)


theorem branch04421 {P : Nat → Prop} (L : Laws P) : AtRow P 21183 41472 :=
  splitThree (r:=21183) (h:=41472) (l07947 L) (l07948 L) (l07949 L)


theorem branch04422 {P : Nat → Prop} (L : Laws P) : AtRow P 35007 41472 :=
  splitThree (r:=35007) (h:=41472) (l07950 L) (l04428 L) (l07951 L)


theorem branch04423 {P : Nat → Prop} (L : Laws P) : AtRow P 7359 13824 :=
  splitThree (r:=7359) (h:=13824) (branch04420 L) (branch04421 L) (branch04422 L)


theorem branch04424 {P : Nat → Prop} (L : Laws P) : AtRow P 447 6912 :=
  splitTwo (r:=447) (h:=6912) (branch04419 L) (branch04423 L)


theorem branch04425 {P : Nat → Prop} (L : Laws P) : AtRow P 3903 6912 :=
  splitThree (r:=3903) (h:=6912) (l00609 L) (l00608 L) (l00610 L)


theorem branch04426 {P : Nat → Prop} (L : Laws P) : AtRow P 447 3456 :=
  splitTwo (r:=447) (h:=3456) (branch04424 L) (branch04425 L)


theorem branch04427 {P : Nat → Prop} (L : Laws P) : AtRow P 5055 10368 :=
  splitTwo (r:=5055) (h:=10368) (l00611 L) (l00612 L)


theorem branch04428 {P : Nat → Prop} (L : Laws P) : AtRow P 8511 10368 :=
  splitTwo (r:=8511) (h:=10368) (l00613 L) (l00614 L)


theorem branch04429 {P : Nat → Prop} (L : Laws P) : AtRow P 1599 3456 :=
  splitThree (r:=1599) (h:=3456) (l00260 L) (branch04427 L) (branch04428 L)


theorem branch04430 {P : Nat → Prop} (L : Laws P) : AtRow P 2751 41472 :=
  splitThree (r:=2751) (h:=41472) (l04420 L) (l07932 L) (l07933 L)


theorem branch04431 {P : Nat → Prop} (L : Laws P) : AtRow P 306879 1492992 :=
  splitThree (r:=306879) (h:=1492992) (l11694 L) (l11695 L) (l11696 L)


theorem branch04432 {P : Nat → Prop} (L : Laws P) : AtRow P 306879 746496 :=
  splitTwo (r:=306879) (h:=746496) (branch04431 L) (l11288 L)


theorem branch04433 {P : Nat → Prop} (L : Laws P) : AtRow P 58047 248832 :=
  splitThree (r:=58047) (h:=248832) (l10397 L) (branch04432 L) (l10398 L)


theorem branch04434 {P : Nat → Prop} (L : Laws P) : AtRow P 680127 746496 :=
  splitTwo (r:=680127) (h:=746496) (l11289 L) (l11290 L)


theorem branch04435 {P : Nat → Prop} (L : Laws P) : AtRow P 182463 248832 :=
  splitThree (r:=182463) (h:=248832) (l10399 L) (l10400 L) (branch04434 L)


theorem branch04436 {P : Nat → Prop} (L : Laws P) : AtRow P 58047 124416 :=
  splitTwo (r:=58047) (h:=124416) (branch04433 L) (branch04435 L)


theorem branch04437 {P : Nat → Prop} (L : Laws P) : AtRow P 16575 41472 :=
  splitThree (r:=16575) (h:=41472) (l07936 L) (branch04436 L) (l04422 L)


theorem branch04438 {P : Nat → Prop} (L : Laws P) : AtRow P 30399 41472 :=
  splitThree (r:=30399) (h:=41472) (l07942 L) (l07943 L) (l07944 L)


theorem branch04439 {P : Nat → Prop} (L : Laws P) : AtRow P 2751 13824 :=
  splitThree (r:=2751) (h:=13824) (branch04430 L) (branch04437 L) (branch04438 L)


theorem branch04440 {P : Nat → Prop} (L : Laws P) : AtRow P 9663 41472 :=
  splitThree (r:=9663) (h:=41472) (l07939 L) (l07940 L) (l07941 L)


theorem branch04441 {P : Nat → Prop} (L : Laws P) : AtRow P 23487 41472 :=
  splitThree (r:=23487) (h:=41472) (l07934 L) (l04421 L) (l07935 L)


theorem branch04442 {P : Nat → Prop} (L : Laws P) : AtRow P 37311 41472 :=
  splitThree (r:=37311) (h:=41472) (l04423 L) (l07937 L) (l07938 L)


theorem branch04443 {P : Nat → Prop} (L : Laws P) : AtRow P 9663 13824 :=
  splitThree (r:=9663) (h:=13824) (branch04440 L) (branch04441 L) (branch04442 L)


theorem branch04444 {P : Nat → Prop} (L : Laws P) : AtRow P 2751 6912 :=
  splitTwo (r:=2751) (h:=6912) (branch04439 L) (branch04443 L)


theorem branch04445 {P : Nat → Prop} (L : Laws P) : AtRow P 6207 6912 :=
  splitThree (r:=6207) (h:=6912) (l00606 L) (l00605 L) (l00607 L)


theorem branch04446 {P : Nat → Prop} (L : Laws P) : AtRow P 2751 3456 :=
  splitTwo (r:=2751) (h:=3456) (branch04444 L) (branch04445 L)


theorem branch04447 {P : Nat → Prop} (L : Laws P) : AtRow P 447 1152 :=
  splitThree (r:=447) (h:=1152) (branch04426 L) (branch04429 L) (branch04446 L)


theorem branch04448 {P : Nat → Prop} (L : Laws P) : AtRow P 831 6912 :=
  splitThree (r:=831) (h:=6912) (l00621 L) (l00624 L) (l00623 L)


theorem branch04449 {P : Nat → Prop} (L : Laws P) : AtRow P 3135 6912 :=
  splitThree (r:=3135) (h:=6912) (l00618 L) (l00620 L) (l00619 L)


theorem branch04450 {P : Nat → Prop} (L : Laws P) : AtRow P 5439 6912 :=
  splitThree (r:=5439) (h:=6912) (l00616 L) (l00615 L) (l00617 L)


theorem branch04451 {P : Nat → Prop} (L : Laws P) : AtRow P 831 2304 :=
  splitThree (r:=831) (h:=2304) (branch04448 L) (branch04449 L) (branch04450 L)


theorem branch04452 {P : Nat → Prop} (L : Laws P) : AtRow P 1983 41472 :=
  splitThree (r:=1983) (h:=41472) (l04855 L) (l04856 L) (l04857 L)


theorem branch04453 {P : Nat → Prop} (L : Laws P) : AtRow P 15807 41472 :=
  splitThree (r:=15807) (h:=41472) (l08220 L) (l08221 L) (l08222 L)


theorem branch04454 {P : Nat → Prop} (L : Laws P) : AtRow P 29631 41472 :=
  splitThree (r:=29631) (h:=41472) (l08226 L) (l08227 L) (l08228 L)


theorem branch04455 {P : Nat → Prop} (L : Laws P) : AtRow P 1983 13824 :=
  splitThree (r:=1983) (h:=13824) (branch04452 L) (branch04453 L) (branch04454 L)


theorem branch04456 {P : Nat → Prop} (L : Laws P) : AtRow P 257727 1492992 :=
  splitThree (r:=257727) (h:=1492992) (l11711 L) (l11712 L) (l11864 L)


theorem branch04457 {P : Nat → Prop} (L : Laws P) : AtRow P 257727 746496 :=
  splitTwo (r:=257727) (h:=746496) (branch04456 L) (l11355 L)


theorem branch04458 {P : Nat → Prop} (L : Laws P) : AtRow P 8895 248832 :=
  splitThree (r:=8895) (h:=248832) (l10521 L) (branch04457 L) (l10999 L)


theorem branch04459 {P : Nat → Prop} (L : Laws P) : AtRow P 91839 1492992 :=
  splitThree (r:=91839) (h:=1492992) (l11716 L) (l11717 L) (l11718 L)


theorem branch04460 {P : Nat → Prop} (L : Laws P) : AtRow P 91839 746496 :=
  splitTwo (r:=91839) (h:=746496) (branch04459 L) (l11357 L)


theorem branch04461 {P : Nat → Prop} (L : Laws P) : AtRow P 589503 746496 :=
  splitTwo (r:=589503) (h:=746496) (l11358 L) (l11359 L)


theorem branch04462 {P : Nat → Prop} (L : Laws P) : AtRow P 91839 248832 :=
  splitThree (r:=91839) (h:=248832) (branch04460 L) (l10529 L) (branch04461 L)


theorem branch04463 {P : Nat → Prop} (L : Laws P) : AtRow P 174783 248832 :=
  splitThree (r:=174783) (h:=248832) (l10526 L) (l10527 L) (l10528 L)


theorem branch04464 {P : Nat → Prop} (L : Laws P) : AtRow P 8895 82944 :=
  splitThree (r:=8895) (h:=82944) (branch04458 L) (branch04462 L) (branch04463 L)


theorem branch04465 {P : Nat → Prop} (L : Laws P) : AtRow P 50367 248832 :=
  splitThree (r:=50367) (h:=248832) (l10523 L) (l10524 L) (l10525 L)


theorem branch04466 {P : Nat → Prop} (L : Laws P) : AtRow P 630975 1492992 :=
  splitThree (r:=630975) (h:=1492992) (l11713 L) (l11714 L) (l11715 L)


theorem branch04467 {P : Nat → Prop} (L : Laws P) : AtRow P 630975 746496 :=
  splitTwo (r:=630975) (h:=746496) (branch04466 L) (l11356 L)


theorem branch04468 {P : Nat → Prop} (L : Laws P) : AtRow P 133311 248832 :=
  splitThree (r:=133311) (h:=248832) (l11000 L) (l10522 L) (branch04467 L)


theorem branch04469 {P : Nat → Prop} (L : Laws P) : AtRow P 962751 1492992 :=
  splitThree (r:=962751) (h:=1492992) (l11719 L) (l11720 L) (l11721 L)


theorem branch04470 {P : Nat → Prop} (L : Laws P) : AtRow P 216255 746496 :=
  splitTwo (r:=216255) (h:=746496) (l11360 L) (branch04469 L)


theorem branch04471 {P : Nat → Prop} (L : Laws P) : AtRow P 465087 746496 :=
  splitTwo (r:=465087) (h:=746496) (l11361 L) (l11362 L)


theorem branch04472 {P : Nat → Prop} (L : Laws P) : AtRow P 216255 248832 :=
  splitThree (r:=216255) (h:=248832) (branch04470 L) (branch04471 L) (l11001 L)


theorem branch04473 {P : Nat → Prop} (L : Laws P) : AtRow P 50367 82944 :=
  splitThree (r:=50367) (h:=82944) (branch04465 L) (branch04468 L) (branch04472 L)


theorem branch04474 {P : Nat → Prop} (L : Laws P) : AtRow P 8895 41472 :=
  splitTwo (r:=8895) (h:=41472) (branch04464 L) (branch04473 L)


theorem branch04475 {P : Nat → Prop} (L : Laws P) : AtRow P 22719 41472 :=
  splitThree (r:=22719) (h:=41472) (l04858 L) (l04859 L) (l04860 L)


theorem branch04476 {P : Nat → Prop} (L : Laws P) : AtRow P 36543 41472 :=
  splitThree (r:=36543) (h:=41472) (l08223 L) (l08224 L) (l08225 L)


theorem branch04477 {P : Nat → Prop} (L : Laws P) : AtRow P 8895 13824 :=
  splitThree (r:=8895) (h:=13824) (branch04474 L) (branch04475 L) (branch04476 L)


theorem branch04478 {P : Nat → Prop} (L : Laws P) : AtRow P 1983 6912 :=
  splitTwo (r:=1983) (h:=6912) (branch04455 L) (branch04477 L)


theorem branch04479 {P : Nat → Prop} (L : Laws P) : AtRow P 11199 41472 :=
  splitThree (r:=11199) (h:=41472) (l04910 L) (l04911 L) (l04912 L)


theorem branch04480 {P : Nat → Prop} (L : Laws P) : AtRow P 31935 41472 :=
  splitThree (r:=31935) (h:=41472) (l04913 L) (l04914 L) (l04915 L)


theorem branch04481 {P : Nat → Prop} (L : Laws P) : AtRow P 11199 20736 :=
  splitTwo (r:=11199) (h:=20736) (branch04479 L) (branch04480 L)


theorem branch04482 {P : Nat → Prop} (L : Laws P) : AtRow P 59583 124416 :=
  splitTwo (r:=59583) (h:=124416) (l09750 L) (l09751 L)


theorem branch04483 {P : Nat → Prop} (L : Laws P) : AtRow P 225471 248832 :=
  splitThree (r:=225471) (h:=248832) (l10573 L) (l11005 L) (l10574 L)


theorem branch04484 {P : Nat → Prop} (L : Laws P) : AtRow P 101055 124416 :=
  splitTwo (r:=101055) (h:=124416) (l09752 L) (branch04483 L)


theorem branch04485 {P : Nat → Prop} (L : Laws P) : AtRow P 18111 41472 :=
  splitThree (r:=18111) (h:=41472) (l01487 L) (branch04482 L) (branch04484 L)


theorem branch04486 {P : Nat → Prop} (L : Laws P) : AtRow P 38847 41472 :=
  splitThree (r:=38847) (h:=41472) (l08276 L) (l01488 L) (l08277 L)


theorem branch04487 {P : Nat → Prop} (L : Laws P) : AtRow P 18111 20736 :=
  splitTwo (r:=18111) (h:=20736) (branch04485 L) (branch04486 L)


theorem branch04488 {P : Nat → Prop} (L : Laws P) : AtRow P 4287 6912 :=
  splitThree (r:=4287) (h:=6912) (l00622 L) (branch04481 L) (branch04487 L)


theorem branch04489 {P : Nat → Prop} (L : Laws P) : AtRow P 6591 41472 :=
  splitThree (r:=6591) (h:=41472) (l08270 L) (l08271 L) (l08272 L)


theorem branch04490 {P : Nat → Prop} (L : Laws P) : AtRow P 20415 41472 :=
  splitThree (r:=20415) (h:=41472) (l01485 L) (l04906 L) (l04907 L)


theorem branch04491 {P : Nat → Prop} (L : Laws P) : AtRow P 34239 41472 :=
  splitThree (r:=34239) (h:=41472) (l04904 L) (l08269 L) (l04905 L)


theorem branch04492 {P : Nat → Prop} (L : Laws P) : AtRow P 6591 13824 :=
  splitThree (r:=6591) (h:=13824) (branch04489 L) (branch04490 L) (branch04491 L)


theorem branch04493 {P : Nat → Prop} (L : Laws P) : AtRow P 13503 41472 :=
  splitThree (r:=13503) (h:=41472) (l08268 L) (l04902 L) (l04903 L)


theorem branch04494 {P : Nat → Prop} (L : Laws P) : AtRow P 27327 41472 :=
  splitThree (r:=27327) (h:=41472) (l08273 L) (l08274 L) (l08275 L)


theorem branch04495 {P : Nat → Prop} (L : Laws P) : AtRow P 41151 41472 :=
  splitThree (r:=41151) (h:=41472) (l04908 L) (l01486 L) (l04909 L)


theorem branch04496 {P : Nat → Prop} (L : Laws P) : AtRow P 13503 13824 :=
  splitThree (r:=13503) (h:=13824) (branch04493 L) (branch04494 L) (branch04495 L)


theorem branch04497 {P : Nat → Prop} (L : Laws P) : AtRow P 6591 6912 :=
  splitTwo (r:=6591) (h:=6912) (branch04492 L) (branch04496 L)


theorem branch04498 {P : Nat → Prop} (L : Laws P) : AtRow P 1983 2304 :=
  splitThree (r:=1983) (h:=2304) (branch04478 L) (branch04488 L) (branch04497 L)


theorem branch04499 {P : Nat → Prop} (L : Laws P) : AtRow P 831 1152 :=
  splitTwo (r:=831) (h:=1152) (branch04451 L) (branch04498 L)


theorem branch04500 {P : Nat → Prop} (L : Laws P) : AtRow P 63 384 :=
  splitThree (r:=63) (h:=384) (branch04415 L) (branch04447 L) (branch04499 L)


theorem branch04501 {P : Nat → Prop} (L : Laws P) : AtRow P 255 41472 :=
  splitThree (r:=255) (h:=41472) (l08200 L) (l08201 L) (l08202 L)


theorem branch04502 {P : Nat → Prop} (L : Laws P) : AtRow P 179967 248832 :=
  splitThree (r:=179967) (h:=248832) (l10997 L) (l10517 L) (l10518 L)


theorem branch04503 {P : Nat → Prop} (L : Laws P) : AtRow P 55551 124416 :=
  splitTwo (r:=55551) (h:=124416) (l09738 L) (branch04502 L)


theorem branch04504 {P : Nat → Prop} (L : Laws P) : AtRow P 97023 248832 :=
  splitThree (r:=97023) (h:=248832) (l10519 L) (l10520 L) (l10998 L)


theorem branch04505 {P : Nat → Prop} (L : Laws P) : AtRow P 97023 124416 :=
  splitTwo (r:=97023) (h:=124416) (branch04504 L) (l09739 L)


theorem branch04506 {P : Nat → Prop} (L : Laws P) : AtRow P 14079 41472 :=
  splitThree (r:=14079) (h:=41472) (l08211 L) (branch04503 L) (branch04505 L)


theorem branch04507 {P : Nat → Prop} (L : Laws P) : AtRow P 27903 41472 :=
  splitThree (r:=27903) (h:=41472) (l08217 L) (l08218 L) (l08219 L)


theorem branch04508 {P : Nat → Prop} (L : Laws P) : AtRow P 255 13824 :=
  splitThree (r:=255) (h:=13824) (branch04501 L) (branch04506 L) (branch04507 L)


theorem branch04509 {P : Nat → Prop} (L : Laws P) : AtRow P 4863 41472 :=
  splitThree (r:=4863) (h:=41472) (l04890 L) (l04891 L) (l04892 L)


theorem branch04510 {P : Nat → Prop} (L : Laws P) : AtRow P 18687 41472 :=
  splitThree (r:=18687) (h:=41472) (l04900 L) (l08264 L) (l08265 L)


theorem branch04511 {P : Nat → Prop} (L : Laws P) : AtRow P 32511 41472 :=
  splitThree (r:=32511) (h:=41472) (l08260 L) (l08261 L) (l08262 L)


theorem branch04512 {P : Nat → Prop} (L : Laws P) : AtRow P 4863 13824 :=
  splitThree (r:=4863) (h:=13824) (branch04509 L) (branch04510 L) (branch04511 L)


theorem branch04513 {P : Nat → Prop} (L : Laws P) : AtRow P 9471 41472 :=
  splitThree (r:=9471) (h:=41472) (l08284 L) (l08285 L) (l04926 L)


theorem branch04514 {P : Nat → Prop} (L : Laws P) : AtRow P 23295 41472 :=
  splitThree (r:=23295) (h:=41472) (l08280 L) (l08281 L) (l08282 L)


theorem branch04515 {P : Nat → Prop} (L : Laws P) : AtRow P 37119 41472 :=
  splitThree (r:=37119) (h:=41472) (l04923 L) (l04924 L) (l04925 L)


theorem branch04516 {P : Nat → Prop} (L : Laws P) : AtRow P 9471 13824 :=
  splitThree (r:=9471) (h:=13824) (branch04513 L) (branch04514 L) (branch04515 L)


theorem branch04517 {P : Nat → Prop} (L : Laws P) : AtRow P 255 4608 :=
  splitThree (r:=255) (h:=4608) (branch04508 L) (branch04512 L) (branch04516 L)


theorem branch04518 {P : Nat → Prop} (L : Laws P) : AtRow P 2559 41472 :=
  splitThree (r:=2559) (h:=41472) (l08278 L) (l04916 L) (l08279 L)


theorem branch04519 {P : Nat → Prop} (L : Laws P) : AtRow P 16383 41472 :=
  splitThree (r:=16383) (h:=41472) (l04920 L) (l04921 L) (l04922 L)


theorem branch04520 {P : Nat → Prop} (L : Laws P) : AtRow P 30207 41472 :=
  splitThree (r:=30207) (h:=41472) (l04927 L) (l08286 L) (l08287 L)


theorem branch04521 {P : Nat → Prop} (L : Laws P) : AtRow P 2559 13824 :=
  splitThree (r:=2559) (h:=13824) (branch04518 L) (branch04519 L) (branch04520 L)


theorem branch04522 {P : Nat → Prop} (L : Laws P) : AtRow P 7167 124416 :=
  splitTwo (r:=7167) (h:=124416) (l09740 L) (l09741 L)


theorem branch04523 {P : Nat → Prop} (L : Laws P) : AtRow P 7167 41472 :=
  splitThree (r:=7167) (h:=41472) (branch04522 L) (l08215 L) (l08216 L)


theorem branch04524 {P : Nat → Prop} (L : Laws P) : AtRow P 20991 248832 :=
  splitThree (r:=20991) (h:=248832) (l10514 L) (l10515 L) (l10516 L)


theorem branch04525 {P : Nat → Prop} (L : Laws P) : AtRow P 20991 124416 :=
  splitTwo (r:=20991) (h:=124416) (branch04524 L) (l09737 L)


theorem branch04526 {P : Nat → Prop} (L : Laws P) : AtRow P 20991 41472 :=
  splitThree (r:=20991) (h:=41472) (branch04525 L) (l08203 L) (l08204 L)


theorem branch04527 {P : Nat → Prop} (L : Laws P) : AtRow P 34815 41472 :=
  splitThree (r:=34815) (h:=41472) (l08212 L) (l08213 L) (l08214 L)


theorem branch04528 {P : Nat → Prop} (L : Laws P) : AtRow P 7167 13824 :=
  splitThree (r:=7167) (h:=13824) (branch04523 L) (branch04526 L) (branch04527 L)


theorem branch04529 {P : Nat → Prop} (L : Laws P) : AtRow P 11775 41472 :=
  splitThree (r:=11775) (h:=41472) (l08257 L) (l08258 L) (l08259 L)


theorem branch04530 {P : Nat → Prop} (L : Laws P) : AtRow P 25599 41472 :=
  splitThree (r:=25599) (h:=41472) (l04893 L) (l04894 L) (l04895 L)


theorem branch04531 {P : Nat → Prop} (L : Laws P) : AtRow P 39423 41472 :=
  splitThree (r:=39423) (h:=41472) (l08266 L) (l04901 L) (l08267 L)


theorem branch04532 {P : Nat → Prop} (L : Laws P) : AtRow P 11775 13824 :=
  splitThree (r:=11775) (h:=13824) (branch04529 L) (branch04530 L) (branch04531 L)


theorem branch04533 {P : Nat → Prop} (L : Laws P) : AtRow P 2559 4608 :=
  splitThree (r:=2559) (h:=4608) (branch04521 L) (branch04528 L) (branch04532 L)


theorem branch04534 {P : Nat → Prop} (L : Laws P) : AtRow P 255 2304 :=
  splitTwo (r:=255) (h:=2304) (branch04517 L) (branch04533 L)


theorem branch04535 {P : Nat → Prop} (L : Laws P) : AtRow P 1407 13824 :=
  splitThree (r:=1407) (h:=13824) (l01109 L) (l01110 L) (l01111 L)


theorem branch04536 {P : Nat → Prop} (L : Laws P) : AtRow P 6015 13824 :=
  splitThree (r:=6015) (h:=13824) (l01113 L) (l01114 L) (l01112 L)


theorem branch04537 {P : Nat → Prop} (L : Laws P) : AtRow P 10623 13824 :=
  splitThree (r:=10623) (h:=13824) (l01106 L) (l01107 L) (l01108 L)


theorem branch04538 {P : Nat → Prop} (L : Laws P) : AtRow P 1407 4608 :=
  splitThree (r:=1407) (h:=4608) (branch04535 L) (branch04536 L) (branch04537 L)


theorem branch04539 {P : Nat → Prop} (L : Laws P) : AtRow P 3711 41472 :=
  splitThree (r:=3711) (h:=41472) (l08208 L) (l08209 L) (l08210 L)


theorem branch04540 {P : Nat → Prop} (L : Laws P) : AtRow P 17535 41472 :=
  splitThree (r:=17535) (h:=41472) (l04852 L) (l04853 L) (l04854 L)


theorem branch04541 {P : Nat → Prop} (L : Laws P) : AtRow P 31359 41472 :=
  splitThree (r:=31359) (h:=41472) (l08205 L) (l08206 L) (l08207 L)


theorem branch04542 {P : Nat → Prop} (L : Laws P) : AtRow P 3711 13824 :=
  splitThree (r:=3711) (h:=13824) (branch04539 L) (branch04540 L) (branch04541 L)


theorem branch04543 {P : Nat → Prop} (L : Laws P) : AtRow P 8319 41472 :=
  splitThree (r:=8319) (h:=41472) (l04898 L) (l04899 L) (l08263 L)


theorem branch04544 {P : Nat → Prop} (L : Laws P) : AtRow P 22143 41472 :=
  splitThree (r:=22143) (h:=41472) (l08254 L) (l08255 L) (l08256 L)


theorem branch04545 {P : Nat → Prop} (L : Laws P) : AtRow P 35967 41472 :=
  splitThree (r:=35967) (h:=41472) (l01484 L) (l04896 L) (l04897 L)


theorem branch04546 {P : Nat → Prop} (L : Laws P) : AtRow P 8319 13824 :=
  splitThree (r:=8319) (h:=13824) (branch04543 L) (branch04544 L) (branch04545 L)


theorem branch04547 {P : Nat → Prop} (L : Laws P) : AtRow P 54399 1492992 :=
  splitThree (r:=54399) (h:=1492992) (l11868 L) (l11731 L) (l11732 L)


theorem branch04548 {P : Nat → Prop} (L : Laws P) : AtRow P 800895 1492992 :=
  splitThree (r:=800895) (h:=1492992) (l11733 L) (l11869 L) (l11734 L)


theorem branch04549 {P : Nat → Prop} (L : Laws P) : AtRow P 54399 746496 :=
  splitTwo (r:=54399) (h:=746496) (branch04547 L) (branch04548 L)


theorem branch04550 {P : Nat → Prop} (L : Laws P) : AtRow P 54399 248832 :=
  splitThree (r:=54399) (h:=248832) (branch04549 L) (l10575 L) (l10576 L)


theorem branch04551 {P : Nat → Prop} (L : Laws P) : AtRow P 427647 1492992 :=
  splitThree (r:=427647) (h:=1492992) (l11735 L) (l11736 L) (l11870 L)


theorem branch04552 {P : Nat → Prop} (L : Laws P) : AtRow P 427647 746496 :=
  splitTwo (r:=427647) (h:=746496) (branch04551 L) (l11384 L)


theorem branch04553 {P : Nat → Prop} (L : Laws P) : AtRow P 178815 248832 :=
  splitThree (r:=178815) (h:=248832) (l10577 L) (branch04552 L) (l10578 L)


theorem branch04554 {P : Nat → Prop} (L : Laws P) : AtRow P 54399 124416 :=
  splitTwo (r:=54399) (h:=124416) (branch04550 L) (branch04553 L)


theorem branch04555 {P : Nat → Prop} (L : Laws P) : AtRow P 12927 41472 :=
  splitThree (r:=12927) (h:=41472) (l08283 L) (branch04554 L) (l01489 L)


theorem branch04556 {P : Nat → Prop} (L : Laws P) : AtRow P 26751 41472 :=
  splitThree (r:=26751) (h:=41472) (l04917 L) (l04918 L) (l04919 L)


theorem branch04557 {P : Nat → Prop} (L : Laws P) : AtRow P 12927 13824 :=
  splitThree (r:=12927) (h:=13824) (branch04555 L) (branch04556 L) (l01115 L)


theorem branch04558 {P : Nat → Prop} (L : Laws P) : AtRow P 3711 4608 :=
  splitThree (r:=3711) (h:=4608) (branch04542 L) (branch04546 L) (branch04557 L)


theorem branch04559 {P : Nat → Prop} (L : Laws P) : AtRow P 1407 2304 :=
  splitTwo (r:=1407) (h:=2304) (branch04538 L) (branch04558 L)


theorem branch04560 {P : Nat → Prop} (L : Laws P) : AtRow P 255 1152 :=
  splitTwo (r:=255) (h:=1152) (branch04534 L) (branch04559 L)


theorem branch04561 {P : Nat → Prop} (L : Laws P) : AtRow P 639 41472 :=
  splitThree (r:=639) (h:=41472) (l08378 L) (l08379 L) (l05015 L)


theorem branch04562 {P : Nat → Prop} (L : Laws P) : AtRow P 14463 41472 :=
  splitThree (r:=14463) (h:=41472) (l08389 L) (l08390 L) (l08391 L)


theorem branch04563 {P : Nat → Prop} (L : Laws P) : AtRow P 111231 248832 :=
  splitThree (r:=111231) (h:=248832) (l10588 L) (l10589 L) (l10590 L)


theorem branch04564 {P : Nat → Prop} (L : Laws P) : AtRow P 111231 124416 :=
  splitTwo (r:=111231) (h:=124416) (branch04563 L) (l09756 L)


theorem branch04565 {P : Nat → Prop} (L : Laws P) : AtRow P 28287 41472 :=
  splitThree (r:=28287) (h:=41472) (l08392 L) (l08393 L) (branch04564 L)


theorem branch04566 {P : Nat → Prop} (L : Laws P) : AtRow P 639 13824 :=
  splitThree (r:=639) (h:=13824) (branch04561 L) (branch04562 L) (branch04565 L)


theorem branch04567 {P : Nat → Prop} (L : Laws P) : AtRow P 5247 41472 :=
  splitThree (r:=5247) (h:=41472) (l08305 L) (l08306 L) (l08307 L)


theorem branch04568 {P : Nat → Prop} (L : Laws P) : AtRow P 19071 41472 :=
  splitThree (r:=19071) (h:=41472) (l04958 L) (l08318 L) (l04959 L)


theorem branch04569 {P : Nat → Prop} (L : Laws P) : AtRow P 32895 41472 :=
  splitThree (r:=32895) (h:=41472) (l08304 L) (l04954 L) (l04955 L)


theorem branch04570 {P : Nat → Prop} (L : Laws P) : AtRow P 5247 13824 :=
  splitThree (r:=5247) (h:=13824) (branch04567 L) (branch04568 L) (branch04569 L)


theorem branch04571 {P : Nat → Prop} (L : Laws P) : AtRow P 9855 41472 :=
  splitThree (r:=9855) (h:=41472) (l08369 L) (l08370 L) (l08371 L)


theorem branch04572 {P : Nat → Prop} (L : Laws P) : AtRow P 23679 41472 :=
  splitThree (r:=23679) (h:=41472) (l05007 L) (l05008 L) (l05009 L)


theorem branch04573 {P : Nat → Prop} (L : Laws P) : AtRow P 37503 41472 :=
  splitThree (r:=37503) (h:=41472) (l08367 L) (l08368 L) (l05014 L)


theorem branch04574 {P : Nat → Prop} (L : Laws P) : AtRow P 9855 13824 :=
  splitThree (r:=9855) (h:=13824) (branch04571 L) (branch04572 L) (branch04573 L)


theorem branch04575 {P : Nat → Prop} (L : Laws P) : AtRow P 639 4608 :=
  splitThree (r:=639) (h:=4608) (branch04566 L) (branch04570 L) (branch04574 L)


theorem branch04576 {P : Nat → Prop} (L : Laws P) : AtRow P 2943 13824 :=
  splitThree (r:=2943) (h:=13824) (l01119 L) (l01120 L) (l01121 L)


theorem branch04577 {P : Nat → Prop} (L : Laws P) : AtRow P 7551 13824 :=
  splitThree (r:=7551) (h:=13824) (l01124 L) (l01122 L) (l01123 L)


theorem branch04578 {P : Nat → Prop} (L : Laws P) : AtRow P 12159 13824 :=
  splitThree (r:=12159) (h:=13824) (l01116 L) (l01117 L) (l01118 L)


theorem branch04579 {P : Nat → Prop} (L : Laws P) : AtRow P 2943 4608 :=
  splitThree (r:=2943) (h:=4608) (branch04576 L) (branch04577 L) (branch04578 L)


theorem branch04580 {P : Nat → Prop} (L : Laws P) : AtRow P 639 2304 :=
  splitTwo (r:=639) (h:=2304) (branch04575 L) (branch04579 L)


theorem branch04581 {P : Nat → Prop} (L : Laws P) : AtRow P 1791 41472 :=
  splitThree (r:=1791) (h:=41472) (l08302 L) (l04950 L) (l04951 L)


theorem branch04582 {P : Nat → Prop} (L : Laws P) : AtRow P 15615 41472 :=
  splitThree (r:=15615) (h:=41472) (l08308 L) (l08309 L) (l08310 L)


theorem branch04583 {P : Nat → Prop} (L : Laws P) : AtRow P 29439 41472 :=
  splitThree (r:=29439) (h:=41472) (l08316 L) (l08317 L) (l04957 L)


theorem branch04584 {P : Nat → Prop} (L : Laws P) : AtRow P 1791 13824 :=
  splitThree (r:=1791) (h:=13824) (branch04581 L) (branch04582 L) (branch04583 L)


theorem branch04585 {P : Nat → Prop} (L : Laws P) : AtRow P 6399 41472 :=
  splitThree (r:=6399) (h:=41472) (l08365 L) (l05010 L) (l05011 L)


theorem branch04586 {P : Nat → Prop} (L : Laws P) : AtRow P 20223 41472 :=
  splitThree (r:=20223) (h:=41472) (l08372 L) (l08373 L) (l08374 L)


theorem branch04587 {P : Nat → Prop} (L : Laws P) : AtRow P 34047 41472 :=
  splitThree (r:=34047) (h:=41472) (l08362 L) (l08363 L) (l08364 L)


theorem branch04588 {P : Nat → Prop} (L : Laws P) : AtRow P 6399 13824 :=
  splitThree (r:=6399) (h:=13824) (branch04585 L) (branch04586 L) (branch04587 L)


theorem branch04589 {P : Nat → Prop} (L : Laws P) : AtRow P 11007 41472 :=
  splitThree (r:=11007) (h:=41472) (l08380 L) (l05016 L) (l08381 L)


theorem branch04590 {P : Nat → Prop} (L : Laws P) : AtRow P 24831 41472 :=
  splitThree (r:=24831) (h:=41472) (l08386 L) (l08387 L) (l08388 L)


theorem branch04591 {P : Nat → Prop} (L : Laws P) : AtRow P 38655 41472 :=
  splitThree (r:=38655) (h:=41472) (l08397 L) (l08398 L) (l08399 L)


theorem branch04592 {P : Nat → Prop} (L : Laws P) : AtRow P 11007 13824 :=
  splitThree (r:=11007) (h:=13824) (branch04589 L) (branch04590 L) (branch04591 L)


theorem branch04593 {P : Nat → Prop} (L : Laws P) : AtRow P 1791 4608 :=
  splitThree (r:=1791) (h:=4608) (branch04584 L) (branch04588 L) (branch04592 L)


theorem branch04594 {P : Nat → Prop} (L : Laws P) : AtRow P 4095 41472 :=
  splitThree (r:=4095) (h:=41472) (l08383 L) (l08384 L) (l08385 L)


theorem branch04595 {P : Nat → Prop} (L : Laws P) : AtRow P 17919 41472 :=
  splitThree (r:=17919) (h:=41472) (l08394 L) (l08395 L) (l08396 L)


theorem branch04596 {P : Nat → Prop} (L : Laws P) : AtRow P 31743 41472 :=
  splitThree (r:=31743) (h:=41472) (l08382 L) (l05017 L) (l05018 L)


theorem branch04597 {P : Nat → Prop} (L : Laws P) : AtRow P 4095 13824 :=
  splitThree (r:=4095) (h:=13824) (branch04594 L) (branch04595 L) (branch04596 L)


theorem branch04598 {P : Nat → Prop} (L : Laws P) : AtRow P 8703 41472 :=
  splitThree (r:=8703) (h:=41472) (l08314 L) (l04956 L) (l08315 L)


theorem branch04599 {P : Nat → Prop} (L : Laws P) : AtRow P 22527 41472 :=
  splitThree (r:=22527) (h:=41472) (l04952 L) (l08303 L) (l04953 L)


theorem branch04600 {P : Nat → Prop} (L : Laws P) : AtRow P 36351 41472 :=
  splitThree (r:=36351) (h:=41472) (l08311 L) (l08312 L) (l08313 L)


theorem branch04601 {P : Nat → Prop} (L : Laws P) : AtRow P 8703 13824 :=
  splitThree (r:=8703) (h:=13824) (branch04598 L) (branch04599 L) (branch04600 L)


theorem branch04602 {P : Nat → Prop} (L : Laws P) : AtRow P 13311 41472 :=
  splitThree (r:=13311) (h:=41472) (l08359 L) (l08360 L) (l08361 L)


theorem branch04603 {P : Nat → Prop} (L : Laws P) : AtRow P 27135 41472 :=
  splitThree (r:=27135) (h:=41472) (l05012 L) (l08366 L) (l05013 L)


theorem branch04604 {P : Nat → Prop} (L : Laws P) : AtRow P 40959 41472 :=
  splitThree (r:=40959) (h:=41472) (l08375 L) (l08376 L) (l08377 L)


theorem branch04605 {P : Nat → Prop} (L : Laws P) : AtRow P 13311 13824 :=
  splitThree (r:=13311) (h:=13824) (branch04602 L) (branch04603 L) (branch04604 L)


theorem branch04606 {P : Nat → Prop} (L : Laws P) : AtRow P 4095 4608 :=
  splitThree (r:=4095) (h:=4608) (branch04597 L) (branch04601 L) (branch04605 L)


theorem branch04607 {P : Nat → Prop} (L : Laws P) : AtRow P 1791 2304 :=
  splitTwo (r:=1791) (h:=2304) (branch04593 L) (branch04606 L)


theorem branch04608 {P : Nat → Prop} (L : Laws P) : AtRow P 639 1152 :=
  splitTwo (r:=639) (h:=1152) (branch04580 L) (branch04607 L)


theorem branch04609 {P : Nat → Prop} (L : Laws P) : AtRow P 1023 41472 :=
  splitThree (r:=1023) (h:=41472) (l07911 L) (l07912 L) (l04414 L)


theorem branch04610 {P : Nat → Prop} (L : Laws P) : AtRow P 14847 41472 :=
  splitThree (r:=14847) (h:=41472) (l07920 L) (l07921 L) (l07922 L)


theorem branch04611 {P : Nat → Prop} (L : Laws P) : AtRow P 28671 41472 :=
  splitThree (r:=28671) (h:=41472) (l04418 L) (l07928 L) (l07929 L)


theorem branch04612 {P : Nat → Prop} (L : Laws P) : AtRow P 1023 13824 :=
  splitThree (r:=1023) (h:=13824) (branch04609 L) (branch04610 L) (branch04611 L)


theorem branch04613 {P : Nat → Prop} (L : Laws P) : AtRow P 7935 41472 :=
  splitThree (r:=7935) (h:=41472) (l07926 L) (l07927 L) (l04417 L)


theorem branch04614 {P : Nat → Prop} (L : Laws P) : AtRow P 21759 41472 :=
  splitThree (r:=21759) (h:=41472) (l04415 L) (l07913 L) (l07914 L)


theorem branch04615 {P : Nat → Prop} (L : Laws P) : AtRow P 35583 41472 :=
  splitThree (r:=35583) (h:=41472) (l07923 L) (l07924 L) (l07925 L)


theorem branch04616 {P : Nat → Prop} (L : Laws P) : AtRow P 7935 13824 :=
  splitThree (r:=7935) (h:=13824) (branch04613 L) (branch04614 L) (branch04615 L)


theorem branch04617 {P : Nat → Prop} (L : Laws P) : AtRow P 1023 6912 :=
  splitTwo (r:=1023) (h:=6912) (branch04612 L) (branch04616 L)


theorem branch04618 {P : Nat → Prop} (L : Laws P) : AtRow P 4479 13824 :=
  splitThree (r:=4479) (h:=13824) (l01076 L) (l01077 L) (l01075 L)


theorem branch04619 {P : Nat → Prop} (L : Laws P) : AtRow P 11391 41472 :=
  splitThree (r:=11391) (h:=41472) (l07915 L) (l04416 L) (l07916 L)


theorem branch04620 {P : Nat → Prop} (L : Laws P) : AtRow P 25215 41472 :=
  splitThree (r:=25215) (h:=41472) (l07917 L) (l07918 L) (l07919 L)


theorem branch04621 {P : Nat → Prop} (L : Laws P) : AtRow P 39039 41472 :=
  splitThree (r:=39039) (h:=41472) (l07930 L) (l04419 L) (l07931 L)


theorem branch04622 {P : Nat → Prop} (L : Laws P) : AtRow P 11391 13824 :=
  splitThree (r:=11391) (h:=13824) (branch04619 L) (branch04620 L) (branch04621 L)


theorem branch04623 {P : Nat → Prop} (L : Laws P) : AtRow P 4479 6912 :=
  splitTwo (r:=4479) (h:=6912) (branch04618 L) (branch04622 L)


theorem branch04624 {P : Nat → Prop} (L : Laws P) : AtRow P 1023 3456 :=
  splitTwo (r:=1023) (h:=3456) (branch04617 L) (branch04623 L)


theorem branch04625 {P : Nat → Prop} (L : Laws P) : AtRow P 2175 41472 :=
  splitThree (r:=2175) (h:=41472) (l07957 L) (l07958 L) (l07959 L)


theorem branch04626 {P : Nat → Prop} (L : Laws P) : AtRow P 15999 41472 :=
  splitThree (r:=15999) (h:=41472) (l07964 L) (l04438 L) (l07965 L)


theorem branch04627 {P : Nat → Prop} (L : Laws P) : AtRow P 29823 41472 :=
  splitThree (r:=29823) (h:=41472) (l04439 L) (l07966 L) (l07967 L)


theorem branch04628 {P : Nat → Prop} (L : Laws P) : AtRow P 2175 13824 :=
  splitThree (r:=2175) (h:=13824) (branch04625 L) (branch04626 L) (branch04627 L)


theorem branch04629 {P : Nat → Prop} (L : Laws P) : AtRow P 9087 13824 :=
  splitThree (r:=9087) (h:=13824) (l01080 L) (l01078 L) (l01079 L)


theorem branch04630 {P : Nat → Prop} (L : Laws P) : AtRow P 2175 6912 :=
  splitTwo (r:=2175) (h:=6912) (branch04628 L) (branch04629 L)


theorem branch04631 {P : Nat → Prop} (L : Laws P) : AtRow P 5631 41472 :=
  splitThree (r:=5631) (h:=41472) (l04432 L) (l04433 L) (l04434 L)


theorem branch04632 {P : Nat → Prop} (L : Laws P) : AtRow P 19455 41472 :=
  splitThree (r:=19455) (h:=41472) (l07968 L) (l07969 L) (l07970 L)


theorem branch04633 {P : Nat → Prop} (L : Laws P) : AtRow P 33279 41472 :=
  splitThree (r:=33279) (h:=41472) (l07962 L) (l07963 L) (l04431 L)


theorem branch04634 {P : Nat → Prop} (L : Laws P) : AtRow P 5631 13824 :=
  splitThree (r:=5631) (h:=13824) (branch04631 L) (branch04632 L) (branch04633 L)


theorem branch04635 {P : Nat → Prop} (L : Laws P) : AtRow P 12543 41472 :=
  splitThree (r:=12543) (h:=41472) (l07960 L) (l04430 L) (l07961 L)


theorem branch04636 {P : Nat → Prop} (L : Laws P) : AtRow P 26367 41472 :=
  splitThree (r:=26367) (h:=41472) (l04435 L) (l04436 L) (l04437 L)


theorem branch04637 {P : Nat → Prop} (L : Laws P) : AtRow P 81663 124416 :=
  splitTwo (r:=81663) (h:=124416) (l09632 L) (l09633 L)


theorem branch04638 {P : Nat → Prop} (L : Laws P) : AtRow P 40191 41472 :=
  splitThree (r:=40191) (h:=41472) (l07971 L) (branch04637 L) (l07972 L)


theorem branch04639 {P : Nat → Prop} (L : Laws P) : AtRow P 12543 13824 :=
  splitThree (r:=12543) (h:=13824) (branch04635 L) (branch04636 L) (branch04638 L)


theorem branch04640 {P : Nat → Prop} (L : Laws P) : AtRow P 5631 6912 :=
  splitTwo (r:=5631) (h:=6912) (branch04634 L) (branch04639 L)


theorem branch04641 {P : Nat → Prop} (L : Laws P) : AtRow P 2175 3456 :=
  splitTwo (r:=2175) (h:=3456) (branch04630 L) (branch04640 L)


theorem branch04642 {P : Nat → Prop} (L : Laws P) : AtRow P 3327 41472 :=
  splitThree (r:=3327) (h:=41472) (l04452 L) (l07993 L) (l07994 L)


theorem branch04643 {P : Nat → Prop} (L : Laws P) : AtRow P 24063 41472 :=
  splitThree (r:=24063) (h:=41472) (l07995 L) (l04453 L) (l04454 L)


theorem branch04644 {P : Nat → Prop} (L : Laws P) : AtRow P 3327 20736 :=
  splitTwo (r:=3327) (h:=20736) (branch04642 L) (branch04643 L)


theorem branch04645 {P : Nat → Prop} (L : Laws P) : AtRow P 13695 20736 :=
  splitTwo (r:=13695) (h:=20736) (l01081 L) (l01082 L)


theorem branch04646 {P : Nat → Prop} (L : Laws P) : AtRow P 3327 10368 :=
  splitTwo (r:=3327) (h:=10368) (branch04644 L) (branch04645 L)


theorem branch04647 {P : Nat → Prop} (L : Laws P) : AtRow P 10239 41472 :=
  splitThree (r:=10239) (h:=41472) (l07996 L) (l07997 L) (l07998 L)


theorem branch04648 {P : Nat → Prop} (L : Laws P) : AtRow P 30975 41472 :=
  splitThree (r:=30975) (h:=41472) (l07999 L) (l08000 L) (l08001 L)


theorem branch04649 {P : Nat → Prop} (L : Laws P) : AtRow P 10239 20736 :=
  splitTwo (r:=10239) (h:=20736) (branch04647 L) (branch04648 L)


theorem branch04650 {P : Nat → Prop} (L : Laws P) : AtRow P 20607 20736 :=
  splitTwo (r:=20607) (h:=20736) (l01083 L) (l01084 L)


theorem branch04651 {P : Nat → Prop} (L : Laws P) : AtRow P 10239 10368 :=
  splitTwo (r:=10239) (h:=10368) (branch04649 L) (branch04650 L)


theorem branch04652 {P : Nat → Prop} (L : Laws P) : AtRow P 3327 3456 :=
  splitThree (r:=3327) (h:=3456) (branch04646 L) (l00261 L) (branch04651 L)


theorem branch04653 {P : Nat → Prop} (L : Laws P) : AtRow P 1023 1152 :=
  splitThree (r:=1023) (h:=1152) (branch04624 L) (branch04641 L) (branch04652 L)


theorem branch04654 {P : Nat → Prop} (L : Laws P) : AtRow P 255 384 :=
  splitThree (r:=255) (h:=384) (branch04560 L) (branch04608 L) (branch04653 L)


theorem branch04655 {P : Nat → Prop} (L : Laws P) : AtRow P 63 192 :=
  splitTwo (r:=63) (h:=192) (branch04500 L) (branch04654 L)


theorem branch04656 {P : Nat → Prop} (L : Laws P) : AtRow P 124575 248832 :=
  splitThree (r:=124575) (h:=248832) (l10380 L) (l10381 L) (l10382 L)


theorem branch04657 {P : Nat → Prop} (L : Laws P) : AtRow P 159 124416 :=
  splitTwo (r:=159) (h:=124416) (l09624 L) (branch04656 L)


theorem branch04658 {P : Nat → Prop} (L : Laws P) : AtRow P 159 41472 :=
  splitThree (r:=159) (h:=41472) (branch04657 L) (l04397 L) (l07900 L)


theorem branch04659 {P : Nat → Prop} (L : Laws P) : AtRow P 179871 248832 :=
  splitThree (r:=179871) (h:=248832) (l10386 L) (l10387 L) (l10388 L)


theorem branch04660 {P : Nat → Prop} (L : Laws P) : AtRow P 55455 124416 :=
  splitTwo (r:=55455) (h:=124416) (l09627 L) (branch04659 L)


theorem branch04661 {P : Nat → Prop} (L : Laws P) : AtRow P 96927 248832 :=
  splitThree (r:=96927) (h:=248832) (l10389 L) (l10967 L) (l10390 L)


theorem branch04662 {P : Nat → Prop} (L : Laws P) : AtRow P 96927 124416 :=
  splitTwo (r:=96927) (h:=124416) (branch04661 L) (l09628 L)


theorem branch04663 {P : Nat → Prop} (L : Laws P) : AtRow P 13983 41472 :=
  splitThree (r:=13983) (h:=41472) (l04407 L) (branch04660 L) (branch04662 L)


theorem branch04664 {P : Nat → Prop} (L : Laws P) : AtRow P 69279 124416 :=
  splitTwo (r:=69279) (h:=124416) (l09629 L) (l09630 L)


theorem branch04665 {P : Nat → Prop} (L : Laws P) : AtRow P 27807 41472 :=
  splitThree (r:=27807) (h:=41472) (l07905 L) (branch04664 L) (l07906 L)


theorem branch04666 {P : Nat → Prop} (L : Laws P) : AtRow P 159 13824 :=
  splitThree (r:=159) (h:=13824) (branch04658 L) (branch04663 L) (branch04665 L)


theorem branch04667 {P : Nat → Prop} (L : Laws P) : AtRow P 7071 41472 :=
  splitThree (r:=7071) (h:=41472) (l04411 L) (l04412 L) (l04413 L)


theorem branch04668 {P : Nat → Prop} (L : Laws P) : AtRow P 20895 41472 :=
  splitThree (r:=20895) (h:=41472) (l04398 L) (l04399 L) (l04400 L)


theorem branch04669 {P : Nat → Prop} (L : Laws P) : AtRow P 34719 41472 :=
  splitThree (r:=34719) (h:=41472) (l04408 L) (l04409 L) (l04410 L)


theorem branch04670 {P : Nat → Prop} (L : Laws P) : AtRow P 7071 13824 :=
  splitThree (r:=7071) (h:=13824) (branch04667 L) (branch04668 L) (branch04669 L)


theorem branch04671 {P : Nat → Prop} (L : Laws P) : AtRow P 159 6912 :=
  splitTwo (r:=159) (h:=6912) (branch04666 L) (branch04670 L)


theorem branch04672 {P : Nat → Prop} (L : Laws P) : AtRow P 86559 124416 :=
  splitTwo (r:=86559) (h:=124416) (l09625 L) (l09626 L)


theorem branch04673 {P : Nat → Prop} (L : Laws P) : AtRow P 3615 41472 :=
  splitThree (r:=3615) (h:=41472) (l04403 L) (l04404 L) (branch04672 L)


theorem branch04674 {P : Nat → Prop} (L : Laws P) : AtRow P 17439 746496 :=
  splitTwo (r:=17439) (h:=746496) (l11283 L) (l11284 L)


theorem branch04675 {P : Nat → Prop} (L : Laws P) : AtRow P 17439 248832 :=
  splitThree (r:=17439) (h:=248832) (branch04674 L) (l10391 L) (l10392 L)


theorem branch04676 {P : Nat → Prop} (L : Laws P) : AtRow P 17439 124416 :=
  splitTwo (r:=17439) (h:=124416) (branch04675 L) (l09631 L)


theorem branch04677 {P : Nat → Prop} (L : Laws P) : AtRow P 17439 41472 :=
  splitThree (r:=17439) (h:=41472) (branch04676 L) (l07907 L) (l07908 L)


theorem branch04678 {P : Nat → Prop} (L : Laws P) : AtRow P 31263 41472 :=
  splitThree (r:=31263) (h:=41472) (l07903 L) (l04402 L) (l07904 L)


theorem branch04679 {P : Nat → Prop} (L : Laws P) : AtRow P 3615 13824 :=
  splitThree (r:=3615) (h:=13824) (branch04673 L) (branch04677 L) (branch04678 L)


theorem branch04680 {P : Nat → Prop} (L : Laws P) : AtRow P 10527 41472 :=
  splitThree (r:=10527) (h:=41472) (l04401 L) (l07901 L) (l07902 L)


theorem branch04681 {P : Nat → Prop} (L : Laws P) : AtRow P 1019679 1492992 :=
  splitThree (r:=1019679) (h:=1492992) (l11683 L) (l11684 L) (l11685 L)


theorem branch04682 {P : Nat → Prop} (L : Laws P) : AtRow P 273183 746496 :=
  splitTwo (r:=273183) (h:=746496) (l11282 L) (branch04681 L)


theorem branch04683 {P : Nat → Prop} (L : Laws P) : AtRow P 24351 248832 :=
  splitThree (r:=24351) (h:=248832) (l10383 L) (branch04682 L) (l10966 L)


theorem branch04684 {P : Nat → Prop} (L : Laws P) : AtRow P 646431 1492992 :=
  splitThree (r:=646431) (h:=1492992) (l11686 L) (l11687 L) (l11688 L)


theorem branch04685 {P : Nat → Prop} (L : Laws P) : AtRow P 1392927 1492992 :=
  splitThree (r:=1392927) (h:=1492992) (l11689 L) (l11690 L) (l11691 L)


theorem branch04686 {P : Nat → Prop} (L : Laws P) : AtRow P 646431 746496 :=
  splitTwo (r:=646431) (h:=746496) (branch04684 L) (branch04685 L)


theorem branch04687 {P : Nat → Prop} (L : Laws P) : AtRow P 148767 248832 :=
  splitThree (r:=148767) (h:=248832) (l10384 L) (l10385 L) (branch04686 L)


theorem branch04688 {P : Nat → Prop} (L : Laws P) : AtRow P 24351 124416 :=
  splitTwo (r:=24351) (h:=124416) (branch04683 L) (branch04687 L)


theorem branch04689 {P : Nat → Prop} (L : Laws P) : AtRow P 24351 41472 :=
  splitThree (r:=24351) (h:=41472) (branch04688 L) (l04405 L) (l04406 L)


theorem branch04690 {P : Nat → Prop} (L : Laws P) : AtRow P 577311 746496 :=
  splitTwo (r:=577311) (h:=746496) (l11285 L) (l11286 L)


theorem branch04691 {P : Nat → Prop} (L : Laws P) : AtRow P 79647 248832 :=
  splitThree (r:=79647) (h:=248832) (l10393 L) (l10394 L) (branch04690 L)


theorem branch04692 {P : Nat → Prop} (L : Laws P) : AtRow P 204063 1492992 :=
  splitThree (r:=204063) (h:=1492992) (l11692 L) (l11693 L) (l11861 L)


theorem branch04693 {P : Nat → Prop} (L : Laws P) : AtRow P 204063 746496 :=
  splitTwo (r:=204063) (h:=746496) (branch04692 L) (l11287 L)


theorem branch04694 {P : Nat → Prop} (L : Laws P) : AtRow P 204063 248832 :=
  splitThree (r:=204063) (h:=248832) (branch04693 L) (l10395 L) (l10396 L)


theorem branch04695 {P : Nat → Prop} (L : Laws P) : AtRow P 79647 124416 :=
  splitTwo (r:=79647) (h:=124416) (branch04691 L) (branch04694 L)


theorem branch04696 {P : Nat → Prop} (L : Laws P) : AtRow P 38175 41472 :=
  splitThree (r:=38175) (h:=41472) (l07909 L) (branch04695 L) (l07910 L)


theorem branch04697 {P : Nat → Prop} (L : Laws P) : AtRow P 10527 13824 :=
  splitThree (r:=10527) (h:=13824) (branch04680 L) (branch04689 L) (branch04696 L)


theorem branch04698 {P : Nat → Prop} (L : Laws P) : AtRow P 3615 6912 :=
  splitTwo (r:=3615) (h:=6912) (branch04679 L) (branch04697 L)


theorem branch04699 {P : Nat → Prop} (L : Laws P) : AtRow P 159 3456 :=
  splitTwo (r:=159) (h:=3456) (branch04671 L) (branch04698 L)


theorem branch04700 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 124416 :=
  splitTwo (r:=1311) (h:=124416) (l09634 L) (l09635 L)


theorem branch04701 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 41472 :=
  splitThree (r:=1311) (h:=41472) (branch04700 L) (l07973 L) (l04440 L)


theorem branch04702 {P : Nat → Prop} (L : Laws P) : AtRow P 15135 124416 :=
  splitTwo (r:=15135) (h:=124416) (l09636 L) (l09637 L)


theorem branch04703 {P : Nat → Prop} (L : Laws P) : AtRow P 222495 248832 :=
  splitThree (r:=222495) (h:=248832) (l10401 L) (l10402 L) (l10968 L)


theorem branch04704 {P : Nat → Prop} (L : Laws P) : AtRow P 98079 124416 :=
  splitTwo (r:=98079) (h:=124416) (l09638 L) (branch04703 L)


theorem branch04705 {P : Nat → Prop} (L : Laws P) : AtRow P 15135 41472 :=
  splitThree (r:=15135) (h:=41472) (branch04702 L) (l07981 L) (branch04704 L)


theorem branch04706 {P : Nat → Prop} (L : Laws P) : AtRow P 28959 41472 :=
  splitThree (r:=28959) (h:=41472) (l07987 L) (l07988 L) (l07989 L)


theorem branch04707 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 13824 :=
  splitThree (r:=1311) (h:=13824) (branch04701 L) (branch04705 L) (branch04706 L)


theorem branch04708 {P : Nat → Prop} (L : Laws P) : AtRow P 8223 41472 :=
  splitThree (r:=8223) (h:=41472) (l07984 L) (l07985 L) (l07986 L)


theorem branch04709 {P : Nat → Prop} (L : Laws P) : AtRow P 22047 41472 :=
  splitThree (r:=22047) (h:=41472) (l04441 L) (l07974 L) (l07975 L)


theorem branch04710 {P : Nat → Prop} (L : Laws P) : AtRow P 533535 746496 :=
  splitTwo (r:=533535) (h:=746496) (l11291 L) (l11292 L)


theorem branch04711 {P : Nat → Prop} (L : Laws P) : AtRow P 35871 248832 :=
  splitThree (r:=35871) (h:=248832) (l10403 L) (l10404 L) (branch04710 L)


theorem branch04712 {P : Nat → Prop} (L : Laws P) : AtRow P 35871 124416 :=
  splitTwo (r:=35871) (h:=124416) (branch04711 L) (l09639 L)


theorem branch04713 {P : Nat → Prop} (L : Laws P) : AtRow P 35871 41472 :=
  splitThree (r:=35871) (h:=41472) (branch04712 L) (l07982 L) (l07983 L)


theorem branch04714 {P : Nat → Prop} (L : Laws P) : AtRow P 8223 13824 :=
  splitThree (r:=8223) (h:=13824) (branch04708 L) (branch04709 L) (branch04713 L)


theorem branch04715 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 6912 :=
  splitTwo (r:=1311) (h:=6912) (branch04707 L) (branch04714 L)


theorem branch04716 {P : Nat → Prop} (L : Laws P) : AtRow P 4767 41472 :=
  splitThree (r:=4767) (h:=41472) (l07978 L) (l07979 L) (l07980 L)


theorem branch04717 {P : Nat → Prop} (L : Laws P) : AtRow P 18591 41472 :=
  splitThree (r:=18591) (h:=41472) (l07990 L) (l07991 L) (l07992 L)


theorem branch04718 {P : Nat → Prop} (L : Laws P) : AtRow P 32415 41472 :=
  splitThree (r:=32415) (h:=41472) (l07976 L) (l07977 L) (l04445 L)


theorem branch04719 {P : Nat → Prop} (L : Laws P) : AtRow P 4767 13824 :=
  splitThree (r:=4767) (h:=13824) (branch04716 L) (branch04717 L) (branch04718 L)


theorem branch04720 {P : Nat → Prop} (L : Laws P) : AtRow P 11679 41472 :=
  splitThree (r:=11679) (h:=41472) (l04442 L) (l04443 L) (l04444 L)


theorem branch04721 {P : Nat → Prop} (L : Laws P) : AtRow P 25503 41472 :=
  splitThree (r:=25503) (h:=41472) (l04446 L) (l04447 L) (l04448 L)


theorem branch04722 {P : Nat → Prop} (L : Laws P) : AtRow P 39327 41472 :=
  splitThree (r:=39327) (h:=41472) (l04449 L) (l04450 L) (l04451 L)


theorem branch04723 {P : Nat → Prop} (L : Laws P) : AtRow P 11679 13824 :=
  splitThree (r:=11679) (h:=13824) (branch04720 L) (branch04721 L) (branch04722 L)


theorem branch04724 {P : Nat → Prop} (L : Laws P) : AtRow P 4767 6912 :=
  splitTwo (r:=4767) (h:=6912) (branch04719 L) (branch04723 L)


theorem branch04725 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 3456 :=
  splitTwo (r:=1311) (h:=3456) (branch04715 L) (branch04724 L)


theorem branch04726 {P : Nat → Prop} (L : Laws P) : AtRow P 159 1152 :=
  splitThree (r:=159) (h:=1152) (branch04699 L) (branch04725 L) (l00163 L)


theorem branch04727 {P : Nat → Prop} (L : Laws P) : AtRow P 42015 248832 :=
  splitThree (r:=42015) (h:=248832) (l10563 L) (l10564 L) (l10565 L)


theorem branch04728 {P : Nat → Prop} (L : Laws P) : AtRow P 42015 124416 :=
  splitTwo (r:=42015) (h:=124416) (branch04727 L) (l09746 L)


theorem branch04729 {P : Nat → Prop} (L : Laws P) : AtRow P 543 41472 :=
  splitThree (r:=543) (h:=41472) (l08242 L) (branch04728 L) (l08243 L)


theorem branch04730 {P : Nat → Prop} (L : Laws P) : AtRow P 14367 41472 :=
  splitThree (r:=14367) (h:=41472) (l08250 L) (l08251 L) (l08252 L)


theorem branch04731 {P : Nat → Prop} (L : Laws P) : AtRow P 28191 41472 :=
  splitThree (r:=28191) (h:=41472) (l01481 L) (l04884 L) (l04885 L)


theorem branch04732 {P : Nat → Prop} (L : Laws P) : AtRow P 543 13824 :=
  splitThree (r:=543) (h:=13824) (branch04729 L) (branch04730 L) (branch04731 L)


theorem branch04733 {P : Nat → Prop} (L : Laws P) : AtRow P 7455 41472 :=
  splitThree (r:=7455) (h:=41472) (l04882 L) (l04883 L) (l01480 L)


theorem branch04734 {P : Nat → Prop} (L : Laws P) : AtRow P 145695 248832 :=
  splitThree (r:=145695) (h:=248832) (l11003 L) (l11004 L) (l10566 L)


theorem branch04735 {P : Nat → Prop} (L : Laws P) : AtRow P 21279 124416 :=
  splitTwo (r:=21279) (h:=124416) (l09747 L) (branch04734 L)


theorem branch04736 {P : Nat → Prop} (L : Laws P) : AtRow P 228639 248832 :=
  splitThree (r:=228639) (h:=248832) (l10567 L) (l10568 L) (l10569 L)


theorem branch04737 {P : Nat → Prop} (L : Laws P) : AtRow P 104223 124416 :=
  splitTwo (r:=104223) (h:=124416) (l09748 L) (branch04736 L)


theorem branch04738 {P : Nat → Prop} (L : Laws P) : AtRow P 21279 41472 :=
  splitThree (r:=21279) (h:=41472) (branch04735 L) (l08244 L) (branch04737 L)


theorem branch04739 {P : Nat → Prop} (L : Laws P) : AtRow P 35103 497664 :=
  splitThree (r:=35103) (h:=497664) (l11373 L) (l11377 L) (l11376 L)


theorem branch04740 {P : Nat → Prop} (L : Laws P) : AtRow P 283935 497664 :=
  splitThree (r:=283935) (h:=497664) (l11375 L) (l11374 L) (l11378 L)


theorem branch04741 {P : Nat → Prop} (L : Laws P) : AtRow P 35103 248832 :=
  splitTwo (r:=35103) (h:=248832) (branch04739 L) (branch04740 L)


theorem branch04742 {P : Nat → Prop} (L : Laws P) : AtRow P 408351 746496 :=
  splitTwo (r:=408351) (h:=746496) (l11379 L) (l11380 L)


theorem branch04743 {P : Nat → Prop} (L : Laws P) : AtRow P 2150175 8957952 :=
  splitThree (r:=2150175) (h:=8957952) (l12028 L) (l12029 L) (l12069 L)


theorem branch04744 {P : Nat → Prop} (L : Laws P) : AtRow P 2150175 4478976 :=
  splitTwo (r:=2150175) (h:=4478976) (branch04743 L) (l11936 L)


theorem branch04745 {P : Nat → Prop} (L : Laws P) : AtRow P 657183 1492992 :=
  splitThree (r:=657183) (h:=1492992) (l11729 L) (branch04744 L) (l11730 L)


theorem branch04746 {P : Nat → Prop} (L : Laws P) : AtRow P 657183 746496 :=
  splitTwo (r:=657183) (h:=746496) (branch04745 L) (l11381 L)


theorem branch04747 {P : Nat → Prop} (L : Laws P) : AtRow P 159519 248832 :=
  splitThree (r:=159519) (h:=248832) (l10570 L) (branch04742 L) (branch04746 L)


theorem branch04748 {P : Nat → Prop} (L : Laws P) : AtRow P 35103 124416 :=
  splitTwo (r:=35103) (h:=124416) (branch04741 L) (branch04747 L)


theorem branch04749 {P : Nat → Prop} (L : Laws P) : AtRow P 615711 746496 :=
  splitTwo (r:=615711) (h:=746496) (l11382 L) (l11383 L)


theorem branch04750 {P : Nat → Prop} (L : Laws P) : AtRow P 118047 248832 :=
  splitThree (r:=118047) (h:=248832) (l10571 L) (l10572 L) (branch04749 L)


theorem branch04751 {P : Nat → Prop} (L : Laws P) : AtRow P 118047 124416 :=
  splitTwo (r:=118047) (h:=124416) (branch04750 L) (l09749 L)


theorem branch04752 {P : Nat → Prop} (L : Laws P) : AtRow P 35103 41472 :=
  splitThree (r:=35103) (h:=41472) (branch04748 L) (l08253 L) (branch04751 L)


theorem branch04753 {P : Nat → Prop} (L : Laws P) : AtRow P 7455 13824 :=
  splitThree (r:=7455) (h:=13824) (branch04733 L) (branch04738 L) (branch04752 L)


theorem branch04754 {P : Nat → Prop} (L : Laws P) : AtRow P 543 6912 :=
  splitTwo (r:=543) (h:=6912) (branch04732 L) (branch04753 L)


theorem branch04755 {P : Nat → Prop} (L : Laws P) : AtRow P 3999 41472 :=
  splitThree (r:=3999) (h:=41472) (l04878 L) (l04879 L) (l04880 L)


theorem branch04756 {P : Nat → Prop} (L : Laws P) : AtRow P 17823 41472 :=
  splitThree (r:=17823) (h:=41472) (l04886 L) (l01482 L) (l04887 L)


theorem branch04757 {P : Nat → Prop} (L : Laws P) : AtRow P 31647 41472 :=
  splitThree (r:=31647) (h:=41472) (l04875 L) (l04876 L) (l04877 L)


theorem branch04758 {P : Nat → Prop} (L : Laws P) : AtRow P 3999 13824 :=
  splitThree (r:=3999) (h:=13824) (branch04755 L) (branch04756 L) (branch04757 L)


theorem branch04759 {P : Nat → Prop} (L : Laws P) : AtRow P 10911 41472 :=
  splitThree (r:=10911) (h:=41472) (l08245 L) (l08246 L) (l08247 L)


end PrincipiaOneFamily
