import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants08
import Collatz.Community.Ledger.Row314Exact62Grants09
import Collatz.Community.Ledger.Row314Exact62Grants10
import Collatz.Community.Ledger.Row314Exact62Grants11
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_10_729 (k : ℕ) : Options (10+729*k) := @directAt 10 729 10 729 coupon359 0 1 rfl rfl k

theorem cell_253_6561 (k : ℕ) : Options (253+6561*k) := @directAt 253 6561 253 6561 coupon360 0 1 rfl rfl k

theorem cell_2440_19683 (k : ℕ) : Options (2440+19683*k) := @signedAt 2440 19683 2440 19683 2440 19683 coupon361 coupon362 0 1 0 1 rfl rfl rfl rfl k

theorem cell_9001_19683 (k : ℕ) : Options (9001+19683*k) := @directAt 9001 19683 9001 19683 coupon363 0 1 rfl rfl k

theorem cell_15562_19683 (k : ℕ) : Options (15562+19683*k) := @directAt 15562 19683 15562 19683 coupon364 0 1 rfl rfl k

theorem cell_2440_6561 : ∀ k, Options (2440+6561*k) :=
  split (r:=2440) (m:=6561) cell_2440_19683 cell_9001_19683 cell_15562_19683

theorem cell_4627_6561 (k : ℕ) : Options (4627+6561*k) := @signedAt 4627 6561 4627 6561 4627 6561 coupon365 coupon366 0 1 0 1 rfl rfl rfl rfl k

theorem cell_253_2187 : ∀ k, Options (253+2187*k) :=
  split (r:=253) (m:=2187) cell_253_6561 cell_2440_6561 cell_4627_6561

theorem cell_982_19683 (k : ℕ) : Options (982+19683*k) := @signedAt 982 19683 982 2187 982 19683 coupon367 coupon368 0 9 0 1 rfl rfl rfl rfl k

theorem cell_7543_19683 (k : ℕ) : Options (7543+19683*k) := @signedAt 7543 19683 982 2187 7543 19683 coupon367 coupon369 3 9 0 1 rfl rfl rfl rfl k

theorem cell_14104_19683 (k : ℕ) : Options (14104+19683*k) := @signedAt 14104 19683 982 2187 14104 19683 coupon367 coupon370 6 9 0 1 rfl rfl rfl rfl k

theorem cell_982_6561 : ∀ k, Options (982+6561*k) :=
  split (r:=982) (m:=6561) cell_982_19683 cell_7543_19683 cell_14104_19683

theorem cell_3169_6561 (k : ℕ) : Options (3169+6561*k) := @directAt 3169 6561 3169 6561 coupon371 0 1 rfl rfl k

theorem cell_5356_6561 (k : ℕ) : Options (5356+6561*k) := @directAt 5356 6561 5356 6561 coupon372 0 1 rfl rfl k

theorem cell_982_2187 : ∀ k, Options (982+2187*k) :=
  split (r:=982) (m:=2187) cell_982_6561 cell_3169_6561 cell_5356_6561

theorem cell_1711_6561 (k : ℕ) : Options (1711+6561*k) := @directAt 1711 6561 1711 6561 coupon373 0 1 rfl rfl k

theorem cell_3898_6561 (k : ℕ) : Options (3898+6561*k) := @directAt 3898 6561 3898 6561 coupon374 0 1 rfl rfl k

theorem cell_6085_6561 (k : ℕ) : Options (6085+6561*k) := @directAt 6085 6561 6085 6561 coupon375 0 1 rfl rfl k

theorem cell_1711_2187 : ∀ k, Options (1711+2187*k) :=
  split (r:=1711) (m:=2187) cell_1711_6561 cell_3898_6561 cell_6085_6561

theorem cell_253_729 : ∀ k, Options (253+729*k) :=
  split (r:=253) (m:=729) cell_253_2187 cell_982_2187 cell_1711_2187

theorem cell_496_6561 (k : ℕ) : Options (496+6561*k) := @signedAt 496 6561 496 2187 496 6561 coupon376 coupon377 0 3 0 1 rfl rfl rfl rfl k

theorem cell_2683_6561 (k : ℕ) : Options (2683+6561*k) := @directAt 2683 6561 2683 6561 coupon378 0 1 rfl rfl k

theorem cell_4870_19683 (k : ℕ) : Options (4870+19683*k) := @directAt 4870 19683 4870 19683 coupon379 0 1 rfl rfl k

theorem cell_11431_19683 (k : ℕ) : Options (11431+19683*k) := @directAt 11431 19683 11431 19683 coupon380 0 1 rfl rfl k

theorem cell_17992_19683 (k : ℕ) : Options (17992+19683*k) := @directAt 17992 19683 17992 19683 coupon381 0 1 rfl rfl k

theorem cell_4870_6561 : ∀ k, Options (4870+6561*k) :=
  split (r:=4870) (m:=6561) cell_4870_19683 cell_11431_19683 cell_17992_19683

theorem cell_496_2187 : ∀ k, Options (496+2187*k) :=
  split (r:=496) (m:=2187) cell_496_6561 cell_2683_6561 cell_4870_6561

theorem cell_1225_2187 (k : ℕ) : Options (1225+2187*k) := @directAt 1225 2187 1225 2187 coupon382 0 1 rfl rfl k

theorem cell_1954_2187 (k : ℕ) : Options (1954+2187*k) := @signedAt 1954 2187 1954 2187 1954 2187 coupon383 coupon384 0 1 0 1 rfl rfl rfl rfl k

theorem cell_496_729 : ∀ k, Options (496+729*k) :=
  split (r:=496) (m:=729) cell_496_2187 cell_1225_2187 cell_1954_2187

theorem cell_10_243 : ∀ k, Options (10+243*k) :=
  split (r:=10) (m:=243) cell_10_729 cell_253_729 cell_496_729

theorem cell_91_729 (k : ℕ) : Options (91+729*k) := @directAt 91 729 91 729 coupon385 0 1 rfl rfl k

theorem cell_334_6561 (k : ℕ) : Options (334+6561*k) := @directAt 334 6561 334 6561 coupon387 0 1 rfl rfl k

theorem cell_2521_6561 (k : ℕ) : Options (2521+6561*k) := @directAt 2521 6561 2521 6561 coupon388 0 1 rfl rfl k

theorem cell_4708_6561 (k : ℕ) : Options (4708+6561*k) := @signedAt 4708 6561 4708 6561 334 729 coupon389 coupon386 0 1 6 9 rfl rfl rfl rfl k

theorem cell_334_2187 : ∀ k, Options (334+2187*k) :=
  split (r:=334) (m:=2187) cell_334_6561 cell_2521_6561 cell_4708_6561

theorem cell_1063_2187 (k : ℕ) : Options (1063+2187*k) := @directAt 1063 2187 1063 2187 coupon390 0 1 rfl rfl k

theorem cell_1792_19683 (k : ℕ) : Options (1792+19683*k) := @signedAt 1792 19683 1792 19683 334 729 coupon391 coupon386 0 1 2 27 rfl rfl rfl rfl k

theorem cell_8353_19683 (k : ℕ) : Options (8353+19683*k) := @signedAt 8353 19683 8353 19683 334 729 coupon392 coupon386 0 1 11 27 rfl rfl rfl rfl k

theorem cell_14914_19683 (k : ℕ) : Options (14914+19683*k) := @directAt 14914 19683 14914 19683 coupon393 0 1 rfl rfl k

theorem cell_1792_6561 : ∀ k, Options (1792+6561*k) :=
  split (r:=1792) (m:=6561) cell_1792_19683 cell_8353_19683 cell_14914_19683

theorem cell_3979_6561 (k : ℕ) : Options (3979+6561*k) := @signedAt 3979 6561 3979 6561 334 729 coupon394 coupon386 0 1 5 9 rfl rfl rfl rfl k

theorem cell_6166_6561 (k : ℕ) : Options (6166+6561*k) := @directAt 6166 6561 6166 6561 coupon395 0 1 rfl rfl k

theorem cell_1792_2187 : ∀ k, Options (1792+2187*k) :=
  split (r:=1792) (m:=2187) cell_1792_6561 cell_3979_6561 cell_6166_6561

theorem cell_334_729 : ∀ k, Options (334+729*k) :=
  split (r:=334) (m:=729) cell_334_2187 cell_1063_2187 cell_1792_2187

theorem cell_577_2187 (k : ℕ) : Options (577+2187*k) := @directAt 577 2187 577 2187 coupon396 0 1 rfl rfl k

theorem cell_1306_2187 (k : ℕ) : Options (1306+2187*k) := @directAt 1306 2187 1306 2187 coupon397 0 1 rfl rfl k

theorem cell_2035_6561 (k : ℕ) : Options (2035+6561*k) := @directAt 2035 6561 2035 6561 coupon399 0 1 rfl rfl k

theorem cell_4222_6561 (k : ℕ) : Options (4222+6561*k) := @directAt 4222 6561 4222 6561 coupon400 0 1 rfl rfl k

theorem cell_6409_19683 (k : ℕ) : Options (6409+19683*k) := @signedAt 6409 19683 2035 2187 6409 19683 coupon398 coupon401 2 9 0 1 rfl rfl rfl rfl k

theorem cell_12970_19683 (k : ℕ) : Options (12970+19683*k) := @directAt 12970 19683 12970 19683 coupon402 0 1 rfl rfl k

theorem cell_19531_19683 (k : ℕ) : Options (19531+19683*k) := @directAt 19531 19683 19531 19683 coupon403 0 1 rfl rfl k

theorem cell_6409_6561 : ∀ k, Options (6409+6561*k) :=
  split (r:=6409) (m:=6561) cell_6409_19683 cell_12970_19683 cell_19531_19683

theorem cell_2035_2187 : ∀ k, Options (2035+2187*k) :=
  split (r:=2035) (m:=2187) cell_2035_6561 cell_4222_6561 cell_6409_6561

theorem cell_577_729 : ∀ k, Options (577+729*k) :=
  split (r:=577) (m:=729) cell_577_2187 cell_1306_2187 cell_2035_2187

theorem cell_91_243 : ∀ k, Options (91+243*k) :=
  split (r:=91) (m:=243) cell_91_729 cell_334_729 cell_577_729

theorem cell_172_729 (k : ℕ) : Options (172+729*k) := @directAt 172 729 172 729 coupon404 0 1 rfl rfl k

theorem cell_415_729 (k : ℕ) : Options (415+729*k) := @directAt 415 729 415 729 coupon405 0 1 rfl rfl k

theorem cell_658_729 (k : ℕ) : Options (658+729*k) := @directAt 658 729 658 729 coupon406 0 1 rfl rfl k

theorem cell_172_243 : ∀ k, Options (172+243*k) :=
  split (r:=172) (m:=243) cell_172_729 cell_415_729 cell_658_729

theorem cell_10_81 : ∀ k, Options (10+81*k) :=
  split (r:=10) (m:=81) cell_10_243 cell_91_243 cell_172_243

theorem cell_37_2187 (k : ℕ) : Options (37+2187*k) := @directAt 37 2187 37 2187 coupon408 0 1 rfl rfl k

theorem cell_766_6561 (k : ℕ) : Options (766+6561*k) := @directAt 766 6561 766 6561 coupon409 0 1 rfl rfl k

theorem cell_2953_6561 (k : ℕ) : Options (2953+6561*k) := @directAt 2953 6561 2953 6561 coupon410 0 1 rfl rfl k

theorem cell_5140_6561 (k : ℕ) : Options (5140+6561*k) := @directAt 5140 6561 5140 6561 coupon411 0 1 rfl rfl k

theorem cell_766_2187 : ∀ k, Options (766+2187*k) :=
  split (r:=766) (m:=2187) cell_766_6561 cell_2953_6561 cell_5140_6561

theorem cell_1495_2187 (k : ℕ) : Options (1495+2187*k) := @signedAt 1495 2187 37 729 1495 2187 coupon407 coupon412 2 3 0 1 rfl rfl rfl rfl k

theorem cell_37_729 : ∀ k, Options (37+729*k) :=
  split (r:=37) (m:=729) cell_37_2187 cell_766_2187 cell_1495_2187

theorem cell_280_6561 (k : ℕ) : Options (280+6561*k) := @signedAt 280 6561 280 6561 280 6561 coupon413 coupon414 0 1 0 1 rfl rfl rfl rfl k

theorem cell_2467_6561 (k : ℕ) : Options (2467+6561*k) := @signedAt 2467 6561 2467 6561 2467 6561 coupon415 coupon416 0 1 0 1 rfl rfl rfl rfl k

theorem cell_4654_6561 (k : ℕ) : Options (4654+6561*k) := @signedAt 4654 6561 4654 6561 4654 6561 coupon417 coupon418 0 1 0 1 rfl rfl rfl rfl k

theorem cell_280_2187 : ∀ k, Options (280+2187*k) :=
  split (r:=280) (m:=2187) cell_280_6561 cell_2467_6561 cell_4654_6561

theorem cell_1009_2187 (k : ℕ) : Options (1009+2187*k) := @directAt 1009 2187 1009 2187 coupon419 0 1 rfl rfl k

theorem cell_1738_6561 (k : ℕ) : Options (1738+6561*k) := @directAt 1738 6561 1738 6561 coupon421 0 1 rfl rfl k

theorem cell_3925_6561 (k : ℕ) : Options (3925+6561*k) := @directAt 3925 6561 3925 6561 coupon422 0 1 rfl rfl k

theorem cell_6112_6561 (k : ℕ) : Options (6112+6561*k) := @signedAt 6112 6561 1738 2187 6112 6561 coupon420 coupon423 2 3 0 1 rfl rfl rfl rfl k

theorem cell_1738_2187 : ∀ k, Options (1738+2187*k) :=
  split (r:=1738) (m:=2187) cell_1738_6561 cell_3925_6561 cell_6112_6561

theorem cell_280_729 : ∀ k, Options (280+729*k) :=
  split (r:=280) (m:=729) cell_280_2187 cell_1009_2187 cell_1738_2187

theorem cell_523_2187 (k : ℕ) : Options (523+2187*k) := @directAt 523 2187 523 2187 coupon425 0 1 rfl rfl k

theorem cell_1252_2187 (k : ℕ) : Options (1252+2187*k) := @signedAt 1252 2187 1252 2187 523 729 coupon426 coupon424 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1981_2187 (k : ℕ) : Options (1981+2187*k) := @signedAt 1981 2187 1981 2187 523 729 coupon427 coupon424 0 1 2 3 rfl rfl rfl rfl k

theorem cell_523_729 : ∀ k, Options (523+729*k) :=
  split (r:=523) (m:=729) cell_523_2187 cell_1252_2187 cell_1981_2187

theorem cell_37_243 : ∀ k, Options (37+243*k) :=
  split (r:=37) (m:=243) cell_37_729 cell_280_729 cell_523_729

theorem cell_118_729 (k : ℕ) : Options (118+729*k) := @signedAt 118 729 118 729 118 729 coupon428 coupon429 0 1 0 1 rfl rfl rfl rfl k

theorem cell_361_729 (k : ℕ) : Options (361+729*k) := @directAt 361 729 361 729 coupon430 0 1 rfl rfl k

theorem cell_604_729 (k : ℕ) : Options (604+729*k) := @directAt 604 729 604 729 coupon431 0 1 rfl rfl k

theorem cell_118_243 : ∀ k, Options (118+243*k) :=
  split (r:=118) (m:=243) cell_118_729 cell_361_729 cell_604_729

theorem cell_199_2187 (k : ℕ) : Options (199+2187*k) := @directAt 199 2187 199 2187 coupon432 0 1 rfl rfl k

theorem cell_928_19683 (k : ℕ) : Options (928+19683*k) := @directAt 928 19683 928 19683 coupon433 0 1 rfl rfl k

theorem cell_7489_19683 (k : ℕ) : Options (7489+19683*k) := @directAt 7489 19683 7489 19683 coupon434 0 1 rfl rfl k

theorem cell_14050_19683 (k : ℕ) : Options (14050+19683*k) := @directAt 14050 19683 14050 19683 coupon435 0 1 rfl rfl k

theorem cell_928_6561 : ∀ k, Options (928+6561*k) :=
  split (r:=928) (m:=6561) cell_928_19683 cell_7489_19683 cell_14050_19683

theorem cell_3115_6561 (k : ℕ) : Options (3115+6561*k) := @directAt 3115 6561 3115 6561 coupon436 0 1 rfl rfl k

theorem cell_5302_6561 (k : ℕ) : Options (5302+6561*k) := @directAt 5302 6561 5302 6561 coupon437 0 1 rfl rfl k

theorem cell_928_2187 : ∀ k, Options (928+2187*k) :=
  split (r:=928) (m:=2187) cell_928_6561 cell_3115_6561 cell_5302_6561

theorem cell_1657_2187 (k : ℕ) : Options (1657+2187*k) := @directAt 1657 2187 1657 2187 coupon438 0 1 rfl rfl k

theorem cell_199_729 : ∀ k, Options (199+729*k) :=
  split (r:=199) (m:=729) cell_199_2187 cell_928_2187 cell_1657_2187

theorem cell_442_2187 (k : ℕ) : Options (442+2187*k) := @directAt 442 2187 442 2187 coupon439 0 1 rfl rfl k

theorem cell_1171_6561 (k : ℕ) : Options (1171+6561*k) := @directAt 1171 6561 1171 6561 coupon440 0 1 rfl rfl k

theorem cell_3358_6561 (k : ℕ) : Options (3358+6561*k) := @directAt 3358 6561 3358 6561 coupon441 0 1 rfl rfl k

theorem cell_5545_6561 (k : ℕ) : Options (5545+6561*k) := @directAt 5545 6561 5545 6561 coupon442 0 1 rfl rfl k

theorem cell_1171_2187 : ∀ k, Options (1171+2187*k) :=
  split (r:=1171) (m:=2187) cell_1171_6561 cell_3358_6561 cell_5545_6561

theorem cell_1900_6561 (k : ℕ) : Options (1900+6561*k) := @directAt 1900 6561 1900 6561 coupon444 0 1 rfl rfl k

theorem cell_4087_19683 (k : ℕ) : Options (4087+19683*k) := @directAt 4087 19683 4087 19683 coupon445 0 1 rfl rfl k

theorem cell_10648_59049 (k : ℕ) : Options (10648+59049*k) := @directAt 10648 59049 10648 59049 coupon446 0 1 rfl rfl k

theorem cell_30331_59049 (k : ℕ) : Options (30331+59049*k) := @directAt 30331 59049 30331 59049 coupon447 0 1 rfl rfl k

theorem cell_50014_59049 (k : ℕ) : Options (50014+59049*k) := @directAt 50014 59049 50014 59049 coupon448 0 1 rfl rfl k

theorem cell_10648_19683 : ∀ k, Options (10648+19683*k) :=
  split (r:=10648) (m:=19683) cell_10648_59049 cell_30331_59049 cell_50014_59049

theorem cell_17209_59049 (k : ℕ) : Options (17209+59049*k) := @signedAt 17209 59049 17209 59049 1900 2187 coupon449 coupon443 0 1 7 27 rfl rfl rfl rfl k

theorem cell_36892_59049 (k : ℕ) : Options (36892+59049*k) := @directAt 36892 59049 36892 59049 coupon450 0 1 rfl rfl k

theorem cell_56575_59049 (k : ℕ) : Options (56575+59049*k) := @signedAt 56575 59049 56575 59049 1900 2187 coupon451 coupon443 0 1 25 27 rfl rfl rfl rfl k

theorem cell_17209_19683 : ∀ k, Options (17209+19683*k) :=
  split (r:=17209) (m:=19683) cell_17209_59049 cell_36892_59049 cell_56575_59049

theorem cell_4087_6561 : ∀ k, Options (4087+6561*k) :=
  split (r:=4087) (m:=6561) cell_4087_19683 cell_10648_19683 cell_17209_19683

theorem cell_6274_6561 (k : ℕ) : Options (6274+6561*k) := @directAt 6274 6561 6274 6561 coupon452 0 1 rfl rfl k

theorem cell_1900_2187 : ∀ k, Options (1900+2187*k) :=
  split (r:=1900) (m:=2187) cell_1900_6561 cell_4087_6561 cell_6274_6561

theorem cell_442_729 : ∀ k, Options (442+729*k) :=
  split (r:=442) (m:=729) cell_442_2187 cell_1171_2187 cell_1900_2187

theorem cell_685_6561 (k : ℕ) : Options (685+6561*k) := @directAt 685 6561 685 6561 coupon453 0 1 rfl rfl k

theorem cell_2872_6561 (k : ℕ) : Options (2872+6561*k) := @directAt 2872 6561 2872 6561 coupon454 0 1 rfl rfl k

theorem cell_5059_6561 (k : ℕ) : Options (5059+6561*k) := @directAt 5059 6561 5059 6561 coupon455 0 1 rfl rfl k

theorem cell_685_2187 : ∀ k, Options (685+2187*k) :=
  split (r:=685) (m:=2187) cell_685_6561 cell_2872_6561 cell_5059_6561

theorem cell_1414_2187 (k : ℕ) : Options (1414+2187*k) := @signedAt 1414 2187 1414 2187 1414 2187 coupon456 coupon457 0 1 0 1 rfl rfl rfl rfl k

theorem cell_2143_2187 (k : ℕ) : Options (2143+2187*k) := @directAt 2143 2187 2143 2187 coupon458 0 1 rfl rfl k

theorem cell_685_729 : ∀ k, Options (685+729*k) :=
  split (r:=685) (m:=729) cell_685_2187 cell_1414_2187 cell_2143_2187

theorem cell_199_243 : ∀ k, Options (199+243*k) :=
  split (r:=199) (m:=243) cell_199_729 cell_442_729 cell_685_729

theorem cell_37_81 : ∀ k, Options (37+81*k) :=
  split (r:=37) (m:=81) cell_37_243 cell_118_243 cell_199_243

theorem cell_64_243 (k : ℕ) : Options (64+243*k) := @directAt 64 243 64 243 coupon459 0 1 rfl rfl k

theorem cell_145_243 (k : ℕ) : Options (145+243*k) := @directAt 145 243 145 243 coupon460 0 1 rfl rfl k

theorem cell_226_729 (k : ℕ) : Options (226+729*k) := @directAt 226 729 226 729 coupon461 0 1 rfl rfl k

theorem cell_469_729 (k : ℕ) : Options (469+729*k) := @directAt 469 729 469 729 coupon462 0 1 rfl rfl k

theorem cell_712_6561 (k : ℕ) : Options (712+6561*k) := @directAt 712 6561 712 6561 coupon463 0 1 rfl rfl k

theorem cell_2899_6561 (k : ℕ) : Options (2899+6561*k) := @directAt 2899 6561 2899 6561 coupon464 0 1 rfl rfl k

theorem cell_5086_6561 (k : ℕ) : Options (5086+6561*k) := @directAt 5086 6561 5086 6561 coupon465 0 1 rfl rfl k

theorem cell_712_2187 : ∀ k, Options (712+2187*k) :=
  split (r:=712) (m:=2187) cell_712_6561 cell_2899_6561 cell_5086_6561

theorem cell_1441_2187 (k : ℕ) : Options (1441+2187*k) := @signedAt 1441 2187 1441 2187 1441 2187 coupon466 coupon467 0 1 0 1 rfl rfl rfl rfl k

theorem cell_2170_19683 (k : ℕ) : Options (2170+19683*k) := @directAt 2170 19683 2170 19683 coupon469 0 1 rfl rfl k

theorem cell_8731_19683 (k : ℕ) : Options (8731+19683*k) := @directAt 8731 19683 8731 19683 coupon470 0 1 rfl rfl k

theorem cell_15292_59049 (k : ℕ) : Options (15292+59049*k) := @directAt 15292 59049 15292 59049 coupon471 0 1 rfl rfl k

theorem cell_34975_59049 (k : ℕ) : Options (34975+59049*k) := @directAt 34975 59049 34975 59049 coupon472 0 1 rfl rfl k

theorem cell_54658_59049 (k : ℕ) : Options (54658+59049*k) := @directAt 54658 59049 54658 59049 coupon473 0 1 rfl rfl k

theorem cell_15292_19683 : ∀ k, Options (15292+19683*k) :=
  split (r:=15292) (m:=19683) cell_15292_59049 cell_34975_59049 cell_54658_59049

theorem cell_2170_6561 : ∀ k, Options (2170+6561*k) :=
  split (r:=2170) (m:=6561) cell_2170_19683 cell_8731_19683 cell_15292_19683

theorem cell_4357_19683 (k : ℕ) : Options (4357+19683*k) := @directAt 4357 19683 4357 19683 coupon474 0 1 rfl rfl k

theorem cell_10918_19683 (k : ℕ) : Options (10918+19683*k) := @directAt 10918 19683 10918 19683 coupon475 0 1 rfl rfl k

theorem cell_17479_19683 (k : ℕ) : Options (17479+19683*k) := @directAt 17479 19683 17479 19683 coupon476 0 1 rfl rfl k

theorem cell_4357_6561 : ∀ k, Options (4357+6561*k) :=
  split (r:=4357) (m:=6561) cell_4357_19683 cell_10918_19683 cell_17479_19683

theorem cell_6544_19683 (k : ℕ) : Options (6544+19683*k) := @signedAt 6544 19683 6544 19683 2170 2187 coupon477 coupon468 0 1 2 9 rfl rfl rfl rfl k

theorem cell_13105_19683 (k : ℕ) : Options (13105+19683*k) := @directAt 13105 19683 13105 19683 coupon478 0 1 rfl rfl k

theorem cell_19666_19683 (k : ℕ) : Options (19666+19683*k) := @directAt 19666 19683 19666 19683 coupon479 0 1 rfl rfl k

theorem cell_6544_6561 : ∀ k, Options (6544+6561*k) :=
  split (r:=6544) (m:=6561) cell_6544_19683 cell_13105_19683 cell_19666_19683

theorem cell_2170_2187 : ∀ k, Options (2170+2187*k) :=
  split (r:=2170) (m:=2187) cell_2170_6561 cell_4357_6561 cell_6544_6561

theorem cell_712_729 : ∀ k, Options (712+729*k) :=
  split (r:=712) (m:=729) cell_712_2187 cell_1441_2187 cell_2170_2187

theorem cell_226_243 : ∀ k, Options (226+243*k) :=
  split (r:=226) (m:=243) cell_226_729 cell_469_729 cell_712_729

theorem cell_64_81 : ∀ k, Options (64+81*k) :=
  split (r:=64) (m:=81) cell_64_243 cell_145_243 cell_226_243

theorem cell_10_27 : ∀ k, Options (10+27*k) :=
  split (r:=10) (m:=27) cell_10_81 cell_37_81 cell_64_81

end CollatzConjecture.Row314Exact62Coupons
