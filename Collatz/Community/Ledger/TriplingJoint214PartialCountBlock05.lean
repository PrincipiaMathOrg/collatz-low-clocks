import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece385 : Tally (H (L 33726497) (L 3998665) (L 33988705)) 9 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece386 : Tally (H (L 37954601) (T (H (T (H (L 33300409) (L 9963897) (L 9963897)) (H (L 9963897) (L 33300409) (L 9963897))) (L 9832793) (L 31891041)) (L 84321177)) (L 16781305)) 105 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece387 : Tally (H (L 16781305) (L 37954601) (T (H (L 9832793) (L 31891041) (T (H (L 33300409) (L 9963897) (L 9963897)) (L 90644385))) (L 85610905))) 3561 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece388 : Tally (L 58865689) 1833 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece389 : Tally (T (H (L 68960703) (L 17371279) (L 17371279)) (H (T (H (L 31891041) (T (L 49225633) (H (L 91182825) (L 9963897) (L 9963897))) (L 9832793)) (L 17371273)) (L 16781305) (T (H (L 47721850) (L 2064882) (H (L 2064882) (L 47721850) (T (L 49225633) (L 91936673)))) (L 17371273)))) 969 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece390 : Tally (T (L 63906713) (L 19829473)) 2697 3456 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece391 : Tally (L 51650801) 393 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece392 : Tally (T (T (L 6425657) (L 59750641)) (T (L 6425657) (L 6425657))) 681 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece393 : Tally (L 1933777) 201 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece394 : Tally (L 1704377) 489 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece395 : Tally (T (T (H (L 19829473) (L 19829473) (L 19829473)) (H (L 163873) (L 524409) (L 80137313))) (L 60045625)) 777 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece396 : Tally (T (T (H (L 163873) (L 30943753) (L 41658289)) (H (L 41658289) (L 163873) (L 30943753))) (T (H (L 524409) (L 44995882) (L 163873)) (H (L 163873) (L 524409) (L 44995882)))) 1641 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s59 : Tally s59 9 96 30 :=
  (tally_three (a:=9) (s:=96) piece385 (tally_three (a:=105) (s:=288) (tally_two (a:=105) (s:=864) (tally_two (a:=105) (s:=1728) (tally_two (a:=105) (s:=3456) piece386 piece387) piece388) (tally_two (a:=969) (s:=1728) piece389 piece390)) piece391 piece392) (tally_three (a:=201) (s:=288) piece393 piece394 (tally_two (a:=777) (s:=864) piece395 piece396)))

private theorem piece397 : Tally (H (T (H (L 37848617) (L 20549553) (L 21628465)) (H (L 21628465) (L 37848617) (L 20549553))) (T (H (L 20353889) (L 21271617) (L 32769)) (H (L 32769) (L 20353889) (L 21271617))) (L 59646617)) 41 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece398 : Tally (T (H (H (L 98322) (L 98322) (L 229425)) (H (L 21271617) (L 32769) (L 20353889)) (H (L 98322) (L 20549553) (L 21628465))) (H (H (L 20549553) (L 21628465) (L 98322)) (H (L 229425) (L 98322) (L 98322)) (H (L 20353889) (L 21271617) (L 32769)))) 617 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece399 : Tally (T (H (H (L 98322) (L 32769) (L 98322)) (H (L 39820201) (H (L 98322) (L 22582657) (L 98322)) (L 78924601)) (H (L 98322) (L 229425) (L 40380025))) (H (L 27531839) (L 27531839) (L 27531839))) 329 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece400 : Tally (H (H (L 98322) (L 73833385) (H (L 46827778) (L 98322) (L 98322))) (H (L 40380025) (L 98322) (L 229425)) (H (L 98322) (L 32769) (L 81153369))) 905 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece401 : Tally (H (H (L 32769) (L 98322) (L 98322)) (H (H (L 98322) (L 98322) (L 46827778)) (L 98322) (L 39820201)) (L 67190793)) 2057 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece402 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 137 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece403 : Tally (H (T (H (T (L 29069290) (H (L 458938) (L 721065) (L 8006921))) (L 2523737) (L 40642233)) (H (L 40642233) (T (H (L 8006921) (L 458938) (L 721065)) (L 29069290)) (L 2523737))) (L 58013513) (T (L 63705745) (H (L 10455121) (L 1212706) (L 1212706)))) 233 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece404 : Tally (H (T (H (L 10455121) (L 1212706) (L 1212706)) (H (L 1212706) (L 10455121) (L 1212706))) (L 58920529) (T (H (L 1278257) (L 2589297) (L 42707123)) (H (L 42707123) (L 1278257) (L 2589297)))) 809 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece405 : Tally (T (H (H (L 1278257) (L 2589297) (L 29660377)) (H (L 29069290) (L 2523737) (L 28413850)) (H (L 1212706) (L 42831849) (L 10455121))) (H (H (L 1212706) (L 10455121) (L 1212706)) (H (L 29660377) (L 1278257) (L 2589297)) (H (L 28413850) (L 77367297) (L 2523737)))) 521 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece406 : Tally (T (H (H (L 28413850) (T (L 82890498) (L 17371273)) (L 2523737)) (H (L 10455121) (L 1212706) (L 79407889)) (H (L 1278257) (L 2589297) (L 29660377))) (H (L 35306671) (L 65420895) (H (L 42831855) (L 10455121) (L 82333311)))) 1097 1152 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s60 : Tally s60 41 96 70 :=
  (tally_three (a:=41) (s:=96) (tally_two (a:=41) (s:=288) (tally_two (a:=41) (s:=576) piece397 piece398) (tally_two (a:=329) (s:=576) piece399 (tally_two (a:=905) (s:=1152) piece400 piece401))) piece402 (tally_two (a:=233) (s:=288) (tally_two (a:=233) (s:=576) piece403 piece404) (tally_two (a:=521) (s:=576) piece405 piece406)))

theorem tally_s61 : Tally s61 73 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s62 : Tally s62 25 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece407 : Tally (L 1704377) 57 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece408 : Tally (T (T (H (L 163873) (L 524409) (L 77798178)) (L 34880961)) (T (H (L 524409) (L 44444250) (L 163873)) (H (L 163873) (L 524409) (L 44444250)))) 345 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece409 : Tally (T (T (H (L 38574882) (L 163873) (L 524409)) (H (L 524409) (L 38574882) (L 163873))) (T (H (L 163873) (L 524409) (L 79154034)) (H (L 1343812) (L 163873) (L 524409)))) 1209 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece410 : Tally (L 1933777) 633 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece411 : Tally (H (L 33988705) (L 33726497) (L 3998665)) 153 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece412 : Tally (T (T (L 19600045) (H (L 19600042) (L 294977) (L 6425129))) (T (H (L 6425129) (L 19600042) (L 294977)) (H (L 294977) (L 6425129) (L 19600042)))) 249 1728 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece413 : Tally (T (T (H (L 20222785) (L 294977) (L 6425129)) (H (L 6425129) (L 20222785) (L 294977))) (T (H (L 294977) (L 6425129) (L 20222785)) (H (L 20222785) (L 294977) (L 6425129)))) 1113 1728 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece414 : Tally (L 18919833) 537 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece415 : Tally (T (T (L 19235337) (L 19235337)) (T (L 19235337) (L 19235337))) 825 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s63 : Tally s63 57 96 32 :=
  (tally_three (a:=57) (s:=96) (tally_three (a:=57) (s:=288) piece407 (tally_two (a:=345) (s:=864) piece408 piece409) piece410) piece411 (tally_three (a:=249) (s:=288) (tally_two (a:=249) (s:=864) piece412 piece413) piece414 piece415))

private theorem piece416 : Tally (T (T (H (L 10260289) (L 1278257) (L 2589297)) (L 34740705)) (T (H (L 1278257) (L 2589297) (L 10260289)) (H (L 10260289) (L 1278257) (L 2589297)))) 89 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece417 : Tally (L 54169169) 665 1728 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece418 : Tally (T (T (H (L 69124577) (L 1212706) (L 10261769)) (H (L 10261769) (L 1212706) (L 1212706))) (T (H (L 1212706) (L 10261769) (L 1212706)) (H (L 1212706) (L 1212706) (L 10261769)))) 1241 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece419 : Tally (T (H (L 61848305) (H (L 70297105) (L 1278257) (L 2589297)) (H (L 71673681) (L 76551513) (L 2523737))) (H (L 27561041) (L 27561041) (L 27561041))) 377 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece420 : Tally (H (T (H (L 2589297) (L 43552577) (L 1278257)) (H (L 1278257) (L 2589297) (L 43552577))) (T (L 63409225) (L 66261649)) (L 61247057)) 953 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece421 : Tally (H (H (L 229425) (L 43034881) (L 98322)) (H (L 98322) (L 98322) (L 32769)) (H (L 98322) (L 38733353) (H (L 22582657) (L 98322) (L 98322)))) 185 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece422 : Tally (H (H (L 38733353) (H (L 98322) (L 98322) (L 22582657)) (L 98322)) (H (L 98322) (L 229425) (L 43034881)) (H (L 32769) (L 98322) (L 98322))) 1337 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece423 : Tally (T (H (H (L 32769) (L 43487313) (L 40928257)) (H (L 40178769) (L 44804785) (L 98322)) (H (L 229425) (L 98322) (L 98322))) (H (L 63388777) (H (L 40928257) (L 32769) (L 43487313)) (H (L 73057697) (L 40178769) (L 44804785)))) 761 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece424 : Tally (H (T (L 36837857) (H (L 40699689) (H (L 22582657) (L 98322) (L 98322)) (L 98322))) (T (H (L 98322) (L 32769) (L 98322)) (L 36837857)) (L 26843537)) 473 1152 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece425 : Tally (T (H (L 26843537) (H (L 32769) (L 98322) (L 98322)) (H (L 72359153) (L 98322) (L 40699689))) (H (L 63519881) (L 26843537) (H (L 98322) (L 32769) (L 98322)))) 1049 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece426 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 281 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s64 : Tally s64 89 96 55 :=
  (tally_three (a:=89) (s:=96) (tally_two (a:=89) (s:=288) (tally_three (a:=89) (s:=576) piece416 piece417 piece418) (tally_two (a:=377) (s:=576) piece419 piece420)) (tally_two (a:=185) (s:=288) (tally_two (a:=185) (s:=576) (tally_two (a:=185) (s:=1152) piece421 piece422) piece423) (tally_two (a:=473) (s:=576) piece424 piece425)) piece426)

private theorem piece427 : Tally (H (H (L 67616881) (L 32769) (L 98322)) (H (L 98322) (H (L 98322) (L 98322) (L 11142761)) (L 6653521)) (H (L 41330530) (L 229425) (L 10521089))) 5 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece428 : Tally (H (H (L 229425) (L 10521089) (L 41330535)) (H (L 98322) (L 98322) (L 32769)) (H (L 6653521) (L 98322) (H (L 11142761) (L 98322) (L 98322)))) 1157 2304 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece429 : Tally (T (H (L 27204073) (L 27204073) (L 27204073)) (H (H (L 32769) (L 98322) (L 98322)) (H (H (L 11142761) (L 98322) (L 98322)) (L 6653521) (L 98322)) (H (L 229425) (L 10521089) (L 98322)))) 581 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece430 : Tally (T (H (L 56336785) (T (L 15404713) (H (L 98322) (H (L 11142761) (L 98322) (L 98322)) (L 6653521))) (T (H (L 70107857) (L 32769) (L 98322)) (L 15404713))) (H (L 15404713) (L 15404713) (L 15404713))) 293 576 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece431 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 101 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece432 : Tally (H (L 56112505) (T (L 13017977) (H (L 1212706) (L 1212706) (L 29265161))) (T (H (T (H (L 458938) (L 721065) (L 3507217)) (H (L 3507217) (L 458938) (L 721065))) (L 2523737) (L 3113713)) (L 13017977))) 197 1152 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece433 : Tally (H (H (L 3113713) (T (H (L 3507217) (L 458938) (L 721065)) (L 84463746)) (L 2523737)) (H (L 29265161) (L 1212706) (L 1212706)) (H (L 1278257) (L 2589297) (L 80970945))) 773 2304 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece434 : Tally (H (L 26614105) (H (L 2523737) (L 3113713) (T (H (L 458938) (L 721065) (L 3507217)) (H (L 3507217) (L 458938) (L 721065)))) (H (L 1212706) (L 29265161) (L 1212706))) 1925 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece435 : Tally (L 53850961) 485 1728 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece436 : Tally (L 54703137) 1061 1728 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece437 : Tally (T (H (L 2523737) (L 3113713) (T (H (L 3507217) (L 458938) (L 721065)) (H (L 721065) (L 3507217) (L 458938)))) (H (T (L 82824946) (H (L 458938) (L 721065) (L 3507217))) (L 2523737) (L 3113713))) 1637 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece438 : Tally (T (H (L 3113713) (T (L 83021601) (H (L 3507217) (L 458938) (L 721065))) (L 2523737)) (H (L 2523737) (L 3113713) (T (H (L 721065) (L 3507217) (L 458938)) (H (L 458938) (L 721065) (L 3507217))))) 3365 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s65 : Tally s65 5 96 66 :=
  (tally_three (a:=5) (s:=96) (tally_two (a:=5) (s:=288) (tally_two (a:=5) (s:=576) (tally_two (a:=5) (s:=1152) piece427 piece428) piece429) piece430) piece431 (tally_two (a:=197) (s:=288) (tally_two (a:=197) (s:=576) piece432 (tally_two (a:=773) (s:=1152) piece433 piece434)) (tally_three (a:=485) (s:=576) piece435 piece436 (tally_two (a:=1637) (s:=1728) piece437 piece438))))

private theorem piece439 : Tally (L 51021529) 53 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece440 : Tally (T (T (H (L 2523737) (L 3113713) (L 77777441)) (H (T (H (L 3507217) (L 458938) (L 721065)) (H (L 721065) (L 3507217) (L 458938))) (L 2523737) (L 3113713))) (T (L 15732473) (H (L 2523737) (L 3113713) (T (L 83644345) (H (L 721065) (L 3507217) (L 458938)))))) 341 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece441 : Tally (T (T (L 12979289) (H (L 3113713) (T (H (L 3507217) (L 458938) (L 721065)) (L 12979289)) (L 2523737))) (L 25893033)) 1205 1728 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece442 : Tally (T (L 34747265) (T (L 26614105) (L 26614105))) 629 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece443 : Tally (T (H (H (L 67846315) (L 6653521) (L 98322)) (H (L 229425) (L 10521089) (L 98322)) (H (L 98322) (L 98322) (L 32769))) (H (L 15732473) (L 15732473) (L 15732473))) 149 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece444 : Tally (H (H (L 98322) (L 229425) (L 10521089)) (H (L 32769) (L 98322) (L 98322)) (H (H (L 98322) (L 98322) (L 11142761)) (L 6653521) (L 98322))) 725 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece445 : Tally (H (H (L 6653521) (L 98322) (L 78596842)) (H (L 10521089) (L 75909209) (L 229425)) (H (L 98322) (L 32769) (L 98322))) 1877 2304 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece446 : Tally (T (T (H (L 12979289) (L 12979289) (L 12979289)) (H (H (L 10521089) (L 98322) (L 229425)) (H (L 98322) (L 32769) (L 98322)) (H (L 98322) (H (L 98322) (L 98322) (L 11142761)) (L 6653521)))) (H (L 26417449) (L 26417449) (L 26417449))) 437 576 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece447 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 245 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s66 : Tally s66 53 96 32 :=
  (tally_three (a:=53) (s:=96) (tally_three (a:=53) (s:=288) piece439 (tally_two (a:=341) (s:=864) piece440 piece441) piece442) (tally_two (a:=149) (s:=288) (tally_two (a:=149) (s:=576) piece443 (tally_two (a:=725) (s:=1152) piece444 piece445)) piece446) piece447)

private theorem piece448 : Tally (H (T (L 24778651) (L 34878457)) (L 1933777) (L 1704377)) 21 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece449 : Tally (H (L 18745769) (L 3998665) (L 18745769)) 117 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece450 : Tally (H (L 18915449) (T (T (L 25893033) (L 26548553)) (T (L 26548553) (L 26548553))) (T (T (T (L 15732473) (H (L 29826154) (L 4228281) (L 294977))) (T (H (L 294977) (L 29826154) (L 4228281)) (L 66654705))) (T (L 25893033) (T (H (L 4228281) (L 294977) (L 29826154)) (L 12979289))))) 213 288 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s67 : Tally s67 21 96 9 :=
  (tally_three (a:=21) (s:=96) piece448 piece449 piece450)

#print axioms tally_s67

end CollatzConjecture.TriplingJoint214PartialCountBinder
