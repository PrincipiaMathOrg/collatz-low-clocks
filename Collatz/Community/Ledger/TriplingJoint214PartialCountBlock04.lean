import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece317 : Tally (H (L 50868345) (L 12323769) (T (L 360529) (T (L 10191369) (L 10191369)))) 6 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece318 : Tally (H (T (T (T (H (L 163873) (L 28808121) (L 1343812)) (H (L 1343812) (L 163873) (L 28808121))) (T (H (L 28808121) (L 1343812) (L 163873)) (H (L 163873) (L 76714937) (L 80923937)))) (L 360529)) (L 1933777) (L 1704377)) 102 288 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece319 : Tally (H (L 24555753) (L 4457529) (L 52605473)) 198 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s40 : Tally s40 6 96 14 :=
  (tally_three (a:=6) (s:=96) piece317 piece318 piece319)

private theorem piece320 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 38 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece321 : Tally (H (L 51155433) (L 34573865) (L 34573865)) 134 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece322 : Tally (H (H (H (L 2097699) (L 2097698) (L 4097649)) (L 2097698) (L 2097698)) (H (L 229425) (L 2097698) (L 2097698)) (H (L 2097698) (L 2097698) (L 32769))) 230 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece323 : Tally (H (H (L 2097698) (L 32769) (L 2097698)) (H (L 2097698) (H (L 4097649) (L 2097699) (L 2097698)) (L 2097698)) (H (L 2097698) (L 229425) (L 2097698))) 1382 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece324 : Tally (H (H (L 2097698) (L 229425) (L 2097698)) (H (L 32769) (L 2097698) (L 2097698)) (H (H (L 2097698) (L 4097649) (L 2097699)) (L 2097698) (L 2097698))) 806 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece325 : Tally (H (H (L 2097698) (L 2097698) (L 78614385)) (H (L 71156689) (L 2097698) (L 229425)) (H (L 73174329) (L 32769) (L 81956929))) 1958 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece326 : Tally (H (L 360529) (L 360529) (L 360529)) 518 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s41 : Tally s41 38 96 43 :=
  (tally_three (a:=38) (s:=96) piece320 piece321 (tally_two (a:=230) (s:=288) (tally_two (a:=230) (s:=576) (tally_two (a:=230) (s:=1152) piece322 piece323) (tally_two (a:=806) (s:=1152) piece324 piece325)) piece326))

theorem tally_s42 : Tally s42 70 96 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s43 : Tally s43 22 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s44 : Tally s44 54 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s45 : Tally s45 86 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s46 : Tally s46 14 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s47 : Tally s47 46 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s48 : Tally s48 78 96 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece327 : Tally (H (L 1704377) (T (T (T (H (L 28187353) (L 163873) (L 524409)) (H (L 524409) (L 28187353) (L 163873))) (T (H (L 163873) (L 524409) (L 28187353)) (L 24778651))) (L 360529)) (L 1933777)) 30 288 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece328 : Tally (H (L 14692545) (T (L 360529) (T (T (H (L 20419441) (L 20812753) (L 15537353)) (L 65650322)) (L 60897801))) (L 4457529)) 126 288 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece329 : Tally (L 360529) 222 1728 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece330 : Tally (T (H (T (H (H (T (L 90887842) (L 4103698)) (L 884946) (L 884946)) (L 3244817) (L 884946)) (L 4103698)) (T (L 4103698) (H (L 6817401) (L 884946) (L 884946))) (L 294977)) (H (L 294977) (L 19213082) (L 19213082))) 1086 3456 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece331 : Tally (T (H (L 28023475) (L 294977) (L 28023474)) (L 28023475)) 2814 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece332 : Tally (L 12323769) 510 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece333 : Tally (T (L 360529) (T (L 10191369) (L 10191369))) 798 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s49 : Tally s49 30 96 33 :=
  (tally_three (a:=30) (s:=96) piece327 piece328 (tally_three (a:=222) (s:=288) (tally_two (a:=222) (s:=864) piece329 (tally_two (a:=1086) (s:=1728) piece330 piece331)) piece332 piece333))

private theorem piece334 : Tally (T (H (L 52933233) (T (L 56691745) (L 59671393)) (L 54989289)) (H (L 360529) (L 360529) (L 360529))) 62 288 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece335 : Tally (H (L 360529) (L 360529) (L 360529)) 158 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece336 : Tally (H (L 19210673) (T (H (L 28711769) (L 5637466) (L 32769)) (H (L 32769) (L 28711769) (L 5637466))) (T (H (L 5637466) (L 229425) (L 5637466)) (H (L 5637466) (L 5637466) (L 229425)))) 446 1152 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece337 : Tally (H (T (H (L 5637466) (L 5637466) (L 229425)) (L 5637466)) (L 19210673) (T (H (L 5637466) (L 32769) (L 28711769)) (L 5637467))) 1022 1152 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece338 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 254 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s50 : Tally s50 62 96 29 :=
  (tally_three (a:=62) (s:=96) piece334 (tally_two (a:=158) (s:=288) piece335 (tally_two (a:=446) (s:=576) piece336 piece337)) piece338)

theorem tally_s51 : Tally s51 94 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s52 : Tally s52 1 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s53 : Tally s53 49 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s54 : Tally s54 97 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece339 : Tally (T (H (H (L 5703017) (L 5965225) (L 40478353)) (H (L 1212706) (L 36579049) (L 1212706)) (H (L 5997761) (L 1278257) (L 2589297))) (H (H (L 1278257) (L 2589297) (L 5997761)) (H (L 40478353) (L 5703017) (L 5965225)) (L 66358345))) 17 1152 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece340 : Tally (H (L 62077737) (H (L 2589297) (L 5997761) (L 1278257)) (H (L 5703017) (L 5965225) (T (L 83578793) (H (T (H (L 90969705) (L 1016049) (L 950497)) (L 90345001)) (L 458938) (L 721065))))) 593 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece341 : Tally (L 5965225) 1745 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece342 : Tally (H (T (H (L 1016049) (L 950497) (T (H (L 6391314) (L 6325761) (L 6260209)) (L 92788850))) (H (T (H (L 6260209) (L 6391314) (L 6325761)) (H (L 6325761) (L 6260209) (L 6391314))) (L 1016049) (L 950497))) (L 458938) (L 721065)) 8657 41472 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece343 : Tally (H (L 721065) (T (H (L 950497) (T (H (L 6325761) (L 6260209) (L 6391314)) (H (L 6391314) (L 6325761) (L 6260209))) (L 1016049)) (H (L 1016049) (L 950497) (T (H (L 6260209) (L 6391314) (L 6325761)) (L 92854402)))) (L 458938)) 29393 41472 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece344 : Tally (L 5703017) 15569 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece345 : Tally (H (L 71083754) (L 1212706) (L 1212706)) 4049 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece346 : Tally (H (L 1278257) (L 2589297) (L 5997761)) 6353 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece347 : Tally (T (H (L 27036753) (L 27036753) (L 27036753)) (H (H (L 28644241) (L 1212706) (L 1212706)) (H (L 1278257) (L 2589297) (L 5997761)) (H (L 72654097) (L 5703017) (L 5965225)))) 305 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece348 : Tally (H (H (T (H (T (H (L 950497) (L 49819514) (L 1016049)) (H (L 1016049) (L 950497) (L 49819514))) (L 458938) (L 721065)) (L 83733561)) (L 5703017) (L 5965225)) (H (L 1212706) (L 1212706) (L 28644241)) (H (L 2589297) (L 5997761) (L 1278257))) 881 2304 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece349 : Tally (H (L 5997761) (L 1278257) (L 2589297)) 2033 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece350 : Tally (H (L 5965225) (T (H (L 458938) (L 721065) (T (H (L 950497) (T (L 92310561) (L 33464290)) (L 1016049)) (H (L 1016049) (L 950497) (L 33464290)))) (H (T (H (L 1016049) (L 950497) (L 33464295)) (L 90243937)) (L 458938) (L 721065))) (L 5703017)) 4337 6912 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece351 : Tally (H (L 28644241) (L 1212706) (L 1212706)) 6641 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece352 : Tally (T (T (H (L 7243489) (L 7243489) (L 7243489)) (H (L 7243489) (L 7243489) (L 7243489))) (T (H (L 7243489) (L 7243489) (L 7243489)) (H (L 26351897) (L 26351897) (L 26351897)))) 113 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece353 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 209 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s55 : Tally s55 17 96 98 :=
  (tally_three (a:=17) (s:=96) (tally_two (a:=17) (s:=288) (tally_two (a:=17) (s:=576) piece339 (tally_two (a:=593) (s:=1152) piece340 (tally_three (a:=1745) (s:=2304) (tally_three (a:=1745) (s:=6912) piece341 (tally_two (a:=8657) (s:=20736) piece342 piece343) piece344) piece345 piece346))) (tally_two (a:=305) (s:=576) piece347 (tally_two (a:=881) (s:=1152) piece348 (tally_three (a:=2033) (s:=2304) piece349 piece350 piece351)))) piece352 piece353)

private theorem piece354 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 65 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece355 : Tally (H (L 53195441) (T (L 35458601) (T (L 37290849) (H (L 5997761) (L 1278257) (L 2589297)))) (T (T (H (L 5703017) (L 5965225) (L 78091609)) (L 37290849)) (L 35458601))) 161 576 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece356 : Tally (T (H (L 27105745) (L 27105745) (L 27105745)) (H (H (L 2589297) (L 5997761) (L 1278257)) (H (L 5703017) (L 5965225) (L 79828257)) (H (L 72828265) (L 77285801) (L 1212706)))) 449 1152 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece357 : Tally (H (L 62558769) (H (L 5997761) (L 1278257) (L 2589297)) (H (L 5965225) (L 77023593) (L 5703017))) 1025 2304 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece358 : Tally (H (H (T (L 45847897) (H (L 458938) (L 721065) (T (L 45847897) (H (L 1016049) (L 950497) (L 92002225))))) (L 5703017) (L 5965225)) (H (L 1212706) (L 76032785) (L 80319377)) (H (L 2589297) (L 5997761) (L 1278257))) 2177 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece359 : Tally (T (H (H (L 67995185) (L 98322) (L 77665361)) (H (L 98322) (L 98322) (L 229425)) (H (L 9144497) (L 32769) (L 80678993))) (H (H (L 32769) (L 98322) (L 9144497)) (H (L 70750178) (L 98322) (L 98322)) (L 66724505))) 257 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece360 : Tally (T (H (L 62339945) (H (L 98322) (L 9144497) (L 32769)) (H (L 98322) (L 98322) (L 81078289))) (H (H (L 98322) (H (L 31755641) (L 98322) (L 98322)) (L 98322)) (H (L 98322) (L 229425) (L 98322)) (H (L 32769) (L 98322) (L 9144497)))) 833 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece361 : Tally (T (H (H (L 98322) (L 9144497) (L 32769)) (H (L 98322) (L 98322) (L 42540274)) (H (L 98322) (L 98322) (L 229425))) (H (H (L 98322) (L 229425) (L 98322)) (H (L 32769) (L 98322) (L 9144497)) (H (L 42540274) (L 98322) (L 98322)))) 545 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece362 : Tally (H (H (H (L 31755641) (L 98322) (L 98322)) (L 98322) (L 98322)) (H (L 229425) (L 98322) (L 98322)) (H (L 98322) (L 9144497) (L 32769))) 1121 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece363 : Tally (H (H (L 9144497) (L 32769) (L 98322)) (H (L 98322) (H (L 98322) (L 31755641) (L 98322)) (L 98322)) (H (L 98322) (L 229425) (L 98322))) 2273 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s56 : Tally s56 65 96 50 :=
  (tally_three (a:=65) (s:=96) piece354 (tally_two (a:=161) (s:=288) piece355 (tally_two (a:=449) (s:=576) piece356 (tally_two (a:=1025) (s:=1152) piece357 piece358))) (tally_two (a:=257) (s:=288) (tally_two (a:=257) (s:=576) piece359 piece360) (tally_two (a:=545) (s:=576) piece361 (tally_two (a:=1121) (s:=1152) piece362 piece363))))

private theorem piece364 : Tally (H (T (T (H (L 28052538) (L 4228282) (L 294977)) (H (L 294977) (L 20284810) (L 4228282))) (L 58537935)) (L 25469169) (T (T (H (L 20284810) (L 20284810) (L 20284810)) (H (L 22025466) (L 22025466) (L 16781305))) (T (H (L 16781305) (L 22025466) (L 22025466)) (L 66961361)))) 33 576 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece365 : Tally (T (H (L 61684425) (H (L 15959810) (L 4228282) (L 294977)) (L 5276934)) (H (H (L 426081) (L 43919833) (L 78367409)) (H (L 15959810) (L 15959810) (L 15959810)) (L 15959811))) 321 1152 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece366 : Tally (H (T (H (L 294977) (L 28052538) (L 4228282)) (H (L 4228282) (L 294977) (L 28052538))) (L 59193449) (T (L 64306506) (H (L 426081) (L 43919833) (L 9341153)))) 897 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece367 : Tally (T (T (H (L 524409) (L 1343812) (L 163873)) (H (L 163873) (L 524409) (L 79602033))) (T (H (L 39260089) (L 163873) (L 524409)) (H (L 524409) (L 39260089) (L 163873)))) 129 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece368 : Tally (T (T (H (L 163873) (L 524409) (L 1343812)) (H (L 1343812) (L 163873) (L 524409))) (T (H (L 524409) (L 74878905) (L 163873)) (H (L 163873) (L 524409) (L 1343812)))) 993 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece369 : Tally (L 1933777) 417 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece370 : Tally (L 1704377) 705 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece371 : Tally (L 34185361) 225 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece372 : Tally (L 3998665) 513 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece373 : Tally (T (T (T (H (L 1671569) (L 1606017) (T (H (L 1540465) (L 1474913) (L 25472514)) (H (L 25472514) (L 1540465) (L 1474913)))) (L 65151721)) (L 60143953)) (T (T (L 63192121) (H (L 1606017) (T (L 83251033) (H (L 1474913) (L 3474249) (L 1540465))) (L 1671569))) (L 61350633))) 801 864 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s57 : Tally s57 33 96 54 :=
  (tally_three (a:=33) (s:=96) (tally_two (a:=33) (s:=288) piece364 (tally_two (a:=321) (s:=576) piece365 piece366)) (tally_three (a:=129) (s:=288) (tally_two (a:=129) (s:=864) piece367 piece368) piece369 piece370) (tally_three (a:=225) (s:=288) piece371 piece372 piece373))

private theorem piece374 : Tally (L 3998665) 81 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece375 : Tally (T (L 61782753) (H (L 1606017) (T (H (L 1540465) (L 1474913) (L 48141906)) (H (L 48141906) (L 1540465) (L 1474913))) (L 1671569))) 369 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece376 : Tally (T (H (L 1671569) (L 1606017) (T (H (L 11340490) (L 1540465) (L 1474913)) (L 85381473))) (H (T (H (L 1474913) (L 11340490) (L 1540465)) (H (L 1540465) (L 1474913) (L 11340490))) (L 1671569) (L 1606017))) 2097 3456 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece377 : Tally (T (H (L 1606017) (T (H (L 11340490) (L 1540465) (L 1474913)) (H (L 1474913) (L 48967338) (L 1540465))) (L 1671569)) (H (L 1671569) (L 1606017) (T (H (L 1540465) (L 1474913) (L 48967338)) (H (L 87168594) (L 1540465) (L 1474913))))) 1233 3456 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece378 : Tally (T (H (T (H (L 1540465) (L 1474913) (L 11340490)) (H (L 86906450) (L 1540465) (L 1474913))) (L 1671569) (L 1606017)) (H (L 1606017) (T (H (L 1474913) (L 11340490) (L 1540465)) (H (L 1540465) (L 1474913) (L 11340490))) (L 1671569))) 2961 3456 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece379 : Tally (L 34185361) 657 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece380 : Tally (H (L 51261657) (L 51786074) (T (L 18920417) (T (T (L 63093793) (L 65938137)) (L 36578009)))) 177 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece381 : Tally (L 1704377) 273 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece382 : Tally (T (T (H (L 38315143) (L 163873) (L 524409)) (H (L 524409) (L 38315143) (L 163873))) (T (H (L 163873) (L 74492521) (L 1343812)) (H (L 1343812) (L 163873) (L 524409)))) 561 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece383 : Tally (T (T (H (L 524409) (L 1343812) (L 163873)) (H (L 163873) (L 524409) (L 80760057))) (T (H (L 40314474) (L 163873) (L 524409)) (H (L 524409) (L 40314474) (L 163873)))) 1425 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece384 : Tally (L 1933777) 849 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s58 : Tally s58 81 96 76 :=
  (tally_three (a:=81) (s:=96) (tally_three (a:=81) (s:=288) piece374 (tally_two (a:=369) (s:=864) (tally_two (a:=369) (s:=1728) piece375 piece376) (tally_two (a:=1233) (s:=1728) piece377 piece378)) piece379) piece380 (tally_three (a:=273) (s:=288) piece381 (tally_two (a:=561) (s:=864) piece382 piece383) piece384))

#print axioms tally_s58

end CollatzConjecture.TriplingJoint214PartialCountBinder
