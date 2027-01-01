import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece72 : Tally (H (L 14684633) (L 34447569) (L 4457529)) 72 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece73 : Tally (T (T (T (H (L 294977) (L 73418235) (L 40573985)) (H (L 40573985) (L 294977) (L 79744001))) (L 35529177)) (T (L 57456321) (T (H (L 294977) (L 74958706) (L 78945313)) (L 66797487)))) 168 864 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece74 : Tally (L 33792049) 456 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece75 : Tally (T (T (L 35529177) (T (H (L 70042305) (L 74754690) (L 426081)) (L 66633601))) (L 55555313)) 744 864 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece76 : Tally (H (T (L 53424873) (T (T (H (L 38544569) (L 163873) (L 41258186)) (H (L 41258186) (L 38544569) (L 163873))) (L 60498217))) (L 1933777) (L 1704377)) 264 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s10 : Tally s10 72 96 14 :=
  (tally_three (a:=72) (s:=96) piece72 (tally_three (a:=168) (s:=288) piece73 piece74 piece75) piece76)

theorem tally_s11 : Tally s11 40 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s12 : Tally s12 88 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s13 : Tally s13 136 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s14 : Tally s14 4 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s15 : Tally s15 52 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s16 : Tally s16 100 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece77 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 20 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece78 : Tally (H (L 15142505) (L 15142505) (L 15142505)) 116 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece79 : Tally (T (H (L 38380689) (L 43428193) (T (H (L 589962) (L 22713762) (L 22713762)) (L 85053713))) (H (T (H (L 22713762) (L 589962) (L 22713762)) (L 46607465)) (L 38380689) (L 43428193))) 692 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece80 : Tally (T (H (L 39232865) (L 44149265) (L 2654850)) (H (L 2654850) (L 39232865) (L 44149265))) 1844 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece81 : Tally (L 60832249) 2996 3456 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece82 : Tally (H (L 25297761) (L 25297761) (L 25297761)) 404 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece83 : Tally (L 51359985) 212 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece84 : Tally (T (L 15142505) (T (H (L 3179266) (H (T (L 86364754) (L 87938001)) (L 3179267) (L 3179266)) (L 9275601)) (H (L 9275601) (L 3179266) (H (L 3179266) (T (L 46607465) (L 88508193)) (L 3179267))))) 500 1728 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece85 : Tally (T (T (H (L 38769537) (L 3179266) (L 3179266)) (H (L 3179266) (L 38769537) (L 3179266))) (T (H (L 9275601) (L 44870337) (H (T (L 47656298) (L 45820841)) (L 3179267) (L 3179266))) (H (H (L 3179267) (L 3179266) (T (L 87446361) (L 47656298))) (L 9275601) (L 44870337)))) 1364 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece86 : Tally (T (T (L 56931905) (T (H (L 39724505) (L 32769) (L 42307665)) (H (L 42307665) (L 39724505) (L 32769)))) (T (L 15142505) (T (H (L 3179266) (L 3179266) (L 32769)) (H (L 32769) (L 3179266) (L 3179266))))) 788 864 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s17 : Tally s17 20 96 47 :=
  (tally_three (a:=20) (s:=96) piece77 (tally_two (a:=116) (s:=288) (tally_two (a:=116) (s:=576) piece78 (tally_three (a:=692) (s:=1152) piece79 piece80 piece81)) piece82) (tally_three (a:=212) (s:=288) piece83 (tally_two (a:=500) (s:=864) piece84 piece85) piece86))

private theorem piece87 : Tally (H (L 67747985) (L 20648873) (T (H (L 7964563) (L 3310369) (L 22648209)) (H (L 22648209) (L 7964563) (L 3310369)))) 68 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece88 : Tally (H (T (H (L 22648209) (L 7964563) (L 88167433)) (H (L 3310369) (L 22648209) (L 7964563))) (T (H (L 86463085) (T (H (T (L 92133330) (L 92461089)) (L 9898345) (L 11701025)) (H (L 11701025) (T (L 92395537) (L 92704737)) (L 9898345))) (L 14192001)) (L 84824281)) (L 20648873)) 3524 6912 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece89 : Tally (T (H (L 20648873) (T (L 17600706) (L 46345257)) (T (L 46345257) (L 17600706))) (H (L 71943313) (L 20648873) (T (H (L 4326426) (L 7964563) (L 3310369)) (L 85763073)))) 1796 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece90 : Tally (L 54080393) 644 1728 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece91 : Tally (H (T (H (L 9636138) (L 9636140) (L 6948507)) (H (L 6948507) (L 9636138) (L 9636140))) (L 32769) (T (H (L 18092345) (L 14355881) (L 11274937)) (L 85184817))) 1220 6912 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece92 : Tally (H (T (H (L 11274937) (L 18092345) (L 14355881)) (H (L 14355881) (L 11274937) (L 18092345))) (L 76204194) (L 32769)) 4676 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece93 : Tally (T (H (L 32769) (L 75089809) (T (H (L 9636138) (L 9636140) (L 6948507)) (H (L 6948507) (L 9636138) (L 9636140)))) (H (T (L 46148601) (L 17600706)) (L 32769) (T (L 46148601) (H (L 17600707) (L 11274937) (L 17600708))))) 2948 3456 15 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece94 : Tally (H (H (L 32769) (L 30711106) (L 30711106)) (H (L 70193121) (L 9275607) (L 30711106)) (L 65748649)) 356 2304 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece95 : Tally (H (H (T (H (L 2982610) (L 3048164) (L 4818065)) (H (L 4818065) (L 2982610) (L 3048164))) (L 4162545) (L 229425)) (H (L 70913337) (L 32769) (L 79794241)) (H (T (H (L 7964563) (L 3310369) (L 4326426)) (L 84234313)) (L 77205361) (L 9275603))) 1508 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece96 : Tally (H (T (H (L 3310369) (L 4326426) (L 7964563)) (H (L 7964563) (L 3310369) (L 4326426))) (T (H (L 86299201) (T (L 31655713) (L 49360650)) (T (L 49360650) (L 31655713))) (L 31655713)) (L 9275603)) 932 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece97 : Tally (H (L 4162545) (L 229425) (T (H (L 2982610) (L 3048164) (L 4818065)) (H (L 4818065) (L 2982610) (L 3048164)))) 3236 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece98 : Tally (H (L 32769) (T (H (L 11274937) (L 18092345) (L 14355881)) (L 84975049)) (T (H (L 32478489) (L 6948507) (L 32478489)) (H (T (L 32478489) (H (L 24024801) (L 23959249) (L 24155905))) (L 18157897) (L 6948507)))) 5540 6912 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece99 : Tally (H (H (T (L 22451554) (L 83828049)) (T (L 82939193) (L 22451554)) (L 32769)) (H (L 9275607) (T (L 22451554) (H (L 3310369) (L 4326426) (L 7964563))) (T (L 83434481) (L 85742010))) (H (T (L 22451554) (H (L 3048164) (L 4818065) (L 2982610))) (L 4162545) (L 229425))) 2084 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece100 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 164 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece101 : Tally (T (H (L 68035657) (L 43100433) (L 40666209)) (H (L 40666209) (T (H (L 589962) (L 48574025) (L 48115161)) (H (L 48115161) (L 589962) (L 48574025))) (L 43100433))) 260 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece102 : Tally (L 25988129) 1412 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece103 : Tally (T (L 63734049) (H (T (H (L 9767241) (L 31727162) (L 31727164)) (H (L 11438817) (L 9767241) (L 88822953))) (T (H (T (L 89380145) (L 90133994)) (L 87675793) (L 88246521)) (L 31727162)) (L 81513907))) 2564 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece104 : Tally (H (L 26248033) (L 26248033) (L 26248033)) 836 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece105 : Tally (L 25988129) 548 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece106 : Tally (T (H (L 28777322) (L 28777322) (L 28777322)) (L 65997705)) 1700 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece107 : Tally (T (H (L 82652065) (L 83405881) (L 84693177)) (H (H (L 22840161) (L 6194658) (L 22840161)) (H (L 22840161) (L 589962) (L 17964753)) (H (L 721065) (L 22840161) (L 458938)))) 2852 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece108 : Tally (L 72914209) 6308 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece109 : Tally (T (H (L 17964753) (L 819394) (L 589962)) (H (L 589962) (L 17964753) (L 819394))) 13220 20736 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece110 : Tally (H (L 6194658) (T (H (L 3933113) (L 3867561) (L 3802010)) (H (L 3802010) (L 3933113) (L 3867561))) (T (H (L 91117274) (L 91477809) (L 91772793)) (L 48344593))) 20132 41472 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece111 : Tally (H (L 48344593) (L 6194658) (T (H (L 3867561) (L 3802010) (L 3933113)) (H (L 3933113) (L 3867561) (L 3802010)))) 40868 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece112 : Tally (H (T (L 37004097) (H (L 71509841) (L 76094737) (L 80423841))) (L 25988129) (T (L 37004097) (L 67539601))) 1124 1152 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s18 : Tally s18 68 96 134 :=
  (tally_three (a:=68) (s:=96) (tally_two (a:=68) (s:=288) (tally_three (a:=68) (s:=576) (tally_two (a:=68) (s:=1728) (tally_two (a:=68) (s:=3456) piece87 piece88) piece89) piece90 (tally_two (a:=1220) (s:=1728) (tally_two (a:=1220) (s:=3456) piece91 piece92) piece93)) (tally_two (a:=356) (s:=576) (tally_two (a:=356) (s:=1152) piece94 piece95) (tally_two (a:=932) (s:=1152) (tally_three (a:=932) (s:=2304) piece96 piece97 piece98) piece99))) piece100 (tally_two (a:=260) (s:=288) (tally_two (a:=260) (s:=576) (tally_three (a:=260) (s:=1152) piece101 piece102 piece103) piece104) (tally_two (a:=548) (s:=576) (tally_three (a:=548) (s:=1152) piece105 piece106 (tally_two (a:=2852) (s:=3456) piece107 (tally_three (a:=6308) (s:=6912) piece108 piece109 (tally_two (a:=20132) (s:=20736) piece110 piece111)))) piece112)))

private theorem piece113 : Tally (H (L 50960177) (L 4457529) (T (T (T (H (H (L 17469602) (L 1474913) (L 17469602)) (L 1671569) (L 1606017)) (H (L 1606017) (L 75770633) (L 1671569))) (T (H (L 1671569) (L 1606017) (T (L 83307273) (L 31445377))) (L 66390441))) (T (L 58034601) (T (L 15503041) (L 15798025))))) 36 288 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece114 : Tally (T (H (L 15503041) (L 15503041) (L 15503041)) (H (L 15798025) (L 15798025) (L 15798025))) 132 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece115 : Tally (T (H (H (L 68534609) (L 294977) (L 17008010)) (H (L 426081) (L 4752513) (H (L 3605090) (L 17008010) (L 17008010))) (H (L 17008010) (L 7636801) (L 17008010))) (H (H (L 15929129) (L 15929129) (L 15929129)) (L 15929129) (L 15929129))) 708 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece116 : Tally (T (L 61979409) (H (T (H (L 5276932) (L 3605092) (L 3605090)) (L 84004881)) (L 426081) (L 4752513))) 420 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece117 : Tally (L 58210169) 1572 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece118 : Tally (T (H (L 40011146) (L 7636801) (L 40011146)) (H (T (L 31435761) (H (L 86987498) (L 32278322) (L 88888506))) (T (H (L 32278322) (L 9832793) (L 32278322)) (L 31435761)) (L 7636801))) 2724 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece119 : Tally (H (H (L 13207346) (L 13207346) (L 7636801)) (H (L 13207347) (L 294977) (L 13207346)) (H (L 426081) (L 4752513) (H (L 13207346) (L 3605090) (L 13207346)))) 996 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece120 : Tally (H (H (L 4752513) (L 74368737) (L 426081)) (L 65355337) (H (H (L 1147154) (L 17469604) (L 17469602)) (L 17469602) (L 294977))) 2148 2304 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece121 : Tally (L 1933777) 228 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece122 : Tally (L 1704377) 516 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece123 : Tally (T (T (H (L 1343812) (L 163873) (L 29861665)) (H (L 29861665) (L 75928713) (L 163873))) (T (H (L 163873) (L 17204626) (L 1343812)) (H (L 72598833) (L 163873) (L 17204626)))) 804 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece124 : Tally (T (T (L 15503041) (L 15798025)) (T (H (L 40408201) (L 163873) (L 17204626)) (H (L 17204626) (L 40408201) (L 163873)))) 1668 1728 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s19 : Tally s19 36 96 44 :=
  (tally_three (a:=36) (s:=96) piece113 (tally_two (a:=132) (s:=288) (tally_two (a:=132) (s:=576) piece114 piece115) (tally_two (a:=420) (s:=576) (tally_three (a:=420) (s:=1152) piece116 piece117 piece118) (tally_two (a:=996) (s:=1152) piece119 piece120))) (tally_three (a:=228) (s:=288) piece121 piece122 (tally_two (a:=804) (s:=864) piece123 piece124)))

private theorem piece125 : Tally (H (L 1704377) (T (T (L 56538593) (T (H (L 39456697) (L 163873) (L 78826273)) (H (L 72172746) (L 39456697) (L 163873)))) (T (T (L 62798810) (H (L 41461634) (L 163873) (L 29871305))) (T (L 64109849) (H (L 163873) (L 17204626) (L 41461634))))) (L 1933777)) 84 288 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece126 : Tally (H (T (L 53293769) (T (L 57483817) (T (L 63978745) (L 66863033)))) (L 51851625) (L 4457529)) 180 288 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece127 : Tally (T (H (T (L 45820841) (H (L 17731810) (L 1147154) (L 1147154))) (L 4237602) (L 294977)) (H (L 294977) (T (H (L 1147154) (L 17731810) (L 1147154)) (H (L 1147154) (L 1147154) (L 17731810))) (L 4237602))) 276 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece128 : Tally (T (H (L 39396746) (L 294977) (L 39396746)) (H (T (H (L 17731810) (L 1147154) (L 1147154)) (H (L 1147154) (L 17731810) (L 1147154))) (L 76859713) (L 294977))) 2004 3456 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece129 : Tally (T (L 57516609) (T (H (L 21202690) (L 21202691) (L 294977)) (H (L 294977) (L 21202690) (L 21202691)))) 1140 1728 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece130 : Tally (L 52179385) 564 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece131 : Tally (T (L 56997457) (T (H (L 13634809) (L 426081) (L 42444913)) (H (L 42444913) (L 13634809) (L 426081)))) 852 1728 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece132 : Tally (T (T (H (L 426081) (L 21599377) (L 13634809)) (H (L 13634809) (L 426081) (L 21599377))) (T (H (L 21599377) (L 13634809) (L 426081)) (H (L 426081) (L 21599377) (L 13634809)))) 1716 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s20 : Tally s20 84 96 44 :=
  (tally_three (a:=84) (s:=96) piece125 piece126 (tally_three (a:=276) (s:=288) (tally_two (a:=276) (s:=864) (tally_two (a:=276) (s:=1728) piece127 piece128) piece129) piece130 (tally_two (a:=852) (s:=864) piece131 piece132)))

private theorem piece133 : Tally (H (L 1933777) (L 1704377) (T (T (T (L 26712433) (L 26712433)) (L 26712433)) (T (T (H (L 20483275) (L 163873) (L 20483274)) (H (L 20483274) (L 20483275) (L 163873))) (L 61225561)))) 12 288 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece134 : Tally (L 4457529) 108 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece135 : Tally (T (T (L 19665593) (H (T (L 19665593) (H (L 1540465) (L 1474913) (L 3474249))) (L 1671569) (L 1606017))) (T (L 19665599) (H (L 1671569) (L 1606017) (L 81218921)))) 396 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece136 : Tally (T (H (T (H (L 1540465) (L 1474913) (L 3474249)) (L 19665593)) (L 1671569) (L 1606017)) (H (L 1606017) (L 76368073) (L 1671569))) 1260 3456 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece137 : Tally (T (H (L 1671569) (L 1606017) (T (H (L 1540465) (L 1474913) (L 3474249)) (L 31632506))) (H (T (L 17535154) (H (L 1474913) (L 3474249) (L 1540465))) (L 1671569) (L 1606017))) 2988 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece138 : Tally (L 52401969) 684 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece139 : Tally (H (T (H (L 67977417) (L 73440537) (L 426081)) (L 5276934)) (T (L 62962695) (H (H (L 31169970) (L 1147154) (L 31169970)) (L 31169970) (L 294977))) (L 60072577)) 204 1152 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece140 : Tally (H (L 38453633) (L 7636801) (L 41002769)) 780 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece141 : Tally (L 294977) 3084 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece142 : Tally (T (H (L 1147154) (L 1147154) (H (T (L 46749385) (L 91576143)) (L 1147154) (L 1147154))) (H (H (L 1147154) (L 1147154) (T (L 50016169) (H (L 1147154) (L 1147155) (T (L 50016169) (L 93051058))))) (L 1147154) (L 1147154))) 9996 20736 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece143 : Tally (H (L 1147154) (L 1147154) (L 6817401)) 16908 20736 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece144 : Tally (H (L 38454457) (T (H (L 3605092) (L 3605090) (L 5276932)) (H (L 5276932) (L 3605092) (L 3605090))) (L 426081)) 5388 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece145 : Tally (H (H (T (L 82628289) (H (L 3605090) (L 5276932) (L 3605092))) (L 426081) (L 4752513)) (H (L 41002769) (T (L 83152705) (L 84955385)) (L 7636801)) (H (H (L 1147154) (L 6817401) (L 1147154)) (L 294977) (T (H (L 1147154) (L 87774122) (L 1147154)) (L 46748121)))) 1932 2304 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece146 : Tally (H (H (L 294977) (T (H (L 47033554) (L 1147154) (L 1147154)) (H (L 1147154) (L 47033554) (L 1147154))) (T (H (L 1147154) (L 1147154) (L 6817401)) (H (L 6817401) (L 1147154) (L 1147154)))) (H (L 4752513) (L 74984105) (L 426081)) (L 10239721)) 492 2304 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece147 : Tally (H (L 63117113) (H (L 71058362) (L 294977) (T (H (L 1147154) (L 1147154) (L 88396866)) (L 85676457))) (H (L 426081) (L 4752513) (L 81800049))) 1644 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece148 : Tally (H (H (L 426081) (L 4752513) (T (L 83274409) (L 85119265))) (H (T (L 17535155) (L 46541913)) (L 7636801) (T (L 17535155) (L 46541913))) (H (L 294977) (T (L 17535154) (H (L 1147154) (L 1147154) (L 89019610))) (T (H (L 6817401) (L 1147154) (L 1147154)) (L 17535154)))) 1068 2304 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece149 : Tally (H (H (H (L 1147154) (L 31006090) (L 31006090)) (L 31006090) (L 294977)) (H (T (H (L 3605092) (L 3605090) (L 5276932)) (L 31632506)) (L 426081) (L 4752513)) (L 67387449)) 2220 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s21 : Tally s21 12 96 106 :=
  (tally_three (a:=12) (s:=96) piece133 (tally_three (a:=108) (s:=288) piece134 (tally_two (a:=396) (s:=864) piece135 (tally_two (a:=1260) (s:=1728) piece136 piece137)) piece138) (tally_two (a:=204) (s:=288) (tally_two (a:=204) (s:=576) piece139 (tally_two (a:=780) (s:=1152) (tally_three (a:=780) (s:=2304) piece140 (tally_three (a:=3084) (s:=6912) piece141 piece142 piece143) piece144) piece145)) (tally_two (a:=492) (s:=576) (tally_two (a:=492) (s:=1152) piece146 piece147) (tally_two (a:=1068) (s:=1152) piece148 piece149))))

#print axioms tally_s21

end CollatzConjecture.TriplingJoint214PartialCountBinder
