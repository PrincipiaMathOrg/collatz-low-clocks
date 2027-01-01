import Collatz.Community.Ledger.WalletClockFailureTimes
import Collatz.Community.Ledger.WalletChartSlopeEquality
import Collatz.Community.Ledger.WalletFarClockGap

/-! The first feasible normalized discrepancy time and the spacing of distinct
ones on the two physical rows and the designated K24 chart. -/
namespace CollatzConjecture.WalletInvoiceGap
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem left_margin : WalletFarClockBox.Above 58883794651 93328606422 100000000001 100000000000 := by
  have v0 := WalletFarClockBox.origin
  have v1 : WalletFarClockBox.Bounds 1 0 3 3 := WalletFarClockBox.step (b:=1) (s:=0) (l':=3) (u':=3) v0 (by decide +kernel) (by decide +kernel)
  have v2 : WalletFarClockBox.Bounds 3 0 27 27 := WalletFarClockBox.step (b:=1) (s:=0) (l':=27) (u':=27) v1 (by decide +kernel) (by decide +kernel)
  have v3 : WalletFarClockBox.Bounds 6 0 729 729 := WalletFarClockBox.step (b:=0) (s:=0) (l':=729) (u':=729) v2 (by decide +kernel) (by decide +kernel)
  have v4 : WalletFarClockBox.Bounds 13 0 1594323 1594323 := WalletFarClockBox.step (b:=1) (s:=0) (l':=1594323) (u':=1594323) v3 (by decide +kernel) (by decide +kernel)
  have v5 : WalletFarClockBox.Bounds 27 0 7625597484987 7625597484987 := WalletFarClockBox.step (b:=1) (s:=0) (l':=7625597484987) (u':=7625597484987) v4 (by decide +kernel) (by decide +kernel)
  have v6 : WalletFarClockBox.Bounds 54 0 58149737003040059690390169 58149737003040059690390169 := WalletFarClockBox.step (b:=0) (s:=0) (l':=58149737003040059690390169) (u':=58149737003040059690390169) v5 (by decide +kernel) (by decide +kernel)
  have v7 : WalletFarClockBox.Bounds 109 69 17184902149998078935150587521865 17184902149998078935150587521866 := WalletFarClockBox.step (b:=1) (s:=69) (l':=17184902149998078935150587521865) (u':=17184902149998078935150587521866) v6 (by decide +kernel) (by decide +kernel)
  have v8 : WalletFarClockBox.Bounds 219 244 10920331989985992273831788072821 10920331989985992273831788072824 := WalletFarClockBox.step (b:=1) (s:=106) (l':=10920331989985992273831788072821) (u':=10920331989985992273831788072824) v7 (by decide +kernel) (by decide +kernel)
  have v9 : WalletFarClockBox.Bounds 438 591 11759317862315614160344158991185 11759317862315614160344158991192 := WalletFarClockBox.step (b:=0) (s:=103) (l':=11759317862315614160344158991185) (u':=11759317862315614160344158991192) v8 (by decide +kernel) (by decide +kernel)
  have v10 : WalletFarClockBox.Bounds 877 1287 10226710678553598550081313811797 10226710678553598550081313811811 := WalletFarClockBox.step (b:=1) (s:=105) (l':=10226710678553598550081313811797) (u':=10226710678553598550081313811811) v9 (by decide +kernel) (by decide +kernel)
  have v11 : WalletFarClockBox.Bounds 1754 2677 10312937500681623120712685578499 10312937500681623120712685578528 := WalletFarClockBox.step (b:=0) (s:=103) (l':=10312937500681623120712685578499) (u':=10312937500681623120712685578528) v10 (by decide +kernel) (by decide +kernel)
  have v12 : WalletFarClockBox.Bounds 3509 5458 15731367520624876856489125325413 15731367520624876856489125325503 := WalletFarClockBox.step (b:=1) (s:=104) (l':=15731367520624876856489125325413) (u':=15731367520624876856489125325503) v11 (by decide +kernel) (by decide +kernel)
  have v13 : WalletFarClockBox.Bounds 7019 11021 18302257638886412940882513430883 18302257638886412940882513431093 := WalletFarClockBox.step (b:=1) (s:=105) (l':=18302257638886412940882513430883) (u':=18302257638886412940882513431093) v12 (by decide +kernel) (by decide +kernel)
  have v14 : WalletFarClockBox.Bounds 14038 22146 16515425988629435945253559599176 16515425988629435945253559599556 := WalletFarClockBox.step (b:=0) (s:=104) (l':=16515425988629435945253559599176) (u':=16515425988629435945253559599556) v13 (by decide +kernel) (by decide +kernel)
  have v15 : WalletFarClockBox.Bounds 28077 44397 20172107327187741283228947390723 20172107327187741283228947391652 := WalletFarClockBox.step (b:=1) (s:=105) (l':=20172107327187741283228947390723) (u':=20172107327187741283228947391652) v14 (by decide +kernel) (by decide +kernel)
  have v16 : WalletFarClockBox.Bounds 56155 88900 15046803682523996147226388725190 15046803682523996147226388726577 := WalletFarClockBox.step (b:=1) (s:=106) (l':=15046803682523996147226388725190) (u':=15046803682523996147226388726577) v15 (by decide +kernel) (by decide +kernel)
  have v17 : WalletFarClockBox.Bounds 112311 177905 16744038712712064853186522979664 16744038712712064853186522982752 := WalletFarClockBox.step (b:=1) (s:=105) (l':=16744038712712064853186522979664) (u':=16744038712712064853186522982752) v16 (by decide +kernel) (by decide +kernel)
  have v18 : WalletFarClockBox.Bounds 224623 355916 10367216145351022288424158803551 10367216145351022288424158807376 := WalletFarClockBox.step (b:=1) (s:=106) (l':=10367216145351022288424158803551) (u':=10367216145351022288424158807376) v17 (by decide +kernel) (by decide +kernel)
  have v19 : WalletFarClockBox.Bounds 449247 711936 15897396715389707605888187506686 15897396715389707605888187518418 := WalletFarClockBox.step (b:=1) (s:=104) (l':=15897396715389707605888187506686) (u':=15897396715389707605888187518418) v18 (by decide +kernel) (by decide +kernel)
  have v20 : WalletFarClockBox.Bounds 898495 1423977 18690621129230779744034177979119 18690621129230779744034178006706 := WalletFarClockBox.step (b:=1) (s:=105) (l':=18690621129230779744034177979119) (u':=18690621129230779744034178006706) v19 (by decide +kernel) (by decide +kernel)
  have v21 : WalletFarClockBox.Bounds 1796990 2848058 17223758173858819015682146972423 17223758173858819015682147023268 := WalletFarClockBox.step (b:=0) (s:=104) (l':=17223758173858819015682146972423) (u':=17223758173858819015682147023268) v20 (by decide +kernel) (by decide +kernel)
  have v22 : WalletFarClockBox.Bounds 3593981 5696222 10969770780273482520154929286951 10969770780273482520154929351718 := WalletFarClockBox.step (b:=1) (s:=106) (l':=10969770780273482520154929286951) (u':=10969770780273482520154929351718) v21 (by decide +kernel) (by decide +kernel)
  have v23 : WalletFarClockBox.Bounds 7187963 11392548 17799049519748847091876243954518 17799049519748847091876244164695 := WalletFarClockBox.step (b:=1) (s:=104) (l':=17799049519748847091876243954518) (u':=17799049519748847091876244164695) v22 (by decide +kernel) (by decide +kernel)
  have v24 : WalletFarClockBox.Bounds 14375926 22785200 15619749822498086511684390739449 15619749822498086511684391108337 := WalletFarClockBox.step (b:=0) (s:=104) (l':=15619749822498086511684390739449) (u':=15619749822498086511684391108337) v23 (by decide +kernel) (by decide +kernel)
  have v25 : WalletFarClockBox.Bounds 28751852 45570504 12028974332196858665618798552915 12028974332196858665618799121087 := WalletFarClockBox.step (b:=0) (s:=104) (l':=12028974332196858665618798552915) (u':=12028974332196858665618799121087) v24 (by decide +kernel) (by decide +kernel)
  have v26 : WalletFarClockBox.Bounds 57503705 91141113 10701111922515328698052744702937 10701111922515328698052745713843 := WalletFarClockBox.step (b:=1) (s:=105) (l':=10701111922515328698052744702937) (u':=10701111922515328698052745713843) v25 (by decide +kernel) (by decide +kernel)
  have v27 : WalletFarClockBox.Bounds 115007411 182282330 16937898200850234323036663167004 16937898200850234323036666367163 := WalletFarClockBox.step (b:=1) (s:=104) (l':=16937898200850234323036663167004) (u':=16937898200850234323036666367163) v26 (by decide +kernel) (by decide +kernel)
  have v28 : WalletFarClockBox.Bounds 230014822 364564764 14144887174091639421210755720693 14144887174091639421210761065618 := WalletFarClockBox.step (b:=0) (s:=104) (l':=14144887174091639421210755720693) (u':=14144887174091639421210761065618) v27 (by decide +kernel) (by decide +kernel)
  have v29 : WalletFarClockBox.Bounds 460029645 729129633 14796898180068301735946042461818 14796898180068301735946053644420 := WalletFarClockBox.step (b:=1) (s:=105) (l':=14796898180068301735946042461818) (u':=14796898180068301735946053644420) v28 (by decide +kernel) (by decide +kernel)
  have v30 : WalletFarClockBox.Bounds 920059291 1458259371 16192469240332932093104959404142 16192469240332932093104983878724 := WalletFarClockBox.step (b:=1) (s:=105) (l':=16192469240332932093104959404142) (u':=16192469240332932093104983878724) v29 (by decide +kernel) (by decide +kernel)
  have v31 : WalletFarClockBox.Bounds 1840118582 2916518846 12927263832198816059543988664674 12927263832198816059544027743258 := WalletFarClockBox.step (b:=0) (s:=104) (l':=12927263832198816059543988664674) (u':=12927263832198816059544027743258) v30 (by decide +kernel) (by decide +kernel)
  have v32 : WalletFarClockBox.Bounds 3680237165 5833037797 12359045605497596695687466989963 12359045605497596695687541711731 := WalletFarClockBox.step (b:=1) (s:=105) (l':=12359045605497596695687466989963) (u':=12359045605497596695687541711731) v31 (by decide +kernel) (by decide +kernel)
  have v33 : WalletFarClockBox.Bounds 7360474331 11666075699 11296439471220584702598699224141 11296439471220584702598835818820 := WalletFarClockBox.step (b:=1) (s:=105) (l':=11296439471220584702598699224141) (u':=11296439471220584702598835818820) v32 (by decide +kernel) (by decide +kernel)
  have v34 : WalletFarClockBox.Bounds 14720948662 23332151501 12583272621017911115452474080363 12583272621017911115452778390070 := WalletFarClockBox.step (b:=0) (s:=103) (l':=12583272621017911115452474080363) (u':=12583272621017911115452778390070) v33 (by decide +kernel) (by decide +kernel)
  have v35 : WalletFarClockBox.Bounds 29441897325 46664303107 11710054644568818667342979087728 11710054644568818667343545471913 := WalletFarClockBox.step (b:=1) (s:=105) (l':=11710054644568818667342979087728) (u':=11710054644568818667343545471913) v34 (by decide +kernel) (by decide +kernel)
  have v36 : WalletFarClockBox.Bounds 58883794651 93328606319 10141204801975269521095808520578 10141204801975269521096789526764 := WalletFarClockBox.step (b:=1) (s:=105) (l':=10141204801975269521095808520578) (u':=10141204801975269521096789526764) v35 (by decide +kernel) (by decide +kernel)
  exact WalletFarClockBox.above (p:=93328606422) (a:=100000000001) (b:=100000000000) v36 (by decide) (by decide +kernel)

theorem right_margin : WalletFarClockBox.Below 6586818670 10439860591 100000000000 100000000001 := by
  have v0 := WalletFarClockBox.origin
  have v1 : WalletFarClockBox.Bounds 1 0 3 3 := WalletFarClockBox.step (b:=1) (s:=0) (l':=3) (u':=3) v0 (by decide +kernel) (by decide +kernel)
  have v2 : WalletFarClockBox.Bounds 3 0 27 27 := WalletFarClockBox.step (b:=1) (s:=0) (l':=27) (u':=27) v1 (by decide +kernel) (by decide +kernel)
  have v3 : WalletFarClockBox.Bounds 6 0 729 729 := WalletFarClockBox.step (b:=0) (s:=0) (l':=729) (u':=729) v2 (by decide +kernel) (by decide +kernel)
  have v4 : WalletFarClockBox.Bounds 12 0 531441 531441 := WalletFarClockBox.step (b:=0) (s:=0) (l':=531441) (u':=531441) v3 (by decide +kernel) (by decide +kernel)
  have v5 : WalletFarClockBox.Bounds 24 0 282429536481 282429536481 := WalletFarClockBox.step (b:=0) (s:=0) (l':=282429536481) (u':=282429536481) v4 (by decide +kernel) (by decide +kernel)
  have v6 : WalletFarClockBox.Bounds 49 0 239299329230617529590083 239299329230617529590083 := WalletFarClockBox.step (b:=1) (s:=0) (l':=239299329230617529590083) (u':=239299329230617529590083) v5 (by decide +kernel) (by decide +kernel)
  have v7 : WalletFarClockBox.Bounds 98 52 12715199775353509809299947544502 12715199775353509809299947544503 := WalletFarClockBox.step (b:=0) (s:=52) (l':=12715199775353509809299947544502) (u':=12715199775353509809299947544503) v6 (by decide +kernel) (by decide +kernel)
  have v8 : WalletFarClockBox.Bounds 196 207 15942514571645524982214531187843 15942514571645524982214531187847 := WalletFarClockBox.step (b:=0) (s:=103) (l':=15942514571645524982214531187843) (u':=15942514571645524982214531187847) v7 (by decide +kernel) (by decide +kernel)
  have v9 : WalletFarClockBox.Bounds 392 518 12531241397539369943720992814984 12531241397539369943720992814991 := WalletFarClockBox.step (b:=0) (s:=104) (l':=12531241397539369943720992814984) (u':=12531241397539369943720992814991) v8 (by decide +kernel) (by decide +kernel)
  have v10 : WalletFarClockBox.Bounds 785 1141 11613413842243790031058110513582 11613413842243790031058110513596 := WalletFarClockBox.step (b:=1) (s:=105) (l':=11613413842243790031058110513582) (u':=11613413842243790031058110513596) v9 (by decide +kernel) (by decide +kernel)
  have v11 : WalletFarClockBox.Bounds 1570 2385 13299344970031298220508840064817 13299344970031298220508840064850 := WalletFarClockBox.step (b:=0) (s:=103) (l':=13299344970031298220508840064817) (u':=13299344970031298220508840064850) v10 (by decide +kernel) (by decide +kernel)
  have v12 : WalletFarClockBox.Bounds 3140 4873 17440982613826360392134610409969 17440982613826360392134610410056 := WalletFarClockBox.step (b:=0) (s:=103) (l':=17440982613826360392134610409969) (u':=17440982613826360392134610410056) v11 (by decide +kernel) (by decide +kernel)
  have v13 : WalletFarClockBox.Bounds 6281 9852 11248215096729446893887581548774 11248215096729446893887581548887 := WalletFarClockBox.step (b:=1) (s:=106) (l':=11248215096729446893887581548774) (u':=11248215096729446893887581548887) v12 (by decide +kernel) (by decide +kernel)
  have v14 : WalletFarClockBox.Bounds 12563 19808 18714099360193327221165465294372 18714099360193327221165465294749 := WalletFarClockBox.step (b:=1) (s:=104) (l':=18714099360193327221165465294372) (u':=18714099360193327221165465294749) v13 (by decide +kernel) (by decide +kernel)
  have v15 : WalletFarClockBox.Bounds 25126 39720 17267056612451742386244431119512 17267056612451742386244431120209 := WalletFarClockBox.step (b:=0) (s:=104) (l':=17267056612451742386244431119512) (u':=17267056612451742386244431120209) v14 (by decide +kernel) (by decide +kernel)
  have v16 : WalletFarClockBox.Bounds 50253 79546 11024993450627801069369351732853 11024993450627801069369351733744 := WalletFarClockBox.step (b:=1) (s:=106) (l':=11024993450627801069369351732853) (u':=11024993450627801069369351733744) v15 (by decide +kernel) (by decide +kernel)
  have v17 : WalletFarClockBox.Bounds 100506 159195 11985802768178176139178617308842 11985802768178176139178617310780 := WalletFarClockBox.step (b:=0) (s:=103) (l':=11985802768178176139178617308842) (u':=11985802768178176139178617310780) v16 (by decide +kernel) (by decide +kernel)
  have v18 : WalletFarClockBox.Bounds 201013 318495 10624437934519599640960561640845 10624437934519599640960561644282 := WalletFarClockBox.step (b:=1) (s:=105) (l':=10624437934519599640960561640845) (u':=10624437934519599640960561644282) v17 (by decide +kernel) (by decide +kernel)
  have v19 : WalletFarClockBox.Bounds 402027 637094 16696046026622439989182340216795 16696046026622439989182340227598 := WalletFarClockBox.step (b:=1) (s:=104) (l':=16696046026622439989182340216795) (u':=16696046026622439989182340227598) v18 (by decide +kernel) (by decide +kernel)
  have v20 : WalletFarClockBox.Bounds 804055 1274294 10307871144396979162532727868197 10307871144396979162532727881537 := WalletFarClockBox.step (b:=1) (s:=106) (l':=10307871144396979162532727868197) (u':=10307871144396979162532727881537) v19 (by decide +kernel) (by decide +kernel)
  have v21 : WalletFarClockBox.Bounds 1608110 2548691 10477276576680722229901936923279 10477276576680722229901936950399 := WalletFarClockBox.step (b:=0) (s:=103) (l':=10477276576680722229901936923279) (u':=10477276576680722229901936950399) v20 (by decide +kernel) (by decide +kernel)
  have v22 : WalletFarClockBox.Bounds 3216220 5097485 10824485513249745939762669413716 10824485513249745939762669469754 := WalletFarClockBox.step (b:=0) (s:=103) (l':=10824485513249745939762669413716) (u':=10824485513249745939762669469754) v21 (by decide +kernel) (by decide +kernel)
  have v23 : WalletFarClockBox.Bounds 6432440 10195073 11553803410563040269497227484679 11553803410563040269497227604307 := WalletFarClockBox.step (b:=0) (s:=103) (l':=11553803410563040269497227484679) (u':=11553803410563040269497227604307) v22 (by decide +kernel) (by decide +kernel)
  have v24 : WalletFarClockBox.Bounds 12864880 20390249 13163167085029617714331780591124 13163167085029617714331780863707 := WalletFarClockBox.step (b:=0) (s:=103) (l':=13163167085029617714331780591124) (u':=13163167085029617714331780863707) v23 (by decide +kernel) (by decide +kernel)
  have v25 : WalletFarClockBox.Bounds 25729760 40780601 17085639339145538323548817413645 17085639339145538323548818121266 := WalletFarClockBox.step (b:=0) (s:=103) (l':=17085639339145538323548817413645) (u':=17085639339145538323548818121266) v24 (by decide +kernel) (by decide +kernel)
  have v26 : WalletFarClockBox.Bounds 51459520 81561306 14392721443452168144665172221792 14392721443452168144665173413975 := WalletFarClockBox.step (b:=0) (s:=104) (l':=14392721443452168144665172221792) (u':=14392721443452168144665173413975) v25 (by decide +kernel) (by decide +kernel)
  have v27 : WalletFarClockBox.Bounds 102919041 163122717 15319957139967647603583508928286 15319957139967647603583511466263 := WalletFarClockBox.step (b:=1) (s:=105) (l':=15319957139967647603583508928286) (u':=15319957139967647603583511466263) v26 (by decide +kernel) (by decide +kernel)
  have v28 : WalletFarClockBox.Bounds 205838083 326245539 17357485478070847216605148496372 17357485478070847216605154247420 := WalletFarClockBox.step (b:=1) (s:=105) (l':=17357485478070847216605148496372) (u':=17357485478070847216605154247420) v27 (by decide +kernel) (by decide +kernel)
  have v29 : WalletFarClockBox.Bounds 411676166 652491182 14854364348661862375179583795801 14854364348661862375179593639182 := WalletFarClockBox.step (b:=0) (s:=104) (l':=14854364348661862375179583795801) (u':=14854364348661862375179593639182) v28 (by decide +kernel) (by decide +kernel)
  have v30 : WalletFarClockBox.Bounds 823352333 1304982469 16318485661812347030466256181447 16318485661812347030466277808636 := WalletFarClockBox.step (b:=1) (s:=105) (l':=16318485661812347030466256181447) (u':=16318485661812347030466277808636) v29 (by decide +kernel) (by decide +kernel)
  have v31 : WalletFarClockBox.Bounds 1646704667 2609965043 19693885945891120828491078958100 19693885945891120828491131159439 := WalletFarClockBox.step (b:=1) (s:=105) (l':=19693885945891120828491078958100) (u':=19693885945891120828491131159439) v30 (by decide +kernel) (by decide +kernel)
  have v32 : WalletFarClockBox.Bounds 3293409335 5219930192 14341829369472659751177691845345 14341829369472659751177767875307 := WalletFarClockBox.step (b:=1) (s:=106) (l':=14341829369472659751177691845345) (u':=14341829369472659751177767875307) v31 (by decide +kernel) (by decide +kernel)
  have v33 : WalletFarClockBox.Bounds 6586818670 10439860487 20282409603446349049725132125770 20282409603446349049725347170977 := WalletFarClockBox.step (b:=0) (s:=103) (l':=20282409603446349049725132125770) (u':=20282409603446349049725347170977) v32 (by decide +kernel) (by decide +kernel)
  exact WalletFarClockBox.below (p:=10439860591) (a:=100000000000) (b:=100000000001) v33 (by decide) (by decide +kernel)

#print axioms left_margin
#print axioms right_margin
local notation "A" => Real.log 3
local notation "D" => Real.log 2
noncomputable def width : ℝ := Real.log 100000000001 - Real.log 100000000000

/-- The same exclusion applies to differences of normalized failure clocks,
since both errors are positive and strictly less than width. -/
theorem strip {k l : ℤ} (hl : 0 < l ∨ (-6586818670 < k ∧ (k ≠ 0 ∨ l ≠ 0)))
    (lo : -width < (k:ℝ)*A - l*D)
    (hi : (k:ℝ)*A - l*D < width) :
    65470613321 ≤ k ∧ 103768467013 ≤ l := by
  have w : 0 < width := by
    apply sub_pos.mpr
    apply Real.log_lt_log <;> norm_num
  let x := 58883794651*A - 93328606422*D
  let y := 6586818670*A - 10439860591*D
  have hx : width < x := by
    have h := WalletFarClockGap.log_above left_margin (by decide) (by decide)
    unfold width
    dsimp [x]
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hy : y < -width := by
    have h := WalletFarClockGap.log_below right_margin (by decide) (by decide)
    unfold width
    dsimp [y]
    rw [neg_sub]
    norm_num only [Nat.cast_ofNat] at h
    exact h
  let a := k*10439860591 - l*6586818670
  let b := l*58883794651 - k*93328606422
  have ks : k = a*58883794651 + b*6586818670 := by unfold a b; ring
  have ls : l = a*93328606422 + b*10439860591 := by unfold a b; ring
  have f : (k:ℝ)*A - l*D = a*x + b*y := by
    unfold a b x y
    push_cast
    ring
  rw [f] at lo hi
  clear_value a b
  have ap : 1 ≤ a := by
    by_contra! h
    have a0 : (a:ℝ) ≤ 0 := by exact_mod_cast (show a ≤ 0 by omega)
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by by_cases za : a = 0 <;> by_cases zb : b = 0 <;> omega)
    have i := mul_nonpos_of_nonpos_of_nonneg a0 (w.trans hx).le
    have j := mul_le_mul_of_nonpos_right b1 (by linarith : y ≤ 0)
    linarith
  have bp : 1 ≤ b := by
    by_contra! h
    have b0 : (b:ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast ap
    have i := mul_nonneg_of_nonpos_of_nonpos b0 (by linarith : y ≤ 0)
    have j := mul_le_mul_of_nonneg_right a1 (w.trans hx).le
    linarith
  omega

theorem spacing {k l k' l' : ℤ} (lt : l < l')
    (ha : 0 < (k:ℝ)*A - l*D ∧ (k:ℝ)*A - l*D < width)
    (hb : 0 < (k':ℝ)*A - l'*D ∧ (k':ℝ)*A - l'*D < width) :
    l + 103768467013 ≤ l' := by
  have res := strip (k:=k'-k) (l:=l'-l) (Or.inl (by omega))
    (by push_cast; linarith [ha.1,ha.2,hb.1,hb.2])
    (by push_cast; linarith [ha.1,ha.2,hb.1,hb.2])
  omega

#print axioms strip
#print axioms spacing
end CollatzConjecture.WalletInvoiceGap

namespace CollatzConjecture.WalletInvoiceGap
open WalletChartNaturalPorts (slope owner intercept)
open WalletChartNaturalPrice (W D Match start)
open WalletChartSurplus (chosen factor)
open WalletCriticalSampleCheck (Row S axis)
open WalletChartAllMembers (Funded)
open WalletFarClockPhysical (num den bval common norm_num' norm_den)
open WalletClockFailureTimes (Failure K L err)
open WalletLadderWords (C)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- Compare before shifting by one, and always use the port with the
smaller relative intercept excess. -/
theorem intercept_bound (z : Row) (R : ℕ) :
    100000000000 * S z * owner z (chosen z) R <
      100000000001 * slope z (chosen z) * axis z R := by
  have fixed : 100000000000 * S z * intercept z (chosen z) <
      100000000001 * slope z (chosen z) * WalletCriticalSampleCheck.A z := by
    cases z <;> decide +kernel
  have rem : 0 ≤ slope z (chosen z) * S z * R := Nat.zero_le _
  unfold owner axis
  linear_combination fixed + rem

private theorem close_arm {z arm h j R n g}
    (p : WalletPositiveFareFloor.Path j h ((start arm n:ℤ)+1)
      ((owner z (chosen z) R:ℤ)+1))
    (debt : W*axis z R ≤ 2^g*C n) :
    100000000000 * (W*S z*factor arm*3^h) <
      100000000001 * (2^g*D*slope z (chosen z)*2^j) := by
  have raw := WalletChartSurplus.raw arm n
  have disc : factor arm * C n ≤ D * start arm n := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,mul_comm (factor arm) 2,
      Nat.mul_assoc, Nat.mul_assoc 2] at raw
    omega
  have h0 := WalletChartSurplus.plain p
  simp only [add_sub_cancel_right] at h0
  have traj : 3^h*start arm n ≤ 2^j*owner z (chosen z) R := by exact_mod_cast h0
  have cost : (W * axis z R) * (factor arm * 3^h) ≤
      2^g * D * 2^j * owner z (chosen z) R := by
    calc
      _ ≤ (2^g*C n)*(factor arm*3^h) := Nat.mul_le_mul_right _ debt
      _ = (2^g*3^h)*(factor arm*C n) := by ring
      _ ≤ (2^g*3^h)*(D*start arm n) := Nat.mul_le_mul_left _ disc
      _ = (2^g*D)*(3^h*start arm n) := by ring
      _ ≤ (2^g*D)*(2^j*owner z (chosen z) R) := Nat.mul_le_mul_left _ traj
      _ = _ := by ring
  have pos : 0 < 2^g*D*2^j := by unfold D; positivity
  have a := Nat.mul_le_mul_left (100000000000*S z) cost
  have b := Nat.mul_lt_mul_of_pos_left (intercept_bound z R) pos
  have total : (100000000000*(W*S z*factor arm*3^h))*axis z R <
      (100000000001*(2^g*D*slope z (chosen z)*2^j))*axis z R := by
    linear_combination a+b
  exact Nat.lt_of_mul_lt_mul_right total

theorem close {z b R j h k n g} (p : Match z b R j h k (n:ℕ))
    (fit : Funded z b j h k g) (debt : W*axis z R ≤ 2^g*C n) :
    100000000000 * den z h < 100000000001 * num z b j g := by
  suffices small : 100000000000 * (W*S z*3^19*3^h) <
      100000000001 * (2^g*D*slope z b*2^j) by
    rw [norm_num',norm_den,←Nat.mul_assoc,←Nat.mul_assoc] at small
    exact Nat.lt_of_mul_lt_mul_right small
  by_cases side : b = chosen z
  · subst b
    apply close_arm (arm:=false) (z:=z) (R:=R) _ debt
    rw [show (start false n:ℤ)+1 = 3199029554+3^19*(n:ℤ) by simp [start];ring]
    exact p.1
  have other : (!b) = chosen z := by cases b <;> cases hh : chosen z <;> simp_all
  have hi : WalletPositiveFareFloor.Path j k ((start true n:ℤ)+1)
      ((owner z (chosen z) R:ℤ)+1) := by
    rw [show (start true n:ℤ)+1 = 2332092543642+3^25*(n:ℤ) by simp [start];ring,←other]
    exact p.2
  have rel : slope z b*(3^25*3^k) = slope z (chosen z)*(3^19*3^h) := by
    have eq := WalletChartSlopeEquality.balance p fit debt
    rw [other] at eq
    simpa only [pow_add,WalletChartSlopeEquality.slope_pow,Nat.mul_assoc]
      using congrArg (fun v => (3:ℕ)^v) eq
  have a := close_arm hi debt
  change 100000000000*(W*S z*3^25*3^k) <
      100000000001*(2^g*D*slope z (chosen z)*2^j) at a
  have bnd := Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < (3:ℕ)^19*3^h)
  have total : 100000000000 * (W*S z*3^19*3^h) * (3^25*3^k) <
      100000000001 * (2^g*D*slope z b*2^j) * (3^25*3^k) := by
    linear_combination bnd - (100000000001*2^g*D*2^j)*rel
  exact Nat.lt_of_mul_lt_mul_right total

theorem error_window (f : Failure) : 0 < err f ∧ err f < width := by
  rcases f with ⟨z,b,R,j,h,k,n,g,p,fit,debt⟩
  let N := num z b j g
  let H := den z h
  have n0 : (0:ℝ) < N := by dsimp [N,num]; positivity
  have h0 : (0:ℝ) < H := by dsimp [H,den]; positivity
  have raw := fit.1
  change 2^g*D*slope z b*2^j < W*S z*3^19*3^h at raw
  rw [norm_num',norm_den] at raw
  have strict : N < H := Nat.lt_of_mul_lt_mul_right raw
  have sn : (N:ℝ) < H := by exact_mod_cast strict
  have sharp : (100000000000:ℝ)*H < 100000000001*N := by
    exact_mod_cast close p fit debt
  have id : err ⟨z,b,R,j,h,k,n,g,p,fit,debt⟩ = Real.log H - Real.log N := by
    dsimp [err,K,L,H,N,num,den]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [id]
  refine ⟨sub_pos.mpr (Real.log_lt_log n0 sn),?_⟩
  have l := Real.log_lt_log (by positivity) sharp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at l
  unfold width
  linarith

theorem first_possible (f : Failure) :
    65470613321 ≤ K f ∧ 103768467013 ≤ L f := by
  obtain ⟨pos,small⟩ := error_window f
  have kk : -6586818670 < K f := by
    have e : bval f.z f.b ≤ 22 := by cases f.z <;> cases f.b <;> decide
    unfold K
    omega
  have ne : K f ≠ 0 ∨ L f ≠ 0 := by
    by_contra! eq
    unfold err at pos
    rw [eq.1,eq.2] at pos
    norm_num at pos
  exact strip (Or.inr ⟨kk,ne⟩) (by unfold err at *; linarith) small

theorem distinct_times (f g : Failure) (lt : L f < L g) :
    L f + 103768467013 ≤ L g :=
  spacing (k:=K f) (k':=K g) lt (error_window f) (error_window g)

#print axioms close
#print axioms first_possible
#print axioms distinct_times
end CollatzConjecture.WalletInvoiceGap
