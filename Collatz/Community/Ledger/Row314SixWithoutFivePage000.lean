import Collatz.Community.Ledger.Row314SixWithoutFiveCore
namespace CollatzConjecture.Row314SixWithoutFive
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 70000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem own27_13 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (60850+124416*z))
    (large : 2^600≤fee (60850+124416*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (60850+124416*z)) : Q P (60850+124416*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=59) (j:=51) (by decide +kernel)
  by_cases e1 : z=1
  · subst z; exact meet inv (i:=40) (j:=78) (by decide +kernel)
  by_cases e2 : z=2
  · subst z; exact meet inv (i:=85) (j:=131) (by decide +kernel)
  by_cases e3 : z=3
  · subst z; exact meet inv (i:=122) (j:=84) (by decide +kernel)
  have e : 60850+124416*z=558514+124416*(z-4) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨558514,124416⟩) (clock:=9) (gs:=[⟨⟨86762094994,19327352832⟩,31,false⟩,⟨⟨5929646930578,1320903770112⟩,26,false⟩,⟨⟨741205866322,165112971264⟩,23,true⟩,⟨⟨505996538078098,112717121716224⟩,34,false⟩,⟨⟨15812391814930,3522410053632⟩,29,false⟩,⟨⟨3513864847762,782757789696⟩,30,true⟩,⟨⟨20012558409874,4458050224128⟩,23,true⟩,⟨⟨9370306269586,2087354105856⟩,33,true⟩,⟨⟨10845261586,2415919104⟩,28,true⟩,⟨⟨7027729517458,1565515579392⟩,31,false⟩,⟨⟨252998262628498,56358560858112⟩,33,true⟩,⟨⟨56221836139666,12524124635136⟩,34,true⟩,⟨⟨30883576978,6879707136⟩,20,true⟩,⟨⟨12493741366162,2783138807808⟩,35,true⟩,⟨⟨65071569682,14495514624⟩,29,true⟩,⟨⟨9370306329490,2087354105856⟩,33,false⟩,⟨⟨694096765138,154618822656⟩,34,true⟩,⟨⟨43381047826,9663676416⟩,30,true⟩,⟨⟨10294526098,2293235712⟩,20,true⟩,⟨⟨5790670930,1289945088⟩,16,false⟩,⟨⟨2342576605330,521838526464⟩,31,true⟩,⟨⟨878466226834,195689447424⟩,28,true⟩,⟨⟨109808278354,24461180928⟩,25,true⟩,⟨⟨1317699339922,293534171136⟩,27,false⟩,⟨⟨12493741889746,2783138807808⟩,35,true⟩,⟨⟨6246870944914,1391569403904⟩,34,false⟩,⟨⟨780858868114,173946175488⟩,31,true⟩,⟨⟨109808281234,24461180928⟩,25,false⟩,⟨⟨878466249874,195689447424⟩,28,true⟩,⟨⟨37481226655186,8349416423424⟩,35,true⟩,⟨⟨694096789906,154618822656⟩,34,true⟩,⟨⟨42364306,9437184⟩,20,true⟩]) (by decide +kernel) (z-4) live large below
theorem own81_25 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (116146+373248*z))
    (large : 2^600≤fee (116146+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (116146+373248*z)) : Q P (116146+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=52) (j:=82) (by decide +kernel)
  have e : 116146+373248*z=489394+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨489394,373248⟩) (clock:=9) (gs:=[⟨⟨6186898,4718592⟩,19,false⟩,⟨⟨49495186,37748736⟩,22,true⟩,⟨⟨1336371346,1019215872⟩,22,false⟩,⟨⟨101366241490,77309411328⟩,33,false⟩,⟨⟨32072911570,24461180928⟩,25,false⟩,⟨⟨8210665364626,6262062317568⟩,33,true⟩,⟨⟨342111056914,260919263232⟩,30,true⟩,⟨⟨16036455826,12230590464⟩,24,true⟩,⟨⟨405464957650,309237645312⟩,35,true⟩,⟨⟨13855497853330,10567230160896⟩,29,false⟩,⟨⟨202732478866,154618822656⟩,34,true⟩,⟨⟨6335390674,4831838208⟩,29,true⟩,⟨⟨405465000850,309237645312⟩,35,false⟩,⟨⟨10947555024274,8349416423424⟩,35,true⟩,⟨⟨1824592504978,1391569403904⟩,34,false⟩,⟨⟨9503085970,7247757312⟩,28,true⟩,⟨⟨85527803026,65229815808⟩,28,false⟩,⟨⟨1336371922,1019215872⟩,22,true⟩,⟨⟨228074150674,173946175488⟩,31,false⟩,⟨⟨769750256530,587068342272⟩,28,false⟩,⟨⟨1824593200786,1391569403904⟩,34,true⟩,⟨⟨395962066,301989888⟩,25,true⟩]) (by decide +kernel) (z-1) live large below
theorem own81_37 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (171442+373248*z))
    (large : 2^600≤fee (171442+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (171442+373248*z)) : Q P (171442+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=127) (j:=70) (by decide +kernel)
  have e : 171442+373248*z=544690+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨544690,373248⟩) (clock:=9) (gs:=[⟨⟨968338,663552⟩,13,false⟩,⟨⟨10576832914,7247757312⟩,28,false⟩,⟨⟨84614663314,57982058496⟩,31,true⟩,⟨⟨1015375962322,695784701952⟩,33,true⟩,⟨⟨225639102610,154618822656⟩,34,true⟩,⟨⟨28204887826,19327352832⟩,31,true⟩,⟨⟨112819544722,77309411328⟩,33,false⟩,⟨⟨14102443090,9663676416⟩,30,true⟩,⟨⟨5288415634,3623878656⟩,27,false⟩,⟨⟨123368160036754,84537841287168⟩,32,false⟩,⟨⟨1015375802770,695784701952⟩,33,true⟩,⟨⟨1487366866,1019215872⟩,22,false⟩,⟨⟨95191479442,65229815808⟩,28,true⟩,⟨⟨220350610,150994944⟩,24,false⟩]) (by decide +kernel) (z-1) live large below
theorem own81_42 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (194482+373248*z))
    (large : 2^600≤fee (194482+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (194482+373248*z)) : Q P (194482+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=48) (j:=124) (by decide +kernel)
  have e : 194482+373248*z=567730+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨567730,373248⟩) (clock:=9) (gs:=[⟨⟨459342226,301989888⟩,25,false⟩,⟨⟨3674737810,2415919104⟩,28,true⟩,⟨⟨470366441362,309237645312⟩,35,true⟩,⟨⟨96892498,63700992⟩,18,false⟩,⟨⟨446480631442,293534171136⟩,27,false⟩,⟨⟨144659724591250,95105071448064⟩,29,false⟩,⟨⟨88193704978,57982058496⟩,31,true⟩,⟨⟨167430332818,110075314176⟩,24,false⟩,⟨⟨1655500114,1088391168⟩,11,false⟩,⟨⟨223240443346,146767085568⟩,26,true⟩,⟨⟨9041237955730,5944066965504⟩,25,true⟩,⟨⟨1190615697874,782757789696⟩,30,true⟩,⟨⟨1411100085394,927712935936⟩,35,false⟩,⟨⟨176387510674,115964116992⟩,32,true⟩,⟨⟨48446290,31850496⟩,17,true⟩,⟨⟨99218014354,65229815808⟩,28,true⟩,⟨⟨11772449938,7739670528⟩,17,false⟩,⟨⟨1471556242,967458816⟩,14,true⟩,⟨⟨3674741266,2415919104⟩,28,false⟩,⟨⟨183944530,120932352⟩,11,true⟩,⟨⟨470366888338,309237645312⟩,35,true⟩,⟨⟨4134083986,2717908992⟩,25,true⟩]) (by decide +kernel) (z-1) live large below
theorem own81_46 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (212914+373248*z))
    (large : 2^600≤fee (212914+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (212914+373248*z)) : Q P (212914+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=94) (j:=75) (by decide +kernel)
  have e : 212914+373248*z=586162+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨586162,373248⟩) (clock:=9) (gs:=[⟨⟨1042066,663552⟩,13,false⟩,⟨⟨22764280978,14495514624⟩,29,false⟩,⟨⟨102439264402,65229815808⟩,28,false⟩,⟨⟨2845535122,1811939328⟩,26,true⟩,⟨⟨711383698,452984832⟩,24,true⟩,⟨⟨819514031122,521838526464⟩,31,false⟩,⟨⟨364228458130,231928233984⟩,33,true⟩,⟨⟨8536604050,5435817984⟩,26,true⟩,⟨⟨15176184850,9663676416⟩,30,false⟩,⟨⟨68292831826,43486543872⟩,29,true⟩,⟨⟨121409478802,77309411328⟩,33,false⟩,⟨⟨3794045842,2415919104⟩,28,false⟩,⟨⟨6556111226002,4174708211712⟩,34,true⟩,⟨⟨546342602194,347892350976⟩,32,false⟩,⟨⟨1456913604754,927712935936⟩,35,true⟩,⟨⟨204878475730,130459631616⟩,29,true⟩,⟨⟨7588091602,4831838208⟩,29,false⟩,⟨⟨273171297682,173946175488⟩,31,true⟩,⟨⟨485637862546,309237645312⟩,35,false⟩,⟨⟨60704732818,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live large below
theorem own81_53 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (245170+373248*z))
    (large : 2^600≤fee (245170+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (245170+373248*z)) : Q P (245170+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=99) (j:=99) (by decide +kernel)
  have e : 245170+373248*z=618418+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨618418,373248⟩) (clock:=9) (gs:=[⟨⟨512361907858,309237645312⟩,35,false⟩,⟨⟨5187664316818,3131031158784⟩,32,false⟩,⟨⟨182378823634,110075314176⟩,24,false⟩,⟨⟨23344489425106,14089640214528⟩,31,false⟩,⟨⟨186755915400850,112717121716224⟩,34,true⟩,⟨⟨48033928594,28991029248⟩,30,false⟩,⟨⟨13833771437458,8349416423424⟩,35,false⟩,⟨⟨486343527058,293534171136⟩,27,false⟩,⟨⟨768542856850,463856467968⟩,34,false⟩,⟨⟨96067857106,57982058496⟩,31,true⟩,⟨⟨4611257151634,2783138807808⟩,35,false⟩,⟨⟨30396470482,18345885696⟩,23,true⟩,⟨⟨192135714706,115964116992⟩,32,true⟩,⟨⟨17590546,10616832⟩,17,false⟩,⟨⟨288203508370,173946175488⟩,31,false⟩,⟨⟨8005653010,4831838208⟩,29,true⟩,⟨⟨140724370,84934656⟩,20,false⟩,⟨⟨12008482642,7247757312⟩,28,true⟩,⟨⟨512361923986,309237645312⟩,35,false⟩,⟨⟨512361914770,309237645312⟩,35,true⟩,⟨⟨13509542674,8153726976⟩,25,false⟩,⟨⟨11398676626,6879707136⟩,20,false⟩,⟨⟨4002827410,2415919104⟩,28,false⟩,⟨⟨500353426,301989888⟩,25,true⟩,⟨⟨32022626770,19327352832⟩,31,false⟩,⟨⟨45594716626,27518828544⟩,22,false⟩,⟨⟨15562996608466,9393093476352⟩,32,false⟩,⟨⟨364757733010,220150628352⟩,25,true⟩,⟨⟨1537086086290,927712935936⟩,35,false⟩,⟨⟨6916887388306,4174708211712⟩,34,false⟩,⟨⟨192135760786,115964116992⟩,32,true⟩]) (by decide +kernel) (z-1) live large below
theorem own81_58 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (268210+373248*z))
    (large : 2^600≤fee (268210+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (268210+373248*z)) : Q P (268210+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=88) (j:=153) (by decide +kernel)
  have e : 268210+373248*z=641458+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨641458,373248⟩) (clock:=9) (gs:=[⟨⟨16607838610,9663676416⟩,30,false⟩,⟨⟨132862708882,77309411328⟩,33,true⟩,⟨⟨74735273746,43486543872⟩,29,false⟩,⟨⟨3503215954,2038431744⟩,23,false⟩,⟨⟨28025727634,16307453952⟩,26,true⟩,⟨⟨398588126482,231928233984⟩,33,true⟩,⟨⟨298941095314,173946175488⟩,31,true⟩,⟨⟨112102913170,65229815808⟩,28,false⟩,⟨⟨1751608018,1019215872⟩,22,true⟩,⟨⟨797176292050,463856467968⟩,34,false⟩,⟨⟨112102916050,65229815808⟩,28,false⟩,⟨⟨207832402,120932352⟩,11,true⟩,⟨⟨33215678866,19327352832⟩,31,false⟩,⟨⟨13301273746,7739670528⟩,17,false⟩,⟨⟨1662659218,967458816⟩,14,true⟩,⟨⟨1008926247826,587068342272⟩,28,false⟩,⟨⟨265725431506,154618822656⟩,34,true⟩,⟨⟨47293418386,27518828544⟩,22,true⟩,⟨⟨112102917778,65229815808⟩,28,true⟩]) (by decide +kernel) (z-1) live large below
theorem own81_64 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (295858+373248*z))
    (large : 2^600≤fee (295858+373248*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (295858+373248*z)) : Q P (295858+373248*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=104) (j:=150) (by decide +kernel)
  have e : 295858+373248*z=669106+373248*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨669106,373248⟩) (clock:=9) (gs:=[⟨⟨1189522,663552⟩,13,false⟩,⟨⟨541364626,301989888⟩,25,false⟩,⟨⟨1870956150418,1043677052928⟩,32,false⟩,⟨⟨69294672082,38654705664⟩,32,false⟩,⟨⟨554357376658,309237645312⟩,35,true⟩,⟨⟨6496375186,3623878656⟩,27,false⟩,⟨⟨151547440465810,84537841287168⟩,32,false⟩,⟨⟨1247304036754,695784701952⟩,33,true⟩,⟨⟨1827105490,1019215872⟩,22,false⟩,⟨⟨14616843922,8153726976⟩,25,true⟩,⟨⟨207884001682,115964116992⟩,32,false⟩,⟨⟨69294666898,38654705664⟩,32,true⟩,⟨⟨49331847826,27518828544⟩,22,false⟩,⟨⟨394654782610,220150628352⟩,25,true⟩,⟨⟨1082729170,603979776⟩,26,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_1 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (5554+1119744*z))
    (large : 2^600≤fee (5554+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (5554+1119744*z)) : Q P (5554+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=84) (j:=46) (by decide +kernel)
  have e : 5554+1119744*z=1125298+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1125298,1119744⟩) (clock:=9) (gs:=[⟨⟨2000530,1990656⟩,13,false⟩,⟨⟨77692875922,77309411328⟩,33,false⟩,⟨⟨932314510738,927712935936⟩,35,false⟩,⟨⟨2796943537810,2783138807808⟩,35,false⟩,⟨⟨349617942226,347892350976⟩,32,true⟩,⟨⟨932314513042,927712935936⟩,35,false⟩,⟨⟨4195415308690,4174708211712⟩,34,true⟩,⟨⟨116539314130,115964116992⟩,32,false⟩,⟨⟨884970416530,880602513408⟩,27,false⟩,⟨⟨174808971154,173946175488⟩,31,true⟩,⟨⟨1536406930,1528823808⟩,21,false⟩,⟨⟨310771495378,309237645312⟩,35,false⟩,⟨⟨1048853795986,1043677052928⟩,32,false⟩,⟨⟨77692873618,77309411328⟩,33,false⟩,⟨⟨221242597138,220150628352⟩,25,false⟩,⟨⟨1769940777106,1761205026816⟩,28,true⟩,⟨⟨349617931282,347892350976⟩,32,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_3 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (14770+1119744*z))
    (large : 2^600≤fee (14770+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14770+1119744*z)) : Q P (14770+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=49) (j:=49) (by decide +kernel)
  by_cases e1 : z=1
  · subst z; exact meet inv (i:=87) (j:=163) (by decide +kernel)
  have e : 14770+1119744*z=2254258+1119744*(z-2) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨2254258,1119744⟩) (clock:=9) (gs:=[⟨⟨933831344530,463856467968⟩,34,false⟩,⟨⟨196980049234,97844723712⟩,27,false⟩,⟨⟨16808964201298,8349416423424⟩,35,true⟩,⟨⟨525280131154,260919263232⟩,30,false⟩,⟨⟨5983268993938,2972033482752⟩,24,true⟩,⟨⟨622554229522,309237645312⟩,35,true⟩,⟨⟨1400747024530,695784701952⟩,33,false⟩,⟨⟨2363760604306,1174136684544⟩,29,false⟩,⟨⟨295470075538,146767085568⟩,26,true⟩,⟨⟨466915674898,231928233984⟩,33,true⟩,⟨⟨911944594,452984832⟩,24,false⟩,⟨⟨32830005394,16307453952⟩,26,true⟩,⟨⟨7295556754,3623878656⟩,27,true⟩,⟨⟨2431852498,1207959552⟩,27,false⟩,⟨⟨155638559890,77309411328⟩,33,false⟩,⟨⟨19454819986,9663676416⟩,30,true⟩,⟨⟨29182230802,14495514624⟩,29,false⟩,⟨⟨2191138642,1088391168⟩,11,false⟩,⟨⟨221602564882,110075314176⟩,24,true⟩,⟨⟨50426894791954,25048249270272⟩,35,true⟩,⟨⟨9455042773522,4696546738176⟩,31,true⟩,⟨⟨311277128338,154618822656⟩,34,true⟩,⟨⟨4202241264082,2087354105856⟩,33,false⟩,⟨⟨1215926290,603979776⟩,26,true⟩]) (by decide +kernel) (z-2) live large below
theorem own243_7 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (33202+1119744*z))
    (large : 2^600≤fee (33202+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (33202+1119744*z)) : Q P (33202+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=31) (j:=104) (by decide +kernel)
  have e : 33202+1119744*z=1152946+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1152946,1119744⟩) (clock:=9) (gs:=[⟨⟨1865666962,1811939328⟩,26,false⟩,⟨⟨14925335698,14495514624⟩,29,true⟩,⟨⟨310944466,301989888⟩,25,false⟩,⟨⟨787078162,764411904⟩,20,false⟩,⟨⟨2865664086418,2783138807808⟩,35,false⟩,⟨⟨113339253394,110075314176⟩,24,false⟩,⟨⟨906714027154,880602513408⟩,27,true⟩,⟨⟨48962557484434,47552535724032⟩,28,false⟩,⟨⟨19343232586450,18786186952704⟩,33,true⟩,⟨⟨11953749394,11609505792⟩,16,true⟩,⟨⟨268656008338,260919263232⟩,30,false⟩,⟨⟨1208952037522,1174136684544⟩,29,false⟩,⟨⟨33582001042,32614907904⟩,27,true⟩,⟨⟨43726546,42467328⟩,19,false⟩]) (by decide +kernel) (z-1) live large below
theorem own243_10 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (47026+1119744*z))
    (large : 2^600≤fee (47026+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (47026+1119744*z)) : Q P (47026+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=68) (j:=103) (by decide +kernel)
  have e : 47026+1119744*z=1166770+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1166770,1119744⟩) (clock:=9) (gs:=[⟨⟨629345170,603979776⟩,26,false⟩,⟨⟨10069522642,9663676416⟩,30,false⟩,⟨⟨2900022520978,2783138807808⟩,35,true⟩,⟨⟨15104283922,14495514624⟩,29,false⟩,⟨⟨966674171026,927712935936⟩,35,true⟩,⟨⟨5664106450,5435817984⟩,26,false⟩,⟨⟨362502812818,347892350976⟩,32,false⟩,⟨⟨45312851602,43486543872⟩,29,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_16 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (74674+1119744*z))
    (large : 2^600≤fee (74674+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (74674+1119744*z)) : Q P (74674+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=29) (j:=102) (by decide +kernel)
  have e : 74674+1119744*z=1194418+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1194418,1119744⟩) (clock:=9) (gs:=[⟨⟨41232520594,38654705664⟩,32,false⟩,⟨⟨164930080402,154618822656⟩,34,false⟩,⟨⟨20616260050,19327352832⟩,31,true⟩,⟨⟨2968741463698,2783138807808⟩,35,true⟩,⟨⟨181197586,169869312⟩,21,false⟩,⟨⟨1449580690,1358954496⟩,24,true⟩,⟨⟨10308122002,9663676416⟩,30,false⟩,⟨⟨278319294226,260919263232⟩,30,false⟩,⟨⟨469663808914,440301256704⟩,26,false⟩,⟨⟨104369735314,97844723712⟩,27,true⟩,⟨⟨185546196370,173946175488⟩,31,true⟩,⟨⟨30058483818898,28179280429056⟩,32,false⟩,⟨⟨123697464274,115964116992⟩,32,true⟩,⟨⟨742184803090,695784701952⟩,33,true⟩,⟨⟨494789868946,463856467968⟩,34,false⟩,⟨⟨4453108834834,4174708211712⟩,34,false⟩,⟨⟨14676994450,13759414272⟩,21,true⟩,⟨⟨2174369554,2038431744⟩,23,true⟩,⟨⟨3865545874,3623878656⟩,27,false⟩,⟨⟨483193234,452984832⟩,24,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_19 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (88498+1119744*z))
    (large : 2^600≤fee (88498+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (88498+1119744*z)) : Q P (88498+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=34) (j:=107) (by decide +kernel)
  have e : 88498+1119744*z=1208242+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1208242,1119744⟩) (clock:=9) (gs:=[⟨⟨166838957074,154618822656⟩,34,false⟩,⟨⟨15641152210,14495514624⟩,29,false⟩,⟨⟨1001033741458,927712935936⟩,35,false⟩,⟨⟨23461728274,21743271936⟩,28,false⟩,⟨⟨1501550609554,1391569403904⟩,34,true⟩,⟨⟨1501550614162,1391569403904⟩,34,true⟩,⟨⟨500516871634,463856467968⟩,34,false⟩,⟨⟨4504651844626,4174708211712⟩,34,false⟩,⟨⟨93846913426,86973087744⟩,30,true⟩,⟨⟨7820576146,7247757312⟩,28,true⟩,⟨⟨3299305618,3057647616⟩,22,false⟩,⟨⟨412413202,382205952⟩,19,true⟩,⟨⟨83419481746,77309411328⟩,33,true⟩,⟨⟨651714706,603979776⟩,26,false⟩]) (by decide +kernel) (z-1) live large below
theorem own243_23 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (106930+1119744*z))
    (large : 2^600≤fee (106930+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (106930+1119744*z)) : Q P (106930+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=66) (j:=55) (by decide +kernel)
  have e : 106930+1119744*z=1226674+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1226674,1119744⟩) (clock:=9) (gs:=[⟨⟨372181906,339738624⟩,22,false⟩,⟨⟨254076181138,231928233984⟩,33,true⟩,⟨⟨643130333650,587068342272⟩,28,true⟩,⟨⟨3048914174482,2783138807808⟩,35,true⟩,⟨⟨4466182546,4076863488⟩,24,false⟩,⟨⟨1143342732178,1043677052928⟩,32,true⟩,⟨⟨157014226,143327232⟩,16,false⟩,⟨⟨338768208082,309237645312⟩,35,true⟩,⟨⟨20676754,18874368⟩,21,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_29 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (134578+1119744*z))
    (large : 2^600≤fee (134578+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (134578+1119744*z)) : Q P (134578+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=49) (j:=49) (by decide +kernel)
  have e : 134578+1119744*z=1254322+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1254322,1119744⟩) (clock:=9) (gs:=[⟨⟨1353139858,1207959552⟩,27,false⟩,⟨⟨10825118866,9663676416⟩,30,true⟩,⟨⟨6089129362,5435817984⟩,26,false⟩,⟨⟨519605706898,463856467968⟩,34,false⟩,⟨⟨109604328850,97844723712⟩,27,true⟩,⟨⟨54802158994,48922361856⟩,26,false⟩,⟨⟨14029352702866,12524124635136⟩,34,true⟩,⟨⟨519605655634,463856467968⟩,34,false⟩,⟨⟨584556362578,521838526464⟩,31,false⟩,⟨⟨73069545106,65229815808⟩,28,false⟩,⟨⟨328812952978,293534171136⟩,27,true⟩,⟨⟨312115420306,278628139008⟩,19,false⟩,⟨⟨1404519391378,1253826625536⟩,18,false⟩,⟨⟨39014427538,34828517376⟩,16,true⟩,⟨⟨43300471186,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_30 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (139186+1119744*z))
    (large : 2^600≤fee (139186+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (139186+1119744*z)) : Q P (139186+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=95) (j:=76) (by decide +kernel)
  have e : 139186+1119744*z=1258930+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1258930,1119744⟩) (clock:=9) (gs:=[⟨⟨5432443282,4831838208⟩,29,false⟩,⟨⟨347676370066,309237645312⟩,35,true⟩,⟨⟨9167248018,8153726976⟩,25,false⟩,⟨⟨10864886482,9663676416⟩,30,false⟩,⟨⟨495031390354,440301256704⟩,26,true⟩,⟨⟨130378637458,115964116992⟩,32,true⟩,⟨⟨16297329682,14495514624⟩,29,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_32 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (148402+1119744*z))
    (large : 2^600≤fee (148402+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (148402+1119744*z)) : Q P (148402+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=103) (j:=103) (by decide +kernel)
  by_cases e1 : z=1
  · subst z; exact meet inv (i:=95) (j:=87) (by decide +kernel)
  by_cases e2 : z=2
  · subst z; exact meet inv (i:=69) (j:=107) (by decide +kernel)
  by_cases e3 : z=3
  · subst z; exact meet inv (i:=60) (j:=125) (by decide +kernel)
  have e : 148402+1119744*z=4627378+1119744*(z-4) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨4627378,1119744⟩) (clock:=9) (gs:=[⟨⟨19967724946,4831838208⟩,29,false⟩,⟨⟨159741799570,38654705664⟩,32,false⟩,⟨⟨718838098642,173946175488⟩,31,true⟩,⟨⟨359419049362,86973087744⟩,30,true⟩,⟨⟨4313028596626,1043677052928⟩,32,false⟩,⟨⟨16847767954,4076863488⟩,24,true⟩,⟨⟨359419058002,86973087744⟩,30,false⟩,⟨⟨25878172176082,6262062317568⟩,33,true⟩,⟨⟨319483607122,77309411328⟩,33,true⟩,⟨⟨8626057399954,2087354105856⟩,33,false⟩,⟨⟨1078257174994,260919263232⟩,30,true⟩,⟨⟨1213039322002,293534171136⟩,27,false⟩,⟨⟨1437676233490,347892350976⟩,32,true⟩,⟨⟨5750704934290,1391569403904⟩,34,true⟩,⟨⟨1277934433426,309237645312⟩,35,false⟩,⟨⟨159741804178,38654705664⟩,32,true⟩,⟨⟨39935451538,9663676416⟩,30,true⟩,⟨⟨79870904722,19327352832⟩,31,false⟩,⟨⟨359419071250,86973087744⟩,30,true⟩,⟨⟨239612715154,57982058496⟩,31,false⟩,⟨⟨404346457234,97844723712⟩,27,false⟩,⟨⟨50543307154,12230590464⟩,24,true⟩]) (by decide +kernel) (z-4) live large below
theorem own243_39 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (180658+1119744*z))
    (large : 2^600≤fee (180658+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (180658+1119744*z)) : Q P (180658+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=135) (j:=135) (by decide +kernel)
  have e : 180658+1119744*z=1300402+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1300402,1119744⟩) (clock:=9) (gs:=[⟨⟨11222799058,9663676416⟩,30,false⟩,⟨⟨134673588370,115964116992⟩,32,true⟩,⟨⟨909046718866,782757789696⟩,30,false⟩,⟨⟨606031145938,521838526464⟩,31,false⟩,⟨⟨3451536760978,2972033482752⟩,24,false⟩,⟨⟨681785039314,587068342272⟩,28,true⟩,⟨⟨808041528082,695784701952⟩,33,true⟩,⟨⟨538694358994,463856467968⟩,34,true⟩,⟨⟨170446261906,146767085568⟩,26,false⟩,⟨⟨1363570095250,1174136684544⟩,29,true⟩,⟨⟨5611399570,4831838208⟩,29,true⟩,⟨⟨110967634,95551488⟩,17,true⟩,⟨⟨227261726866,195689447424⟩,28,true⟩,⟨⟨26965136530,23219011584⟩,17,false⟩,⟨⟨3370642066,2902376448⟩,14,true⟩,⟨⟨179564821138,154618822656⟩,34,false⟩,⟨⟨14544750512530,12524124635136⟩,34,false⟩,⟨⟨29089501024978,25048249270272⟩,35,false⟩,⟨⟨4734619282,4076863488⟩,24,false⟩,⟨⟨37876954258,32614907904⟩,27,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_41 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (189874+1119744*z))
    (large : 2^600≤fee (189874+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (189874+1119744*z)) : Q P (189874+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=54) (j:=97) (by decide +kernel)
  by_cases e1 : z=1
  · subst z; exact meet inv (i:=49) (j:=160) (by decide +kernel)
  have e : 189874+1119744*z=2429362+1119744*(z-2) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨2429362,1119744⟩) (clock:=9) (gs:=[⟨⟨23586763474,10871635968⟩,27,false⟩,⟨⟨81515854566802,37572373905408⟩,34,false⟩,⟨⟨97929477870994,45137758519296⟩,20,false⟩,⟨⟨103168503436114,47552535724032⟩,28,true⟩,⟨⟨163031709132946,75144747810816⟩,35,true⟩,⟨⟨91705336387282,42268920643584⟩,31,false⟩,⟨⟨45852668193682,21134460321792⟩,30,true⟩,⟨⟨167728095442,77309411328⟩,33,false⟩,⟨⟨7862254354,3623878656⟩,27,false⟩,⟨⟨35380144594,16307453952⟩,26,false⟩,⟨⟨6633777106,3057647616⟩,22,false⟩,⟨⟨53070216850,24461180928⟩,25,true⟩,⟨⟨8845035922,4076863488⟩,24,false⟩,⟨⟨2264329196434,1043677052928⟩,32,true⟩,⟨⟨310958290,143327232⟩,16,false⟩,⟨⟨335456172946,154618822656⟩,34,true⟩,⟨⟨47173527442,21743271936⟩,28,false⟩,⟨⟨377388219538,173946175488⟩,31,true⟩,⟨⟨29851997842,13759414272⟩,21,false⟩,⟨⟨238815982738,110075314176⟩,24,true⟩,⟨⟨167728097746,77309411328⟩,33,true⟩,⟨⟨47173529746,21743271936⟩,28,true⟩,⟨⟨26535110482,12230590464⟩,24,false⟩,⟨⟨83864052946,38654705664⟩,32,false⟩,⟨⟨670912423570,309237645312⟩,35,true⟩]) (by decide +kernel) (z-2) live large below
theorem own243_43 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (199090+1119744*z))
    (large : 2^600≤fee (199090+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (199090+1119744*z)) : Q P (199090+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=94) (j:=105) (by decide +kernel)
  have e : 199090+1119744*z=1318834+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1318834,1119744⟩) (clock:=9) (gs:=[⟨⟨5690933650,4831838208⟩,29,false⟩,⟨⟨45527469202,38654705664⟩,32,true⟩,⟨⟨1638988891282,1391569403904⟩,34,false⟩,⟨⟨88505400130066,75144747810816⟩,35,true⟩,⟨⟨74676431368594,63403380965376⟩,30,false⟩,⟨⟨88505400140434,75144747810816⟩,35,true⟩,⟨⟨4148690628754,3522410053632⟩,29,true⟩,⟨⟨2333638478674,1981355655168⟩,25,false⟩,⟨⟨518586328594,440301256704⟩,26,true⟩,⟨⟨218778607378,185752092672⟩,20,true⟩,⟨⟨3687725003410,3131031158784⟩,32,false⟩,⟨⟨546329630098,463856467968⟩,34,true⟩,⟨⟨68291208082,57982058496⟩,31,false⟩,⟨⟨1229241745810,1043677052928⟩,32,true⟩,⟨⟨75026962,63700992⟩,18,true⟩,⟨⟨3601295506,3057647616⟩,22,false⟩,⟨⟨450161938,382205952⟩,19,true⟩,⟨⟨614621105938,521838526464⟩,31,true⟩,⟨⟨194469959314,165112971264⟩,23,true⟩,⟨⟨68291234002,57982058496⟩,31,true⟩,⟨⟨1229242250962,1043677052928⟩,32,false⟩,⟨⟨4916969002450,4174708211712⟩,34,true⟩,⟨⟨91054981522,77309411328⟩,33,true⟩,⟨⟨230482949266,195689447424⟩,28,false⟩,⟨⟨3601296082,3057647616⟩,22,true⟩,⟨⟨364219973650,309237645312⟩,35,false⟩,⟨⟨182109986578,154618822656⟩,34,false⟩,⟨⟨97234996114,82556485632⟩,22,true⟩,⟨⟨230482953874,195689447424⟩,28,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_44 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (203698+1119744*z))
    (large : 2^600≤fee (203698+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (203698+1119744*z)) : Q P (203698+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=94) (j:=75) (by decide +kernel)
  by_cases e1 : z=1
  · subst z; exact meet inv (i:=122) (j:=84) (by decide +kernel)
  have e : 203698+1119744*z=2443186+1119744*(z-2) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨2443186,1119744⟩) (clock:=9) (gs:=[⟨⟨10542658258,4831838208⟩,29,false⟩,⟨⟨13663285102738,6262062317568⟩,33,true⟩,⟨⟨674730128530,309237645312⟩,35,false⟩,⟨⟨69495058,31850496⟩,17,false⟩,⟨⟨1518142708882,695784701952⟩,33,false⟩,⟨⟨189767838610,86973087744⟩,30,true⟩,⟨⟨312727762,143327232⟩,16,true⟩,⟨⟨555960466,254803968⟩,20,false⟩,⟨⟨2024190409618,927712935936⟩,35,false⟩,⟨⟨506047602322,231928233984⟩,33,false⟩,⟨⟨1707910657426,782757789696⟩,30,false⟩,⟨⟨81979711562386,37572373905408⟩,34,true⟩,⟨⟨9108856840402,4174708211712⟩,34,true⟩,⟨⟨5271329170,2415919104⟩,28,true⟩,⟨⟨20014579090,9172942848⟩,22,true⟩,⟨⟨4323149089426,1981355655168⟩,25,false⟩,⟨⟨120087474706,55037657088⟩,23,true⟩,⟨⟨2024190520210,927712935936⟩,35,true⟩,⟨⟨2277214335442,1043677052928⟩,32,false⟩,⟨⟨674730173458,309237645312⟩,35,true⟩,⟨⟨168682543570,77309411328⟩,33,false⟩,⟨⟨92227180698514,42268920643584⟩,31,true⟩,⟨⟨853955376850,391378894848⟩,29,true⟩,⟨⟨31627976914,14495514624⟩,29,true⟩,⟨⟨674730186130,309237645312⟩,35,false⟩,⟨⟨506047639762,231928233984⟩,33,false⟩,⟨⟨1707910784146,782757789696⟩,30,false⟩,⟨⟨120087477010,55037657088⟩,23,true⟩,⟨⟨213488848018,97844723712⟩,27,false⟩,⟨⟨26686106002,12230590464⟩,24,true⟩]) (by decide +kernel) (z-2) live large below
theorem own243_51 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (235954+1119744*z))
    (large : 2^600≤fee (235954+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (235954+1119744*z)) : Q P (235954+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=72) (j:=110) (by decide +kernel)
  have e : 235954+1119744*z=1355698+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1355698,1119744⟩) (clock:=9) (gs:=[⟨⟨23400030610,19327352832⟩,31,false⟩,⟨⟨93600123346,77309411328⟩,33,true⟩,⟨⟨11700017938,9663676416⟩,30,false⟩,⟨⟨9871890130,8153726976⟩,25,false⟩,⟨⟨355388044690,293534171136⟩,27,true⟩,⟨⟨631800968338,521838526464⟩,31,false⟩,⟨⟨78975121042,65229815808⟩,28,true⟩,⟨⟨6581260306,5435817984⟩,26,false⟩,⟨⟨3369605281426,2783138807808⟩,35,true⟩,⟨⟨409407041855890,338151365148672⟩,34,false⟩,⟨⟨5054407924114,4174708211712⟩,34,true⟩,⟨⟨1123201760914,927712935936⟩,35,true⟩,⟨⟨561600880786,463856467968⟩,34,false⟩,⟨⟨374400621586,309237645312⟩,35,false⟩,⟨⟨280800466066,231928233984⟩,33,false⟩,⟨⟨35100058258,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live large below
theorem own243_55 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} (z : ℕ) (live : Live (254386+1119744*z))
    (large : 2^600≤fee (254386+1119744*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (254386+1119744*z)) : Q P (254386+1119744*z) := by
  by_cases e0 : z=0
  · subst z; exact meet inv (i:=107) (j:=80) (by decide +kernel)
  have e : 254386+1119744*z=1374130+1119744*(z-1) := by omega
  rw [e] at live large below ⊢
  exact leaf tar inv (f:=⟨1374130,1119744⟩) (clock:=9) (gs:=[⟨⟨11581138,9437184⟩,20,false⟩,⟨⟨3752290450,3057647616⟩,22,false⟩,⟨⟨469036306,382205952⟩,19,true⟩,⟨⟨22513742866,18345885696⟩,23,false⟩,⟨⟨1440879543442,1174136684544⟩,29,false⟩,⟨⟨180109942930,146767085568⟩,26,false⟩,⟨⟨284618181394,231928233984⟩,33,false⟩,⟨⟨2223579538,1811939328⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

inductive Part0 : ℕ → Prop where
  | ray27_13 (z : ℕ) : Part0 (13+27*z)
  | ray81_25 (z : ℕ) : Part0 (25+81*z)
  | ray81_37 (z : ℕ) : Part0 (37+81*z)
  | ray81_42 (z : ℕ) : Part0 (42+81*z)
  | ray81_46 (z : ℕ) : Part0 (46+81*z)
  | ray81_53 (z : ℕ) : Part0 (53+81*z)
  | ray81_58 (z : ℕ) : Part0 (58+81*z)
  | ray81_64 (z : ℕ) : Part0 (64+81*z)
  | ray243_1 (z : ℕ) : Part0 (1+243*z)
  | ray243_3 (z : ℕ) : Part0 (3+243*z)
  | ray243_7 (z : ℕ) : Part0 (7+243*z)
  | ray243_10 (z : ℕ) : Part0 (10+243*z)
  | ray243_16 (z : ℕ) : Part0 (16+243*z)
  | ray243_19 (z : ℕ) : Part0 (19+243*z)
  | ray243_23 (z : ℕ) : Part0 (23+243*z)
  | ray243_29 (z : ℕ) : Part0 (29+243*z)
  | ray243_30 (z : ℕ) : Part0 (30+243*z)
  | ray243_32 (z : ℕ) : Part0 (32+243*z)
  | ray243_39 (z : ℕ) : Part0 (39+243*z)
  | ray243_41 (z : ℕ) : Part0 (41+243*z)
  | ray243_43 (z : ℕ) : Part0 (43+243*z)
  | ray243_44 (z : ℕ) : Part0 (44+243*z)
  | ray243_51 (z : ℕ) : Part0 (51+243*z)
  | ray243_55 (z : ℕ) : Part0 (55+243*z)
theorem part0 {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {v : ℕ} (tag : Part0 v) (live : Live (946+4608*v)) (large : 2^600≤fee (946+4608*v))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (946+4608*v)) : Q P (946+4608*v) := by
  cases tag with
  | ray27_13 z =>
    have e : 946+4608*(13+27*z)=60850+124416*z := by omega
    rw [e] at live large below ⊢
    exact own27_13 tar inv z live large below
  | ray81_25 z =>
    have e : 946+4608*(25+81*z)=116146+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_25 tar inv z live large below
  | ray81_37 z =>
    have e : 946+4608*(37+81*z)=171442+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_37 tar inv z live large below
  | ray81_42 z =>
    have e : 946+4608*(42+81*z)=194482+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_42 tar inv z live large below
  | ray81_46 z =>
    have e : 946+4608*(46+81*z)=212914+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_46 tar inv z live large below
  | ray81_53 z =>
    have e : 946+4608*(53+81*z)=245170+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_53 tar inv z live large below
  | ray81_58 z =>
    have e : 946+4608*(58+81*z)=268210+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_58 tar inv z live large below
  | ray81_64 z =>
    have e : 946+4608*(64+81*z)=295858+373248*z := by omega
    rw [e] at live large below ⊢
    exact own81_64 tar inv z live large below
  | ray243_1 z =>
    have e : 946+4608*(1+243*z)=5554+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_1 tar inv z live large below
  | ray243_3 z =>
    have e : 946+4608*(3+243*z)=14770+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_3 tar inv z live large below
  | ray243_7 z =>
    have e : 946+4608*(7+243*z)=33202+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_7 tar inv z live large below
  | ray243_10 z =>
    have e : 946+4608*(10+243*z)=47026+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_10 tar inv z live large below
  | ray243_16 z =>
    have e : 946+4608*(16+243*z)=74674+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_16 tar inv z live large below
  | ray243_19 z =>
    have e : 946+4608*(19+243*z)=88498+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_19 tar inv z live large below
  | ray243_23 z =>
    have e : 946+4608*(23+243*z)=106930+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_23 tar inv z live large below
  | ray243_29 z =>
    have e : 946+4608*(29+243*z)=134578+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_29 tar inv z live large below
  | ray243_30 z =>
    have e : 946+4608*(30+243*z)=139186+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_30 tar inv z live large below
  | ray243_32 z =>
    have e : 946+4608*(32+243*z)=148402+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_32 tar inv z live large below
  | ray243_39 z =>
    have e : 946+4608*(39+243*z)=180658+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_39 tar inv z live large below
  | ray243_41 z =>
    have e : 946+4608*(41+243*z)=189874+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_41 tar inv z live large below
  | ray243_43 z =>
    have e : 946+4608*(43+243*z)=199090+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_43 tar inv z live large below
  | ray243_44 z =>
    have e : 946+4608*(44+243*z)=203698+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_44 tar inv z live large below
  | ray243_51 z =>
    have e : 946+4608*(51+243*z)=235954+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_51 tar inv z live large below
  | ray243_55 z =>
    have e : 946+4608*(55+243*z)=254386+1119744*z := by omega
    rw [e] at live large below ⊢
    exact own243_55 tar inv z live large below

end CollatzConjecture.Row314SixWithoutFive
