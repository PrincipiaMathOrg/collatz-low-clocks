import Collatz.Community.Ledger.Row314CompSixCore

namespace CollatzConjecture.Row314CompSixRank
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray729_314 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1447858+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1447858+3359232*z)) : Q P (1447858+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=127) (by decide +kernel)
  have eqn : 1447858+3359232*z=4807090+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4807090,3359232⟩) (clock:=9) (gs:=[⟨⟨108037522,75497472⟩,23,false⟩,⟨⟨1296449938,905969664⟩,25,false⟩,⟨⟨1230614578,859963392⟩,17,false⟩,⟨⟨17502074002,12230590464⟩,24,true⟩,⟨⟨9844916626,6879707136⟩,20,false⟩,⟨⟨78759333010,55037657088⟩,23,true⟩,⟨⟨44302124818,30958682112⟩,19,false⟩,⟨⟨273469906,191102976⟩,18,true⟩,⟨⟨162056242,113246208⟩,22,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_319 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1470898+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1470898+3359232*z)) : Q P (1470898+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=94) (j:=113) (by decide +kernel)
  have eqn : 1470898+3359232*z=4830130+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4830130,3359232⟩) (clock:=9) (gs:=[⟨⟨13895083666,9663676416⟩,30,false⟩,⟨⟨62527876498,43486543872⟩,29,true⟩,⟨⟨55580334994,38654705664⟩,32,true⟩,⟨⟨750334523698,521838526464⟩,31,false⟩,⟨⟨100157568562,69657034752⟩,17,false⟩,⟨⟨4502007139474,3131031158784⟩,32,false⟩,⟨⟨562750892434,391378894848⟩,29,true⟩,⟨⟨618256594,429981696⟩,16,false⟩,⟨⟨500223014290,347892350976⟩,32,true⟩,⟨⟨22898386,15925248⟩,16,false⟩,⟨⟨183187090,127401984⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_322 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1484722+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1484722+3359232*z)) : Q P (1484722+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have eqn : 1484722+3359232*z=4843954+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4843954,3359232⟩) (clock:=9) (gs:=[⟨⟨217732114,150994944⟩,24,false⟩,⟨⟨752482186642,521838526464⟩,31,false⟩,⟨⟨52908903730,36691771392⟩,24,false⟩,⟨⟨167218262578,115964116992⟩,32,false⟩,⟨⟨8818150546,6115295232⟩,23,false⟩,⟨⟨1102268818,764411904⟩,20,true⟩,⟨⟨3483713746,2415919104⟩,28,false⟩,⟨⟨125413694866,86973087744⟩,30,true⟩,⟨⟨27869709106,19327352832⟩,31,false⟩,⟨⟨250827382162,173946175488⟩,31,true⟩,⟨⟨3306806290,2293235712⟩,20,false⟩,⟨⟨31353422482,21743271936⟩,28,false⟩,⟨⟨250827379858,173946175488⟩,31,true⟩,⟨⟨83609118514,57982058496⟩,31,false⟩,⟨⟨205709785071922,142657607172096⟩,28,false⟩,⟨⟨1071405130546,743008370688⟩,22,false⟩,⟨⟨8571241044370,5944066965504⟩,25,true⟩,⟨⟨846542325394,587068342272⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_334 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1540018+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1540018+3359232*z)) : Q P (1540018+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=119) (by decide +kernel)
  have eqn : 1540018+3359232*z=4899250+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4899250,3359232⟩) (clock:=9) (gs:=[⟨⟨220217554,150994944⟩,24,false⟩,⟨⟨7927831954,5435817984⟩,26,true⟩,⟨⟨1321305490,905969664⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_336 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1549234+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1549234+3359232*z)) : Q P (1549234+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=121) (j:=56) (by decide +kernel)
  have eqn : 1549234+3359232*z=4908466+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4908466,3359232⟩) (clock:=9) (gs:=[⟨⟨15885497746,10871635968⟩,27,false⟩,⟨⟨3431267514514,2348273369088⟩,30,true⟩,⟨⟨1930087976914,1320903770112⟩,26,false⟩,⟨⟨381251946034,260919263232⟩,30,true⟩,⟨⟨127083981106,86973087744⟩,30,false⟩,⟨⟨643362654610,440301256704⟩,26,true⟩,⟨⟨214454217106,146767085568⟩,26,false⟩,⟨⟨1715633736850,1174136684544⟩,29,true⟩,⟨⟨26806777138,18345885696⟩,23,true⟩,⟨⟨21180663442,14495514624⟩,29,true⟩,⟨⟨93079090,63700992⟩,18,false⟩,⟨⟨381251959858,260919263232⟩,30,false⟩,⟨⟨15885498322,10871635968⟩,27,false⟩,⟨⟨7942749202,5435817984⟩,26,true⟩,⟨⟨21180664594,14495514624⟩,29,false⟩,⟨⟨571877944210,391378894848⟩,29,false⟩,⟨⟨8685396277714,5944066965504⟩,25,false⟩,⟨⟨2573450748946,1761205026816⟩,28,true⟩,⟨⟨127083988018,86973087744⟩,30,true⟩,⟨⟨5295165202,3623878656⟩,27,true⟩,⟨⟨14120440786,9663676416⟩,30,false⟩,⟨⟨2573450348338,1761205026816⟩,28,false⟩,⟨⟨9771069291346,6687075336192⟩,22,false⟩,⟨⟨7060220434,4831838208⟩,29,true⟩,⟨⟨11914122034,8153726976⟩,25,true⟩,⟨⟨7942747186,5435817984⟩,26,false⟩,⟨⟨496421650,339738624⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_339 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1563058+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1563058+3359232*z)) : Q P (1563058+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=117) (by decide +kernel)
  have eqn : 1563058+3359232*z=4922290+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4922290,3359232⟩) (clock:=9) (gs:=[⟨⟨221253202,150994944⟩,24,false⟩,⟨⟨1146976600978,782757789696⟩,30,true⟩,⟨⟨7965115282,5435817984⟩,26,true⟩,⟨⟨1451642331538,990677827584⟩,24,false⟩,⟨⟨26882265394,18345885696⟩,23,true⟩,⟨⟨573488328466,391378894848⟩,29,false⟩,⟨⟨127441850770,86973087744⟩,30,true⟩,⟨⟨143372082322,97844723712⟩,27,false⟩,⟨⟨645174370450,440301256704⟩,26,false⟩,⟨⟨17921510290,12230590464⟩,24,true⟩,⟨⟨420035410,286654464⟩,17,true⟩,⟨⟨63720928306,43486543872⟩,29,true⟩,⟨⟨2655038674,1811939328⟩,26,false⟩,⟨⟨104518252453330,71328803586048⟩,27,false⟩,⟨⟨470332136039986,320979616137216⟩,26,true⟩,⟨⟨29395758502450,20061226008576⟩,22,false⟩,⟨⟨3440930121874,2348273369088⟩,30,true⟩,⟨⟨95581392274,65229815808⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_353 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1627570+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1627570+3359232*z)) : Q P (1627570+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=43) (j:=216) (by decide +kernel)
  have eqn : 1627570+3359232*z=4986802+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4986802,3359232⟩) (clock:=9) (gs:=[⟨⟨336229426,226492416⟩,23,false⟩,⟨⟨1008688402,679477248⟩,23,true⟩,⟨⟨28691581330,19327352832⟩,31,true⟩,⟨⟨1743013601074,1174136684544⟩,29,false⟩,⟨⟨15687122409874,10567230160896⟩,29,true⟩,⟨⟨28691581906,19327352832⟩,31,false⟩,⟨⟨129112118578,86973087744⟩,30,true⟩,⟨⟨326815050034,220150628352⟩,25,false⟩,⟨⟨283693618,191102976⟩,18,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_354 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1632178+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1632178+3359232*z)) : Q P (1632178+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=103) (by decide +kernel)
  have eqn : 1632178+3359232*z=4991410+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4991410,3359232⟩) (clock:=9) (gs:=[⟨⟨1009620370,679477248⟩,23,false⟩,⟨⟨86154271570,57982058496⟩,31,false⟩,⟨⟨47104847981362,31701690482688⟩,29,false⟩,⟨⟨6978495997234,4696546738176⟩,31,true⟩,⟨⟨28718090290,19327352832⟩,31,false⟩,⟨⟨258462816562,173946175488⟩,31,true⟩,⟨⟨516925633330,347892350976⟩,32,true⟩,⟨⟨897440338,603979776⟩,26,true⟩,⟨⟨21538568242,14495514624⟩,29,true⟩,⟨⟨16153924402,10871635968⟩,27,false⟩,⟨⟨981350908210,660451885056⟩,25,true⟩,⟨⟨2326165115698,1565515579392⟩,31,true⟩,⟨⟨1744623839026,1174136684544⟩,29,false⟩,⟨⟨872311919410,587068342272⟩,28,true⟩,⟨⟨1308467883538,880602513408⟩,27,true⟩,⟨⟨490675456306,330225942528⟩,24,true⟩,⟨⟨28718087986,19327352832⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_357 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1646002+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1646002+3359232*z)) : Q P (1646002+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=49) (by decide +kernel)
  have eqn : 1646002+3359232*z=5005234+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5005234,3359232⟩) (clock:=9) (gs:=[⟨⟨7199408530,4831838208⟩,29,false⟩,⟨⟨16198668946,10871635968⟩,27,true⟩,⟨⟨57595267378,38654705664⟩,32,true⟩,⟨⟨172785788722,115964116992⟩,32,false⟩,⟨⟨2624184166546,1761205026816⟩,28,false⟩,⟨⟨328023020818,220150628352⟩,25,true⟩,⟨⟨194384012338,130459631616⟩,29,true⟩,⟨⟨86392894258,57982058496⟩,31,false⟩,⟨⟨1555072081714,1043677052928⟩,32,false⟩,⟨⟨427113298,286654464⟩,17,false⟩,⟨⟨8099333650,5435817984⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_378 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1742770+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1742770+3359232*z)) : Q P (1742770+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=137) (by decide +kernel)
  have eqn : 1742770+3359232*z=5102002+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5102002,3359232⟩) (clock:=9) (gs:=[⟨⟨3669298066,2415919104⟩,28,false⟩,⟨⟨1547985106,1019215872⟩,22,false⟩,⟨⟨7338596050,4831838208⟩,29,false⟩,⟨⟨1585136784178,1043677052928⟩,32,true⟩,⟨⟨1337459162770,880602513408⟩,27,true⟩,⟨⟨2006188744402,1320903770112⟩,26,true⟩,⟨⟨1504641558322,990677827584⟩,24,true⟩,⟨⟨58708769842,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_386 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1779634+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1779634+3359232*z)) : Q P (1779634+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=64) (by decide +kernel)
  have eqn : 1779634+3359232*z=5138866+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5138866,3359232⟩) (clock:=9) (gs:=[⟨⟨59132962450,38654705664⟩,32,false⟩,⟨⟨266098331026,173946175488⟩,31,true⟩,⟨⟨28065058354,18345885696⟩,23,false⟩,⟨⟨299360622610,195689447424⟩,28,true⟩,⟨⟨177398887474,115964116992⟩,32,true⟩,⟨⟨1169377426,764411904⟩,20,false⟩,⟨⟨1847904562,1207959552⟩,27,false⟩,⟨⟨519723154,339738624⟩,22,false⟩,⟨⟨4157785234,2717908992⟩,25,false⟩,⟨⟨64965394,42467328⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_394 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1816498+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1816498+3359232*z)) : Q P (1816498+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=145) (by decide +kernel)
  have eqn : 1816498+3359232*z=5175730+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5175730,3359232⟩) (clock:=9) (gs:=[⟨⟨465290290,301989888⟩,25,false⟩,⟨⟨14889288754,9663676416⟩,30,false⟩,⟨⟨14133192850,9172942848⟩,22,false⟩,⟨⟨6868731727666,4458050224128⟩,23,false⟩,⟨⟨43417168450354,28179280429056⟩,32,false⟩,⟨⟨178671475090,115964116992⟩,32,true⟩,⟨⟨7236194958226,4696546738176⟩,31,false⟩,⟨⟨904524369490,587068342272⟩,28,false⟩,⟨⟨201005415442,130459631616⟩,29,true⟩,⟨⟨56532773170,36691771392⟩,24,false⟩,⟨⟨59557160242,38654705664⟩,32,true⟩,⟨⟨523451602,339738624⟩,22,false⟩,⟨⟨1608043336498,1043677052928⟩,32,false⟩,⟨⟨29778580306,19327352832⟩,31,true⟩,⟨⟨2791741906,1811939328⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_395 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1821106+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1821106+3359232*z)) : Q P (1821106+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=99) (by decide +kernel)
  have eqn : 1821106+3359232*z=5180338+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5180338,3359232⟩) (clock:=9) (gs:=[⟨⟨59610182194,38654705664⟩,32,false⟩,⟨⟨147351826,95551488⟩,17,false⟩,⟨⟨59610180754,38654705664⟩,32,false⟩,⟨⟨268245813394,173946175488⟩,31,false⟩,⟨⟨663083218,429981696⟩,16,true⟩,⟨⟨1178814610,764411904⟩,20,false⟩,⟨⟨201184365970,130459631616⟩,29,false⟩,⟨⟨5588454610,3623878656⟩,27,true⟩,⟨⟨59610183058,38654705664⟩,32,true⟩,⟨⟨9430517458,6115295232⟩,23,false⟩,⟨⟨586653630368050,380420285792256⟩,31,false⟩,⟨⟨402368745106,260919263232⟩,30,true⟩,⟨⟨268245830098,173946175488⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_396 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1825714+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1825714+3359232*z)) : Q P (1825714+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=145) (by decide +kernel)
  have eqn : 1825714+3359232*z=5184946+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5184946,3359232⟩) (clock:=9) (gs:=[⟨⟨3728950930,2415919104⟩,28,false⟩,⟨⟨5436810466354,3522410053632⟩,29,false⟩,⟨⟨1208180103634,782757789696⟩,30,true⟩,⟨⟨226533769426,146767085568⟩,26,false⟩,⟨⟨8155215699346,5283615080448⟩,28,true⟩,⟨⟨100681675282,65229815808⟩,28,false⟩,⟨⟨48931294187314,31701690482688⟩,29,true⟩,⟨⟨53757525394,34828517376⟩,16,true⟩,⟨⟨402726701458,260919263232⟩,30,true⟩,⟨⟨7457901202,4831838208⟩,29,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_402 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1853362+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1853362+3359232*z)) : Q P (1853362+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=31) (j:=47) (by decide +kernel)
  have eqn : 1853362+3359232*z=5212594+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5212594,3359232⟩) (clock:=9) (gs:=[⟨⟨468604306,301989888⟩,25,false⟩,⟨⟨341612541586,220150628352⟩,25,false⟩,⟨⟨2732900332690,1761205026816⟩,28,true⟩,⟨⟨2049675249682,1320903770112⟩,26,true⟩,⟨⟨648530059474,417942208512⟩,18,true⟩,⟨⟨1729413491986,1114512556032⟩,21,true⟩,⟨⟨1024837624882,660451885056⟩,25,true⟩,⟨⟨9007361938,5804752896⟩,15,true⟩,⟨⟨32026175794,20639121408⟩,20,true⟩,⟨⟨37956949138,24461180928⟩,25,false⟩,⟨⟨4744618642,3057647616⟩,22,true⟩,⟨⟨16869755026,10871635968⟩,27,true⟩,⟨⟨3748834450,2415919104⟩,28,true⟩,⟨⟨3748833586,2415919104⟩,28,false⟩,⟨⟨2372308786,1528823808⟩,21,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_403 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1857970+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1857970+3359232*z)) : Q P (1857970+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have eqn : 1857970+3359232*z=5217202+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5217202,3359232⟩) (clock:=9) (gs:=[⟨⟨30017192338,19327352832⟩,31,false⟩,⟨⟨135077365522,86973087744⟩,30,true⟩,⟨⟨6331751506,4076863488⟩,24,false⟩,⟨⟨50654012050,32614907904⟩,27,true⟩,⟨⟨270154713394,173946175488⟩,31,false⟩,⟨⟨90051571090,57982058496⟩,31,true⟩,⟨⟨22512892690,14495514624⟩,29,false⟩,⟨⟨180103141522,115964116992⟩,32,true⟩,⟨⟨101308017106,65229815808⟩,28,false⟩,⟨⟨810464131378,521838526464⟩,31,false⟩,⟨⟨21369659698,13759414272⟩,21,true⟩,⟨⟨7504297426,4831838208⟩,29,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_406 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1871794+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1871794+3359232*z)) : Q P (1871794+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=121) (by decide +kernel)
  have eqn : 1871794+3359232*z=5231026+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5231026,3359232⟩) (clock:=9) (gs:=[⟨⟨529043986,339738624⟩,22,false⟩,⟨⟨19045583506,12230590464⟩,24,true⟩,⟨⟨1218917352754,782757789696⟩,30,true⟩,⟨⟨4875669411634,3131031158784⟩,32,true⟩,⟨⟨592393834303282,380420285792256⟩,31,false⟩,⟨⟨812611569682,521838526464⟩,31,true⟩,⟨⟨15048362386,9663676416⟩,30,true⟩,⟨⟨1881045298,1207959552⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_411 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1894834+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1894834+3359232*z)) : Q P (1894834+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eqn : 1894834+3359232*z=5254066+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5254066,3359232⟩) (clock:=9) (gs:=[⟨⟨181375707538,115964116992⟩,32,false⟩,⟨⟨5229518630194,3343537668096⟩,21,true⟩,⟨⟨66111445399186,42268920643584⟩,31,true⟩,⟨⟨99167168100754,63403380965376⟩,30,false⟩,⟨⟨12395896012594,7925422620672⟩,27,true⟩,⟨⟨22671963442,14495514624⟩,29,true⟩,⟨⟨306071506738,195689447424⟩,28,true⟩,⟨⟨8501986450,5435817984⟩,26,false⟩,⟨⟨132843538,84934656⟩,20,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_419 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1931698+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1931698+3359232*z)) : Q P (1931698+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=96) (by decide +kernel)
  have eqn : 1931698+3359232*z=5290930+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5290930,3359232⟩) (clock:=9) (gs:=[⟨⟨237823282,150994944⟩,24,false⟩,⟨⟨25684916626,16307453952⟩,26,false⟩,⟨⟨410958666514,260919263232⟩,30,true⟩,⟨⟨3210614578,2038431744⟩,23,true⟩,⟨⟨115582126546,73383542784⟩,25,false⟩,⟨⟨877701773458,557256278016⟩,20,false⟩,⟨⟨12482869667122,7925422620672⟩,27,true⟩,⟨⟨5142783826,3265173504⟩,11,false⟩,⟨⟨520119569170,330225942528⟩,24,true⟩,⟨⟨2140409746,1358954496⟩,24,true⟩,⟨⟨34246556722,21743271936⟩,28,false⟩,⟨⟨410958680626,260919263232⟩,30,false⟩,⟨⟨462328515730,293534171136⟩,27,false⟩,⟨⟨57791064466,36691771392⟩,24,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_422 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1945522+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1945522+3359232*z)) : Q P (1945522+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=134) (by decide +kernel)
  have eqn : 1945522+3359232*z=5304754+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5304754,3359232⟩) (clock:=9) (gs:=[⟨⟨2861337394,1811939328⟩,26,false⟩,⟨⟨1810690066,1146617856⟩,19,false⟩,⟨⟨8148105298,5159780352⟩,18,true⟩,⟨⟨14485520530,9172942848⟩,22,false⟩,⟨⟨34336048690,21743271936⟩,28,true⟩,⟨⟨59611186,37748736⟩,22,false⟩,⟨⟨2146002706,1358954496⟩,24,false⟩,⟨⟨68672088370,43486543872⟩,29,true⟩,⟨⟨91562784562,57982058496⟩,31,false⟩,⟨⟨347652447634,220150628352⟩,25,false⟩,⟨⟨2414253106,1528823808⟩,21,true⟩,⟨⟨21728278162,13759414272⟩,21,false⟩,⟨⟨2716034770,1719926784⟩,18,true⟩,⟨⟨77256100306,48922361856⟩,26,true⟩,⟨⟨4292004754,2717908992⟩,25,false⟩,⟨⟨30520922770,19327352832⟩,31,true⟩,⟨⟨3815115058,2415919104⟩,28,false⟩,⟨⟨1073001106,679477248⟩,23,false⟩,⟨⟨45781380658,28991029248⟩,30,true⟩,⟨⟨4944389113234,3131031158784⟩,32,true⟩,⟨⟨7630230034,4831838208⟩,29,false⟩,⟨⟨274688281234,173946175488⟩,31,true⟩,⟨⟨1854145900594,1174136684544⟩,29,false⟩,⟨⟨14833167204754,9393093476352⟩,32,true⟩,⟨⟨463536475282,293534171136⟩,27,false⟩,⟨⟨57942059410,36691771392⟩,24,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_434 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2000818+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2000818+3359232*z)) : Q P (2000818+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=91) (j:=75) (by decide +kernel)
  have eqn : 2000818+3359232*z=5360050+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5360050,3359232⟩) (clock:=9) (gs:=[⟨⟨481860370,301989888⟩,25,false⟩,⟨⟨277551576370,173946175488⟩,31,true⟩,⟨⟨104081841298,65229815808⟩,28,true⟩,⟨⟨185034384946,115964116992⟩,32,true⟩,⟨⟨832654732690,521838526464⟩,31,false⟩,⟨⟨5620419445906,3522410053632⟩,29,false⟩,⟨⟨2497964198194,1565515579392⟩,31,true⟩,⟨⟨686086354,429981696⟩,16,false⟩,⟨⟨26020460242,16307453952⟩,26,true⟩,⟨⟨4995928508050,3131031158784⟩,32,false⟩,⟨⟨624491063506,391378894848⟩,29,true⟩,⟨⟨39030691474,24461180928⟩,25,true⟩,⟨⟨8673486994,5435817984⟩,26,true⟩,⟨⟨3659127346,2293235712⟩,20,false⟩,⟨⟨138775792690,86973087744⟩,30,true⟩,⟨⟨2891162386,1811939328⟩,26,false⟩,⟨⟨23129299090,14495514624⟩,29,true⟩,⟨⟨304927282,191102976⟩,18,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_435 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2005426+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2005426+3359232*z)) : Q P (2005426+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=115) (j:=104) (by decide +kernel)
  have eqn : 2005426+3359232*z=5364658+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5364658,3359232⟩) (clock:=9) (gs:=[⟨⟨30142162,18874368⟩,21,false⟩,⟨⟨23149180306,14495514624⟩,29,false⟩,⟨⟨185193441586,115964116992⟩,32,false⟩,⟨⟨185193435538,115964116992⟩,32,false⟩,⟨⟨18540254674,11609505792⟩,16,false⟩,⟨⟨833370458770,521838526464⟩,31,false⟩,⟨⟨2812625298226,1761205026816⟩,28,true⟩,⟨⟨104171307346,65229815808⟩,28,true⟩,⟨⟨61731144082,38654705664⟩,32,false⟩,⟨⟨7716393010,4831838208⟩,29,true⟩,⟨⟨7500334019122,4696546738176⟩,31,false⟩,⟨⟨16480226098,10319560704⟩,19,false⟩,⟨⟨312513916978,195689447424⟩,28,false⟩,⟨⟨2500111335826,1565515579392⟩,31,true⟩,⟨⟨6510706642,4076863488⟩,24,false⟩,⟨⟨29298179890,18345885696⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_437 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2014642+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2014642+3359232*z)) : Q P (2014642+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=35) (j:=119) (by decide +kernel)
  have eqn : 2014642+3359232*z=5373874+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5373874,3359232⟩) (clock:=9) (gs:=[⟨⟨67936402,42467328⟩,19,true⟩,⟨⟨30918610738,19327352832⟩,31,false⟩,⟨⟨4347928882,2717908992⟩,25,false⟩,⟨⟨92755816210,57982058496⟩,31,false⟩,⟨⟨3756610557586,2348273369088⟩,30,true⟩,⟨⟨556534897426,347892350976⟩,32,true⟩,⟨⟨90581842,56623104⟩,21,false⟩,⟨⟨11594475730,7247757312⟩,28,false⟩,⟨⟨92755805842,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_439 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2023858+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2023858+3359232*z)) : Q P (2023858+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=88) (by decide +kernel)
  have eqn : 2023858+3359232*z=5383090+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5383090,3359232⟩) (clock:=9) (gs:=[⟨⟨181474354,113246208⟩,22,false⟩,⟨⟨14699423890,9172942848⟩,22,false⟩,⟨⟨1837427986,1146617856⟩,19,true⟩,⟨⟨313587710866,195689447424⟩,28,true⟩,⟨⟨557489263762,347892350976⟩,32,false⟩,⟨⟨30971625778,19327352832⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_459 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2116018+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2116018+3359232*z)) : Q P (2116018+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=91) (j:=64) (by decide +kernel)
  have eqn : 2116018+3359232*z=5475250+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5475250,3359232⟩) (clock:=9) (gs:=[⟨⟨7875470386,4831838208⟩,29,false⟩,⟨⟨106318850194,65229815808⟩,28,true⟩,⟨⟨6644927890,4076863488⟩,24,false⟩,⟨⟨53159423122,32614907904⟩,27,false⟩,⟨⟨47252820754,28991029248⟩,30,true⟩,⟨⟨5606657938,3439853568⟩,19,true⟩,⟨⟨1275826165138,782757789696⟩,30,false⟩,⟨⟨70879231378,43486543872⟩,29,false⟩,⟨⟨984433618,603979776⟩,26,false⟩,⟨⟨4429951282,2717908992⟩,25,true⟩,⟨⟨7875468946,4831838208⟩,29,false⟩,⟨⟨63003751570,38654705664⟩,32,true⟩,⟨⟨43802002,26873856⟩,12,false⟩,⟨⟨94505612338,57982058496⟩,31,false⟩,⟨⟨31501870642,19327352832⟩,31,false⟩,⟨⟨1968866866,1207959552⟩,27,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_461 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2125234+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2125234+3359232*z)) : Q P (2125234+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eqn : 2125234+3359232*z=5484466+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5484466,3359232⟩) (clock:=9) (gs:=[⟨⟨7888722994,4831838208⟩,29,false⟩,⟨⟨94664675890,57982058496⟩,31,true⟩,⟨⟨702011602,429981696⟩,16,false⟩,⟨⟨26624440018,16307453952⟩,26,true⟩,⟨⟨7888721554,4831838208⟩,29,false⟩,⟨⟨63109772434,38654705664⟩,32,true⟩,⟨⟨986090194,603979776⟩,26,true⟩,⟨⟨94664662066,57982058496⟩,31,true⟩,⟨⟨1703963920690,1043677052928⟩,32,false⟩,⟨⟨8424138034,5159780352⟩,18,true⟩,⟨⟨5916541330,3623878656⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_475 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2189746+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2189746+3359232*z)) : Q P (2189746+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=51) (by decide +kernel)
  have eqn : 2189746+3359232*z=5548978+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5548978,3359232⟩) (clock:=9) (gs:=[⟨⟨15963031954,9663676416⟩,30,false⟩,⟨⟨31926063826,19327352832⟩,31,false⟩,⟨⟨104733452408626,63403380965376⟩,30,false⟩,⟨⟨545486731282,330225942528⟩,24,false⟩,⟨⟨157100178609298,95105071448064⟩,29,false⟩,⟨⟨2454690290770,1486016741376⟩,23,true⟩,⟨⟨15516067023154,9393093476352⟩,32,true⟩,⟨⟨561200338,339738624⟩,22,true⟩,⟨⟨63852128146,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_480 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2212786+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2212786+3359232*z)) : Q P (2212786+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eqn : 2212786+3359232*z=5572018+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5572018,3359232⟩) (clock:=9) (gs:=[⟨⟨187843474,113246208⟩,22,false⟩,⟨⟨1502747794,905969664⟩,25,true⟩,⟨⟨16029309970,9663676416⟩,30,true⟩,⟨⟨1643254915474,990677827584⟩,24,false⟩,⟨⟨30430646578,18345885696⟩,23,true⟩,⟨⟨821627458354,495338913792⟩,23,true⟩,⟨⟨216395709202,130459631616⟩,29,true⟩,⟨⟨1001831986,603979776⟩,26,true⟩,⟨⟨24043967794,14495514624⟩,29,true⟩,⟨⟨6010992082,3623878656⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_484 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2231218+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2231218+3359232*z)) : Q P (2231218+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=45) (by decide +kernel)
  have eqn : 2231218+3359232*z=5590450+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5590450,3359232⟩) (clock:=9) (gs:=[⟨⟨192988016434,115964116992⟩,32,false⟩,⟨⟨15632029331218,9393093476352⟩,32,false⟩,⟨⟨17586032997394,10567230160896⟩,29,false⟩,⟨⟨140688263979154,84537841287168⟩,32,false⟩,⟨⟨1648690593490,990677827584⟩,24,false⟩,⟨⟨13189524747922,7925422620672⟩,27,true⟩,⟨⟨11449240210,6879707136⟩,20,false⟩,⟨⟨318034450,191102976⟩,18,true⟩,⟨⟨192988032562,115964116992⟩,32,true⟩,⟨⟨8041168018,4831838208⟩,29,true⟩,⟨⟨1005146002,603979776⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_488 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2249650+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2249650+3359232*z)) : Q P (2249650+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=27) (j:=92) (by decide +kernel)
  have eqn : 2249650+3359232*z=5608882+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5608882,3359232⟩) (clock:=9) (gs:=[⟨⟨2016919954,1207959552⟩,27,false⟩,⟨⟨435654706834,260919263232⟩,30,false⟩,⟨⟨54456838354,32614907904⟩,27,true⟩,⟨⟨18152280370,10871635968⟩,27,true⟩,⟨⟨3920892576562,2348273369088⟩,30,false⟩,⟨⟨27228420658,16307453952⟩,26,false⟩,⟨⟨35288033173714,21134460321792⟩,30,false⟩,⟨⟨217827365266,130459631616⟩,29,true⟩,⟨⟨122527893970,73383542784⟩,25,false⟩,⟨⟨930446194834,557256278016⟩,20,false⟩,⟨⟨13233012548914,7925422620672⟩,27,true⟩,⟨⟨5451833170,3265173504⟩,11,false⟩,⟨⟨551375522578,330225942528⟩,24,true⟩,⟨⟨145218244402,86973087744⟩,30,true⟩,⟨⟨7657993522,4586471424⟩,21,false⟩,⟨⟨217827371314,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_500 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2304946+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2304946+3359232*z)) : Q P (2304946+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=109) (by decide +kernel)
  have eqn : 2304946+3359232*z=5664178+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5664178,3359232⟩) (clock:=9) (gs:=[⟨⟨1018402066,603979776⟩,26,false⟩,⟨⟨7733490706,4586471424⟩,21,false⟩,⟨⟨293299795666,173946175488⟩,31,true⟩,⟨⟨195533197138,115964116992⟩,32,false⟩,⟨⟨439949693458,260919263232⟩,30,false⟩,⟨⟨15838188964498,9393093476352⟩,32,true⟩,⟨⟨879899389714,521838526464⟩,31,false⟩,⟨⟨195533197714,115964116992⟩,32,true⟩,⟨⟨46400945554,27518828544⟩,22,true⟩,⟨⟨16294433554,9663676416⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_504 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2323378+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2323378+3359232*z)) : Q P (2323378+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=64) (by decide +kernel)
  have eqn : 2323378+3359232*z=5682610+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5682610,3359232⟩) (clock:=9) (gs:=[⟨⟨255429010,150994944⟩,24,false⟩,⟨⟨1149430546,679477248⟩,23,false⟩,⟨⟨8979922,5308416⟩,16,false⟩,⟨⟨12260586034,7247757312⟩,28,true⟩,⟨⟨220690549810,130459631616⟩,29,false⟩,⟨⟨5818989106,3439853568⟩,19,true⟩,⟨⟨3972429900082,2348273369088⟩,30,false⟩,⟨⟨139655738674,82556485632⟩,22,true⟩,⟨⟨18641790802,11019960576⟩,8,false⟩,⟨⟨8937967275730,5283615080448⟩,28,true⟩,⟨⟨744830606098,440301256704⟩,26,false⟩,⟨⟨40220852728978,23776267862016⟩,27,false⟩,⟨⟨628450823890,371504185344⟩,21,true⟩,⟨⟨662071649842,391378894848⟩,29,true⟩,⟨⟨3972429894034,2348273369088⟩,30,false⟩,⟨⟨17875934523154,10567230160896⟩,29,true⟩,⟨⟨837934430770,495338913792⟩,23,false⟩,⟨⟨53627803569298,31701690482688⟩,29,false⟩,⟨⟨6703475446162,3962711310336⟩,26,true⟩,⟨⟨8173724050,4831838208⟩,29,true⟩]) (by decide +kernel) (z-1) live below

end CollatzConjecture.Row314CompSixRank
