import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray59049_16862 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (38852146+136048896*z)) (large : base*unit≤fee (38852146+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (38852146+136048896*z)) : Q P (38852146+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=192) (j:=130) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=136) (j:=109) (by decide +kernel)
  have eq : 38852146+136048896*z=310949938+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨310949938,136048896⟩) (clock:=8) (gs:=[⟨⟨795134016946,347892350976⟩,32,false⟩,⟨⟨53068789522,23219011584⟩,17,false⟩,⟨⟨48304391529394,21134460321792⟩,30,true⟩,⟨⟨3396402529714,1486016741376⟩,23,false⟩,⟨⟨99391752082,43486543872⟩,29,false⟩,⟨⟨96608783024146,42268920643584⟩,31,false⟩,⟨⟨2417946721714,1057916215296⟩,13,false⟩,⟨⟨20378415168946,8916100448256⟩,24,false⟩,⟨⟨144913174540210,63403380965376⟩,30,true⟩,⟨⟨402991120306,176319369216⟩,12,true⟩,⟨⟨1132134175666,495338913792⟩,23,false⟩,⟨⟨21468618442162,9393093476352⟩,32,false⟩,⟨⟨88348223890,38654705664⟩,32,false⟩,⟨⟨167723581330,73383542784⟩,25,false⟩,⟨⟨2547301891474,1114512556032⟩,21,true⟩,⟨⟨318412736434,139314069504⟩,18,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_18938 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (43635250+136048896*z)) (large : base*unit≤fee (43635250+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43635250+136048896*z)) : Q P (43635250+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=68) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=77) (j:=123) (by decide +kernel)
  have eq : 43635250+136048896*z=315733042+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨315733042,136048896⟩) (clock:=8) (gs:=[⟨⟨3633142289842,1565515579392⟩,31,false⟩,⟨⟨766365951826,330225942528⟩,24,false⟩,⟨⟨85151772370,36691771392⟩,24,false⟩,⟨⟨89707216978,38654705664⟩,32,true⟩,⟨⟨2299097853874,990677827584⟩,24,false⟩,⟨⟨8174570145202,3522410053632⟩,29,false⟩,⟨⟨151380928594,65229815808⟩,28,false⟩,⟨⟨10899426858706,4696546738176⟩,31,false⟩,⟨⟨12261855215026,5283615080448⟩,28,false⟩,⟨⟨588569050332082,253613523861504⟩,32,true⟩,⟨⟨862161694642,371504185344⟩,21,false⟩,⟨⟨454142785618,195689447424⟩,28,false⟩,⟨⟨510910633810,220150628352⟩,25,false⟩,⟨⟨646621270930,278628139008⟩,19,true⟩,⟨⟨21798853688242,9393093476352⟩,32,true⟩,⟨⟨20691880649650,8916100448256⟩,24,true⟩,⟨⟨2422094854546,1043677052928⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_18953 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (43669810+136048896*z)) (large : base*unit≤fee (43669810+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43669810+136048896*z)) : Q P (43669810+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=95) (by decide +kernel)
  have eq : 43669810+136048896*z=179718706+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨179718706,136048896⟩) (clock:=8) (gs:=[⟨⟨459560975122,347892350976⟩,32,false⟩,⟨⟨1272028875942322,962938848411648⟩,26,true⟩,⟨⟨55836658477522,42268920643584⟩,31,true⟩,⟨⟨387754572754,293534171136⟩,27,true⟩,⟨⟨1034012193490,782757789696⟩,30,false⟩,⟨⟨11179941286834,8463329722368⟩,16,false⟩,⟨⟨18612219483154,14089640214528⟩,31,true⟩,⟨⟨459560974258,347892350976⟩,32,true⟩,⟨⟨775509144274,587068342272⟩,28,false⟩,⟨⟨335019950324146,253613523861504⟩,32,false⟩,⟨⟨125632481371570,95105071448064⟩,29,true⟩,⟨⟨17667067692466,13374150672384⟩,23,false⟩,⟨⟨9306109730962,7044820107264⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_19049 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (43890994+136048896*z)) (large : base*unit≤fee (43890994+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43890994+136048896*z)) : Q P (43890994+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  have eq : 43890994+136048896*z=179939890+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨179939890,136048896⟩) (clock:=8) (gs:=[⟨⟨43136866450,32614907904⟩,27,false⟩,⟨⟨31446775651762,23776267862016⟩,27,true⟩,⟨⟨1035284793778,782757789696⟩,30,false⟩,⟨⟨15723387805618,11888133931008⟩,26,false⟩,⟨⟨2487489086386,1880739938304⟩,17,false⟩,⟨⟨19899912691090,15045919506432⟩,20,false⟩,⟨⟨6633304230322,5015306502144⟩,20,true⟩,⟨⟨291173848210,220150628352⟩,25,false⟩,⟨⟨19171940626,14495514624⟩,29,true⟩,⟨⟨10482258545074,7925422620672⟩,27,false⟩,⟨⟨582347696914,440301256704⟩,26,false⟩,⟨⟨4549591378,3439853568⟩,19,false⟩,⟨⟨86273732530,65229815808⟩,28,true⟩,⟨⟨2274795730,1719926784⟩,18,false⟩,⟨⟨41929034896306,31701690482688⟩,29,false⟩,⟨⟨57515822866,43486543872⟩,29,false⟩,⟨⟨2696054194,2038431744⟩,23,true⟩,⟨⟨38343883186,28991029248⟩,30,true⟩,⟨⟨142174738,107495424⟩,14,true⟩,⟨⟨194115913138,146767085568⟩,26,true⟩,⟨⟨115031652274,86973087744⟩,30,true⟩,⟨⟨1797369778,1358954496⟩,24,true⟩,⟨⟨337007026,254803968⟩,20,true⟩,⟨⟨1164696358834,880602513408⟩,27,false⟩,⟨⟨258821412274,195689447424⟩,28,false⟩,⟨⟨74890450,56623104⟩,21,false⟩,⟨⟨898685362,679477248⟩,23,false⟩,⟨⟨758265778,573308928⟩,18,true⟩,⟨⟨12781293490,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_19071 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (43941682+136048896*z)) (large : base*unit≤fee (43941682+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43941682+136048896*z)) : Q P (43941682+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=145) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=177) (j:=139) (by decide +kernel)
  have eq : 43941682+136048896*z=316039474+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨316039474,136048896⟩) (clock:=8) (gs:=[⟨⟨340937663410,146767085568⟩,26,false⟩,⟨⟨2045625980338,880602513408⟩,27,false⟩,⟨⟨404074267570,173946175488⟩,31,true⟩,⟨⟨7273336818322,3131031158784⟩,32,false⟩,⟨⟨255703247506,110075314176⟩,24,false⟩,⟨⟨21820010453938,9393093476352⟩,32,true⟩,⟨⟨808148534194,347892350976⟩,32,false⟩,⟨⟨1212222800818,521838526464⟩,31,false⟩,⟨⟨10910005207570,4696546738176⟩,31,true⟩,⟨⟨7273336805074,3131031158784⟩,32,true⟩,⟨⟨1363750650802,587068342272⟩,28,false⟩,⟨⟨10910005206418,4696546738176⟩,31,false⟩,⟨⟨9205316892082,3962711310336⟩,26,false⟩,⟨⟨9205316892370,3962711310336⟩,26,true⟩,⟨⟨1022812988050,440301256704⟩,26,true⟩,⟨⟨2424445600690,1043677052928⟩,32,false⟩,⟨⟨13807975335346,5944066965504⟩,25,false⟩,⟨⟨36821267560882,15850845241344⟩,28,false⟩,⟨⟨1725996916882,743008370688⟩,22,true⟩,⟨⟨12273755849650,5283615080448⟩,28,false⟩,⟨⟨17475718778290,7522959753216⟩,19,true⟩,⟨⟨10910005199794,4696546738176⟩,31,true⟩,⟨⟨767109740626,330225942528⟩,24,true⟩,⟨⟨9205316887474,3962711310336⟩,26,false⟩,⟨⟨647248843666,278628139008⟩,19,true⟩,⟨⟨1534219479442,660451885056⟩,25,false⟩,⟨⟨12273755835538,5283615080448⟩,28,true⟩,⟨⟨2588995371538,1114512556032⟩,21,false⟩,⟨⟨2045625972562,880602513408⟩,27,false⟩,⟨⟨32730015558034,14089640214528⟩,31,false⟩,⟨⟨11650479170482,5015306502144⟩,20,false⟩,⟨⟨6136877916946,2641807540224⟩,27,true⟩,⟨⟨1363750648210,587068342272⟩,28,true⟩,⟨⟨745630666943410,320979616137216⟩,26,false⟩,⟨⟨147285070013458,63403380965376⟩,30,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_19822 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (45671986+136048896*z)) (large : base*unit≤fee (45671986+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (45671986+136048896*z)) : Q P (45671986+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=99) (j:=240) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=93) (j:=196) (by decide +kernel)
  have eq : 45671986+136048896*z=317769778+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨317769778,136048896⟩) (clock:=8) (gs:=[⟨⟨12340954175410,5283615080448⟩,28,false⟩,⟨⟨7996938305666482,3423782572130304⟩,31,true⟩,⟨⟨15993876611332018,6847565144260608⟩,32,false⟩,⟨⟨444274350314770,190210142896128⟩,30,false⟩,⟨⟨1999234576416178,855945643032576⟩,29,true⟩,⟨⟨5997703729248658,2567836929097728⟩,29,false⟩,⟨⟨1332823050944146,570630428688384⟩,30,true⟩,⟨⟨23990814917002162,10271347716390912⟩,31,false⟩,⟨⟨215917334253019666,92442129447518208⟩,31,true⟩,⟨⟨1777097401259410,760840571584512⟩,32,true⟩,⟨⟨592365800419858,253613523861504⟩,32,false⟩,⟨⟨2665646101889362,1141260857376768⟩,31,true⟩,⟨⟨666411525472402,285315214344192⟩,29,false⟩,⟨⟨3998469152838034,1711891286065152⟩,30,false⟩,⟨⟨4498277796943282,1925877696823296⟩,27,true⟩,⟨⟨107958667126635442,46221064723759104⟩,30,false⟩,⟨⟨333205762736530,142657607172096⟩,28,true⟩,⟨⟨203143278610,86973087744⟩,30,true⟩,⟨⟨3656579015314,1565515579392⟩,31,false⟩,⟨⟨749712966249394,320979616137216⟩,26,false⟩,⟨⟨6170477088466,2641807540224⟩,27,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_23423 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (53968690+136048896*z)) (large : base*unit≤fee (53968690+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (53968690+136048896*z)) : Q P (53968690+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=245) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=89) (j:=246) (by decide +kernel)
  have eq : 53968690+136048896*z=326066482+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨326066482,136048896⟩) (clock:=8) (gs:=[⟨⟨9770961682,4076863488⟩,24,true⟩,⟨⟨2171324818,905969664⟩,25,true⟩,⟨⟨1030531474,429981696⟩,16,false⟩,⟨⟨7504101191602,3131031158784⟩,32,true⟩,⟨⟨138964834738,57982058496⟩,31,false⟩,⟨⟨312670878130,130459631616⟩,29,false⟩,⟨⟨19541929906,8153726976⟩,25,true⟩,⟨⟨128816434,53747712⟩,13,true⟩,⟨⟨3664112050,1528823808⟩,21,true⟩,⟨⟨10992336274,4586471424⟩,21,true⟩,⟨⟨1374042034,573308928⟩,18,true⟩,⟨⟨34741196722,14495514624⟩,29,false⟩,⟨⟨277929573778,115964116992⟩,32,false⟩,⟨⟨92643191218,38654705664⟩,32,false⟩,⟨⟨1876024622674,782757789696⟩,30,false⟩,⟨⟨75978997218226,31701690482688⟩,29,true⟩,⟨⟨7123030989202,2972033482752⟩,24,false⟩,⟨⟨16884221603986,7044820107264⟩,30,true⟩,⟨⟨2110527700498,880602513408⟩,27,true⟩,⟨⟨2501366163346,1043677052928⟩,32,false⟩,⟨⟨11256147735058,4696546738176⟩,31,true⟩,⟨⟨13522629142450,5642219814912⟩,17,false⟩,⟨⟨202610659231666,84537841287168⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_25499 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (58751794+136048896*z)) (large : base*unit≤fee (58751794+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (58751794+136048896*z)) : Q P (58751794+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=215) (j:=177) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=174) (j:=166) (by decide +kernel)
  have eq : 58751794+136048896*z=330849586+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨330849586,136048896⟩) (clock:=8) (gs:=[⟨⟨23500546066,9663676416⟩,30,false⟩,⟨⟨1269029487538,521838526464⟩,31,false⟩,⟨⟨3613759751602,1486016741376⟩,23,false⟩,⟨⟨2141487259570,880602513408⟩,27,false⟩,⟨⟨48785756632210,20061226008576⟩,22,false⟩,⟨⟨6098219579026,2507653251072⟩,19,true⟩,⟨⟨616748330761138,253613523861504⟩,32,true⟩,⟨⟨903439937458,371504185344⟩,21,false⟩,⟨⟨475886057554,195689447424⟩,28,false⟩,⟨⟨535371814738,220150628352⟩,25,false⟩,⟨⟨677579953042,278628139008⟩,19,true⟩,⟨⟨22842530741170,9393093476352⟩,32,true⟩,⟨⟨21682558477234,8916100448256⟩,24,true⟩,⟨⟨2538058971538,1043677052928⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_25514 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (58786354+136048896*z)) (large : base*unit≤fee (58786354+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (58786354+136048896*z)) : Q P (58786354+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=124) (j:=105) (by decide +kernel)
  have eq : 58786354+136048896*z=330884146+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨330884146,136048896⟩) (clock:=8) (gs:=[⟨⟨846108031762,347892350976⟩,32,false⟩,⟨⟨2341960929733042,962938848411648⟩,26,true⟩,⟨⟨102802125859282,42268920643584⟩,31,true⟩,⟨⟨713903651794,293534171136⟩,27,true⟩,⟨⟨1903743070930,782757789696⟩,30,false⟩,⟨⟨20583640978354,8463329722368⟩,16,false⟩,⟨⟨34267375277074,14089640214528⟩,31,true⟩,⟨⟨51401062864306,21134460321792⟩,30,false⟩,⟨⟨11422458414226,4696546738176⟩,31,false⟩,⟨⟨178475912722,73383542784⟩,25,true⟩,⟨⟨2855614603186,1174136684544⟩,29,false⟩,⟨⟨7614972275410,3131031158784⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_25610 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (59007538+136048896*z)) (large : base*unit≤fee (59007538+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (59007538+136048896*z)) : Q P (59007538+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=131) (j:=177) (by decide +kernel)
  have eq : 59007538+136048896*z=195056434+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨195056434,136048896⟩) (clock:=8) (gs:=[⟨⟨420846696370,293534171136⟩,27,false⟩,⟨⟨1262540089234,880602513408⟩,27,true⟩,⟨⟨1496343809458,1043677052928⟩,32,false⟩,⟨⟨22193087410,15479341056⟩,18,false⟩,⟨⟨3463758802,2415919104⟩,28,true⟩,⟨⟨27710070706,19327352832⟩,31,false⟩,⟨⟨498781272466,347892350976⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_25632 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (59058226+136048896*z)) (large : base*unit≤fee (59058226+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (59058226+136048896*z)) : Q P (59058226+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=57) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=38) (j:=38) (by decide +kernel)
  have eq : 59058226+136048896*z=331156018+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨331156018,136048896⟩) (clock:=8) (gs:=[⟨⟨47044624402,19327352832⟩,31,false⟩,⟨⟨1851958684224946,760840571584512⟩,32,false⟩,⟨⟨1808553402514,743008370688⟩,22,true⟩,⟨⟨3215206048402,1320903770112⟩,26,false⟩,⟨⟨25721648387218,10567230160896⟩,29,true⟩,⟨⟨423401619538,173946175488⟩,31,false⟩,⟨⟨115747417741330,47552535724032⟩,28,true⟩,⟨⟨68591062365202,28179280429056⟩,32,true⟩,⟨⟨7234213608370,2972033482752⟩,24,false⟩,⟨⟨1607603022226,660451885056⟩,25,false⟩,⟨⟨12860824177810,5283615080448⟩,28,true⟩,⟨⟨2712830099986,1114512556032⟩,21,false⟩,⟨⟨2143470696274,880602513408⟩,27,false⟩,⟨⟨34295531137426,14089640214528⟩,31,false⟩,⟨⟨12207735448498,5015306502144⟩,20,false⟩,⟨⟨6430412088082,2641807540224⟩,27,true⟩,⟨⟨1428980464018,587068342272⟩,28,true⟩,⟨⟨781295068736434,320979616137216⟩,26,false⟩,⟨⟨154329890120722,63403380965376⟩,30,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_26383 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (60788530+136048896*z)) (large : base*unit≤fee (60788530+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (60788530+136048896*z)) : Q P (60788530+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=31) (j:=31) (by decide +kernel)
  have eq : 60788530+136048896*z=196837426+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨196837426,136048896⟩) (clock:=8) (gs:=[⟨⟨167778491410,115964116992⟩,32,false⟩,⟨⟨3302384046429106,2282521714753536⟩,32,false⟩,⟨⟨755003211346,521838526464⟩,31,true⟩,⟨⟨3317885362,2293235712⟩,20,true⟩,⟨⟨9953656210,6879707136⟩,20,true⟩,⟨⟨1244207026,859963392⟩,17,true⟩,⟨⟨3413458,2359296⟩,18,false⟩,⟨⟨40961458,28311552⟩,20,true⟩,⟨⟨55926163378,38654705664⟩,32,false⟩,⟨⟨849378604978,587068342272⟩,28,false⟩,⟨⟨637033953682,440301256704⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_26957 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (62111026+136048896*z)) (large : base*unit≤fee (62111026+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (62111026+136048896*z)) : Q P (62111026+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=142) (j:=118) (by decide +kernel)
  have eq : 62111026+136048896*z=198159922+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨198159922,136048896⟩) (clock:=8) (gs:=[⟨⟨7037739442,4831838208⟩,29,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_29297 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (67502386+136048896*z)) (large : base*unit≤fee (67502386+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (67502386+136048896*z)) : Q P (67502386+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=55) (by decide +kernel)
  have eq : 67502386+136048896*z=203551282+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨203551282,136048896⟩) (clock:=8) (gs:=[⟨⟨28916864146,19327352832⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_29873 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (68829490+136048896*z)) (large : base*unit≤fee (68829490+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68829490+136048896*z)) : Q P (68829490+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=69) (j:=139) (by decide +kernel)
  have eq : 68829490+136048896*z=340927282+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨340927282,136048896⟩) (clock:=8) (gs:=[⟨⟨145298243602,57982058496⟩,31,false⟩,⟨⟨268116124577554,106993205379072⟩,26,false⟩,⟨⟨59581361017234,23776267862016⟩,27,true⟩,⟨⟨70614946410418,28179280429056⟩,32,false⟩,⟨⟨635534517713842,253613523861504⟩,32,true⟩,⟨⟨930958766002,371504185344⟩,21,false⟩,⟨⟨490381572178,195689447424⟩,28,false⟩,⟨⟨551679268690,220150628352⟩,25,false⟩,⟨⟨698219074450,278628139008⟩,19,true⟩,⟨⟨23538315443122,9393093476352⟩,32,true⟩,⟨⟨22343010362290,8916100448256⟩,24,true⟩,⟨⟨2615368382866,1043677052928⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_29888 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (68864050+136048896*z)) (large : base*unit≤fee (68864050+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68864050+136048896*z)) : Q P (68864050+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=117) (j:=128) (by decide +kernel)
  have eq : 68864050+136048896*z=204912946+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨204912946,136048896⟩) (clock:=8) (gs:=[⟨⟨14555152306,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_30006 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (69135922+136048896*z)) (large : base*unit≤fee (69135922+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (69135922+136048896*z)) : Q P (69135922+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=150) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=52) (j:=152) (by decide +kernel)
  have eq : 69135922+136048896*z=341233714+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨341233714,136048896⟩) (clock:=8) (gs:=[⟨⟨368116753330,146767085568⟩,26,false⟩,⟨⟨2208700519858,880602513408⟩,27,false⟩,⟨⟨2617719133618,1043677052928⟩,32,false⟩,⟨⟨72714420370,28991029248⟩,30,false⟩,⟨⟨981644673970,391378894848⟩,29,false⟩,⟨⟨92029188178,36691771392⟩,24,false⟩,⟨⟨7075822308274,2821109907456⟩,16,false⟩,⟨⟨5724951738205618,2282521714753536⟩,32,false⟩,⟨⟨5889868043410,2348273369088⟩,30,true⟩,⟨⟨1308859564978,521838526464⟩,31,false⟩,⟨⟨11779736085010,4696546738176⟩,31,true⟩,⟨⟨7853157390034,3131031158784⟩,32,true⟩,⟨⟨1472467010482,587068342272⟩,28,false⟩,⟨⟨11779736083858,4696546738176⟩,31,false⟩,⟨⟨9939152319922,3962711310336⟩,26,false⟩,⟨⟨9939152320210,3962711310336⟩,26,true⟩,⟨⟨1104350257810,440301256704⟩,26,true⟩,⟨⟨2617719129010,1043677052928⟩,32,false⟩,⟨⟨232948882450,92876046336⟩,19,false⟩,⟨⟨212035249447858,84537841287168⟩,32,true⟩,⟨⟨145428840370,57982058496⟩,31,false⟩,⟨⟨2729869714,1088391168⟩,11,true⟩,⟨⟨872573042098,347892350976⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_32060 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (73868338+136048896*z)) (large : base*unit≤fee (73868338+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (73868338+136048896*z)) : Q P (73868338+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=144) (by decide +kernel)
  have eq : 73868338+136048896*z=209917234+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨209917234,136048896⟩) (clock:=8) (gs:=[⟨⟨14910611410,9663676416⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_32075 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (73902898+136048896*z)) (large : base*unit≤fee (73902898+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (73902898+136048896*z)) : Q P (73902898+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have eq : 73902898+136048896*z=209951794+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨209951794,136048896⟩) (clock:=8) (gs:=[⟨⟨536870386450,347892350976⟩,32,false⟩,⟨⟨1486015286700466,962938848411648⟩,26,true⟩,⟨⟨65229751953874,42268920643584⟩,31,true⟩,⟨⟨452984388562,293534171136⟩,27,true⟩,⟨⟨1207958368978,782757789696⟩,30,false⟩,⟨⟨13060681225138,8463329722368⟩,16,false⟩,⟨⟨21743250641938,14089640214528⟩,31,true⟩,⟨⟨536870385586,347892350976⟩,32,true⟩,⟨⟨905968775890,587068342272⟩,28,false⟩,⟨⟨391378511182258,253613523861504⟩,32,false⟩,⟨⟨146766941693362,95105071448064⟩,29,true⟩,⟨⟨20639101175218,13374150672384⟩,23,false⟩,⟨⟨10871625310354,7044820107264⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_32193 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (74174770+136048896*z)) (large : base*unit≤fee (74174770+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (74174770+136048896*z)) : Q P (74174770+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=240) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=115) (j:=185) (by decide +kernel)
  have eq : 74174770+136048896*z=346272562+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨346272562,136048896⟩) (clock:=8) (gs:=[⟨⟨373552571314,146767085568⟩,26,false⟩,⟨⟨2241315427762,880602513408⟩,27,false⟩,⟨⟨442728973234,173946175488⟩,31,true⟩,⟨⟨7969121520274,3131031158784⟩,32,false⟩,⟨⟨280164428434,110075314176⟩,24,false⟩,⟨⟨23907364559794,9393093476352⟩,32,true⟩,⟨⟨885457945522,347892350976⟩,32,false⟩,⟨⟨1328186917810,521838526464⟩,31,false⟩,⟨⟨11953682260498,4696546738176⟩,31,true⟩,⟨⟨7969121507026,3131031158784⟩,32,true⟩,⟨⟨1494210282418,587068342272⟩,28,false⟩,⟨⟨11953682259346,4696546738176⟩,31,false⟩,⟨⟨10085919405490,3962711310336⟩,26,false⟩,⟨⟨10085919405778,3962711310336⟩,26,true⟩,⟨⟨1120657711762,440301256704⟩,26,true⟩,⟨⟨2656373834674,1043677052928⟩,32,false⟩,⟨⟨15128879105458,5944066965504⟩,25,false⟩,⟨⟨40343677614514,15850845241344⟩,28,false⟩,⟨⟨1891109888146,743008370688⟩,22,true⟩,⟨⟨13447892534194,5283615080448⟩,28,false⟩,⟨⟨19147487612338,7522959753216⟩,19,true⟩,⟨⟨11953682252722,4696546738176⟩,31,true⟩,⟨⟨840493283410,330225942528⟩,24,true⟩,⟨⟨10085919400882,3962711310336⟩,26,false⟩,⟨⟨709166207890,278628139008⟩,19,true⟩,⟨⟨1680986565010,660451885056⟩,25,false⟩,⟨⟨13447892520082,5283615080448⟩,28,true⟩,⟨⟨2836664828434,1114512556032⟩,21,false⟩,⟨⟨2241315419986,880602513408⟩,27,false⟩,⟨⟨35861046716818,14089640214528⟩,31,false⟩,⟨⟨12764991726514,5015306502144⟩,20,false⟩,⟨⟨6723946259218,2641807540224⟩,27,true⟩,⟨⟨1494210279826,587068342272⟩,28,true⟩,⟨⟨816959470529458,320979616137216⟩,26,false⟩,⟨⟨161374710227986,63403380965376⟩,30,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_36449 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (83980594+136048896*z)) (large : base*unit≤fee (83980594+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (83980594+136048896*z)) : Q P (83980594+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=101) (j:=79) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=106) (j:=266) (by decide +kernel)
  have eq : 83980594+136048896*z=356078386+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨356078386,136048896⟩) (clock:=8) (gs:=[⟨⟨8194792855474,3131031158784⟩,32,false⟩,⟨⟨26883017962395058,10271347716390912⟩,31,false⟩,⟨⟨4480502993737138,1711891286065152⟩,30,false⟩,⟨⟨5974003991649682,2282521714753536⟩,32,false⟩,⟨⟨1991334663881650,760840571584512⟩,32,true⟩,⟨⟨82972277661106,31701690482688⟩,29,false⟩,⟨⟨105011788915090,40122452017152⟩,23,true⟩,⟨⟨73753135696018,28179280429056⟩,32,true⟩,⟨⟨20743069414546,7925422620672⟩,27,true⟩,⟨⟨11667976545682,4458050224128⟩,23,false⟩,⟨⟨324110459602,123834728448⟩,21,true⟩,⟨⟨6914356472242,2641807540224⟩,27,true⟩,⟨⟨331889110670098,126806761930752⟩,31,false⟩,⟨⟨2592883677106,990677827584⟩,24,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_36545 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (84201778+136048896*z)) (large : base*unit≤fee (84201778+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (84201778+136048896*z)) : Q P (84201778+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=114) (j:=84) (by decide +kernel)
  have eq : 84201778+136048896*z=220250674+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨220250674,136048896⟩) (clock:=8) (gs:=[⟨⟨5866726834,3623878656⟩,27,false⟩,⟨⟨2851229262034,1761205026816⟩,28,false⟩,⟨⟨9622898759314,5944066965504⟩,25,false⟩,⟨⟨2338364398517650,1444408272617472⟩,25,true⟩,⟨⟨292295549814706,180551034077184⟩,22,true⟩,⟨⟨102644253431218,63403380965376⟩,30,false⟩,⟨⟨14434348138930,8916100448256⟩,24,true⟩,⟨⟨3911151250,2415919104⟩,28,true⟩,⟨⟨1603816465330,990677827584⟩,24,false⟩,⟨⟨11404917085618,7044820107264⟩,30,false⟩,⟨⟨2138421953458,1320903770112⟩,26,false⟩,⟨⟨17107375627666,10567230160896⟩,29,false⟩,⟨⟨25661063440306,15850845241344⟩,28,false⟩,⟨⟨102644253758386,63403380965376⟩,30,false⟩,⟨⟨8119320853906,5015306502144⟩,20,true⟩,⟨⟨1014915106738,626913312768⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_38621 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (88984882+136048896*z)) (large : base*unit≤fee (88984882+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (88984882+136048896*z)) : Q P (88984882+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=138) (j:=149) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=117) (j:=201) (by decide +kernel)
  have eq : 88984882+136048896*z=361082674+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨361082674,136048896⟩) (clock:=8) (gs:=[⟨⟨4154980816306,1565515579392⟩,31,false⟩,⟨⟨24929884899730,9393093476352⟩,32,true⟩,⟨⟨461664535186,173946175488⟩,31,true⟩,⟨⟨692496802450,260919263232⟩,30,false⟩,⟨⟨2629323796402,990677827584⟩,24,false⟩,⟨⟨9348706829746,3522410053632⟩,29,false⟩,⟨⟨173124200530,65229815808⟩,28,false⟩,⟨⟨12464942438098,4696546738176⟩,31,false⟩,⟨⟨14023060241842,5283615080448⟩,28,false⟩,⟨⟨673106891619250,253613523861504⟩,32,true⟩,⟨⟨985996423090,371504185344⟩,21,false⟩,⟨⟨519372601426,195689447424⟩,28,false⟩,⟨⟨584294176594,220150628352⟩,25,false⟩,⟨⟨739497317266,278628139008⟩,19,true⟩,⟨⟨102592118674,38654705664⟩,32,false⟩,⟨⟨3505765055410,1320903770112⟩,26,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_38636 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (89019442+136048896*z)) (large : base*unit≤fee (89019442+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (89019442+136048896*z)) : Q P (89019442+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=176) (j:=187) (by decide +kernel)
  have eq : 89019442+136048896*z=225068338+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨225068338,136048896⟩) (clock:=8) (gs:=[⟨⟨575525092114,347892350976⟩,32,false⟩,⟨⟨1593008492079538,962938848411648⟩,26,true⟩,⟨⟨69926298692050,42268920643584⟩,31,true⟩,⟨⟨485599296466,293534171136⟩,27,true⟩,⟨⟨1294931456722,782757789696⟩,30,false⟩,⟨⟨14001051194290,8463329722368⟩,16,false⟩,⟨⟨23308766221330,14089640214528⟩,31,true⟩,⟨⟨575525091250,347892350976⟩,32,true⟩,⟨⟨971198591698,587068342272⟩,28,false⟩,⟨⟨419557791611314,253613523861504⟩,32,false⟩,⟨⟨157334171854258,95105071448064⟩,29,true⟩,⟨⟨22125117916594,13374150672384⟩,23,false⟩,⟨⟨11654383100050,7044820107264⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_38754 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (89291314+136048896*z)) (large : base*unit≤fee (89291314+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (89291314+136048896*z)) : Q P (89291314+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=130) (j:=103) (by decide +kernel)
  have eq : 89291314+136048896*z=225340210+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨225340210,136048896⟩) (clock:=8) (gs:=[⟨⟨64024477714,38654705664⟩,32,false⟩,⟨⟨4922632010674,2972033482752⟩,24,false⟩,⟨⟨11668461042610,7044820107264⟩,30,false⟩,⟨⟨70010766255538,42268920643584⟩,31,false⟩,⟨⟨3115103063986,1880739938304⟩,17,true⟩,⟨⟨23336922081682,14089640214528⟩,31,false⟩,⟨⟨8306941502386,5015306502144⟩,20,false⟩,⟨⟨4375672890130,2641807540224⟩,27,true⟩,⟨⟨972371753362,587068342272⟩,28,true⟩,⟨⟨531644256185266,320979616137216⟩,26,false⟩,⟨⟨105016149369874,63403380965376⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_39505 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (91021618+136048896*z)) (large : base*unit≤fee (91021618+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (91021618+136048896*z)) : Q P (91021618+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=130) (j:=92) (by decide +kernel)
  have eq : 91021618+136048896*z=227070514+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨227070514,136048896⟩) (clock:=8) (gs:=[⟨⟨32258048914,19327352832⟩,31,false⟩,⟨⟨8370727429042,5015306502144⟩,20,false⟩,⟨⟨8818544122642,5283615080448⟩,28,false⟩,⟨⟨1269870353665426,760840571584512⟩,32,true⟩,⟨⟨59525172828082,35664401793024⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_43106 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (99318322+136048896*z)) (large : base*unit≤fee (99318322+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (99318322+136048896*z)) : Q P (99318322+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=192) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=126) (j:=107) (by decide +kernel)
  have eq : 99318322+136048896*z=371416114+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨371416114,136048896⟩) (clock:=8) (gs:=[⟨⟨11129916178,4076863488⟩,24,true⟩,⟨⟨2473314706,905969664⟩,25,true⟩,⟨⟨309164338,113246208⟩,22,true⟩,⟨⟨105528103858,38654705664⟩,32,true⟩,⟨⟨695620018,254803968⟩,20,true⟩,⟨⟨1648876978,603979776⟩,26,false⟩,⟨⟨4173719986,1528823808⟩,21,true⟩,⟨⟨12521160082,4586471424⟩,21,true⟩,⟨⟨1565145010,573308928⟩,18,true⟩,⟨⟨39573034930,14495514624⟩,29,false⟩,⟨⟨316584279442,115964116992⟩,32,false⟩,⟨⟨173092454817202,63403380965376⟩,30,true⟩,⟨⟨36511689688498,13374150672384⟩,23,false⟩,⟨⟨230789939759506,84537841287168⟩,32,true⟩,⟨⟨76929979922866,28179280429056⟩,32,true⟩,⟨⟨86546227413394,31701690482688⟩,29,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_45182 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (104101426+136048896*z)) (large : base*unit≤fee (104101426+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (104101426+136048896*z)) : Q P (104101426+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=135) (j:=116) (by decide +kernel)
  have eq : 104101426+136048896*z=240150322+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨240150322,136048896⟩) (clock:=8) (gs:=[⟨⟨68232380338,38654705664⟩,32,false⟩,⟨⟨37306053951922,21134460321792⟩,30,true⟩,⟨⟨1842274269586,1043677052928⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_45197 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (104135986+136048896*z)) (large : base*unit≤fee (104135986+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (104135986+136048896*z)) : Q P (104135986+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=119) (j:=54) (by decide +kernel)
  have eq : 104135986+136048896*z=240184882+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨240184882,136048896⟩) (clock:=8) (gs:=[⟨⟨8530274962,4831838208⟩,29,false⟩,⟨⟨1036428407506,587068342272⟩,28,false⟩,⟨⟨94444538633650,53496602689536⟩,25,false⟩,⟨⟨1700001695408050,962938848411648⟩,26,true⟩,⟨⟨27200027126531602,15407021574586368⟩,30,true⟩,⟨⟨16809098794930,9521245937664⟩,13,true⟩,⟨⟨23611134657970,13374150672384⟩,23,false⟩,⟨⟨12437140889746,7044820107264⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_45315 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (104407858+136048896*z)) (large : base*unit≤fee (104407858+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (104407858+136048896*z)) : Q P (104407858+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=97) (j:=119) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=122) (j:=133) (by decide +kernel)
  have eq : 104407858+136048896*z=376505650+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨376505650,136048896⟩) (clock:=8) (gs:=[⟨⟨406167479218,146767085568⟩,26,false⟩,⟨⟨2437004875186,880602513408⟩,27,false⟩,⟨⟨481383678898,173946175488⟩,31,true⟩,⟨⟨8664906222226,3131031158784⟩,32,false⟩,⟨⟨304625609362,110075314176⟩,24,false⟩,⟨⟨25994718665650,9393093476352⟩,32,true⟩,⟨⟨962767356850,347892350976⟩,32,false⟩,⟨⟨1444151034802,521838526464⟩,31,false⟩,⟨⟨12997359313426,4696546738176⟩,31,true⟩,⟨⟨8664906208978,3131031158784⟩,32,true⟩,⟨⟨1624669914034,587068342272⟩,28,false⟩,⟨⟨12997359312274,4696546738176⟩,31,false⟩,⟨⟨10966521918898,3962711310336⟩,26,false⟩,⟨⟨10966521919186,3962711310336⟩,26,true⟩,⟨⟨1218502435474,440301256704⟩,26,true⟩,⟨⟨2888302068658,1043677052928⟩,32,false⟩,⟨⟨257027857426,92876046336⟩,19,false⟩,⟨⟨233952467559346,84537841287168⟩,32,true⟩,⟨⟨14622029218738,5283615080448⟩,28,false⟩,⟨⟨20819256446386,7522959753216⟩,19,true⟩,⟨⟨12997359305650,4696546738176⟩,31,true⟩,⟨⟨913876826194,330225942528⟩,24,true⟩,⟨⟨10966521914290,3962711310336⟩,26,false⟩,⟨⟨9748019479474,3522410053632⟩,29,true⟩,⟨⟨53487075250,19327352832⟩,31,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_46066 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (106138162+136048896*z)) (large : base*unit≤fee (106138162+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (106138162+136048896*z)) : Q P (106138162+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=81) (j:=100) (by decide +kernel)
  have eq : 106138162+136048896*z=242187058+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨242187058,136048896⟩) (clock:=8) (gs:=[⟨⟨38706224050,21743271936⟩,28,false⟩,⟨⟨4180272201874,2348273369088⟩,30,true⟩,⟨⟨2351403113554,1320903770112⟩,26,false⟩,⟨⟨84650512087954,47552535724032⟩,28,false⟩,⟨⟨18811224908434,10567230160896⟩,29,true⟩,⟨⟨17202766258,9663676416⟩,30,true⟩,⟨⟨4702806237106,2641807540224⟩,27,false⟩,⟨⟨12540816632242,7044820107264⟩,30,true⟩,⟨⟨51608298898,28991029248⟩,30,true⟩,⟨⟨1045068052402,587068342272⟩,28,false⟩,⟨⟨783801039250,440301256704⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_46640 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (107460658+136048896*z)) (large : base*unit≤fee (107460658+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (107460658+136048896*z)) : Q P (107460658+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=102) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  have eq : 107460658+136048896*z=379558450+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨379558450,136048896⟩) (clock:=8) (gs:=[⟨⟨485286855058,173946175488⟩,31,false⟩,⟨⟨2763860291506,990677827584⟩,24,false⟩,⟨⟨970573709746,347892350976⟩,32,false⟩,⟨⟨24874742615986,8916100448256⟩,24,false⟩,⟨⟨14740588215730,5283615080448⟩,28,false⟩,⟨⟨707548234365874,253613523861504⟩,32,true⟩,⟨⟨121321713682,43486543872⟩,29,false⟩,⟨⟨26205490129330,9393093476352⟩,32,false⟩,⟨⟨58962352790962,21134460321792⟩,30,false⟩,⟨⟨1637843132818,587068342272⟩,28,false⟩,⟨⟨132665293758610,47552535724032⟩,28,false⟩,⟨⟨3685147048882,1320903770112⟩,26,true⟩]) (by decide +kernel) (z-2) live large below

end CollatzConjecture.Row314CompFiveHigh
