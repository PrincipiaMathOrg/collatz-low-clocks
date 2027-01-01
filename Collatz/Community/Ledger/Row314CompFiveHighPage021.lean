import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray59049_24302 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (55993906+136048896*z)) (large : base*unit≤fee (55993906+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (55993906+136048896*z)) : Q P (55993906+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have eq : 55993906+136048896*z=192042802+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨192042802,136048896⟩) (clock:=8) (gs:=[⟨⟨27281948626,19327352832⟩,31,false⟩,⟨⟨4832915353600402,3423782572130304⟩,31,false⟩,⟨⟨12233316988800946,8666449635704832⟩,26,true⟩,⟨⟨119331243298738,84537841287168⟩,32,true⟩,⟨⟨196651829170,139314069504⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_25355 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (58420018+136048896*z)) (large : base*unit≤fee (58420018+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (58420018+136048896*z)) : Q P (58420018+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=48) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=125) (j:=71) (by decide +kernel)
  have eq : 58420018+136048896*z=330517810+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨330517810,136048896⟩) (clock:=8) (gs:=[⟨⟨70430939218,28991029248⟩,30,false⟩,⟨⟨89139157426,36691771392⟩,24,false⟩,⟨⟨713113259410,293534171136⟩,27,false⟩,⟨⟨57762174012850,23776267862016⟩,27,false⟩,⟨⟨2852453035954,1174136684544⟩,29,false⟩,⟨⟨2406757248946,990677827584⟩,24,false⟩,⟨⟨1069669887922,440301256704⟩,26,false⟩,⟨⟨616129855470514,253613523861504⟩,32,true⟩,⟨⟨902533967794,371504185344⟩,21,false⟩,⟨⟨8557359101362,3522410053632⟩,29,false⟩,⟨⟨5415203806354,2229025112064⟩,22,false⟩,⟨⟨676900475794,278628139008⟩,19,true⟩,⟨⟨401126207410,165112971264⟩,23,false⟩,⟨⟨2406757244338,990677827584⟩,24,false⟩,⟨⟨6418019318194,2641807540224⟩,27,false⟩,⟨⟨51344154545554,21134460321792⟩,30,false⟩,⟨⟨14440543465906,5944066965504⟩,25,false⟩,⟨⟨1848389563635634,760840571584512⟩,32,false⟩,⟨⟨308064927272338,126806761930752⟩,31,true⟩,⟨⟨32491222798258,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_25754 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (59339314+136048896*z)) (large : base*unit≤fee (59339314+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (59339314+136048896*z)) : Q P (59339314+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=158) (j:=169) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=155) (j:=147) (by decide +kernel)
  have eq : 59339314+136048896*z=331437106+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨331437106,136048896⟩) (clock:=8) (gs:=[⟨⟨68649283073458,28179280429056⟩,32,false⟩,⟨⟨8340887893428658,3423782572130304⟩,31,true⟩,⟨⟨926765321491378,380420285792256⟩,31,true⟩,⟨⟨1072645048018,440301256704⟩,26,false⟩,⟨⟨16681775786888626,6847565144260608⟩,32,true⟩,⟨⟨2780295964481458,1141260857376768⟩,31,true⟩,⟨⟨1810088518546,743008370688⟩,22,true⟩,⟨⟨847522013266,347892350976⟩,32,false⟩,⟨⟨16760078866,6879707136⟩,20,false⟩,⟨⟨154460886839218,63403380965376⟩,30,true⟩,⟨⟨429542490034,176319369216⟩,12,true⟩,⟨⟨2145290094226,880602513408⟩,27,false⟩,⟨⟨19307610847666,7925422620672⟩,27,true⟩,⟨⟨7240354067890,2972033482752⟩,24,true⟩,⟨⟨47084556178,19327352832⟩,31,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_26660 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (61426738+136048896*z)) (large : base*unit≤fee (61426738+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (61426738+136048896*z)) : Q P (61426738+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=104) (j:=123) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=93) (j:=109) (by decide +kernel)
  have eq : 61426738+136048896*z=333524530+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨333524530,136048896⟩) (clock:=8) (gs:=[⟨⟨53303736754,21743271936⟩,28,false⟩,⟨⟨94762198450,38654705664⟩,32,true⟩,⟨⟨959467263922,391378894848⟩,29,false⟩,⟨⟨4196709812409778,1711891286065152⟩,30,true⟩,⟨⟨1180324634740498,481469424205824⟩,25,false⟩,⟨⟨28327791233780146,11555266180939776⟩,28,false⟩,⟨⟨5595613083215794,2282521714753536⟩,32,true⟩,⟨⟨69081642999730,28179280429056⟩,32,false⟩,⟨⟨663932607013810,270826551115776⟩,21,true⟩,⟨⟨1918934527762,782757789696⟩,30,true⟩,⟨⟨7675738109362,3131031158784⟩,32,false⟩,⟨⟨284286596626,115964116992⟩,32,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_28676 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (66071602+136048896*z)) (large : base*unit≤fee (66071602+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (66071602+136048896*z)) : Q P (66071602+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=86) (by decide +kernel)
  have eq : 66071602+136048896*z=202120498+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨202120498,136048896⟩) (clock:=8) (gs:=[⟨⟨129211219666,86973087744⟩,30,false⟩,⟨⟨1130339749742002,760840571584512⟩,32,false⟩,⟨⟨188389958290354,126806761930752⟩,31,true⟩,⟨⟨620914169170,417942208512⟩,18,true⟩,⟨⟨13954811725234,9393093476352⟩,32,true⟩,⟨⟨1695509624665522,1141260857376768⟩,31,false⟩,⟨⟨91557519731938738,61628086298345472⟩,32,true⟩,⟨⟨125593305530770,84537841287168⟩,32,true⟩,⟨⟨3924790797970,2641807540224⟩,27,false⟩,⟨⟨1550534636242,1043677052928⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_29729 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (68497714+136048896*z)) (large : base*unit≤fee (68497714+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68497714+136048896*z)) : Q P (68497714+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=69) (j:=169) (by decide +kernel)
  have eq : 68497714+136048896*z=340595506+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨340595506,136048896⟩) (clock:=8) (gs:=[⟨⟨290313691282,115964116992⟩,32,true⟩,⟨⟨2939426123698,1174136684544⟩,29,false⟩,⟨⟨2480140791730,990677827584⟩,24,false⟩,⟨⟨1102284795826,440301256704⟩,26,false⟩,⟨⟨634916042423218,253613523861504⟩,32,true⟩,⟨⟨435470536594,173946175488⟩,31,true⟩,⟨⟨2724764050,1088391168⟩,11,false⟩,⟨⟨21798112402,8707129344⟩,14,true⟩,⟨⟨3919234826674,1565515579392⟩,31,false⟩,⟨⟨122476088242,48922361856⟩,26,false⟩,⟨⟨2480140787122,990677827584⟩,24,false⟩,⟨⟨6613708765618,2641807540224⟩,27,false⟩,⟨⟨52909670124946,21134460321792⟩,30,false⟩,⟨⟨14880844722610,5944066965504⟩,25,false⟩,⟨⟨1904748124493746,760840571584512⟩,32,false⟩,⟨⟨317458020748690,126806761930752⟩,31,true⟩,⟨⟨33481900625842,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_30305 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (69824818+136048896*z)) (large : base*unit≤fee (69824818+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (69824818+136048896*z)) : Q P (69824818+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=128) (j:=98) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=45) (j:=45) (by decide +kernel)
  have eq : 69824818+136048896*z=341922610+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨341922610,136048896⟩) (clock:=8) (gs:=[⟨⟨97148291986,38654705664⟩,32,false⟩,⟨⟨2213159526802,880602513408⟩,27,false⟩,⟨⟨3734706701746,1486016741376⟩,23,false⟩,⟨⟨2623003882930,1043677052928⟩,32,false⟩,⟨⟨70821104839570,28179280429056⟩,32,true⟩,⟨⟨3319739289010,1320903770112⟩,26,true⟩,⟨⟨40984435666,16307453952⟩,26,true⟩,⟨⟨2735380882,1088391168⟩,11,false⟩,⟨⟨4426319048626,1761205026816⟩,28,false⟩,⟨⟨179265921470866,71328803586048⟩,27,false⟩,⟨⟨159347485751698,63403380965376⟩,30,true⟩,⟨⟨983626455250,391378894848⟩,29,false⟩,⟨⟨3734706697138,1486016741376⟩,23,false⟩,⟨⟨2950879365586,1174136684544⟩,29,false⟩,⟨⟨1575579387826,626913312768⟩,17,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_30841 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (71059762+136048896*z)) (large : base*unit≤fee (71059762+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (71059762+136048896*z)) : Q P (71059762+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=46) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=32) (j:=32) (by decide +kernel)
  have eq : 71059762+136048896*z=343157554+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨343157554,136048896⟩) (clock:=8) (gs:=[⟨⟨1974358168498,782757789696⟩,30,false⟩,⟨⟨71076894060466,28179280429056⟩,32,false⟩,⟨⟨17769223508914,7044820107264⟩,30,false⟩,⟨⟨213230682105778,84537841287168⟩,32,false⟩,⟨⟨77722583627567026,30814043149172736⟩,31,true⟩,⟨⟨2668393145170,1057916215296⟩,13,false⟩,⟨⟨2428830738359218,962938848411648⟩,26,true⟩,⟨⟨1974358167634,782757789696⟩,30,false⟩,⟨⟨5757228416822194,2282521714753536⟩,32,false⟩,⟨⟨71076894034834,28179280429056⟩,32,true⟩,⟨⟨23692298011570,9393093476352⟩,32,false⟩,⟨⟨97499168722,38654705664⟩,32,false⟩,⟨⟨17769223499698,7044820107264⟩,30,false⟩,⟨⟨19521851986,7739670528⟩,17,false⟩,⟨⟨702786671506,278628139008⟩,19,true⟩,⟨⟨312349631410,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_30863 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (71110450+136048896*z)) (large : base*unit≤fee (71110450+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (71110450+136048896*z)) : Q P (71110450+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=90) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=55) (j:=139) (by decide +kernel)
  have eq : 71110450+136048896*z=343208242+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨343208242,136048896⟩) (clock:=8) (gs:=[⟨⟨877622133682,347892350976⟩,32,false⟩,⟨⟨1110740512690,440301256704⟩,26,false⟩,⟨⟨639786535336882,253613523861504⟩,32,true⟩,⟨⟨1480987349938,587068342272⟩,28,false⟩,⟨⟨8885924099506,3522410053632⟩,29,false⟩,⟨⟨5623123844242,2229025112064⟩,22,false⟩,⟨⟨702890480530,278628139008⟩,19,true⟩,⟨⟨416527691698,165112971264⟩,23,false⟩,⟨⟨1974649797586,782757789696⟩,30,false⟩,⟨⟨6664443066802,2641807540224⟩,27,false⟩,⟨⟨53315544534418,21134460321792⟩,30,false⟩,⟨⟨14994996900274,5944066965504⟩,25,false⟩,⟨⟨1919359603234738,760840571584512⟩,32,false⟩,⟨⟨319893267205522,126806761930752⟩,31,true⟩,⟨⟨33738743025586,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_31321 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (72165682+136048896*z)) (large : base*unit≤fee (72165682+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (72165682+136048896*z)) : Q P (72165682+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=130) (by decide +kernel)
  have eq : 72165682+136048896*z=208214578+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨208214578,136048896⟩) (clock:=8) (gs:=[⟨⟨177476042386,115964116992⟩,32,false⟩,⟨⟨32345008746418,21134460321792⟩,30,true⟩,⟨⟨798642191314,521838526464⟩,31,true⟩,⟨⟨7187779723186,4696546738176⟩,31,true⟩,⟨⟨59158680850,38654705664⟩,32,true⟩,⟨⟨133107031954,86973087744⟩,30,false⟩,⟨⟨4791853150354,3131031158784⟩,32,true⟩,⟨⟨2695417397074,1761205026816⟩,28,false⟩,⟨⟨32345008764850,21134460321792⟩,30,true⟩,⟨⟨982479641249170,641959232274432⟩,27,false⟩,⟨⟨17684633542483378,11555266180939776⟩,28,false⟩,⟨⟨21563339176882,14089640214528⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_31916 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (73536562+136048896*z)) (large : base*unit≤fee (73536562+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (73536562+136048896*z)) : Q P (73536562+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=91) (j:=110) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=195) (j:=111) (by decide +kernel)
  have eq : 73536562+136048896*z=345634354+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨345634354,136048896⟩) (clock:=8) (gs:=[⟨⟨110478247858,43486543872⟩,29,true⟩,⟨⟨2184750514,859963392⟩,17,true⟩,⟨⟨98202886066,38654705664⟩,32,false⟩,⟨⟨2765074834,1088391168⟩,11,false⟩,⟨⟨22120598674,8707129344⟩,14,true⟩,⟨⟨3977216885170,1565515579392⟩,31,false⟩,⟨⟨124288027570,48922361856⟩,26,false⟩,⟨⟨2516832558514,990677827584⟩,24,false⟩,⟨⟨6711553489330,2641807540224⟩,27,false⟩,⟨⟨53692427914642,21134460321792⟩,30,false⟩,⟨⟨15100995350962,5944066965504⟩,25,false⟩,⟨⟨1932927404922802,760840571584512⟩,32,false⟩,⟨⟨322154567486866,126806761930752⟩,31,true⟩,⟨⟨33977239539634,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_32315 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (74455858+136048896*z)) (large : base*unit≤fee (74455858+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (74455858+136048896*z)) : Q P (74455858+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=106) (j:=274) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=155) (j:=98) (by decide +kernel)
  have eq : 74455858+136048896*z=346553650+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨346553650,136048896⟩) (clock:=8) (gs:=[⟨⟨71780314232242,28179280429056⟩,32,false⟩,⟨⟨8721308179220914,3423782572130304⟩,31,true⟩,⟨⟨969034242134962,380420285792256⟩,31,true⟩,⟨⟨1121567409874,440301256704⟩,26,false⟩,⟨⟨17442616358473138,6847565144260608⟩,32,true⟩,⟨⟨2907102726412210,1141260857376768⟩,31,true⟩,⟨⟨1892645004178,743008370688⟩,22,true⟩,⟨⟨886176718930,347892350976⟩,32,false⟩,⟨⟨17524490770,6879707136⟩,20,false⟩,⟨⟨161505706946482,63403380965376⟩,30,true⟩,⟨⟨449133531058,176319369216⟩,12,true⟩,⟨⟨2243134817938,880602513408⟩,27,false⟩,⟨⟨20188213361074,7925422620672⟩,27,true⟩,⟨⟨7570580010418,2972033482752⟩,24,true⟩,⟨⟨664632538066,260919263232⟩,30,false⟩,⟨⟨5981692842514,2348273369088⟩,30,false⟩,⟨⟨215340942330514,84537841287168⟩,32,true⟩,⟨⟨747711605170,293534171136⟩,27,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_33221 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (76543282+136048896*z)) (large : base*unit≤fee (76543282+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (76543282+136048896*z)) : Q P (76543282+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=98) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=67) (j:=121) (by decide +kernel)
  have eq : 76543282+136048896*z=348641074+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨348641074,136048896⟩) (clock:=8) (gs:=[⟨⟨2674543514194,1043677052928⟩,32,false⟩,⟨⟨2005907635090,782757789696⟩,30,false⟩,⟨⟨24070891614130,9393093476352⟩,32,false⟩,⟨⟨1002953817010,391378894848⟩,29,false⟩,⟨⟨326482354,127401984⟩,19,true⟩,⟨⟨4643304850,1811939328⟩,26,true⟩,⟨⟨55719657874,21743271936⟩,28,false⟩,⟨⟨125369230258,48922361856⟩,26,true⟩,⟨⟨445757263282,173946175488⟩,31,true⟩,⟨⟨74292874642,28991029248⟩,30,false⟩,⟨⟨8023630463506,3131031158784⟩,32,false⟩,⟨⟨216638022514834,84537841287168⟩,32,true⟩,⟨⟨27079752814354,10567230160896⟩,29,false⟩,⟨⟨231341482050994,90275517038592⟩,21,false⟩,⟨⟨102818436467122,40122452017152⟩,23,true⟩,⟨⟨108319011257746,42268920643584⟩,31,true⟩,⟨⟨13539876407218,5283615080448⟩,28,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_36549 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (84210994+136048896*z)) (large : base*unit≤fee (84210994+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (84210994+136048896*z)) : Q P (84210994+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=114) (j:=84) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=88) (j:=123) (by decide +kernel)
  have eq : 84210994+136048896*z=356308786+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨356308786,136048896⟩) (clock:=8) (gs:=[⟨⟨24600285956530,9393093476352⟩,32,false⟩,⟨⟨108106725394,41278242816⟩,21,true⟩,⟨⟨23351052686770,8916100448256⟩,24,true⟩,⟨⟨102616930738,39182082048⟩,13,false⟩,⟨⟨12300142976434,4696546738176⟩,31,false⟩,⟨⟨8200095317650,3131031158784⟩,32,true⟩,⟨⟨664207720746418,253613523861504⟩,32,false⟩,⟨⟨3459415210930,1320903770112⟩,26,false⟩,⟨⟨166051930117042,63403380965376⟩,30,false⟩,⟨⟨341670638098,130459631616⟩,29,true⟩,⟨⟨18017787538,6879707136⟩,20,false⟩,⟨⟨24600285919666,9393093476352⟩,32,true⟩,⟨⟨3075035739058,1174136684544⟩,29,false⟩,⟨⟨2733365100466,1043677052928⟩,32,false⟩,⟨⟨6150071474578,2348273369088⟩,30,true⟩,⟨⟨7783684209586,2972033482752⟩,24,false⟩,⟨⟨576569200402,220150628352⟩,25,true⟩,⟨⟨1025011911826,391378894848⟩,29,false⟩,⟨⟨2850470290,1088391168⟩,11,true⟩,⟨⟨2733365097874,1043677052928⟩,32,false⟩,⟨⟨41512982423986,15850845241344⟩,28,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_37100 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (85480498+136048896*z)) (large : base*unit≤fee (85480498+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (85480498+136048896*z)) : Q P (85480498+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=204) (j:=101) (by decide +kernel)
  have eq : 85480498+136048896*z=221529394+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨221529394,136048896⟩) (clock:=8) (gs:=[⟨⟨62941734802,38654705664⟩,32,false⟩,⟨⟨4301674187986,2641807540224⟩,27,true⟩,⟨⟨7259075192242,4458050224128⟩,23,false⟩,⟨⟨1772235154,1088391168⟩,11,true⟩,⟨⟨1699426838962,1043677052928⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_37402 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (86176306+136048896*z)) (large : base*unit≤fee (86176306+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (86176306+136048896*z)) : Q P (86176306+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=155) (j:=82) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=228) (j:=152) (by decide +kernel)
  have eq : 86176306+136048896*z=358274098+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨358274098,136048896⟩) (clock:=8) (gs:=[⟨⟨2061331256242,782757789696⟩,30,false⟩,⟨⟨74207925219250,28179280429056⟩,32,false⟩,⟨⟨18551981298610,7044820107264⟩,30,false⟩,⟨⟨222623775582130,84537841287168⟩,32,false⟩,⟨⟨81146366199697330,30814043149172736⟩,31,true⟩,⟨⟨2785939391314,1057916215296⟩,13,false⟩,⟨⟨2535823943738290,962938848411648⟩,26,true⟩,⟨⟨2061331255378,782757789696⟩,30,false⟩,⟨⟨6010841940683698,2282521714753536⟩,32,false⟩,⟨⟨74207925193618,28179280429056⟩,32,true⟩,⟨⟨24735975064498,9393093476352⟩,32,false⟩,⟨⟨579749415346,220150628352⟩,25,false⟩,⟨⟨1304436184498,495338913792⟩,23,false⟩,⟨⟨2748441672658,1043677052928⟩,32,false⟩,⟨⟨20381815378,7739670528⟩,17,false⟩,⟨⟨733745353618,278628139008⟩,19,true⟩,⟨⟨326109045682,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_37424 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (86226994+136048896*z)) (large : base*unit≤fee (86226994+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (86226994+136048896*z)) : Q P (86226994+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=138) (j:=84) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  have eq : 86226994+136048896*z=358324786+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨358324786,136048896⟩) (clock:=8) (gs:=[⟨⟨916276839346,347892350976⟩,32,false⟩,⟨⟨1159662874546,440301256704⟩,26,false⟩,⟨⟨667965815765938,253613523861504⟩,32,true⟩,⟨⟨1546217165746,587068342272⟩,28,false⟩,⟨⟨9277302994354,3522410053632⟩,29,false⟩,⟨⟨5870793301138,2229025112064⟩,22,false⟩,⟨⟨733849162642,278628139008⟩,19,true⟩,⟨⟨434873577394,165112971264⟩,23,false⟩,⟨⟨2061622885330,782757789696⟩,30,false⟩,⟨⟨6957977237938,2641807540224⟩,27,false⟩,⟨⟨55663817903506,21134460321792⟩,30,false⟩,⟨⟨15655448785330,5944066965504⟩,25,false⟩,⟨⟨2003897444521906,760840571584512⟩,32,false⟩,⟨⟨333982907420050,126806761930752⟩,31,true⟩,⟨⟨35224759766962,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_37882 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (87282226+136048896*z)) (large : base*unit≤fee (87282226+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (87282226+136048896*z)) : Q P (87282226+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=97) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=60) (j:=60) (by decide +kernel)
  have eq : 87282226+136048896*z=359380018+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨359380018,136048896⟩) (clock:=8) (gs:=[⟨⟨918975187378,347892350976⟩,32,false⟩,⟨⟨258461771410,97844723712⟩,27,false⟩,⟨⟨4652311883410,1761205026816⟩,28,false⟩,⟨⟨581538985426,220150628352⟩,25,true⟩,⟨⟨125612420853682,47552535724032⟩,28,true⟩,⟨⟨111655485206290,42268920643584⟩,31,false⟩,⟨⟨24812330045842,9393093476352⟩,32,true⟩,⟨⟨1744616955826,660451885056⟩,25,false⟩,⟨⟨74436990115762,28179280429056⟩,32,true⟩,⟨⟨2756925558802,1043677052928⟩,32,false⟩,⟨⟨516923542162,195689447424⟩,28,false⟩,⟨⟨64615442770,24461180928⟩,25,true⟩,⟨⟨245336759218,92876046336⟩,19,false⟩,⟨⟨2756925555634,1043677052928⟩,32,false⟩,⟨⟨4135388332978,1565515579392⟩,31,false⟩,⟨⟨8270776665010,3131031158784⟩,32,false⟩,⟨⟨2009798729594290,760840571584512⟩,32,false⟩,⟨⟨6203082498706,2348273369088⟩,30,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_38567 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (88860466+136048896*z)) (large : base*unit≤fee (88860466+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (88860466+136048896*z)) : Q P (88860466+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=95) (j:=109) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=58) (j:=123) (by decide +kernel)
  have eq : 88860466+136048896*z=360958258+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨360958258,136048896⟩) (clock:=8) (gs:=[⟨⟨8307098323858,3131031158784⟩,32,false⟩,⟨⟨57688182802,21743271936⟩,28,true⟩,⟨⟨2769032776114,1043677052928⟩,32,false⟩,⟨⟨923010924178,347892350976⟩,32,false⟩,⟨⟨18167624020750258,6847565144260608⟩,32,false⟩,⟨⟨6653182624786,2507653251072⟩,19,true⟩,⟨⟨1513968668348338,570630428688384⟩,30,false⟩,⟨⟨6055874673395122,2282521714753536⟩,32,true⟩,⟨⟨7484830452658,2821109907456⟩,16,true⟩,⟨⟨74763884856754,28179280429056⟩,32,true⟩,⟨⟨2628417826738,990677827584⟩,24,false⟩,⟨⟨461505461842,173946175488⟩,31,false⟩,⟨⟨756984333787570,285315214344192⟩,29,false⟩,⟨⟨63082027815634,23776267862016⟩,27,true⟩,⟨⟨18690971204530,7044820107264⟩,30,true⟩,⟨⟨18690971206546,7044820107264⟩,30,true⟩,⟨⟨346129096114,130459631616⟩,29,false⟩,⟨⟨43266136978,16307453952⟩,26,false⟩,⟨⟨346129095826,130459631616⟩,29,true⟩,⟨⟨9345485588914,3522410053632⟩,29,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_38876 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (89572402+136048896*z)) (large : base*unit≤fee (89572402+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (89572402+136048896*z)) : Q P (89572402+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=85) (by decide +kernel)
  have eq : 89572402+136048896*z=225621298+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨225621298,136048896⟩) (clock:=8) (gs:=[⟨⟨13522009618,8153726976⟩,25,false⟩,⟨⟨3894338770354,2348273369088⟩,30,true⟩,⟨⟨865408615858,521838526464⟩,31,true⟩,⟨⟨576939078802,347892350976⟩,32,false⟩,⟨⟨72117384850,43486543872⟩,29,true⟩,⟨⟨32052170674,19327352832⟩,31,false⟩,⟨⟨81132057010,48922361856⟩,26,false⟩,⟨⟨8762262157234,5283615080448⟩,28,false⟩,⟨⟨486792341938,293534171136⟩,27,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_41776 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (96254002+136048896*z)) (large : base*unit≤fee (96254002+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (96254002+136048896*z)) : Q P (96254002+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=114) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=39) (j:=39) (by decide +kernel)
  have eq : 96254002+136048896*z=368351794+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨368351794,136048896⟩) (clock:=8) (gs:=[⟨⟨2119313314738,782757789696⟩,30,false⟩,⟨⟨76295279325106,28179280429056⟩,32,false⟩,⟨⟨19073819825074,7044820107264⟩,30,false⟩,⟨⟨228885837899698,84537841287168⟩,32,false⟩,⟨⟨83428887914450866,30814043149172736⟩,31,true⟩,⟨⟨2864303555410,1057916215296⟩,13,false⟩,⟨⟨2607152747324338,962938848411648⟩,26,true⟩,⟨⟨2119313313874,782757789696⟩,30,false⟩,⟨⟨6179917623258034,2282521714753536⟩,32,false⟩,⟨⟨76295279299474,28179280429056⟩,32,true⟩,⟨⟨25431759766450,9393093476352⟩,32,false⟩,⟨⟨596056869298,220150628352⟩,25,false⟩,⟨⟨1341127955890,495338913792⟩,23,false⟩,⟨⟨2825751083986,1043677052928⟩,32,false⟩,⟨⟨78493085650,28991029248⟩,30,false⟩,⟨⟨14305364859826,5283615080448⟩,28,false⟩,⟨⟨335281988530,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_43110 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (99327538+136048896*z)) (large : base*unit≤fee (99327538+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (99327538+136048896*z)) : Q P (99327538+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=55) (by decide +kernel)
  have eq : 99327538+136048896*z=235376434+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨235376434,136048896⟩) (clock:=8) (gs:=[⟨⟨856979445682,495338913792⟩,23,false⟩,⟨⟨16250869488466,9393093476352⟩,32,false⟩,⟨⟨11569222516690,6687075336192⟩,22,true⟩,⟨⟨740430241068466,427972821516288⟩,28,true⟩,⟨⟨246810080356498,142657607172096⟩,28,false⟩,⟨⟨190439876818,110075314176⟩,24,true⟩,⟨⟨1805652164530,1043677052928⟩,32,false⟩,⟨⟨8359500754,4831838208⟩,29,false⟩,⟨⟨1805652161938,1043677052928⟩,32,false⟩,⟨⟨27423342209458,15850845241344⟩,28,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_43963 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (101292850+136048896*z)) (large : base*unit≤fee (101292850+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (101292850+136048896*z)) : Q P (101292850+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=55) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=60) (j:=117) (by decide +kernel)
  have eq : 101292850+136048896*z=373390642+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨373390642,136048896⟩) (clock:=8) (gs:=[⟨⟨2148304343986,782757789696⟩,30,false⟩,⟨⟨77338956378034,28179280429056⟩,32,false⟩,⟨⟨19334739088306,7044820107264⟩,30,false⟩,⟨⟨587292699807442,213986410758144⟩,27,false⟩,⟨⟨73411587475858,26748301344768⟩,24,false⟩,⟨⟨1812631789522,660451885056⟩,25,false⟩,⟨⟨2718947684242,990677827584⟩,24,false⟩,⟨⟨1044075910750354,380420285792256⟩,31,false⟩,⟨⟨348025303583506,126806761930752⟩,31,true⟩,⟨⟨522037955376082,190210142896128⟩,30,false⟩,⟨⟨97882116633010,35664401793024⟩,26,true⟩,⟨⟨587292699798226,213986410758144⟩,27,true⟩,⟨⟨42285074385499570,15407021574586368⟩,30,false⟩,⟨⟨2416842386002,880602513408⟩,27,true⟩,⟨⟨604210596274,220150628352⟩,25,false⟩,⟨⟨25779652108498,9393093476352⟩,32,false⟩,⟨⟨12889826054866,4696546738176⟩,31,true⟩,⟨⟨79566827410,28991029248⟩,30,false⟩,⟨⟨339868459954,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_43985 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (101343538+136048896*z)) (large : base*unit≤fee (101343538+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (101343538+136048896*z)) : Q P (101343538+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  have eq : 101343538+136048896*z=237392434+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨237392434,136048896⟩) (clock:=8) (gs:=[⟨⟨607039194034,347892350976⟩,32,false⟩,⟨⟨768283979698,440301256704⟩,26,false⟩,⟨⟨442531572333490,253613523861504⟩,32,true⟩,⟨⟨1024378639282,587068342272⟩,28,false⟩,⟨⟨6146271835570,3522410053632⟩,29,false⟩,⟨⟨16390058228146,9393093476352⟩,32,false⟩,⟨⟨67448799154,38654705664⟩,32,false⟩,⟨⟨20743667403922,11888133931008⟩,26,false⟩,⟨⟨2592958425490,1486016741376⟩,23,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_45038 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (103769650+136048896*z)) (large : base*unit≤fee (103769650+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (103769650+136048896*z)) : Q P (103769650+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=170) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=73) (j:=184) (by decide +kernel)
  have eq : 103769650+136048896*z=375867442+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨375867442,136048896⟩) (clock:=8) (gs:=[⟨⟨80094615634,28991029248⟩,30,false⟩,⟨⟨101369747890,36691771392⟩,24,false⟩,⟨⟨810957983122,293534171136⟩,27,false⟩,⟨⟨65687596633522,23776267862016⟩,27,false⟩,⟨⟨3243831930802,1174136684544⟩,29,false⟩,⟨⟨2736983191474,990677827584⟩,24,false⟩,⟨⟨1216436973490,440301256704⟩,26,false⟩,⟨⟨700667696757682,253613523861504⟩,32,true⟩,⟨⟨1026368696242,371504185344⟩,21,false⟩,⟨⟨9731495785906,3522410053632⟩,29,false⟩,⟨⟨6158212177042,2229025112064⟩,22,false⟩,⟨⟨769776522130,278628139008⟩,19,true⟩,⟨⟨456163864498,165112971264⟩,23,false⟩,⟨⟨2736983186866,990677827584⟩,24,false⟩,⟨⟨7298621831602,2641807540224⟩,27,false⟩,⟨⟨58388974652818,21134460321792⟩,30,false⟩,⟨⟨16421899121074,5944066965504⟩,25,false⟩,⟨⟨2102003087497138,760840571584512⟩,32,false⟩,⟨⟨350333847915922,126806761930752⟩,31,true⟩,⟨⟨36949273022386,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_45437 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (104688946+136048896*z)) (large : base*unit≤fee (104688946+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (104688946+136048896*z)) : Q P (104688946+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=154) (j:=116) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eq : 104688946+136048896*z=376786738+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨376786738,136048896⟩) (clock:=8) (gs:=[⟨⟨78042376549810,28179280429056⟩,32,false⟩,⟨⟨9482148750805426,3423782572130304⟩,31,true⟩,⟨⟨1053572083422130,380420285792256⟩,31,true⟩,⟨⟨1219412133586,440301256704⟩,26,false⟩,⟨⟨18964297501642162,6847565144260608⟩,32,true⟩,⟨⟨3160716250273714,1141260857376768⟩,31,true⟩,⟨⟨2057757975442,743008370688⟩,22,true⟩,⟨⟨963486130258,347892350976⟩,32,false⟩,⟨⟨19053314578,6879707136⟩,20,false⟩,⟨⟨175595347161010,63403380965376⟩,30,true⟩,⟨⟨488315613106,176319369216⟩,12,true⟩,⟨⟨2438824265362,880602513408⟩,27,false⟩,⟨⟨21949418387890,7925422620672⟩,27,true⟩,⟨⟨8231031895474,2972033482752⟩,24,true⟩,⟨⟨722614596562,260919263232⟩,30,false⟩,⟨⟨6503531368978,2348273369088⟩,30,false⟩,⟨⟨234127129283218,84537841287168⟩,32,true⟩,⟨⟨812941420978,293534171136⟩,27,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_46343 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (106776370+136048896*z)) (large : base*unit≤fee (106776370+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (106776370+136048896*z)) : Q P (106776370+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=265) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=74) (j:=209) (by decide +kernel)
  have eq : 106776370+136048896*z=378874162+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨378874162,136048896⟩) (clock:=8) (gs:=[⟨⟨2906471719954,1043677052928⟩,32,false⟩,⟨⟨1191835059663826,427972821516288⟩,28,false⟩,⟨⟨171624248591584690,61628086298345472⟩,32,true⟩,⟨⟨1696968278310322,609359740010496⟩,19,false⟩,⟨⟨529704470961586,190210142896128⟩,30,true⟩,⟨⟨5892250966354,2115832430592⟩,14,false⟩,⟨⟨1059408941923090,380420285792256⟩,31,false⟩,⟨⟨10726515536971186,3851755393646592⟩,28,false⟩,⟨⟨19069360954616242,6847565144260608⟩,32,true⟩,⟨⟨13079122739794,4696546738176⟩,31,true⟩,⟨⟨3103737134482,1114512556032⟩,21,true⟩,⟨⟨387967141810,139314069504⟩,18,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_47307 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (108997426+136048896*z)) (large : base*unit≤fee (108997426+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (108997426+136048896*z)) : Q P (108997426+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=204) (by decide +kernel)
  have eq : 108997426+136048896*z=245046322+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨245046322,136048896⟩) (clock:=8) (gs:=[⟨⟨17405862418,9663676416⟩,30,false⟩,⟨⟨176234356882,97844723712⟩,27,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_48359 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (111421234+136048896*z)) (large : base*unit≤fee (111421234+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (111421234+136048896*z)) : Q P (111421234+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=59) (j:=227) (by decide +kernel)
  have eq : 111421234+136048896*z=247470130+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨247470130,136048896⟩) (clock:=8) (gs:=[⟨⟨1898427000754,1043677052928⟩,32,true⟩,⟨⟨118651687570,65229815808⟩,28,true⟩,⟨⟨51257529035218,28179280429056⟩,32,true⟩,⟨⟨4271460752818,2348273369088⟩,30,false⟩,⟨⟨474606748594,260919263232⟩,30,false⟩,⟨⟨533932592050,293534171136⟩,27,false⟩,⟨⟨800898887602,440301256704⟩,26,false⟩,⟨⟨461317759286194,253613523861504⟩,32,true⟩,⟨⟨675758436274,371504185344⟩,21,false⟩,⟨⟨6407191098802,3522410053632⟩,29,false⟩,⟨⟨17085842930098,9393093476352⟩,32,false⟩,⟨⟨2197253458,1207959552⟩,27,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_49412 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (113847346+136048896*z)) (large : base*unit≤fee (113847346+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (113847346+136048896*z)) : Q P (113847346+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=231) (j:=193) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=149) (j:=206) (by decide +kernel)
  have eq : 113847346+136048896*z=385945138+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨385945138,136048896⟩) (clock:=8) (gs:=[⟨⟨328968396946,115964116992⟩,32,true⟩,⟨⟨3330805018546,1174136684544⟩,29,false⟩,⟨⟨2810366734258,990677827584⟩,24,false⟩,⟨⟨1249051881394,440301256704⟩,26,false⟩,⟨⟨719453883710386,253613523861504⟩,32,true⟩,⟨⟨493452595090,173946175488⟩,31,true⟩,⟨⟨3087561106,1088391168⟩,11,false⟩,⟨⟨24700488850,8707129344⟩,14,true⟩,⟨⟨4441073353138,1565515579392⟩,31,false⟩,⟨⟨138783542194,48922361856⟩,26,false⟩,⟨⟨2810366729650,990677827584⟩,24,false⟩,⟨⟨7494311279026,2641807540224⟩,27,false⟩,⟨⟨59954490232210,21134460321792⟩,30,false⟩,⟨⟨16862200377778,5944066965504⟩,25,false⟩,⟨⟨2158361648355250,760840571584512⟩,32,false⟩,⟨⟨359726941392274,126806761930752⟩,31,true⟩,⟨⟨37939950849970,13374150672384⟩,23,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_49988 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (115174450+136048896*z)) (large : base*unit≤fee (115174450+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (115174450+136048896*z)) : Q P (115174450+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=65) (j:=100) (by decide +kernel)
  have eq : 115174450+136048896*z=251223346+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨251223346,136048896⟩) (clock:=8) (gs:=[⟨⟨35689244050,19327352832⟩,31,false⟩,⟨⟨13008729458098,7044820107264⟩,30,false⟩,⟨⟨71378488018,38654705664⟩,32,false⟩,⟨⟨58539282486706,31701690482688⟩,29,true⟩,⟨⟨1927219176370,1043677052928⟩,32,false⟩,⟨⟨257252706226,139314069504⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_50524 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (116409394+136048896*z)) (large : base*unit≤fee (116409394+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (116409394+136048896*z)) : Q P (116409394+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=71) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=154) (j:=81) (by decide +kernel)
  have eq : 116409394+136048896*z=388507186+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨388507186,136048896⟩) (clock:=8) (gs:=[⟨⟨2235277431730,782757789696⟩,30,false⟩,⟨⟨80469987536818,28179280429056⟩,32,false⟩,⟨⟨20117496878002,7044820107264⟩,30,false⟩,⟨⟨241409962534834,84537841287168⟩,32,false⟩,⟨⟨87993931343957938,30814043149172736⟩,31,true⟩,⟨⟨3021031883602,1057916215296⟩,13,false⟩,⟨⟨2749810354496434,962938848411648⟩,26,true⟩,⟨⟨2235277430866,782757789696⟩,30,false⟩,⟨⟨6518068988406706,2282521714753536⟩,32,false⟩,⟨⟨80469987511186,28179280429056⟩,32,true⟩,⟨⟨26823329170354,9393093476352⟩,32,false⟩,⟨⟨628671777202,220150628352⟩,25,false⟩,⟨⟨1414511498674,495338913792⟩,23,false⟩,⟨⟨2980369906642,1043677052928⟩,32,false⟩,⟨⟨22101742162,7739670528⟩,17,false⟩,⟨⟨795662717842,278628139008⟩,19,true⟩,⟨⟨353627874226,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

end CollatzConjecture.Row314CompFiveHigh
