import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray19683_17140 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (39492658+45349632*z)) (large : base*unit≤fee (39492658+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (39492658+45349632*z)) : Q P (39492658+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=36) (by decide +kernel)
  have eq : 39492658+45349632*z=84842290+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨84842290,45349632⟩) (clock:=8) (gs:=[⟨⟨18079274386,9663676416⟩,30,false⟩,⟨⟨549157958578,293534171136⟩,27,false⟩,⟨⟨3706816220434,1981355655168⟩,25,false⟩,⟨⟨225189085391794,120367356051456⟩,23,true⟩,⟨⟨133445383935922,71328803586048⟩,27,true⟩,⟨⟨1042542062002,557256278016⟩,20,true⟩,⟨⟨3127626186130,1671768834048⟩,20,true⟩,⟨⟨390953273266,208971104256⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_18894 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (43533874+45349632*z)) (large : base*unit≤fee (43533874+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (43533874+45349632*z)) : Q P (43533874+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=159) (j:=148) (by decide +kernel)
  have eq : 43533874+45349632*z=88883506+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨88883506,45349632⟩) (clock:=8) (gs:=[⟨⟨75761712082,38654705664⟩,32,false⟩,⟨⟨6136698678706,3131031158784⟩,32,true⟩,⟨⟨647229938770,330225942528⟩,24,false⟩,⟨⟨23300277795730,11888133931008⟩,26,false⟩,⟨⟨5177839510162,2641807540224⟩,27,true⟩,⟨⟨575315500978,293534171136⟩,27,false⟩,⟨⟨4602524007826,2348273369088⟩,30,false⟩,⟨⟨511391556370,260919263232⟩,30,false⟩,⟨⟨2301262003666,1174136684544⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_1191 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2746162+136048896*z)) (large : base*unit≤fee (2746162+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2746162+136048896*z)) : Q P (2746162+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=41) (j:=125) (by decide +kernel)
  have eq : 2746162+136048896*z=138795058+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨138795058,136048896⟩) (clock:=8) (gs:=[⟨⟨39434955346,38654705664⟩,32,false⟩,⟨⟨654917253273010,641959232274432⟩,27,true⟩,⟨⟨3492892017456562,3423782572130304⟩,31,true⟩,⟨⟨32341592757682,31701690482688⟩,29,true⟩,⟨⟨21055724434,20639121408⟩,20,false⟩,⟨⟨758006079634,743008370688⟩,22,true⟩,⟨⟨21561061817746,21134460321792⟩,30,true⟩,⟨⟨2695132727218,2641807540224⟩,27,true⟩,⟨⟨2395673529778,2348273369088⟩,30,true⟩,⟨⟨1705513675186,1671768834048⟩,20,true⟩,⟨⟨5116541025682,5015306502144⟩,20,true⟩,⟨⟨639567628210,626913312768⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_3195 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (7363378+136048896*z)) (large : base*unit≤fee (7363378+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7363378+136048896*z)) : Q P (7363378+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eq : 7363378+136048896*z=143412274+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨143412274,136048896⟩) (clock:=8) (gs:=[⟨⟨1856526770098,1761205026816⟩,28,false⟩,⟨⟨206280752050,195689447424⟩,28,false⟩,⟨⟨18356771026,17414258688⟩,15,false⟩,⟨⟨100252445498290,95105071448064⟩,29,true⟩,⟨⟨660843756946,626913312768⟩,17,false⟩,⟨⟨146854168210,139314069504⟩,18,true⟩,⟨⟨10186703794,9663676416⟩,30,true⟩,⟨⟨103140376498,97844723712⟩,27,false⟩,⟨⟨696197540242,660451885056⟩,25,false⟩,⟨⟨5569580321938,5283615080448⟩,28,true⟩,⟨⟨1174833349138,1114512556032⟩,21,false⟩,⟨⟨928263386962,880602513408⟩,27,false⟩,⟨⟨3132888930226,2972033482752⟩,24,false⟩,⟨⟨18797333581234,17832200896512⟩,25,false⟩,⟨⟨275041003474,260919263232⟩,30,true⟩,⟨⟨1392395080114,1320903770112⟩,26,true⟩,⟨⟨338352004492210,320979616137216⟩,26,false⟩,⟨⟨66834963850258,63403380965376⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_3378 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (7785010+136048896*z)) (large : base*unit≤fee (7785010+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (7785010+136048896*z)) : Q P (7785010+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=152) (j:=60) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=186) (j:=162) (by decide +kernel)
  have eq : 7785010+136048896*z=279882802+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨279882802,136048896⟩) (clock:=8) (gs:=[⟨⟨39760658578,19327352832⟩,31,true⟩,⟨⟨301932500914,146767085568⟩,26,false⟩,⟨⟨2038044381202,990677827584⟩,24,true⟩,⟨⟨19323680058802,9393093476352⟩,32,false⟩,⟨⟨3220613343154,1565515579392⟩,31,true⟩,⟨⟨268384445074,130459631616⟩,29,false⟩,⟨⟨2147075556274,1043677052928⟩,32,false⟩,⟨⟨2415460000690,1174136684544⟩,29,false⟩,⟨⟨21739140003250,10567230160896⟩,29,false⟩,⟨⟨21739140002962,10567230160896⟩,29,false⟩,⟨⟨2717392500370,1320903770112⟩,26,true⟩,⟨⟨79521316786,38654705664⟩,32,false⟩,⟨⟨42459257746,20639121408⟩,20,false⟩,⟨⟨1528533278866,743008370688⟩,22,true⟩,⟨⟨362728112050,176319369216⟩,12,false⟩,⟨⟨1073537776018,521838526464⟩,31,true⟩,⟨⟨4830919986610,2348273369088⟩,30,true⟩,⟨⟨3439199873458,1671768834048⟩,20,true⟩,⟨⟨57971039842450,28179280429056⟩,32,true⟩,⟨⟨1173913556812210,570630428688384⟩,30,true⟩,⟨⟨6441226648498,3131031158784⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_16317 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (37596466+136048896*z)) (large : base*unit≤fee (37596466+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (37596466+136048896*z)) : Q P (37596466+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=56) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=112) (j:=142) (by decide +kernel)
  have eq : 37596466+136048896*z=309694258+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨309694258,136048896⟩) (clock:=8) (gs:=[⟨⟨3563653958578,1565515579392⟩,31,true⟩,⟨⟨3563653957138,1565515579392⟩,31,false⟩,⟨⟨288655970527666,126806761930752⟩,31,true⟩,⟨⟨5845283403182002,2567836929097728⟩,29,false⟩,⟨⟨136998829762066,60183678025728⟩,22,false⟩,⟨⟨36081996315922,15850845241344⟩,28,false⟩,⟨⟨288655970527378,126806761930752⟩,31,true⟩,⟨⟨54122994474418,23776267862016⟩,27,false⟩,⟨⟨64145771229106,28179280429056⟩,32,true⟩,⟨⟨432983955797938,190210142896128⟩,30,true⟩,⟨⟨20296122929074,8916100448256⟩,24,true⟩,⟨⟨8018221404178,3522410053632⟩,29,true⟩,⟨⟨144327985275826,63403380965376⟩,30,true⟩,⟨⟨96218656850962,42268920643584⟩,31,true⟩,⟨⟨222728372146,97844723712⟩,27,false⟩,⟨⟨1503416510866,660451885056⟩,25,false⟩,⟨⟨12027332086930,5283615080448⟩,28,true⟩,⟨⟨2537015362066,1114512556032⟩,21,false⟩,⟨⟨2004555347794,880602513408⟩,27,false⟩,⟨⟨32072885561746,14089640214528⟩,31,false⟩,⟨⟨263974366738,115964116992⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_17320 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (39907378+136048896*z)) (large : base*unit≤fee (39907378+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (39907378+136048896*z)) : Q P (39907378+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=151) (j:=113) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=153) (j:=129) (by decide +kernel)
  have eq : 39907378+136048896*z=312005170+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨312005170,136048896⟩) (clock:=8) (gs:=[⟨⟨99729045586,43486543872⟩,29,false⟩,⟨⟨797832364690,347892350976⟩,32,true⟩,⟨⟨1703964239794,743008370688⟩,22,false⟩,⟨⟨145404948462994,63403380965376⟩,30,false⟩,⟨⟨18175618557874,7925422620672⟩,27,true⟩,⟨⟨10770736919986,4696546738176⟩,31,false⟩,⟨⟨149593568338,65229815808⟩,28,true⟩,⟨⟨2019513172690,880602513408⟩,27,false⟩,⟨⟨490741700964274,213986410758144⟩,27,true⟩,⟨⟨16156105381522,7044820107264⟩,30,true⟩,⟨⟨5385368458162,2348273369088⟩,30,false⟩,⟨⟨53000103681074098,23110532361879552⟩,29,true⟩,⟨⟨436214845111186,190210142896128⟩,30,false⟩,⟨⟨6058539515314,2641807540224⟩,27,false⟩,⟨⟨8078052686770,3522410053632⟩,29,false⟩,⟨⟨581619793384882,253613523861504⟩,32,false⟩,⟨⟨239619971026,104485552128⟩,16,false⟩,⟨⟨1514634878386,660451885056⟩,25,false⟩,⟨⟨378658719154,165112971264⟩,23,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_19507 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (44946226+136048896*z)) (large : base*unit≤fee (44946226+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (44946226+136048896*z)) : Q P (44946226+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=178) (by decide +kernel)
  have eq : 44946226+136048896*z=180995122+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨180995122,136048896⟩) (clock:=8) (gs:=[⟨⟨803515474,603979776⟩,26,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_20874 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (48095794+136048896*z)) (large : base*unit≤fee (48095794+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (48095794+136048896*z)) : Q P (48095794+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=91) (j:=80) (by decide +kernel)
  have eq : 48095794+136048896*z=184144690+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨184144690,136048896⟩) (clock:=8) (gs:=[⟨⟨706318084018,521838526464⟩,31,true⟩,⟨⟨353159042482,260919263232⟩,30,true⟩,⟨⟨1059477134770,782757789696⟩,30,true⟩,⟨⟨44144880562,32614907904⟩,27,true⟩,⟨⟨38320210,28311552⟩,20,true⟩,⟨⟨52319857042,38654705664⟩,32,false⟩,⟨⟨1059477105106,782757789696⟩,30,false⟩,⟨⟨198651957202,146767085568⟩,26,false⟩,⟨⟨2383823486386,1761205026816⟩,28,false⟩,⟨⟨3178431314866,2348273369088⟩,30,false⟩,⟨⟨188564162482,139314069504⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_23061 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (53134642+136048896*z)) (large : base*unit≤fee (53134642+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (53134642+136048896*z)) : Q P (53134642+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 53134642+136048896*z=189183538+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨189183538,136048896⟩) (clock:=8) (gs:=[⟨⟨204087776914,146767085568⟩,26,false⟩,⟨⟨1632702215314,1174136684544⟩,29,true⟩,⟨⟨396746638346674,285315214344192⟩,29,true⟩,⟨⟨25510972114,18345885696⟩,23,true⟩,⟨⟨4898106646930,3522410053632⟩,29,false⟩,⟨⟨408175553458,293534171136⟩,27,false⟩,⟨⟨11020739943826,7925422620672⟩,27,true⟩,⟨⟨2449053320626,1761205026816⟩,28,true⟩,⟨⟨38266458130,27518828544⟩,22,false⟩,⟨⟨3265404427090,2348273369088⟩,30,true⟩,⟨⟨2324687331538,1671768834048⟩,20,false⟩,⟨⟨88165919537074,63403380965376⟩,30,true⟩,⟨⟨5510369971090,3962711310336⟩,26,true⟩,⟨⟨13437878194,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_29622 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (68251186+136048896*z)) (large : base*unit≤fee (68251186+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (68251186+136048896*z)) : Q P (68251186+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=150) (j:=153) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=71) (j:=90) (by decide +kernel)
  have eq : 68251186+136048896*z=340348978+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨340348978,136048896⟩) (clock:=8) (gs:=[⟨⟨105742747317682,42268920643584⟩,31,false⟩,⟨⟨5710108355155378,2282521714753536⟩,32,true⟩,⟨⟨145051779538,57982058496⟩,31,false⟩,⟨⟨23498388284338,9393093476352⟩,32,false⟩,⟨⟨326366503570,130459631616⟩,29,false⟩,⟨⟨48350592946,19327352832⟩,31,false⟩,⟨⟨35247582260146,14089640214528⟩,31,false⟩,⟨⟨1903369442048434,760840571584512⟩,32,false⟩,⟨⟨602237987524018,240734712102912⟩,24,false⟩,⟨⟨105742746780562,42268920643584⟩,31,false⟩,⟨⟨2937298521682,1174136684544⟩,29,true⟩,⟨⟨44610221298610,17832200896512⟩,25,false⟩,⟨⟨17130324978672562,6847565144260608⟩,32,true⟩,⟨⟨23498388173746,9393093476352⟩,32,true⟩,⟨⟨5874597039538,2348273369088⟩,30,true⟩,⟨⟨4182208244146,1671768834048⟩,20,true⟩,⟨⟨70495164477586,28179280429056⟩,32,true⟩,⟨⟨1427527080673714,570630428688384⟩,30,true⟩,⟨⟨7832796052402,3131031158784⟩,32,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_36000 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (82946098+136048896*z)) (large : base*unit≤fee (82946098+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82946098+136048896*z)) : Q P (82946098+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=168) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=95) (j:=87) (by decide +kernel)
  have eq : 82946098+136048896*z=355043890+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨355043890,136048896⟩) (clock:=8) (gs:=[⟨⟨4085492485042,1565515579392⟩,31,true⟩,⟨⟨4085492483602,1565515579392⟩,31,false⟩,⟨⟨330924891171250,126806761930752⟩,31,true⟩,⟨⟨6701229046214578,2567836929097728⟩,29,false⟩,⟨⟨157060055770642,60183678025728⟩,22,false⟩,⟨⟨41365611396370,15850845241344⟩,28,false⟩,⟨⟨330924891170962,126806761930752⟩,31,true⟩,⟨⟨62048417095090,23776267862016⟩,27,false⟩,⟨⟨73538864705458,28179280429056⟩,32,true⟩,⟨⟨496387336763314,190210142896128⟩,30,true⟩,⟨⟨23268156411826,8916100448256⟩,24,true⟩,⟨⟨9192358088722,3522410053632⟩,29,true⟩,⟨⟨165462445597618,63403380965376⟩,30,true⟩,⟨⟨110308297065490,42268920643584⟩,31,true⟩,⟨⟨100876357522,38654705664⟩,32,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_37003 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (85257010+136048896*z)) (large : base*unit≤fee (85257010+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (85257010+136048896*z)) : Q P (85257010+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=130) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=110) (j:=148) (by decide +kernel)
  have eq : 85257010+136048896*z=357354802+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨357354802,136048896⟩) (clock:=8) (gs:=[⟨⟨114224560210,43486543872⟩,29,false⟩,⟨⟨913796481682,347892350976⟩,32,true⟩,⟨⟨1951633696690,743008370688⟩,22,false⟩,⟨⟨166539408784786,63403380965376⟩,30,false⟩,⟨⟨20817426098098,7925422620672⟩,27,true⟩,⟨⟨12336252499378,4696546738176⟩,31,false⟩,⟨⟨171336840274,65229815808⟩,28,true⟩,⟨⟨2313047343826,880602513408⟩,27,false⟩,⟨⟨562070504550322,213986410758144⟩,27,true⟩,⟨⟨18504378750610,7044820107264⟩,30,true⟩,⟨⟨6168126247858,2348273369088⟩,30,false⟩,⟨⟨60703614468367282,23110532361879552⟩,29,true⟩,⟨⟨499618226076562,190210142896128⟩,30,false⟩,⟨⟨6939142028722,2641807540224⟩,27,false⟩,⟨⟨9252189371314,3522410053632⟩,29,false⟩,⟨⟨666157634672050,253613523861504⟩,32,false⟩,⟨⟨274448488402,104485552128⟩,16,false⟩,⟨⟨1734785506738,660451885056⟩,25,false⟩,⟨⟨433696376242,165112971264⟩,23,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_39190 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (90295858+136048896*z)) (large : base*unit≤fee (90295858+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (90295858+136048896*z)) : Q P (90295858+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=98) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=106) (j:=144) (by decide +kernel)
  have eq : 90295858+136048896*z=362393650+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨362393650,136048896⟩) (clock:=8) (gs:=[⟨⟨164929377682,61917364224⟩,20,false⟩,⟨⟨42221920686994,15850845241344⟩,28,true⟩,⟨⟨4581371602,1719926784⟩,18,true⟩,⟨⟨1390022079922,521838526464⟩,31,false⟩,⟨⟨347505519538,130459631616⟩,29,false⟩,⟨⟨77223448594,28991029248⟩,30,false⟩,⟨⟨6255099335602,2348273369088⟩,30,false⟩,⟨⟨61559560111399858,23110532361879552⟩,29,true⟩,⟨⟨506663046183826,190210142896128⟩,30,false⟩,⟨⟨7036986752434,2641807540224⟩,27,false⟩,⟨⟨9382649002930,3522410053632⟩,29,false⟩,⟨⟨675550728148402,253613523861504⟩,32,false⟩,⟨⟨278318323666,104485552128⟩,16,false⟩,⟨⟨1759246687666,660451885056⟩,25,false⟩,⟨⟨439811671474,165112971264⟩,23,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_40557 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (93445426+136048896*z)) (large : base*unit≤fee (93445426+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (93445426+136048896*z)) : Q P (93445426+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=203) (j:=184) (by decide +kernel)
  have eq : 93445426+136048896*z=229494322+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨229494322,136048896⟩) (clock:=8) (gs:=[⟨⟨30946789810,18345885696⟩,23,false⟩,⟨⟨509412178,301989888⟩,25,true⟩,⟨⟨48903569362,28991029248⟩,30,false⟩,⟨⟨8912675516338,5283615080448⟩,28,false⟩,⟨⟨5640052475314,3343537668096⟩,21,false⟩,⟨⟨470004372946,278628139008⟩,19,true⟩,⟨⟨1338410890162,793437161472⟩,11,true⟩,⟨⟨1443853433715634,855945643032576⟩,29,true⟩,⟨⟨26738026550290,15850845241344⟩,28,true⟩,⟨⟨406083778233778,240734712102912⟩,24,true⟩,⟨⟨240642238953394,142657607172096⟩,28,true⟩,⟨⟨3342253318066,1981355655168⟩,25,false⟩,⟨⟨26738026544530,15850845241344⟩,28,false⟩,⟨⟨440132124178,260919263232⟩,30,false⟩,⟨⟨34815138706,20639121408⟩,20,false⟩,⟨⟨1253344993426,743008370688⟩,22,true⟩,⟨⟨146710707922,86973087744⟩,30,false⟩,⟨⟨17825351013298,10567230160896⟩,29,false⟩,⟨⟨5013379972018,2972033482752⟩,24,false⟩,⟨⟨69630277330,41278242816⟩,21,false⟩,⟨⟨1835954578,1088391168⟩,11,true⟩,⟨⟨3961189109170,2348273369088⟩,30,true⟩,⟨⟨2820026231218,1671768834048⟩,20,true⟩,⟨⟨8460078693778,5015306502144⟩,20,true⟩,⟨⟨1057509836722,626913312768⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_42561 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (98062642+136048896*z)) (large : base*unit≤fee (98062642+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (98062642+136048896*z)) : Q P (98062642+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=211) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=160) (j:=171) (by decide +kernel)
  have eq : 98062642+136048896*z=370160434+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨370160434,136048896⟩) (clock:=8) (gs:=[⟨⟨315513977266,115964116992⟩,32,false⟩,⟨⟨14789717938,5435817984⟩,26,true⟩,⟨⟨26292825010,9663676416⟩,30,false⟩,⟨⟨2839625110162,1043677052928⟩,32,false⟩,⟨⟨6239410642,2293235712⟩,20,true⟩,⟨⟨59158857106,21743271936⟩,28,true⟩,⟨⟨105171301522,38654705664⟩,32,false⟩,⟨⟨13146412690,4831838208⟩,29,true⟩,⟨⟨2031058,746496⟩,10,true⟩,⟨⟨105171324850,38654705664⟩,32,false⟩,⟨⟨473270961682,173946175488⟩,31,false⟩,⟨⟨2129719327570,782757789696⟩,30,true⟩,⟨⟨57502421845426,21134460321792⟩,30,true⟩,⟨⟨12778315965874,4696546738176⟩,31,true⟩,⟨⟨199661186962,73383542784⟩,25,false⟩,⟨⟨19167473948050,7044820107264⟩,30,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_42744 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (98484274+136048896*z)) (large : base*unit≤fee (98484274+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (98484274+136048896*z)) : Q P (98484274+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=138) (by decide +kernel)
  have eq : 98484274+136048896*z=234533170+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨234533170,136048896⟩) (clock:=8) (gs:=[⟨⟨33318207442,19327352832⟩,31,false⟩,⟨⟨35579550610,20639121408⟩,20,false⟩,⟨⟨1280863821970,743008370688⟩,22,true⟩,⟨⟨303954988978,176319369216⟩,12,false⟩,⟨⟨899591600530,521838526464⟩,31,true⟩,⟨⟨4048162196914,2348273369088⟩,30,true⟩,⟨⟨2881943595442,1671768834048⟩,20,true⟩,⟨⟨8645830786450,5015306502144⟩,20,true⟩,⟨⟨1080728848306,626913312768⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_55683 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (128295730+136048896*z)) (large : base*unit≤fee (128295730+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (128295730+136048896*z)) : Q P (128295730+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=167) (j:=175) (by decide +kernel)
  have eq : 128295730+136048896*z=264344626+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨264344626,136048896⟩) (clock:=8) (gs:=[⟨⟨37553276818,19327352832⟩,31,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_56686 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (130606642+136048896*z)) (large : base*unit≤fee (130606642+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (130606642+136048896*z)) : Q P (130606642+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=156) (j:=140) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=162) (j:=89) (by decide +kernel)
  have eq : 130606642+136048896*z=402704434+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨402704434,136048896⟩) (clock:=8) (gs:=[⟨⟨128720074834,43486543872⟩,29,false⟩,⟨⟨1029760598674,347892350976⟩,32,true⟩,⟨⟨2199303153586,743008370688⟩,22,false⟩,⟨⟨187673869106578,63403380965376⟩,30,false⟩,⟨⟨23459233638322,7925422620672⟩,27,true⟩,⟨⟨13901768078770,4696546738176⟩,31,false⟩,⟨⟨193080112210,65229815808⟩,28,true⟩,⟨⟨2606581514962,880602513408⟩,27,false⟩,⟨⟨633399308136370,213986410758144⟩,27,true⟩,⟨⟨20852652119698,7044820107264⟩,30,true⟩,⟨⟨6950884037554,2348273369088⟩,30,false⟩,⟨⟨68407125255660466,23110532361879552⟩,29,true⟩,⟨⟨563021607041938,190210142896128⟩,30,false⟩,⟨⟨7819744542130,2641807540224⟩,27,false⟩,⟨⟨10426326055858,3522410053632⟩,29,false⟩,⟨⟨750695475959218,253613523861504⟩,32,false⟩,⟨⟨309277005778,104485552128⟩,16,false⟩,⟨⟨1954936135090,660451885056⟩,25,false⟩,⟨⟨488734033330,165112971264⟩,23,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_58873 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (135645490+136048896*z)) (large : base*unit≤fee (135645490+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (135645490+136048896*z)) : Q P (135645490+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=99) (j:=259) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=40) (j:=40) (by decide +kernel)
  have eq : 135645490+136048896*z=407743282+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨407743282,136048896⟩) (clock:=8) (gs:=[⟨⟨185568499090,61917364224⟩,20,false⟩,⟨⟨47505535767442,15850845241344⟩,28,true⟩,⟨⟨5154680530,1719926784⟩,18,true⟩,⟨⟨1563968255410,521838526464⟩,31,false⟩,⟨⟨390992063410,130459631616⟩,29,false⟩,⟨⟨86887125010,28991029248⟩,30,false⟩,⟨⟨7037857125298,2348273369088⟩,30,false⟩,⟨⟨69263070898693042,23110532361879552⟩,29,true⟩,⟨⟨570066427149202,190210142896128⟩,30,false⟩,⟨⟨7917589265842,2641807540224⟩,27,false⟩,⟨⟨10556785687474,3522410053632⟩,29,false⟩,⟨⟨760088569435570,253613523861504⟩,32,false⟩,⟨⟨313146841042,104485552128⟩,16,false⟩,⟨⟨1979397316018,660451885056⟩,25,false⟩,⟨⟨494849328562,165112971264⟩,23,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_6934 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (15978034+136048896*z)) (large : base*unit≤fee (15978034+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15978034+136048896*z)) : Q P (15978034+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=145) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=76) (j:=84) (by decide +kernel)
  have eq : 15978034+136048896*z=288075826+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨288075826,136048896⟩) (clock:=8) (gs:=[⟨⟨621541970866,293534171136⟩,27,false⟩,⟨⟨4972335766930,2348273369088⟩,30,false⟩,⟨⟨50344899640210,23776267862016⟩,27,false⟩,⟨⟨537012262827442,253613523861504⟩,32,false⟩,⟨⟨18879337364914,8916100448256⟩,24,false⟩,⟨⟨33563266427314,15850845241344⟩,28,false⟩,⟨⟨127435527218098,60183678025728⟩,22,true⟩,⟨⟨4833110365610194,2282521714753536⟩,32,false⟩,⟨⟨537012262845586,253613523861504⟩,32,true⟩,⟨⟨48935242451852722,23110532361879552⟩,29,false⟩,⟨⟨89502043807666,42268920643584⟩,31,true⟩,⟨⟨373346271154,176319369216⟩,12,true⟩,⟨⟨196659764146,92876046336⟩,19,false⟩,⟨⟨92080291762,43486543872⟩,29,false⟩,⟨⟨736642334098,347892350976⟩,32,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_13495 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (31094578+136048896*z)) (large : base*unit≤fee (31094578+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (31094578+136048896*z)) : Q P (31094578+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=119) (j:=184) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=123) (j:=104) (by decide +kernel)
  have eq : 31094578+136048896*z=303192370+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨303192370,136048896⟩) (clock:=8) (gs:=[⟨⟨654156878770,293534171136⟩,27,false⟩,⟨⟨5233255030162,2348273369088⟩,30,false⟩,⟨⟨52986707180434,23776267862016⟩,27,false⟩,⟨⟨565191543256498,253613523861504⟩,32,false⟩,⟨⟨19870015192498,8916100448256⟩,24,false⟩,⟨⟨35324471454130,15850845241344⟩,28,false⟩,⟨⟨134122602554290,60183678025728⟩,22,true⟩,⟨⟨5086723889471698,2282521714753536⟩,32,false⟩,⟨⟨565191543274642,253613523861504⟩,32,true⟩,⟨⟨51503079380950450,23110532361879552⟩,29,false⟩,⟨⟨94198590545842,42268920643584⟩,31,true⟩,⟨⟨392937312178,176319369216⟩,12,true⟩,⟨⟨206979324850,92876046336⟩,19,false⟩,⟨⟨96912129970,43486543872⟩,29,false⟩,⟨⟨775297039762,347892350976⟩,32,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_9673 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (22288690+136048896*z)) (large : base*unit≤fee (22288690+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22288690+136048896*z)) : Q P (22288690+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 22288690+136048896*z=158337586+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨158337586,136048896⟩) (clock:=8) (gs:=[⟨⟨359899592338,309237645312⟩,35,false⟩,⟨⟨44987449042,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_27624 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (63647794+136048896*z)) (large : base*unit≤fee (63647794+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (63647794+136048896*z)) : Q P (63647794+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=166) (by decide +kernel)
  have eq : 63647794+136048896*z=199696690+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨199696690,136048896⟩) (clock:=8) (gs:=[⟨⟨2042587715986,1391569403904⟩,34,false⟩,⟨⟨27574934165938,18786186952704⟩,33,true⟩,⟨⟨287238897586,195689447424⟩,28,true⟩,⟨⟨5170300158898,3522410053632⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_29356 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (67638322+136048896*z)) (large : base*unit≤fee (67638322+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (67638322+136048896*z)) : Q P (67638322+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=101) (by decide +kernel)
  have eq : 67638322+136048896*z=203687218+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨203687218,136048896⟩) (clock:=8) (gs:=[⟨⟨694468211410,463856467968⟩,34,false⟩,⟨⟨585957553426,391378894848⟩,29,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_35917 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (82754866+136048896*z)) (large : base*unit≤fee (82754866+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82754866+136048896*z)) : Q P (82754866+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=133) (j:=149) (by decide +kernel)
  have eq : 82754866+136048896*z=218803762+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨218803762,136048896⟩) (clock:=8) (gs:=[⟨⟨746007820210,463856467968⟩,34,false⟩,⟨⟨14003440786,8707129344⟩,14,false⟩,⟨⟨7553329179058,4696546738176⟩,31,false⟩,⟨⟨199160046514,123834728448⟩,21,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_49039 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (112987954+136048896*z)) (large : base*unit≤fee (112987954+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (112987954+136048896*z)) : Q P (112987954+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=170) (by decide +kernel)
  have eq : 112987954+136048896*z=249036850+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨249036850,136048896⟩) (clock:=8) (gs:=[⟨⟨849087034066,463856467968⟩,34,false⟩,⟨⟨716417185042,391378894848⟩,29,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_5240 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (12075058+136048896*z)) (large : base*unit≤fee (12075058+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (12075058+136048896*z)) : Q P (12075058+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=155) (j:=136) (by decide +kernel)
  have eq : 12075058+136048896*z=148123954+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨148123954,136048896⟩) (clock:=8) (gs:=[⟨⟨336684119986,309237645312⟩,35,false⟩,⟨⟨11505127662514,10567230160896⟩,29,true⟩,⟨⟨1184991634,1088391168⟩,11,true⟩,⟨⟨2556695034802,2348273369088⟩,30,true⟩,⟨⟨63128272402,57982058496⟩,31,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_5927 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (13657906+136048896*z)) (large : base*unit≤fee (13657906+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13657906+136048896*z)) : Q P (13657906+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=151) (by decide +kernel)
  have eq : 13657906+136048896*z=149706802+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨149706802,136048896⟩) (clock:=8) (gs:=[⟨⟨1531268615890,1391569403904⟩,34,false⟩,⟨⟨517386706354,470184984576⟩,15,true⟩,⟨⟨9187611696082,8349416423424⟩,35,true⟩,⟨⟨229949647282,208971104256⟩,17,true⟩,⟨⟨255211435954,231928233984⟩,33,true⟩,⟨⟨340281915922,309237645312⟩,35,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_24923 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (57424690+136048896*z)) (large : base*unit≤fee (57424690+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (57424690+136048896*z)) : Q P (57424690+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=150) (j:=85) (by decide +kernel)
  have eq : 57424690+136048896*z=193473586+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨193473586,136048896⟩) (clock:=8) (gs:=[⟨⟨5936805016210,4174708211712⟩,34,false⟩,⟨⟨1081982714204818,760840571584512⟩,32,false⟩,⟨⟨961762412626642,676302730297344⟩,35,true⟩,⟨⟨8905207524274,6262062317568⟩,33,false⟩,⟨⟨240440603156434,169075682574336⟩,33,false⟩,⟨⟨742100627026,521838526464⟩,31,true⟩,⟨⟨176103957394,123834728448⟩,21,true⟩,⟨⟨1319290003666,927712935936⟩,35,true⟩,⟨⟨659645001874,463856467968⟩,34,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_32171 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (74124082+136048896*z)) (large : base*unit≤fee (74124082+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (74124082+136048896*z)) : Q P (74124082+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  have eq : 74124082+136048896*z=210172978+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨210172978,136048896⟩) (clock:=8) (gs:=[⟨⟨238860434962,154618822656⟩,34,false⟩,⟨⟨19347695231410,12524124635136⟩,34,false⟩,⟨⟨63768038482,41278242816⟩,21,true⟩,⟨⟨806153968018,521838526464⟩,31,true⟩,⟨⟨537435978130,347892350976⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray59049_38732 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (89240626+136048896*z)) (large : base*unit≤fee (89240626+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (89240626+136048896*z)) : Q P (89240626+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=188) (j:=85) (by decide +kernel)
  have eq : 89240626+136048896*z=225289522+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨225289522,136048896⟩) (clock:=8) (gs:=[⟨⟨512080608178,309237645312⟩,35,false⟩,⟨⟨576090683794,347892350976⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

end CollatzConjecture.Row314CompFiveHigh
