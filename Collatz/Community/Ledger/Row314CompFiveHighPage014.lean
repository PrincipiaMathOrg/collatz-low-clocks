import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray19683_5762 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (13277746+45349632*z)) (large : base*unit≤fee (13277746+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13277746+45349632*z)) : Q P (13277746+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=92) (j:=116) (by decide +kernel)
  have eq : 13277746+45349632*z=58627378+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨58627378,45349632⟩) (clock:=8) (gs:=[⟨⟨195204178,150994944⟩,24,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_6087 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (14026546+45349632*z)) (large : base*unit≤fee (14026546+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14026546+45349632*z)) : Q P (14026546+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=116) (j:=100) (by decide +kernel)
  have eq : 14026546+45349632*z=59376178+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨59376178,45349632⟩) (clock:=8) (gs:=[⟨⟨2049726257074,1565515579392⟩,31,false⟩,⟨⟨709185268091314,541653102231552⟩,22,false⟩,⟨⟨62260435058770,47552535724032⟩,28,true⟩,⟨⟨2127555804274066,1624959306694656⟩,22,false⟩,⟨⟨13835652235282,10567230160896⟩,29,true⟩,⟨⟨46695326294962,35664401793024⟩,26,true⟩,⟨⟨4503793042,3439853568⟩,19,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_6192 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (14268466+45349632*z)) (large : base*unit≤fee (14268466+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14268466+45349632*z)) : Q P (14268466+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=110) (j:=94) (by decide +kernel)
  have eq : 14268466+45349632*z=59618098+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨59618098,45349632⟩) (clock:=8) (gs:=[⟨⟨1372051723186,1043677052928⟩,32,false⟩,⟨⟨488391458194,371504185344⟩,21,true⟩,⟨⟨61048932274,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_6560 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (15116338+45349632*z)) (large : base*unit≤fee (15116338+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15116338+45349632*z)) : Q P (15116338+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=148) (j:=72) (by decide +kernel)
  have eq : 15116338+45349632*z=60465970+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨60465970,45349632⟩) (clock:=8) (gs:=[⟨⟨48922196914,36691771392⟩,24,true⟩,⟨⟨115963726258,86973087744⟩,30,true⟩,⟨⟨195688789426,146767085568⟩,26,false⟩,⟨⟨156727801234,117546246144⟩,13,false⟩,⟨⟨15850791947026,11888133931008⟩,26,true⟩,⟨⟨587066368402,440301256704⟩,26,true⟩,⟨⟨260918386066,195689447424⟩,28,true⟩,⟨⟨32614798258,24461180928⟩,25,true⟩,⟨⟨12884858290,9663676416⟩,30,false⟩,⟨⟨86972793778,65229815808⟩,28,false⟩,⟨⟨65229595282,48922361856⟩,26,false⟩,⟨⟨2348265430162,1761205026816⟩,28,true⟩,⟨⟨8153699410,6115295232⟩,23,true⟩,⟨⟨5159762866,3869835264⟩,16,false⟩,⟨⟨880599528370,660451885056⟩,25,false⟩,⟨⟨660449646226,495338913792⟩,23,false⟩,⟨⟨5283597169810,3962711310336⟩,26,true⟩,⟨⟨84537554717458,63403380965376⟩,30,false⟩,⟨⟨82556205778,61917364224⟩,20,true⟩,⟨⟨201325906,150994944⟩,24,false⟩,⟨⟨32614796818,24461180928⟩,25,false⟩,⟨⟨1174132685458,880602513408⟩,27,true⟩,⟨⟨9393061483954,7044820107264⟩,30,true⟩,⟨⟨1610607250,1207959552⟩,27,true⟩,⟨⟨260918375122,195689447424⟩,28,false⟩,⟨⟨23776186932658,17832200896512⟩,25,false⟩,⟨⟨427971364790194,320979616137216⟩,26,true⟩,⟨⟨6847541836645906,5135673858195456⟩,30,true⟩,⟨⟨4231650457522,3173748645888⟩,13,true⟩,⟨⟨5944046732722,4458050224128⟩,23,false⟩,⟨⟨3131020501138,2348273369088⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_6678 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (15388210+45349632*z)) (large : base*unit≤fee (15388210+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15388210+45349632*z)) : Q P (15388210+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=221) (j:=118) (by decide +kernel)
  have eq : 15388210+45349632*z=60737842+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨60737842,45349632⟩) (clock:=8) (gs:=[⟨⟨155313504658,115964116992⟩,32,false⟩,⟨⟨1572549234706,1174136684544⟩,29,true⟩,⟨⟨28305886225330,21134460321792⟩,30,true⟩,⟨⟨18870590817298,14089640214528⟩,31,true⟩,⟨⟨9707093938,7247757312⟩,28,false⟩,⟨⟨165854800306,123834728448⟩,21,true⟩,⟨⟨497564401042,371504185344⟩,21,true⟩,⟨⟨62195550130,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_7264 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (16738354+45349632*z)) (large : base*unit≤fee (16738354+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (16738354+45349632*z)) : Q P (16738354+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  have eq : 16738354+45349632*z=62087986+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨62087986,45349632⟩) (clock:=8) (gs:=[⟨⟨52921991602,38654705664⟩,32,false⟩,⟨⟨357223443346,260919263232⟩,30,false⟩,⟨⟨1017249571090,743008370688⟩,22,false⟩,⟨⟨1607505495058,1174136684544⟩,29,true⟩,⟨⟨3139659154,2293235712⟩,20,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_7641 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (17606962+45349632*z)) (large : base*unit≤fee (17606962+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (17606962+45349632*z)) : Q P (17606962+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=142) (by decide +kernel)
  have eq : 17606962+45349632*z=62956594+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨62956594,45349632⟩) (clock:=8) (gs:=[⟨⟨181110489490,130459631616⟩,29,false⟩,⟨⟨1448883915922,1043677052928⟩,32,true⟩,⟨⟨515740417426,371504185344⟩,21,true⟩,⟨⟨64467552178,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_8971 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (20671282+45349632*z)) (large : base*unit≤fee (20671282+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (20671282+45349632*z)) : Q P (20671282+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=74) (by decide +kernel)
  have eq : 20671282+45349632*z=66020914+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨66020914,45349632⟩) (clock:=8) (gs:=[⟨⟨80124941746,55037657088⟩,23,false⟩,⟨⟨15827148946,10871635968⟩,27,true⟩,⟨⟨3517144210,2415919104⟩,28,true⟩,⟨⟨7034288050,4831838208⟩,29,false⟩,⟨⟨45070277266,30958682112⟩,19,true⟩,⟨⟨934577269540786,641959232274432⟩,27,false⟩,⟨⟨7476618156326290,5135673858195456⟩,30,false⟩,⟨⟨1709331997330,1174136684544⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_9108 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (20986930+45349632*z)) (large : base*unit≤fee (20986930+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (20986930+45349632*z)) : Q P (20986930+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=146) (by decide +kernel)
  have eq : 20986930+45349632*z=66336562+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨66336562,45349632⟩) (clock:=8) (gs:=[⟨⟨7067919250,4831838208⟩,29,false⟩,⟨⟨1449144318898,990677827584⟩,24,false⟩,⟨⟨135857279890,92876046336⟩,19,false⟩,⟨⟨1717504377778,1174136684544⟩,29,true⟩,⟨⟨381667638034,260919263232⟩,30,false⟩,⟨⟨139117854063538,95105071448064⟩,29,false⟩,⟨⟨834707124381106,570630428688384⟩,30,false⟩,⟨⟨3094998645394,2115832430592⟩,14,true⟩,⟨⟨1717504371154,1174136684544⟩,29,true⟩,⟨⟨3435008742802,2348273369088⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_9216 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (21235762+45349632*z)) (large : base*unit≤fee (21235762+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (21235762+45349632*z)) : Q P (21235762+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=94) (by decide +kernel)
  have eq : 21235762+45349632*z=66585394+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨66585394,45349632⟩) (clock:=8) (gs:=[⟨⟨886803922,603979776⟩,26,false⟩,⟨⟨71831117746,48922361856⟩,26,true⟩,⟨⟨95774823442,65229815808⟩,28,false⟩,⟨⟨3447893643922,2348273369088⟩,30,true⟩,⟨⟨34909923143602,23776267862016⟩,27,false⟩,⟨⟨484860043666,330225942528⟩,24,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_9828 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (22645810+45349632*z)) (large : base*unit≤fee (22645810+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22645810+45349632*z)) : Q P (22645810+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=98) (j:=166) (by decide +kernel)
  have eq : 22645810+45349632*z=67995442+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨67995442,45349632⟩) (clock:=8) (gs:=[⟨⟨195606004114,130459631616⟩,29,false⟩,⟨⟨1564848032914,1043677052928⟩,32,true⟩,⟨⟨557018660242,371504185344⟩,21,true⟩,⟨⟨69627332530,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_9891 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (22790962+45349632*z)) (large : base*unit≤fee (22790962+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (22790962+45349632*z)) : Q P (22790962+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=116) (by decide +kernel)
  have eq : 22790962+45349632*z=68140594+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨68140594,45349632⟩) (clock:=8) (gs:=[⟨⟨1568188561330,1043677052928⟩,32,false⟩,⟨⟨941975569234,626913312768⟩,17,false⟩,⟨⟨381069820403218,253613523861504⟩,32,false⟩,⟨⟨57225015830962,38084983750656⟩,15,true⟩,⟨⟨21170545577938,14089640214528⟩,31,true⟩,⟨⟨10585272789010,7044820107264⟩,30,true⟩,⟨⟨837311616946,557256278016⟩,20,false⟩,⟨⟨196023570130,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_10305 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (23744818+45349632*z)) (large : base*unit≤fee (23744818+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (23744818+45349632*z)) : Q P (23744818+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=48) (by decide +kernel)
  have eq : 23744818+45349632*z=69094450+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨69094450,45349632⟩) (clock:=8) (gs:=[⟨⟨7361762194,4831838208⟩,29,false⟩,⟨⟨530046877618,347892350976⟩,32,false⟩,⟨⟨894454104466,587068342272⟩,28,false⟩,⟨⟨10733449251250,7044820107264⟩,30,false⟩,⟨⟨1788908208562,1174136684544⟩,29,true⟩,⟨⟨10733449264786,7044820107264⟩,30,true⟩,⟨⟨1590140631826,1043677052928⟩,32,true⟩,⟨⟨530046875026,347892350976⟩,32,false⟩,⟨⟨8050086914482,5283615080448⟩,28,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_10461 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (24104242+45349632*z)) (large : base*unit≤fee (24104242+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (24104242+45349632*z)) : Q P (24104242+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=140) (j:=83) (by decide +kernel)
  have eq : 24104242+45349632*z=69453874+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨69453874,45349632⟩) (clock:=8) (gs:=[⟨⟨177601379986,115964116992⟩,32,false⟩,⟨⟨10789283834290,7044820107264⟩,30,false⟩,⟨⟨1517243038642,990677827584⟩,24,false⟩,⟨⟨66600517042,43486543872⟩,29,false⟩,⟨⟨1517243029426,990677827584⟩,24,false⟩,⟨⟨9103458176434,5944066965504⟩,25,false⟩,⟨⟨16183925647282,10567230160896⟩,29,true⟩,⟨⟨5394641883058,3522410053632⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_10856 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (25014322+45349632*z)) (large : base*unit≤fee (25014322+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (25014322+45349632*z)) : Q P (25014322+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=94) (by decide +kernel)
  have eq : 25014322+45349632*z=70363954+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨70363954,45349632⟩) (clock:=8) (gs:=[⟨⟨7497023122,4831838208⟩,29,false⟩,⟨⟨33736604050,21743271936⟩,28,true⟩,⟨⟨937127890,603979776⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_11585 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (26693938+45349632*z)) (large : base*unit≤fee (26693938+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (26693938+45349632*z)) : Q P (26693938+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=93) (by decide +kernel)
  have eq : 26693938+45349632*z=72043570+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨72043570,45349632⟩) (clock:=8) (gs:=[⟨⟨184223522962,115964116992⟩,32,true⟩,⟨⟨16787368531378,10567230160896⟩,29,true⟩,⟨⟨116578948114,73383542784⟩,25,false⟩,⟨⟨604345267027378,380420285792256⟩,31,true⟩,⟨⟨73772615602,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_11860 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (27327538+45349632*z)) (large : base*unit≤fee (27327538+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (27327538+45349632*z)) : Q P (27327538+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=93) (by decide +kernel)
  have eq : 27327538+45349632*z=72677170+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨72677170,45349632⟩) (clock:=8) (gs:=[⟨⟨185843710738,115964116992⟩,32,false⟩,⟨⟨5017780190098,3131031158784⟩,32,false⟩,⟨⟨49614281650,30958682112⟩,19,false⟩,⟨⟨66152375218,41278242816⟩,21,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_12078 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (27829810+45349632*z)) (large : base*unit≤fee (27829810+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (27829810+45349632*z)) : Q P (27829810+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=61) (by decide +kernel)
  have eq : 27829810+45349632*z=73179442+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨73179442,45349632⟩) (clock:=8) (gs:=[⟨⟨1684152678322,1043677052928⟩,32,false⟩,⟨⟨1011632603986,626913312768⟩,17,false⟩,⟨⟨409249100832274,253613523861504⟩,32,false⟩,⟨⟨61456680692146,38084983750656⟩,15,true⟩,⟨⟨22736061157330,14089640214528⟩,31,true⟩,⟨⟨11368030578706,7044820107264⟩,30,true⟩,⟨⟨899228981170,557256278016⟩,20,false⟩,⟨⟨210519084754,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_12179 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (28062514+45349632*z)) (large : base*unit≤fee (28062514+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28062514+45349632*z)) : Q P (28062514+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=122) (by decide +kernel)
  have eq : 28062514+45349632*z=73412146+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨73412146,45349632⟩) (clock:=8) (gs:=[⟨⟨4399760818,2717908992⟩,25,true⟩,⟨⟨1955449234,1207959552⟩,27,false⟩,⟨⟨8799521554,5435817984⟩,26,false⟩,⟨⟨475174163890,293534171136⟩,27,false⟩,⟨⟨400928200786,247669456896⟩,22,false⟩,⟨⟨4811138409394,2972033482752⟩,24,true⟩,⟨⟨2138283738514,1320903770112⟩,26,false⟩,⟨⟨422377034770,260919263232⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_12323 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (28394290+45349632*z)) (large : base*unit≤fee (28394290+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (28394290+45349632*z)) : Q P (28394290+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=145) (j:=107) (by decide +kernel)
  have eq : 28394290+45349632*z=73743922+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨73743922,45349632⟩) (clock:=8) (gs:=[⟨⟨31428585874,19327352832⟩,31,false⟩,⟨⟨805480281010,495338913792⟩,23,true⟩,⟨⟨141428636434,86973087744⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_12648 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (29143090+45349632*z)) (large : base*unit≤fee (29143090+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29143090+45349632*z)) : Q P (29143090+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=135) (by decide +kernel)
  have eq : 29143090+45349632*z=74492722+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨74492722,45349632⟩) (clock:=8) (gs:=[⟨⟨31747713490,19327352832⟩,31,false⟩,⟨⟨11572041577618,7044820107264⟩,30,true⟩,⟨⟨7322932561330,4458050224128⟩,23,false⟩,⟨⟨7714694385586,4696546738176⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_12753 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (29385010+45349632*z)) (large : base*unit≤fee (29385010+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29385010+45349632*z)) : Q P (29385010+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=102) (by decide +kernel)
  have eq : 29385010+45349632*z=74734642+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨74734642,45349632⟩) (clock:=8) (gs:=[⟨⟨15925408210,9663676416⟩,30,false⟩,⟨⟨5804811292690,3522410053632⟩,29,false⟩,⟨⟨176321143015858,106993205379072⟩,26,true⟩,⟨⟨470189714709394,285315214344192⟩,29,true⟩,⟨⟨2755017859474,1671768834048⟩,20,false⟩,⟨⟨470189714684338,285315214344192⟩,29,true⟩,⟨⟨1451202823090,880602513408⟩,27,true⟩,⟨⟨1632603175858,990677827584⟩,24,false⟩,⟨⟨153056547730,92876046336⟩,19,false⟩,⟨⟨1934937097138,1174136684544⟩,29,true⟩,⟨⟨429986020114,260919263232⟩,30,false⟩,⟨⟨156729904331698,95105071448064⟩,29,false⟩,⟨⟨940379425990066,570630428688384⟩,30,false⟩,⟨⟨3486819465874,2115832430592⟩,14,true⟩,⟨⟨1934937090514,1174136684544⟩,29,true⟩,⟨⟨3869874181522,2348273369088⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_13121 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (30232882+45349632*z)) (large : base*unit≤fee (30232882+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (30232882+45349632*z)) : Q P (30232882+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=97) (by decide +kernel)
  have eq : 30232882+45349632*z=75582514+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨75582514,45349632⟩) (clock:=8) (gs:=[⟨⟨193273001362,115964116992⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_13239 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (30504754+45349632*z)) (large : base*unit≤fee (30504754+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (30504754+45349632*z)) : Q P (30504754+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=71) (by decide +kernel)
  have eq : 30504754+45349632*z=75854386+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨75854386,45349632⟩) (clock:=8) (gs:=[⟨⟨193968210322,115964116992⟩,32,false⟩,⟨⟨1963928129554,1174136684544⟩,29,true⟩,⟨⟨35350706332594,21134460321792⟩,30,true⟩,⟨⟨23567137555474,14089640214528⟩,31,true⟩,⟨⟨64656069778,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_13825 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (31854898+45349632*z)) (large : base*unit≤fee (31854898+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (31854898+45349632*z)) : Q P (31854898+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=93) (by decide +kernel)
  have eq : 31854898+45349632*z=77204530+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨77204530,45349632⟩) (clock:=8) (gs:=[⟨⟨32903446546,19327352832⟩,31,false⟩,⟨⟨431759025567154,253613523861504⟩,32,false⟩,⟨⟨1332589585042,782757789696⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_14202 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (32723506+45349632*z)) (large : base*unit≤fee (32723506+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (32723506+45349632*z)) : Q P (32723506+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=149) (j:=125) (by decide +kernel)
  have eq : 32723506+45349632*z=78073138+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨78073138,45349632⟩) (clock:=8) (gs:=[⟨⟨224597033362,130459631616⟩,29,false⟩,⟨⟨1796776266898,1043677052928⟩,32,true⟩,⟨⟨639575145874,371504185344⟩,21,true⟩,⟨⟨79946893234,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_14502 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (33414706+45349632*z)) (large : base*unit≤fee (33414706+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (33414706+45349632*z)) : Q P (33414706+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=92) (j:=92) (by decide +kernel)
  have eq : 33414706+45349632*z=78764338+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨78764338,45349632⟩) (clock:=8) (gs:=[⟨⟨33568213906,19327352832⟩,31,false⟩,⟨⟨1019634497938,587068342272⟩,28,false⟩,⟨⟨8157075983506,4696546738176⟩,31,true⟩,⟨⟨5161899645874,2972033482752⟩,24,true⟩,⟨⟨2719025327890,1565515579392⟩,31,false⟩,⟨⟨604227850642,347892350976⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_15532 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (35787826+45349632*z)) (large : base*unit≤fee (35787826+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (35787826+45349632*z)) : Q P (35787826+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=173) (by decide +kernel)
  have eq : 35787826+45349632*z=81137458+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨81137458,45349632⟩) (clock:=8) (gs:=[⟨⟨155608221106,86973087744⟩,30,true⟩,⟨⟨207477629074,115964116992⟩,32,false⟩,⟨⟨8644901266,4831838208⟩,29,true⟩,⟨⟨34579603378,19327352832⟩,31,false⟩,⟨⟨25208530869682,14089640214528⟩,31,true⟩,⟨⟨4615819858,2579890176⟩,17,false⟩,⟨⟨166169514898,92876046336⟩,19,true⟩,⟨⟨73853117362,41278242816⟩,21,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_15554 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (35838514+45349632*z)) (large : base*unit≤fee (35838514+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (35838514+45349632*z)) : Q P (35838514+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=95) (by decide +kernel)
  have eq : 35838514+45349632*z=81188146+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨81188146,45349632⟩) (clock:=8) (gs:=[⟨⟨51901808338,28991029248⟩,30,false⟩,⟨⟨454037019444658,253613523861504⟩,32,false⟩,⟨⟨75672836574130,42268920643584⟩,31,true⟩,⟨⟨249409983826,139314069504⟩,18,true⟩,⟨⟨5605395301810,3131031158784⟩,32,true⟩,⟨⟨681055529219506,380420285792256⟩,31,false⟩,⟨⟨36776998577853874,20542695432781824⟩,32,true⟩,⟨⟨50448557719954,28179280429056⟩,32,true⟩,⟨⟨1576517428882,880602513408⟩,27,false⟩,⟨⟨622821700306,347892350976⟩,32,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_15669 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (36103474+45349632*z)) (large : base*unit≤fee (36103474+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (36103474+45349632*z)) : Q P (36103474+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eq : 36103474+45349632*z=81453106+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨81453106,45349632⟩) (clock:=8) (gs:=[⟨⟨1874562896818,1043677052928⟩,32,false⟩,⟨⟨667263843730,371504185344⟩,21,true⟩,⟨⟨83407980466,46438023168⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_15777 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (36352306+45349632*z)) (large : base*unit≤fee (36352306+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (36352306+45349632*z)) : Q P (36352306+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=117) (by decide +kernel)
  have eq : 36352306+45349632*z=81701938+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨81701938,45349632⟩) (clock:=8) (gs:=[⟨⟨705108576178,391378894848⟩,29,false⟩,⟨⟨16922605829266,9393093476352⟩,32,false⟩,⟨⟨2115325728658,1174136684544⟩,29,true⟩,⟨⟨2379741443506,1320903770112⟩,26,false⟩,⟨⟨1880289534898,1043677052928⟩,32,false⟩,⟨⟨25383908721682,14089640214528⟩,31,true⟩,⟨⟨117518095378,65229815808⟩,28,false⟩,⟨⟨4230651433618,2348273369088⟩,30,true⟩,⟨⟨42835345764274,23776267862016⟩,27,false⟩,⟨⟨594935357842,330225942528⟩,24,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray19683_16389 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (37762354+45349632*z)) (large : base*unit≤fee (37762354+45349632*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (37762354+45349632*z)) : Q P (37762354+45349632*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=103) (by decide +kernel)
  have eq : 37762354+45349632*z=83111986+45349632*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨83111986,45349632⟩) (clock:=8) (gs:=[⟨⟨70842236338,38654705664⟩,32,false⟩]) (by decide +kernel) (z-1) live large below

end CollatzConjecture.Row314CompFiveHigh
