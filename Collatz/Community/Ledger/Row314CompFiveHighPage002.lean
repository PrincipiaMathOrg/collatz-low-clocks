import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray6561_6321 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (14565682+15116544*z)) (large : base*unit≤fee (14565682+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (14565682+15116544*z)) : Q P (14565682+15116544*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=45) (by decide +kernel)
  have eq : 14565682+15116544*z=29682226+15116544*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨29682226,15116544⟩) (clock:=8) (gs:=[⟨⟨18975199186,9663676416⟩,30,true⟩,⟨⟨6916460107186,3522410053632⟩,29,true⟩,⟨⟨4502903698,2293235712⟩,20,false⟩,⟨⟨162104533138,82556485632⟩,22,true⟩,⟨⟨56925597106,28991029248⟩,30,true⟩,⟨⟨6003871570,3057647616⟩,22,false⟩,⟨⟨9005807314,4586471424⟩,21,false⟩,⟨⟨237457810,120932352⟩,11,true⟩,⟨⟨341553580498,173946175488⟩,31,false⟩,⟨⟨2593672501906,1320903770112⟩,26,false⟩,⟨⟨124496280093106,63403380965376⟩,30,true⟩,⟨⟨12007743058,6115295232⟩,23,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_84 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (195634+559872*z)) (large : base*unit≤fee (195634+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (195634+559872*z)) : Q P (195634+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=122) (by decide +kernel)
  have eq : 195634+559872*z=755506+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨755506,559872⟩) (clock:=8) (gs:=[⟨⟨815027122,603979776⟩,26,false⟩,⟨⟨29340970930,21743271936⟩,28,false⟩,⟨⟨18567333298,13759414272⟩,21,false⟩,⟨⟨792206222770,587068342272⟩,28,false⟩,⟨⟨19012949347762,14089640214528⟩,31,false⟩,⟨⟨352091654578,260919263232⟩,30,true⟩,⟨⟨3260107666,2415919104⟩,28,false⟩,⟨⟨6520214962,4831838208⟩,29,false⟩,⟨⟨114613138,84934656⟩,20,false⟩,⟨⟨4126072978,3057647616⟩,22,true⟩,⟨⟨1630053298,1207959552⟩,27,true⟩,⟨⟨58681922482,43486543872⟩,29,false⟩,⟨⟨16504290226,12230590464⟩,24,false⟩,⟨⟨13040419762,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_165 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (382258+1679616*z)) (large : base*unit≤fee (382258+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (382258+1679616*z)) : Q P (382258+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=136) (j:=82) (by decide +kernel)
  have eq : 382258+1679616*z=2061874+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨2061874,1679616⟩) (clock:=8) (gs:=[⟨⟨5931501490,4831838208⟩,29,false⟩,⟨⟨608071584178,495338913792⟩,23,false⟩,⟨⟨1368161064370,1114512556032⟩,21,false⟩,⟨⟨3648429504946,2972033482752⟩,24,false⟩,⟨⟨19458290692018,15850845241344⟩,28,false⟩,⟨⟨213534054226,173946175488⟩,31,true⟩,⟨⟨312794002,254803968⟩,20,false⟩,⟨⟨11260584082,9172942848⟩,22,true⟩,⟨⟨2672189362,2176782336⟩,12,false⟩,⟨⟨71178012082,57982058496⟩,31,true⟩,⟨⟨11863002034,9663676416⟩,30,true⟩,⟨⟨16494994,13436928⟩,11,false⟩,⟨⟨625587922,509607936⟩,21,true⟩,⟨⟨13345874866,10871635968⟩,27,false⟩,⟨⟨14251674034,11609505792⟩,16,false⟩,⟨⟨40037624722,32614907904⟩,27,true⟩,⟨⟨135126983602,110075314176⟩,24,true⟩,⟨⟨60056438194,48922361856⟩,26,true⟩,⟨⟨834117202,679477248⟩,23,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray6561_5754 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (13259314+15116544*z)) (large : base*unit≤fee (13259314+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (13259314+15116544*z)) : Q P (13259314+15116544*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=197) (by decide +kernel)
  have eq : 13259314+15116544*z=28375858+15116544*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨28375858,15116544⟩) (clock:=8) (gs:=[⟨⟨81630297010,43486543872⟩,29,false⟩,⟨⟨413253380530,220150628352⟩,25,true⟩,⟨⟨326521189522,173946175488⟩,31,false⟩,⟨⟨40815148690,21743271936⟩,28,true⟩,⟨⟨1133754130,603979776⟩,26,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray2187_2109 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (4861234+5038848*z)) (large : base*unit≤fee (4861234+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4861234+5038848*z)) : Q P (4861234+5038848*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=35) (j:=35) (by decide +kernel)
  have eq : 4861234+5038848*z=9900082+5038848*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨9900082,5038848⟩) (clock:=8) (gs:=[⟨⟨37973437138,19327352832⟩,31,false⟩,⟨⟨2306886304690,1174136684544⟩,29,false⟩,⟨⟨13841317828018,7044820107264⟩,30,false⟩,⟨⟨157661260877746,80244904034304⟩,24,false⟩,⟨⟨27682635654802,14089640214528⟩,31,true⟩,⟨⟨1537924203442,782757789696⟩,30,true⟩,⟨⟨256320701362,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_57 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (133426+559872*z)) (large : base*unit≤fee (133426+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (133426+559872*z)) : Q P (133426+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=67) (j:=40) (by decide +kernel)
  have eq : 133426+559872*z=693298+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨693298,559872⟩) (clock:=8) (gs:=[⟨⟨23372434,18874368⟩,21,false⟩,⟨⟨11966686642,9663676416⟩,30,false⟩,⟨⟨841407634,679477248⟩,23,false⟩,⟨⟨107700174226,86973087744⟩,30,true⟩,⟨⟨13462521778,10871635968⟩,27,true⟩,⟨⟨5546386,4478976⟩,11,false⟩,⟨⟨210351826,169869312⟩,21,true⟩,⟨⟨5983338898,4831838208⟩,29,false⟩,⟨⟨71800064434,57982058496⟩,31,false⟩,⟨⟨11966677426,9663676416⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_138 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (320050+559872*z)) (large : base*unit≤fee (320050+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (320050+559872*z)) : Q P (320050+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=106) (j:=87) (by decide +kernel)
  have eq : 320050+559872*z=879922+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨879922,559872⟩) (clock:=8) (gs:=[⟨⟨30375805330,19327352832⟩,31,false⟩,⟨⟨136691123986,86973087744⟩,30,true⟩,⟨⟨6407396434,4076863488⟩,24,false⟩,⟨⟨230666271634,146767085568⟩,26,false⟩,⟨⟨51259171474,32614907904⟩,27,true⟩,⟨⟨34172781490,21743271936⟩,28,false⟩,⟨⟨273382251922,173946175488⟩,31,false⟩,⟨⟨91127417266,57982058496⟩,31,true⟩,⟨⟨2402773714,1528823808⟩,21,false⟩,⟨⟨19222189714,12230590464⟩,24,true⟩,⟨⟨48656167858,30958682112⟩,19,false⟩,⟨⟨99647831781298,63403380965376⟩,30,true⟩,⟨⟨273382254514,173946175488⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_219 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (506674+1679616*z)) (large : base*unit≤fee (506674+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (506674+1679616*z)) : Q P (506674+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=143) (by decide +kernel)
  have eq : 506674+1679616*z=2186290+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨2186290,1679616⟩) (clock:=8) (gs:=[⟨⟨49136050,37748736⟩,22,false⟩,⟨⟨6289414066,4831838208⟩,29,false⟩,⟨⟨12578828050,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_705 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1626418+1679616*z)) (large : base*unit≤fee (1626418+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1626418+1679616*z)) : Q P (1626418+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=43) (j:=59) (by decide +kernel)
  have eq : 1626418+1679616*z=3306034+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨3306034,1679616⟩) (clock:=8) (gs:=[⟨⟨2377659826,1207959552⟩,27,false⟩,⟨⟨14265958834,7247757312⟩,28,false⟩,⟨⟨96295222162,48922361856⟩,26,false⟩,⟨⟨64196813746,32614907904⟩,27,false⟩,⟨⟨770361763762,391378894848⟩,29,false⟩,⟨⟨114127668658,57982058496⟩,31,true⟩,⟨⟨57063834514,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_12 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (29746+1679616*z)) (large : base*unit≤fee (29746+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (29746+1679616*z)) : Q P (29746+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=44) (by decide +kernel)
  have eq : 29746+1679616*z=1709362+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨1709362,1679616⟩) (clock:=8) (gs:=[⟨⟨614676178,603979776⟩,26,true⟩,⟨⟨448098956722,440301256704⟩,26,false⟩,⟨⟨9834819346,9663676416⟩,30,true⟩,⟨⟨4667697586,4586471424⟩,21,true⟩,⟨⟨14003092882,13759414272⟩,21,true⟩,⟨⟨1750386610,1719926784⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray2187_255 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (589618+5038848*z)) (large : base*unit≤fee (589618+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (589618+5038848*z)) : Q P (589618+5038848*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=131) (by decide +kernel)
  have eq : 589618+5038848*z=5628466+5038848*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨5628466,5038848⟩) (clock:=8) (gs:=[⟨⟨21588932530,19327352832⟩,31,false⟩,⟨⟨122955717394,110075314176⟩,24,false⟩,⟨⟨582901178770,521838526464⟩,31,true⟩,⟨⟨194300394418,173946175488⟩,31,true⟩,⟨⟨1367717266,1224440064⟩,8,false⟩,⟨⟨40985239474,36691771392⟩,24,true⟩,⟨⟨163940959666,146767085568⟩,26,true⟩,⟨⟨437175892882,391378894848⟩,29,false⟩,⟨⟨582901190578,521838526464⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray6561_1713 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3948850+15116544*z)) (large : base*unit≤fee (3948850+15116544*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (3948850+15116544*z)) : Q P (3948850+15116544*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 3948850+15116544*z=19065394+15116544*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨19065394,15116544⟩) (clock:=8) (gs:=[⟨⟨3047022514,2415919104⟩,28,false⟩,⟨⟨24376180114,19327352832⟩,31,false⟩,⟨⟨658156862386,521838526464⟩,31,true⟩,⟨⟨4632890770,3673320192⟩,8,false⟩,⟨⟨138829963186,110075314176⟩,24,true⟩,⟨⟨555319854514,440301256704⟩,26,true⟩,⟨⟨1480852945810,1174136684544⟩,29,false⟩,⟨⟨1974470594482,1565515579392⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray2187_1956 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (4508722+5038848*z)) (large : base*unit≤fee (4508722+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4508722+5038848*z)) : Q P (4508722+5038848*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=73) (j:=162) (by decide +kernel)
  have eq : 4508722+5038848*z=9547570+5038848*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨9547570,5038848⟩) (clock:=8) (gs:=[⟨⟨1144416178,603979776⟩,26,false⟩,⟨⟨9155329426,4831838208⟩,29,true⟩,⟨⟨123596947378,65229815808⟩,28,false⟩,⟨⟨988775579026,521838526464⟩,31,false⟩,⟨⟨18310658770,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_174 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (402994+559872*z)) (large : base*unit≤fee (402994+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (402994+559872*z)) : Q P (402994+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=139) (by decide +kernel)
  have eq : 402994+559872*z=962866+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨962866,559872⟩) (clock:=8) (gs:=[⟨⟨16230034,9437184⟩,20,false⟩,⟨⟨129840274,75497472⟩,23,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_147 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (340786+559872*z)) (large : base*unit≤fee (340786+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (340786+559872*z)) : Q P (340786+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=65) (by decide +kernel)
  have eq : 340786+559872*z=900658+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨900658,559872⟩) (clock:=8) (gs:=[⟨⟨485807122,301989888⟩,25,false⟩,⟨⟨33201880498,20639121408⟩,20,false⟩,⟨⟨2518424101810,1565515579392⟩,31,false⟩,⟨⟨93274966738,57982058496⟩,31,true⟩,⟨⟨314803013266,195689447424⟩,28,true⟩,⟨⟨209868674482,130459631616⟩,29,true⟩,⟨⟨23318738866,14495514624⟩,29,false⟩,⟨⟨4918796434,3057647616⟩,22,true⟩,⟨⟨45544402,28311552⟩,20,false⟩,⟨⟨57642130,35831808⟩,14,false⟩,⟨⟨7205266,4478976⟩,11,true⟩,⟨⟨15545820178,9663676416⟩,30,false⟩,⟨⟨69956190802,43486543872⟩,29,true⟩,⟨⟨17489047762,10871635968⟩,27,true⟩,⟨⟨17489047474,10871635968⟩,27,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_228 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (527410+559872*z)) (large : base*unit≤fee (527410+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (527410+559872*z)) : Q P (527410+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=99) (j:=64) (by decide +kernel)
  have eq : 527410+559872*z=1087282+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨1087282,559872⟩) (clock:=8) (gs:=[⟨⟨586470322,301989888⟩,25,false⟩,⟨⟨168903453106,86973087744⟩,30,false⟩,⟨⟨23752047538,12230590464⟩,24,false⟩,⟨⟨4691760850,2415919104⟩,28,false⟩,⟨⟨168903390610,86973087744⟩,30,false⟩,⟨⟨37534086802,19327352832⟩,31,true⟩,⟨⟨31669386130,16307453952⟩,26,false⟩,⟨⟨4691760562,2415919104⟩,28,false⟩,⟨⟨40081564594,20639121408⟩,20,false⟩,⟨⟨112602254770,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_507 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1170226+1679616*z)) (large : base*unit≤fee (1170226+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1170226+1679616*z)) : Q P (1170226+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=100) (j:=54) (by decide +kernel)
  have eq : 1170226+1679616*z=2849842+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨2849842,1679616⟩) (clock:=8) (gs:=[⟨⟨256196530,150994944⟩,24,false⟩,⟨⟨1729326610,1019215872⟩,22,true⟩,⟨⟨5836477330,3439853568⟩,19,true⟩,⟨⟨49189728178,28991029248⟩,30,false⟩,⟨⟨62255749042,36691771392⟩,24,false⟩,⟨⟨373534494130,220150628352⟩,25,false⟩,⟨⟨664061323186,391378894848⟩,29,true⟩,⟨⟨1152884242,679477248⟩,23,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_102 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (237106+559872*z)) (large : base*unit≤fee (237106+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (237106+559872*z)) : Q P (237106+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=50) (by decide +kernel)
  have eq : 237106+559872*z=796978+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨796978,559872⟩) (clock:=8) (gs:=[⟨⟨6878122930,4831838208⟩,29,false⟩,⟨⟨6528843154,4586471424⟩,21,true⟩,⟨⟨816105394,573308928⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_210 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (485938+559872*z)) (large : base*unit≤fee (485938+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (485938+559872*z)) : Q P (485938+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=151) (by decide +kernel)
  have eq : 485938+559872*z=1045810+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨1045810,559872⟩) (clock:=8) (gs:=[⟨⟨70512562,37748736⟩,22,false⟩,⟨⟨54153645490,28991029248⟩,30,true⟩,⟨⟨91384276402,48922361856⟩,26,true⟩,⟨⟨4386445278130,2348273369088⟩,30,false⟩,⟨⟨51403655602,27518828544⟩,22,true⟩,⟨⟨1096611320530,587068342272⟩,28,false⟩,⟨⟨29608505654194,15850845241344⟩,28,false⟩,⟨⟨731074213522,391378894848⟩,29,true⟩,⟨⟨19276370866,10319560704⟩,19,true⟩,⟨⟨15230712754,8153726976⟩,25,false⟩,⟨⟨1128200914,603979776⟩,26,false⟩,⟨⟨9025607314,4831838208⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray81_75 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (174898+186624*z)) (large : base*unit≤fee (174898+186624*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (174898+186624*z)) : Q P (174898+186624*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=57) (by decide +kernel)
  have eq : 174898+186624*z=361522+186624*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨361522,186624⟩) (clock:=8) (gs:=[⟨⟨585004978,301989888⟩,25,false⟩,⟨⟨27293992425874,14089640214528⟩,31,false⟩,⟨⟨10929924579250,5642219814912⟩,17,true⟩,⟨⟨9097997475250,4696546738176⟩,31,true⟩,⟨⟨1010888608402,521838526464⟩,31,false⟩,⟨⟨28080239122,14495514624⟩,29,true⟩,⟨⟨2961587602,1528823808⟩,21,true⟩,⟨⟨370198450,191102976⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray27_6 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (15922+62208*z)) (large : base*unit≤fee (15922+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15922+62208*z)) : Q P (15922+62208*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=72) (j:=45) (by decide +kernel)
  have eq : 15922+62208*z=78130+62208*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨78130,62208⟩) (clock:=8) (gs:=[⟨⟨138898,110592⟩,12,false⟩,⟨⟨142231474,113246208⟩,22,false⟩,⟨⟨6068543122,4831838208⟩,29,true⟩,⟨⟨12137076658,9663676416⟩,30,false⟩,⟨⟨491551604146,391378894848⟩,29,false⟩,⟨⟨1474654812562,1174136684544⟩,29,true⟩,⟨⟨72822459826,57982058496⟩,31,false⟩,⟨⟨122887900594,97844723712⟩,27,true⟩,⟨⟨9102807442,7247757312⟩,28,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray27_15 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (36658+62208*z)) (large : base*unit≤fee (36658+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (36658+62208*z)) : Q P (36658+62208*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=22) (j:=95) (by decide +kernel)
  have eq : 36658+62208*z=98866+62208*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨98866,62208⟩) (clock:=8) (gs:=[⟨⟨175762,110592⟩,12,false⟩,⟨⟨479947186,301989888⟩,25,true⟩,⟨⟨11518733746,7247757312⟩,28,false⟩,⟨⟨2159761330,1358954496⟩,24,false⟩,⟨⟨12958567858,8153726976⟩,25,false⟩,⟨⟨30716606386,19327352832⟩,31,true⟩,⟨⟨3644597170,2293235712⟩,20,false⟩,⟨⟨3839575474,2415919104⟩,28,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray27_24 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (57394+62208*z)) (large : base*unit≤fee (57394+62208*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (57394+62208*z)) : Q P (57394+62208*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=64) (by decide +kernel)
  have eq : 57394+62208*z=119602+62208*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨119602,62208⟩) (clock:=8) (gs:=[⟨⟨212626,110592⟩,12,false⟩,⟨⟨4644887698,2415919104⟩,28,false⟩,⟨⟨20901994642,10871635968⟩,27,false⟩,⟨⟨580610962,301989888⟩,25,true⟩,⟨⟨13934666674,7247757312⟩,28,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_1 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (4402+559872*z)) (large : base*unit≤fee (4402+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (4402+559872*z)) : Q P (4402+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=84) (j:=46) (by decide +kernel)
  have eq : 4402+559872*z=564274+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨564274,559872⟩) (clock:=8) (gs:=[⟨⟨19022770,18874368⟩,21,false⟩,⟨⟨2054459314,2038431744⟩,23,false⟩,⟨⟨5478558130,5435817984⟩,26,true⟩,⟨⟨58437961138,57982058496⟩,31,true⟩,⟨⟨9739660690,9663676416⟩,30,true⟩,⟨⟨2600175538,2579890176⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_163 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (377650+559872*z)) (large : base*unit≤fee (377650+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (377650+559872*z)) : Q P (377650+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=84) (by decide +kernel)
  have eq : 377650+559872*z=937522+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨937522,559872⟩) (clock:=8) (gs:=[⟨⟨6068294578,3623878656⟩,27,false⟩,⟨⟨3932254891954,2348273369088⟩,30,true⟩,⟨⟨1366907986,816293376⟩,9,true⟩,⟨⟨4423786763698,2641807540224⟩,27,true⟩,⟨⟨23593529406898,14089640214528⟩,31,true⟩,⟨⟨4045529746,2415919104⟩,28,false⟩,⟨⟨32364237970,19327352832⟩,31,true⟩,⟨⟨1011382354,603979776⟩,26,false⟩,⟨⟨655375750066,391378894848⟩,29,false⟩,⟨⟨291278111122,173946175488⟩,31,true⟩,⟨⟨97092703666,57982058496⟩,31,false⟩,⟨⟨1517073490,905969664⟩,25,false⟩,⟨⟨436917165202,260919263232⟩,30,true⟩,⟨⟨640015282,382205952⟩,19,false⟩,⟨⟨3413413810,2038431744⟩,23,false⟩,⟨⟨9102436786,5435817984⟩,26,true⟩,⟨⟨97092666802,57982058496⟩,31,true⟩,⟨⟨40960969138,24461180928⟩,25,false⟩,⟨⟨11796759139762,7044820107264⟩,30,false⟩,⟨⟨218458502578,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray243_28 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (66610+559872*z)) (large : base*unit≤fee (66610+559872*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (66610+559872*z)) : Q P (66610+559872*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=22) (j:=106) (by decide +kernel)
  have eq : 66610+559872*z=626482+559872*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨626482,559872⟩) (clock:=8) (gs:=[⟨⟨675837874,603979776⟩,26,false⟩,⟨⟨1443415474,1289945088⟩,16,true⟩,⟨⟨12165081490,10871635968⟩,27,false⟩,⟨⟨23648918419090,21134460321792⟩,30,true⟩,⟨⟨11824459210162,10567230160896⟩,29,true⟩,⟨⟨1313828799922,1174136684544⟩,29,false⟩,⟨⟨1751771732914,1565515579392⟩,31,false⟩,⟨⟨29229162418,26121388032⟩,14,false⟩,⟨⟨194641303474,173946175488⟩,31,true⟩,⟨⟨427678642,382205952⟩,19,false⟩,⟨⟨5406700690,4831838208⟩,29,false⟩,⟨⟨84479698,75497472⟩,23,true⟩,⟨⟨5011858,4478976⟩,11,false⟩,⟨⟨5132142514,4586471424⟩,21,false⟩,⟨⟨41057140114,36691771392⟩,24,false⟩,⟨⟨21626805682,19327352832⟩,31,false⟩,⟨⟨194641251346,173946175488⟩,31,false⟩,⟨⟨2217085503634,1981355655168⟩,25,false⟩,⟨⟨7882970679730,7044820107264⟩,30,true⟩,⟨⟨18247617298,16307453952⟩,26,true⟩,⟨⟨2703350674,2415919104⟩,28,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_352 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (813106+1679616*z)) (large : base*unit≤fee (813106+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (813106+1679616*z)) : Q P (813106+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=93) (by decide +kernel)
  have eq : 813106+1679616*z=2492722+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨2492722,1679616⟩) (clock:=8) (gs:=[⟨⟨3585471922,2415919104⟩,28,false⟩,⟨⟨48403870642,32614907904⟩,27,false⟩,⟨⟨326726126866,220150628352⟩,25,false⟩,⟨⟨1161692896402,782757789696⟩,30,true⟩,⟨⟨1701698482,1146617856⟩,19,false⟩,⟨⟨5105095570,3439853568⟩,19,false⟩,⟨⟨64538492050,43486543872⟩,29,false⟩,⟨⟨8067311506,5435817984⟩,26,true⟩,⟨⟨7170942898,4831838208⟩,29,false⟩,⟨⟨567232786,382205952⟩,19,false⟩,⟨⟨11486463922,7739670528⟩,17,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_55 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (128818+1679616*z)) (large : base*unit≤fee (128818+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (128818+1679616*z)) : Q P (128818+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=130) (by decide +kernel)
  have eq : 128818+1679616*z=1808434+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨1808434,1679616⟩) (clock:=8) (gs:=[⟨⟨20321938,18874368⟩,21,false⟩,⟨⟨91448722,84934656⟩,20,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_541 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1248562+1679616*z)) (large : base*unit≤fee (1248562+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (1248562+1679616*z)) : Q P (1248562+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=111) (j:=87) (by decide +kernel)
  have eq : 1248562+1679616*z=2928178+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨2928178,1679616⟩) (clock:=8) (gs:=[⟨⟨16847282098,9663676416⟩,30,false⟩,⟨⟨18422502995602,10567230160896⟩,29,false⟩,⟨⟨2302812874450,1320903770112⟩,26,true⟩,⟨⟨36845005990834,21134460321792⟩,30,false⟩,⟨⟨383802145714,220150628352⟩,25,true⟩,⟨⟨11384756146,6530347008⟩,12,false⟩,⟨⟨14214894418,8153726976⟩,25,false⟩,⟨⟨15991756210,9172942848⟩,22,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray729_136 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (315442+1679616*z)) (large : base*unit≤fee (315442+1679616*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (315442+1679616*z)) : Q P (315442+1679616*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=87) (by decide +kernel)
  have eq : 315442+1679616*z=1995058+1679616*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨1995058,1679616⟩) (clock:=8) (gs:=[⟨⟨1434821554,1207959552⟩,27,false⟩,⟨⟨16343514514,13759414272⟩,21,true⟩,⟨⟨2042939314,1719926784⟩,18,true⟩]) (by decide +kernel) (z-1) live large below

theorem ray2187_379 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (875314+5038848*z)) (large : base*unit≤fee (875314+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (875314+5038848*z)) : Q P (875314+5038848*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=37) (j:=110) (by decide +kernel)
  have eq : 875314+5038848*z=5914162+5038848*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨5914162,5038848⟩) (clock:=8) (gs:=[⟨⟨2835596242,2415919104⟩,28,false⟩,⟨⟨102081464722,86973087744⟩,30,true⟩,⟨⟨34027154866,28991029248⟩,30,true⟩,⟨⟨4253394322,3623878656⟩,27,false⟩,⟨⟨3488315020210,2972033482752⟩,24,false⟩,⟨⟨6976630039474,5944066965504⟩,25,false⟩,⟨⟨669756483801010,570630428688384⟩,30,true⟩,⟨⟨4134299259826,3522410053632⟩,29,false⟩,⟨⟨1837466337682,1565515579392⟩,31,true⟩,⟨⟨689049875890,587068342272⟩,28,false⟩,⟨⟨306244388242,260919263232⟩,30,false⟩,⟨⟨7664754610,6530347008⟩,12,true⟩,⟨⟨4037401522,3439853568⟩,19,false⟩,⟨⟨68054306194,57982058496⟩,31,true⟩,⟨⟨8506788274,7247757312⟩,28,true⟩,⟨⟨299066770,254803968⟩,20,false⟩]) (by decide +kernel) (z-1) live large below

theorem ray2187_1108 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2554930+5038848*z)) (large : base*unit≤fee (2554930+5038848*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2554930+5038848*z)) : Q P (2554930+5038848*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=82) (by decide +kernel)
  have eq : 2554930+5038848*z=7593778+5038848*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨7593778,5038848⟩) (clock:=8) (gs:=[⟨⟨29127221650,19327352832⟩,31,false⟩,⟨⟨49152186514,32614907904⟩,27,false⟩,⟨⟨262144994194,173946175488⟩,31,false⟩,⟨⟨629858388754,417942208512⟩,18,false⟩,⟨⟨3538957421458,2348273369088⟩,30,true⟩,⟨⟨36864139186,24461180928⟩,25,false⟩,⟨⟨294913113490,195689447424⟩,28,false⟩,⟨⟨196608741778,130459631616⟩,29,false⟩,⟨⟨746498816434,495338913792⟩,23,false⟩,⟨⟨63701232335794,42268920643584⟩,31,true⟩,⟨⟨262144989010,173946175488⟩,31,true⟩,⟨⟨5461353874,3623878656⟩,27,false⟩,⟨⟨4478992847794,2972033482752⟩,24,false⟩,⟨⟨8957985694642,5944066965504⟩,25,false⟩,⟨⟨859966626697138,570630428688384⟩,30,true⟩,⟨⟨5308435944370,3522410053632⟩,29,false⟩,⟨⟨2359304864146,1565515579392⟩,31,true⟩,⟨⟨884739323314,587068342272⟩,28,false⟩,⟨⟨29127220498,19327352832⟩,31,false⟩,⟨⟨384001426,254803968⟩,20,false⟩]) (by decide +kernel) (z-1) live large below

end CollatzConjecture.Row314CompFiveHigh
