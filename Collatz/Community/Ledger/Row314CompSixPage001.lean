import Collatz.Community.Ledger.Row314CompSixCore

namespace CollatzConjecture.Row314CompSixRank
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray729_297 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1369522+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1369522+3359232*z)) : Q P (1369522+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=124) (j:=67) (by decide +kernel)
  have eqn : 1369522+3359232*z=4728754+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4728754,3359232⟩) (clock:=9) (gs:=[⟨⟨26569234,18874368⟩,21,false⟩,⟨⟨367293096082,260919263232⟩,30,false⟩,⟨⟨45911637298,32614907904⟩,27,false⟩,⟨⟨103301183890,73383542784⟩,25,false⟩,⟨⟨12912647986,9172942848⟩,22,true⟩,⟨⟨19368972082,13759414272⟩,21,false⟩,⟨⟨734586200722,521838526464⟩,31,true⟩,⟨⟨4958456859442,3522410053632⟩,29,false⟩,⟨⟨10202586130,7247757312⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_585 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2696626+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2696626+3359232*z)) : Q P (2696626+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  have eqn : 2696626+3359232*z=6055858+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6055858,3359232⟩) (clock:=9) (gs:=[⟨⟨1088824978,603979776⟩,26,false⟩,⟨⟨49609588114,27518828544⟩,22,false⟩,⟨⟨516766546,286654464⟩,17,true⟩,⟨⟨156790799506,86973087744⟩,30,false⟩,⟨⟨19598849938,10871635968⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_408 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1881010+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1881010+3359232*z)) : Q P (1881010+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=172) (j:=50) (by decide +kernel)
  have eqn : 1881010+3359232*z=5240242+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5240242,3359232⟩) (clock:=9) (gs:=[⟨⟨1884359314,1207959552⟩,27,true⟩,⟨⟨5653078066,3623878656⟩,27,false⟩,⟨⟨203510810386,130459631616⟩,29,false⟩,⟨⟨76316553874,48922361856⟩,26,true⟩,⟨⟨3820136338,2448880128⟩,9,false⟩,⟨⟨915798646738,587068342272⟩,28,true⟩,⟨⟨45224624530,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_255 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1175986+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1175986+3359232*z)) : Q P (1175986+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=92) (j:=165) (by decide +kernel)
  have eqn : 1175986+3359232*z=4535218+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4535218,3359232⟩) (clock:=9) (gs:=[⟨⟨101927314,75497472⟩,23,false⟩,⟨⟨815418514,603979776⟩,26,true⟩,⟨⟨458672914,339738624⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_498 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2295730+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2295730+3359232*z)) : Q P (2295730+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=93) (j:=139) (by decide +kernel)
  have eqn : 2295730+3359232*z=5654962+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5654962,3359232⟩) (clock:=9) (gs:=[⟨⟨254186290,150994944⟩,24,false⟩,⟨⟨9150706738,5435817984⟩,26,false⟩,⟨⟨571919122,339738624⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_93 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (429490+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (429490+3359232*z)) : Q P (429490+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=24) (by decide +kernel)
  have eqn : 429490+3359232*z=3788722+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3788722,3359232⟩) (clock:=9) (gs:=[⟨⟨12261619090,10871635968⟩,27,false⟩,⟨⟨331063715602,293534171136⟩,27,true⟩,⟨⟨65395301842,57982058496⟩,31,false⟩,⟨⟨294278858290,260919263232⟩,30,true⟩,⟨⟨98092951858,86973087744⟩,30,false⟩,⟨⟨496595569042,440301256704⟩,26,true⟩,⟨⟨165531855250,146767085568⟩,26,false⟩,⟨⟨1324254842002,1174136684544⟩,29,true⟩,⟨⟨20691481906,18345885696⟩,23,true⟩,⟨⟨16348825234,14495514624⟩,29,true⟩,⟨⟨71845426,63700992⟩,18,false⟩,⟨⟨294278872114,260919263232⟩,30,false⟩,⟨⟨12261619666,10871635968⟩,27,false⟩,⟨⟨6130809874,5435817984⟩,26,true⟩,⟨⟨65395305874,57982058496⟩,31,false⟩,⟨⟨170300242,150994944⟩,24,false⟩,⟨⟨31037219218,27518828544⟩,22,true⟩,⟨⟨10899215506,9663676416⟩,30,false⟩,⟨⟨6130807858,5435817984⟩,26,false⟩,⟨⟨383175442,339738624⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_417 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1922482+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1922482+3359232*z)) : Q P (1922482+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=88) (j:=61) (by decide +kernel)
  have eqn : 1922482+3359232*z=5281714+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5281714,3359232⟩) (clock:=9) (gs:=[⟨⟨15194177938,9663676416⟩,30,false⟩,⟨⟨149533502190130,95105071448064⟩,29,false⟩,⟨⟨757013354837650,481469424205824⟩,25,true⟩,⟨⟨21028148745490,13374150672384⟩,23,true⟩,⟨⟨3692185239250,2348273369088⟩,30,false⟩,⟨⟨6230562591250,3962711310336⟩,26,true⟩,⟨⟨2769138929458,1761205026816⟩,28,true⟩,⟨⟨16614833578642,10567230160896⟩,29,true⟩,⟨⟨1899272242,1207959552⟩,27,true⟩,⟨⟨91165068082,57982058496⟩,31,true⟩,⟨⟨1557640782226,990677827584⟩,24,false⟩,⟨⟨28845199666,18345885696⟩,23,true⟩,⟨⟨5538278342962,3522410053632⟩,29,true⟩,⟨⟨51280355026,32614907904⟩,27,true⟩,⟨⟨307682130322,195689447424⟩,28,false⟩,⟨⟨38460266290,24461180928⟩,25,true⟩,⟨⟨76920532786,48922361856⟩,26,false⟩,⟨⟨273495227698,173946175488⟩,31,false⟩,⟨⟨3692185572754,2348273369088⟩,30,false⟩,⟨⟨91165075858,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_660 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3042226+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (3042226+3359232*z)) : Q P (3042226+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=102) (by decide +kernel)
  have eqn : 3042226+3359232*z=6401458+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6401458,3359232⟩) (clock:=9) (gs:=[⟨⟨575481394,301989888⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_399 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1839538+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1839538+3359232*z)) : Q P (1839538+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=53) (by decide +kernel)
  have eqn : 1839538+3359232*z=5198770+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5198770,3359232⟩) (clock:=9) (gs:=[⟨⟨29911140658,19327352832⟩,31,false⟩,⟨⟨8412508306,5435817984⟩,26,false⟩,⟨⟨22433355154,14495514624⟩,29,false⟩,⟨⟨443628370,286654464⟩,17,true⟩,⟨⟨89733423250,57982058496⟩,31,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_330 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1521586+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1521586+3359232*z)) : Q P (1521586+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=37) (j:=105) (by decide +kernel)
  have eqn : 1521586+3359232*z=4880818+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4880818,3359232⟩) (clock:=9) (gs:=[⟨⟨438778162,301989888⟩,25,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_573 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2641330+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2641330+3359232*z)) : Q P (2641330+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=15) (j:=15) (by decide +kernel)
  have eqn : 2641330+3359232*z=6000562+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6000562,3359232⟩) (clock:=9) (gs:=[⟨⟨33715090,18874368⟩,21,false⟩,⟨⟨269720722,150994944⟩,24,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_177 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (816562+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (816562+3359232*z)) : Q P (816562+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=25) (by decide +kernel)
  have eqn : 816562+3359232*z=4175794+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4175794,3359232⟩) (clock:=9) (gs:=[⟨⟨750795058,603979776⟩,26,false⟩,⟨⟨1231491703186,990677827584⟩,24,false⟩,⟨⟨22805401906,18345885696⟩,23,true⟩,⟨⟨1641988938898,1320903770112⟩,26,false⟩,⟨⟨1459545723442,1174136684544⟩,29,true⟩,⟨⟨12012722002,9663676416⟩,30,true⟩,⟨⟨121628810386,97844723712⟩,27,false⟩,⟨⟨547329646738,440301256704⟩,26,false⟩,⟨⟨15203601298,12230590464⟩,24,true⟩,⟨⟨34208103826,27518828544⟩,22,true⟩,⟨⟨162171751474,130459631616⟩,29,false⟩,⟨⟨36038166994,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_420 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1936306+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1936306+3359232*z)) : Q P (1936306+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eqn : 1936306+3359232*z=5295538+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5295538,3359232⟩) (clock:=9) (gs:=[⟨⟨119015218,75497472⟩,23,false⟩,⟨⟨451885906,286654464⟩,17,false⟩,⟨⟨43381046674,27518828544⟩,22,true⟩,⟨⟨205658295346,130459631616⟩,29,false⟩,⟨⟨45701843410,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_645 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2973106+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2973106+3359232*z)) : Q P (2973106+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=74) (by decide +kernel)
  have eqn : 2973106+3359232*z=6332338+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6332338,3359232⟩) (clock:=9) (gs:=[⟨⟨9108281746,4831838208⟩,29,false⟩,⟨⟨1244988262450,660451885056⟩,25,false⟩,⟨⟨983694429586,521838526464⟩,31,true⟩,⟨⟨1138535218,603979776⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_82 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (378802+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (378802+3359232*z)) : Q P (378802+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=25) (j:=98) (by decide +kernel)
  have eqn : 378802+3359232*z=3738034+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3738034,3359232⟩) (clock:=9) (gs:=[⟨⟨21506789170,19327352832⟩,31,false⟩,⟨⟨36292706866,32614907904⟩,27,true⟩,⟨⟨489951544114,440301256704⟩,26,false⟩,⟨⟨72585413938,65229815808⟩,28,true⟩,⟨⟨826793231410,743008370688⟩,22,false⟩,⟨⟨183731829202,165112971264⟩,23,true⟩,⟨⟨108878121010,97844723712⟩,27,true⟩,⟨⟨1742049939250,1565515579392⟩,31,true⟩,⟨⟨10207324306,9172942848⟩,22,false⟩,⟨⟨1275915538,1146617856⟩,19,true⟩,⟨⟨64520371090,57982058496⟩,31,true⟩,⟨⟨30621973906,27518828544⟩,22,true⟩,⟨⟨54439064722,48922361856⟩,26,false⟩,⟨⟨6804883090,6115295232⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_325 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1498546+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1498546+3359232*z)) : Q P (1498546+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=73) (by decide +kernel)
  have eqn : 1498546+3359232*z=4857778+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4857778,3359232⟩) (clock:=9) (gs:=[⟨⟨491295250,339738624⟩,22,false⟩,⟨⟨17686629010,12230590464⟩,24,true⟩,⟨⟨62885791378,43486543872⟩,29,false⟩,⟨⟨2263888488754,1565515579392⟩,31,false⟩,⟨⟨27949240594,19327352832⟩,31,false⟩,⟨⟨13264971922,9172942848⟩,22,false⟩,⟨⟨1658121490,1146617856⟩,19,true⟩,⟨⟨83847723922,57982058496⟩,31,true⟩,⟨⟨39794916754,27518828544⟩,22,true⟩,⟨⟨70746518674,48922361856⟩,26,false⟩,⟨⟨8843314834,6115295232⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_568 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2618290+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2618290+3359232*z)) : Q P (2618290+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=31) (j:=131) (by decide +kernel)
  have eqn : 2618290+3359232*z=5977522+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5977522,3359232⟩) (clock:=9) (gs:=[⟨⟨268685074,150994944⟩,24,true⟩,⟨⟨16322619538,9172942848⟩,22,false⟩,⟨⟨2040327442,1146617856⟩,19,true⟩,⟨⟨103175076754,57982058496⟩,31,true⟩,⟨⟨48967859602,27518828544⟩,22,true⟩,⟨⟨87053972626,48922361856⟩,26,false⟩,⟨⟨10881746578,6115295232⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_85 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (392626+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (392626+3359232*z)) : Q P (392626+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  have eqn : 392626+3359232*z=3751858+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3751858,3359232⟩) (clock:=9) (gs:=[⟨⟨21586327858,19327352832⟩,31,false⟩,⟨⟨1748492557714,1565515579392⟩,31,true⟩,⟨⟨16189745554,14495514624⟩,29,false⟩,⟨⟨8644280626,7739670528⟩,17,false⟩,⟨⟨569170738,509607936⟩,21,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_328 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1512370+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1512370+3359232*z)) : Q P (1512370+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=67) (j:=56) (by decide +kernel)
  have eqn : 1512370+3359232*z=4871602+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4871602,3359232⟩) (clock:=9) (gs:=[⟨⟨6842962,4718592⟩,19,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_238 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1097650+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1097650+3359232*z)) : Q P (1097650+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=77) (j:=50) (by decide +kernel)
  have eqn : 1097650+3359232*z=4456882+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4456882,3359232⟩) (clock:=9) (gs:=[⟨⟨25041682,18874368⟩,21,false⟩,⟨⟨21128914,15925248⟩,16,false⟩,⟨⟨169031314,127401984⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_481 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2217394+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2217394+3359232*z)) : Q P (2217394+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=101) (by decide +kernel)
  have eqn : 2217394+3359232*z=5576626+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5576626,3359232⟩) (clock:=9) (gs:=[⟨⟨8021283634,4831838208⟩,29,false⟩,⟨⟨140999122,84934656⟩,20,false⟩,⟨⟨634496050,382205952⟩,19,true⟩,⟨⟨26437330,15925248⟩,16,false⟩,⟨⟨211498642,127401984⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_565 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2604466+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2604466+3359232*z)) : Q P (2604466+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eqn : 2604466+3359232*z=5963698+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5963698,3359232⟩) (clock:=9) (gs:=[⟨⟨804191122,452984832⟩,24,false⟩,⟨⟨781673775922,440301256704⟩,26,false⟩,⟨⟨82442156050,46438023168⟩,18,false⟩,⟨⟨5276297987218,2972033482752⟩,24,true⟩,⟨⟨34312154770,19327352832⟩,31,true⟩,⟨⟨463214090386,260919263232⟩,30,false⟩,⟨⟨57901761298,32614907904⟩,27,true⟩,⟨⟨27480718738,15479341056⟩,18,false⟩,⟨⟨6106826386,3439853568⟩,19,true⟩,⟨⟨134031826,75497472⟩,23,false⟩,⟨⟨1017804178,573308928⟩,18,false⟩,⟨⟨1042231475602,587068342272⟩,28,true⟩,⟨⟨3126694426930,1761205026816⟩,28,true⟩,⟨⟨260557868818,146767085568⟩,26,true⟩,⟨⟨11593425682,6530347008⟩,12,true⟩,⟨⟨7237718578,4076863488⟩,24,true⟩,⟨⟨4825145746,2717908992⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_241 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1111474+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1111474+3359232*z)) : Q P (1111474+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=103) (by decide +kernel)
  have eqn : 1111474+3359232*z=4470706+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4470706,3359232⟩) (clock:=9) (gs:=[⟨⟨1607638834,1207959552⟩,27,false⟩,⟨⟨12861110674,9663676416⟩,30,true⟩,⟨⟨173624993074,130459631616⟩,29,false⟩,⟨⟨115749995410,86973087744⟩,30,true⟩,⟨⟨1526000914,1146617856⟩,19,false⟩,⟨⟨12208007314,9172942848⟩,22,true⟩,⟨⟨401909554,301989888⟩,25,false⟩,⟨⟨3215276434,2415919104⟩,28,true⟩,⟨⟨28937488402,21743271936⟩,28,true⟩,⟨⟨1144500274,859963392⟩,17,true⟩,⟨⟨25722212050,19327352832⟩,31,true⟩,⟨⟨3617186194,2717908992⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_218 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1005490+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1005490+3359232*z)) : Q P (1005490+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=87) (by decide +kernel)
  have eqn : 1005490+3359232*z=4364722+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4364722,3359232⟩) (clock:=9) (gs:=[⟨⟨784763794,603979776⟩,26,false⟩,⟨⟨1177145650,905969664⟩,25,false⟩,⟨⟨226011976498,173946175488⟩,31,true⟩,⟨⟨3051161699122,2348273369088⟩,30,false⟩,⟨⟨21188622898,16307453952⟩,26,false⟩,⟨⟨27460455276754,21134460321792⟩,30,false⟩,⟨⟨169508983186,130459631616⟩,29,true⟩,⟨⟨12556221202,9663676416⟩,30,false⟩,⟨⟨47674402354,36691771392⟩,24,false⟩,⟨⟨10594311634,8153726976⟩,25,true⟩,⟨⟨248304178,191102976⟩,18,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_704 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3244978+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (3244978+3359232*z)) : Q P (3244978+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=69) (by decide +kernel)
  have eqn : 3244978+3359232*z=6604210+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6604210,3359232⟩) (clock:=9) (gs:=[⟨⟨18998671762,9663676416⟩,30,false⟩,⟨⟨256482069202,130459631616⟩,29,false⟩,⟨⟨2374833970,1207959552⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_47 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (217522+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (217522+3359232*z)) : Q P (217522+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eqn : 217522+3359232*z=3576754+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3576754,3359232⟩) (clock:=9) (gs:=[⟨⟨5144718034,4831838208⟩,29,false⟩,⟨⟨61736616082,57982058496⟩,31,true⟩,⟨⟨34726846546,32614907904⟩,27,false⟩,⟨⟨7717077010,7247757312⟩,28,true⟩,⟨⟨312541624018,293534171136⟩,27,false⟩,⟨⟨8240843602,7739670528⟩,17,true⟩,⟨⟨1250166496402,1174136684544⟩,29,false⟩,⟨⟨3750499489330,3522410053632⟩,29,true⟩,⟨⟨34726847122,32614907904⟩,27,true⟩,⟨⟨1286179282,1207959552⟩,27,false⟩,⟨⟨5493894706,5159780352⟩,18,false⟩,⟨⟨1220865490,1146617856⟩,19,true⟩,⟨⟨234406175122,220150628352⟩,25,false⟩,⟨⟨6511282642,6115295232⟩,23,true⟩,⟨⟨45217234,42467328⟩,19,false⟩,⟨⟨34726836178,32614907904⟩,27,true⟩,⟨⟨1406436865426,1320903770112⟩,26,true⟩,⟨⟨1875249154450,1761205026816⟩,28,true⟩,⟨⟨203477554,191102976⟩,18,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_128 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (590770+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (590770+3359232*z)) : Q P (590770+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=47) (by decide +kernel)
  have eqn : 590770+3359232*z=3950002+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3950002,3359232⟩) (clock:=9) (gs:=[⟨⟨710198290,603979776⟩,26,false⟩,⟨⟨388300915090,330225942528⟩,24,false⟩,⟨⟨48537614386,41278242816⟩,21,true⟩,⟨⟨3195892306,2717908992⟩,25,true⟩,⟨⟨5681586322,4831838208⟩,29,false⟩,⟨⟨17044756786,14495514624⟩,29,true⟩,⟨⟨10786135186,9172942848⟩,22,false⟩,⟨⟨22726342450,19327352832⟩,31,true⟩,⟨⟨2130594706,1811939328⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_209 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (964018+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (964018+3359232*z)) : Q P (964018+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=136) (by decide +kernel)
  have eqn : 964018+3359232*z=4323250+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4323250,3359232⟩) (clock:=9) (gs:=[⟨⟨1554614578,1207959552⟩,27,false⟩,⟨⟨54654418,42467328⟩,19,true⟩,⟨⟨74621502514,57982058496⟩,31,false⟩,⟨⟨23610709810,18345885696⟩,23,false⟩,⟨⟨335796761746,260919263232⟩,30,true⟩,⟨⟨37310750866,28991029248⟩,30,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_452 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2083762+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2083762+3359232*z)) : Q P (2083762+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=142) (j:=66) (by decide +kernel)
  have eqn : 2083762+3359232*z=5442994+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5442994,3359232⟩) (clock:=9) (gs:=[⟨⟨15291154,9437184⟩,20,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_74 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (341938+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (341938+3359232*z)) : Q P (341938+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=95) (j:=65) (by decide +kernel)
  have eqn : 341938+3359232*z=3701170+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3701170,3359232⟩) (clock:=9) (gs:=[⟨⟨2661836626,2415919104⟩,28,true⟩,⟨⟨95826119122,86973087744⟩,30,true⟩,⟨⟨1996377490,1811939328⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_194 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (894898+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (894898+3359232*z)) : Q P (894898+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=41) (j:=63) (by decide +kernel)
  have eqn : 894898+3359232*z=4254130+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4254130,3359232⟩) (clock:=9) (gs:=[⟨⟨53780626,42467328⟩,19,true⟩,⟨⟨30251602,23887872⟩,15,false⟩,⟨⟨2973853500562,2348273369088⟩,30,true⟩,⟨⟨371731687570,293534171136⟩,27,true⟩,⟨⟨330428166706,260919263232⟩,30,true⟩,⟨⟨30110266728658,23776267862016⟩,27,false⟩,⟨⟨2973853504018,2348273369088⟩,30,true⟩,⟨⟨2973853504306,2348273369088⟩,30,true⟩,⟨⟨3441960082,2717908992⟩,25,true⟩,⟨⟨1936102546,1528823808⟩,21,false⟩,⟨⟨6119039890,4831838208⟩,29,false⟩,⟨⟨17424922258,13759414272⟩,21,false⟩,⟨⟨2178115282,1719926784⟩,18,true⟩,⟨⟨52274766898,41278242816⟩,21,false⟩,⟨⟨11616614866,9172942848⟩,22,true⟩,⟨⟨18357119794,14495514624⟩,29,true⟩,⟨⟨24476152978,19327352832⟩,31,false⟩,⟨⟨1720979506,1358954496⟩,24,true⟩,⟨⟨71707474,56623104⟩,21,false⟩,⟨⟨9178556626,7247757312⟩,28,false⟩,⟨⟨73428453010,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_680 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3134386+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (3134386+3359232*z)) : Q P (3134386+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=80) (by decide +kernel)
  have eqn : 3134386+3359232*z=6493618+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨6493618,3359232⟩) (clock:=9) (gs:=[⟨⟨56041574194,28991029248⟩,30,false⟩,⟨⟨37361049490,19327352832⟩,31,true⟩,⟨⟨1477658674,764411904⟩,20,false⟩,⟨⟨15761692306,8153726976⟩,25,false⟩,⟨⟨126093538450,65229815808⟩,28,true⟩,⟨⟨7005196594,3623878656⟩,27,true⟩,⟨⟨21015589906,10871635968⟩,27,true⟩,⟨⟨9340261426,4831838208⟩,29,false⟩,⟨⟨84062353042,43486543872⟩,29,true⟩,⟨⟨10507794130,5435817984⟩,26,false⟩,⟨⟨17731902610,9172942848⟩,22,false⟩,⟨⟨79793561746,41278242816⟩,21,false⟩,⟨⟨2216487826,1146617856⟩,19,true⟩,⟨⟨5253897106,2717908992⟩,25,true⟩,⟨⟨504374138002,260919263232⟩,30,true⟩,⟨⟨8865951634,4586471424⟩,21,false⟩,⟨⟨319174258834,165112971264⟩,23,true⟩,⟨⟨245125830788146,126806761930752⟩,31,false⟩,⟨⟨37361047186,19327352832⟩,31,true⟩]) (by decide +kernel) (z-1) live below

end CollatzConjecture.Row314CompSixRank
