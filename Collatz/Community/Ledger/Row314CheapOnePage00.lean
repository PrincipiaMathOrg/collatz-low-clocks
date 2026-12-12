import Collatz.Community.Ledger.Row314CheapOneCore

namespace CollatzConjecture.Row314CheapOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray243_123 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (70930+139968*z)) (below : TriplingAgreementBelowWith (weight G L) P (70930+139968*z)) : Q P (70930+139968*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=83) (by decide +kernel)
  have eqn : 70930+139968*z=210898+139968*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨210898,139968⟩) (clock:=6) (gs:=[⟨⟨116486627122,77309411328⟩,33,false⟩,⟨⟨43682485042,28991029248⟩,30,false⟩,⟨⟨1397839523122,927712935936⟩,35,true⟩,⟨⟨698919761458,463856467968⟩,34,true⟩,⟨⟨4193518569778,2783138807808⟩,35,true⟩,⟨⟨767856178,509607936⟩,21,false⟩,⟨⟨10614843822898,7044820107264⟩,30,false⟩,⟨⟨21841242418,14495514624⟩,29,true⟩,⟨⟨2358854189362,1565515579392⟩,31,true⟩,⟨⟨10920621106,7247757312⟩,28,false⟩,⟨⟨232973249842,154618822656⟩,34,true⟩,⟨⟨1572569434162,1043677052928⟩,32,false⟩,⟨⟨1048379622706,695784701952⟩,33,false⟩,⟨⟨24571397170,16307453952⟩,26,true⟩,⟨⟨116486620210,77309411328⟩,33,false⟩,⟨⟨232973226802,154618822656⟩,34,false⟩,⟨⟨73714185010,48922361856⟩,26,true⟩,⟨⟨116486613298,77309411328⟩,33,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_13 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7570+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (7570+419904*z)) : Q P (7570+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=86) (j:=56) (by decide +kernel)
  have eqn : 7570+419904*z=427474+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨427474,419904⟩) (clock:=6) (gs:=[⟨⟨614868274,603979776⟩,26,false⟩,⟨⟨378201634354,371504185344⟩,21,true⟩,⟨⟨9562431446578,9393093476352⟩,32,false⟩,⟨⟨8499939063346,8349416423424⟩,35,true⟩,⟨⟨172123766032690,169075682574336⟩,33,false⟩,⟨⟨12749908593970,12524124635136⟩,34,false⟩,⟨⟨531246191410,521838526464⟩,31,true⟩,⟨⟨78703137586,77309411328⟩,33,false⟩,⟨⟨583644466,573308928⟩,18,false⟩,⟨⟨132811540786,130459631616⟩,29,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_48 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (27730+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (27730+419904*z)) : Q P (27730+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=145) (by decide +kernel)
  have eqn : 27730+419904*z=447634+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨447634,419904⟩) (clock:=6) (gs:=[⟨⟨160966450,150994944⟩,24,false⟩,⟨⟨208612521010,195689447424⟩,28,true⟩,⟨⟨417225042226,391378894848⟩,29,false⟩,⟨⟨329659291954,309237645312⟩,35,false⟩,⟨⟨139075020082,130459631616⟩,29,false⟩,⟨⟨5794792498,5435817984⟩,26,true⟩,⟨⟨23179170610,21743271936⟩,28,false⟩,⟨⟨61811121970,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_67 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (38674+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (38674+419904*z)) : Q P (38674+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=109) (j:=55) (by decide +kernel)
  have eqn : 38674+419904*z=458578+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨458578,419904⟩) (clock:=6) (gs:=[⟨⟨3957645106,3623878656⟩,27,false⟩,⟨⟨1484116786,1358954496⟩,24,false⟩,⟨⟨189966942514,173946175488⟩,31,false⟩,⟨⟨1519735541554,1391569403904⟩,34,true⟩,⟨⟨2885122946098,2641807540224⟩,27,false⟩,⟨⟨42214876210,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_76 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (43858+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (43858+419904*z)) : Q P (43858+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=106) (by decide +kernel)
  have eqn : 43858+419904*z=463762+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨463762,419904⟩) (clock:=6) (gs:=[⟨⟨5211442,4718592⟩,19,false⟩,⟨⟨341536923442,309237645312⟩,35,false⟩,⟨⟨5835478528306,5283615080448⟩,28,false⟩,⟨⟨82993472402482,75144747810816⟩,35,false⟩,⟨⟨384229038898,347892350976⟩,32,true⟩,⟨⟨170768461618,154618822656⟩,34,false⟩,⟨⟨128076346162,115964116992⟩,32,false⟩,⟨⟨1458869635378,1320903770112⟩,26,true⟩,⟨⟨2917739270962,2641807540224⟩,27,true⟩,⟨⟨31122552227122,28179280429056⟩,32,true⟩,⟨⟨2305374239026,2087354105856⟩,33,true⟩,⟨⟨3458061360946,3131031158784⟩,32,true⟩,⟨⟨9005368114,8153726976⟩,25,false⟩,⟨⟨4502683954,4076863488⟩,24,false⟩,⟨⟨384229031986,347892350976⟩,32,true⟩,⟨⟨62537266,56623104⟩,21,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_87 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (50194+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (50194+419904*z)) : Q P (50194+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=130) (by decide +kernel)
  have eqn : 50194+419904*z=470098+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨470098,419904⟩) (clock:=6) (gs:=[⟨⟨338088754,301989888⟩,25,false⟩,⟨⟨346202901298,309237645312⟩,35,false⟩,⟨⟨438163047730,391378894848⟩,29,true⟩,⟨⟨876326095666,782757789696⟩,30,true⟩,⟨⟨389478260530,347892350976⟩,32,false⟩,⟨⟨438163043122,391378894848⟩,29,true⟩,⟨⟨97369564978,86973087744⟩,30,false⟩,⟨⟨1168434779698,1043677052928⟩,32,true⟩,⟨⟨1314489127474,1174136684544⟩,29,false⟩,⟨⟨20538892594,18345885696⟩,23,false⟩,⟨⟨7010608665394,6262062317568⟩,33,false⟩,⟨⟨89837116120882,80244904034304⟩,24,true⟩,⟨⟨1752652166194,1565515579392⟩,31,false⟩,⟨⟨70982412730930,63403380965376⟩,30,false⟩,⟨⟨1168434777394,1043677052928⟩,32,false⟩,⟨⟨48684782386,43486543872⟩,29,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_90 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (51922+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (51922+419904*z)) : Q P (51922+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=149) (by decide +kernel)
  have eqn : 51922+419904*z=471826+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨471826,419904⟩) (clock:=6) (gs:=[⟨⟨42416434,37748736⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_114 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (65746+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (65746+419904*z)) : Q P (65746+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=105) (j:=105) (by decide +kernel)
  have eqn : 65746+419904*z=485650+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨485650,419904⟩) (clock:=6) (gs:=[⟨⟨130977586,113246208⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_131 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (75538+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (75538+419904*z)) : Q P (75538+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=72) (j:=91) (by decide +kernel)
  have eqn : 75538+419904*z=495442+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨495442,419904⟩) (clock:=6) (gs:=[⟨⟨22804217650,19327352832⟩,31,false⟩,⟨⟨51309489970,43486543872⟩,29,true⟩,⟨⟨230892705586,195689447424⟩,28,true⟩,⟨⟨17103163186,14495514624⟩,29,true⟩,⟨⟨11402108722,9663676416⟩,30,false⟩,⟨⟨5701054258,4831838208⟩,29,false⟩,⟨⟨1641903611698,1391569403904⟩,34,false⟩,⟨⟨820951805746,695784701952⟩,33,false⟩,⟨⟨265988385072946,225434243432448⟩,35,false⟩,⟨⟨1753341405490,1486016741376⟩,23,true⟩,⟨⟨10823095090,9172942848⟩,22,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_170 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (98002+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (98002+419904*z)) : Q P (98002+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=96) (by decide +kernel)
  have eqn : 98002+419904*z=517906+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨517906,419904⟩) (clock:=6) (gs:=[⟨⟨34919218,28311552⟩,20,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_185 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (106642+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (106642+419904*z)) : Q P (106642+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=50) (by decide +kernel)
  have eqn : 106642+419904*z=526546+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨526546,419904⟩) (clock:=6) (gs:=[⟨⟨3029483314,2415919104⟩,28,false⟩,⟨⟨70671786785074,56358560858112⟩,33,false⟩,⟨⟨141343573570354,112717121716224⟩,34,false⟩,⟨⟨23557262261554,18786186952704⟩,33,true⟩,⟨⟨6625480011058,5283615080448⟩,28,true⟩,⟨⟨276061667122,220150628352⟩,25,true⟩,⟨⟨145415208754,115964116992⟩,32,false⟩,⟨⟨207046264114,165112971264⟩,23,true⟩,⟨⟨31409685107506,25048249270272⟩,35,true⟩,⟨⟨22360996527922,17832200896512⟩,25,false⟩,⟨⟨318023061730354,253613523861504⟩,32,false⟩,⟨⟨245388164914,195689447424⟩,28,true⟩,⟨⟨290830429234,231928233984⟩,33,true⟩,⟨⟨981552697138,782757789696⟩,30,false⟩,⟨⟨89443989533746,71328803586048⟩,27,false⟩,⟨⟨212015382598450,169075682574336⟩,33,true⟩,⟨⟨290830426930,231928233984⟩,33,false⟩,⟨⟨1308736921906,1043677052928⟩,32,false⟩,⟨⟨94229058378034,75144747810816⟩,35,false⟩,⟨⟨1163321708338,927712935936⟩,35,true⟩,⟨⟨436245663538,347892350976⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_212 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (122194+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (122194+419904*z)) : Q P (122194+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=117) (j:=125) (by decide +kernel)
  have eqn : 122194+419904*z=542098+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨542098,419904⟩) (clock:=6) (gs:=[⟨⟨24366898,18874368⟩,21,false⟩,⟨⟨1197681861682,927712935936⟩,35,false⟩,⟨⟨291036692385586,225434243432448⟩,35,false⟩,⟨⟨24253057702450,18786186952704⟩,33,true⟩,⟨⟨6821172479026,5283615080448⟩,28,true⟩,⟨⟨1347392095282,1043677052928⟩,32,true⟩,⟨⟨37427558194,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_218 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (125650+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (125650+419904*z)) : Q P (125650+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=90) (by decide +kernel)
  have eqn : 125650+419904*z=545554+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨545554,419904⟩) (clock:=6) (gs:=[⟨⟨2354134834,1811939328⟩,26,false⟩,⟨⟨1986301234,1528823808⟩,21,false⟩,⟨⟨112998470194,86973087744⟩,30,false⟩,⟨⟨24407669567026,18786186952704⟩,33,false⟩,⟨⟨602658507826,463856467968⟩,34,true⟩,⟨⟨4067944929586,3131031158784⟩,32,false⟩,⟨⟨451993881394,347892350976⟩,32,true⟩,⟨⟨225996935986,173946175488⟩,31,false⟩,⟨⟨100443082546,77309411328⟩,33,false⟩,⟨⟨1355981614642,1043677052928⟩,32,true⟩,⟨⟨97630676255026,75144747810816⟩,35,true⟩,⟨⟨75332311858,57982058496⟩,31,false⟩,⟨⟨2033972416306,1565515579392⟩,31,false⟩,⟨⟨1144109484082,880602513408⟩,27,true⟩,⟨⟨90500847922,69657034752⟩,17,true⟩,⟨⟨10296985365298,7925422620672⟩,27,true⟩,⟨⟨13729313820466,10567230160896⟩,29,true⟩,⟨⟨50221541170,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_220 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (126802+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (126802+419904*z)) : Q P (126802+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=87) (by decide +kernel)
  have eqn : 126802+419904*z=546706+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨546706,419904⟩) (clock:=6) (gs:=[⟨⟨12287026,9437184⟩,20,false⟩,⟨⟨150982838578,115964116992⟩,32,false⟩,⟨⟨663498802,509607936⟩,21,true⟩,⟨⟨786368818,603979776⟩,26,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_222 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (127954+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (127954+419904*z)) : Q P (127954+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=144) (j:=144) (by decide +kernel)
  have eqn : 127954+419904*z=547858+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨547858,419904⟩) (clock:=6) (gs:=[⟨⟨50433638194,38654705664⟩,32,false⟩,⟨⟨151300914994,115964116992⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_256 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (147538+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (147538+419904*z)) : Q P (147538+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=141) (j:=141) (by decide +kernel)
  have eqn : 147538+419904*z=567442+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨567442,419904⟩) (clock:=6) (gs:=[⟨⟨13059117874,9663676416⟩,30,false⟩,⟨⟨470128243762,347892350976⟩,32,false⟩,⟨⟨4131986482,3057647616⟩,22,false⟩,⟨⟨6529558834,4831838208⟩,29,true⟩,⟨⟨313418831410,231928233984⟩,33,true⟩,⟨⟨74375757874,55037657088⟩,23,true⟩,⟨⟨26118235954,19327352832⟩,31,true⟩,⟨⟨470128250674,347892350976⟩,32,true⟩,⟨⟨14280145617970,10567230160896⟩,29,false⟩,⟨⟨940256501554,695784701952⟩,33,true⟩,⟨⟨132223573810,97844723712⟩,27,false⟩,⟨⟨3173365771570,2348273369088⟩,30,true⟩,⟨⟨228482335553842,169075682574336⟩,33,false⟩,⟨⟨33849234897202,25048249270272⟩,35,true⟩,⟨⟨8462308722994,6262062317568⟩,33,false⟩,⟨⟨1880513049394,1391569403904⟩,34,false⟩,⟨⟨626837681458,463856467968⟩,34,false⟩,⟨⟨44074524466,32614907904⟩,27,true⟩]) (by decide +kernel) (z-1) live below
end CollatzConjecture.Row314CheapOne
