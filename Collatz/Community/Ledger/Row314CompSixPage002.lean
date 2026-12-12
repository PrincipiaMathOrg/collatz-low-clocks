import Collatz.Community.Ledger.Row314CompSixCore

namespace CollatzConjecture.Row314CompSixRank
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray729_383 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1765810+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1765810+3359232*z)) : Q P (1765810+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=145) (j:=91) (by decide +kernel)
  have eqn : 1765810+3359232*z=5125042+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5125042,3359232⟩) (clock:=9) (gs:=[⟨⟨115183378,75497472⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_221 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1019314+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1019314+3359232*z)) : Q P (1019314+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=78) (by decide +kernel)
  have eqn : 1019314+3359232*z=4378546+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4378546,3359232⟩) (clock:=9) (gs:=[⟨⟨25191978130,19327352832⟩,31,false⟩,⟨⟨3148997266,2415919104⟩,28,true⟩,⟨⟨3985449778,3057647616⟩,22,false⟩,⟨⟨75575936530,57982058496⟩,31,false⟩,⟨⟨340091714386,260919263232⟩,30,true⟩,⟨⟨31883598226,24461180928⟩,25,true⟩,⟨⟨191301594418,146767085568⟩,26,true⟩,⟨⟨680183446834,521838526464⟩,31,false⟩,⟨⟨63767198098,48922361856⟩,26,false⟩,⟨⟨7970899762,6115295232⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (65458+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (65458+3359232*z)) : Q P (65458+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=32) (j:=43) (by decide +kernel)
  have eqn : 65458+3359232*z=3424690+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨3424690,3359232⟩) (clock:=9) (gs:=[⟨⟨22166975026,21743271936⟩,28,false⟩,⟨⟨29555966674,28991029248⟩,30,false⟩,⟨⟨168330466450,165112971264⟩,23,false⟩,⟨⟨21041308306,20639121408⟩,20,true⟩,⟨⟨4925994130,4831838208⟩,29,true⟩,⟨⟨2770871698,2717908992⟩,25,false⟩,⟨⟨1009982734642,990677827584⟩,24,true⟩,⟨⟨2394033148306,2348273369088⟩,30,false⟩,⟨⟨64638895004722,63403380965376⟩,30,true⟩,⟨⟨299254143538,293534171136⟩,27,true⟩,⟨⟨76968658,75497472⟩,23,true⟩,⟨⟨307874098,301989888⟩,25,false⟩,⟨⟨86589586,84934656⟩,20,false⟩,⟨⟨615748114,603979776⟩,26,false⟩,⟨⟨22166932114,21743271936⟩,28,true⟩,⟨⟨3506878162,3439853568⟩,19,false⟩,⟨⟨92466514,90699264⟩,9,true⟩,⟨⟨10823698,10616832⟩,17,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_251 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1157554+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1157554+3359232*z)) : Q P (1157554+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  have eqn : 1157554+3359232*z=4516786+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4516786,3359232⟩) (clock:=9) (gs:=[⟨⟨1624209202,1207959552⟩,27,false⟩,⟨⟨12993673618,9663676416⟩,30,true⟩,⟨⟨58471531570,43486543872⟩,29,true⟩,⟨⟨233886126898,173946175488⟩,31,false⟩,⟨⟨1827235378,1358954496⟩,24,true⟩,⟨⟨4872627730,3623878656⟩,27,false⟩,⟨⟨21926824786,16307453952⟩,26,true⟩,⟨⟨38981021842,28991029248⟩,30,false⟩,⟨⟨3248418610,2415919104⟩,28,true⟩,⟨⟨111004558642,82556485632⟩,22,false⟩,⟨⟨7308942130,5435817984⟩,26,true⟩,⟨⟨36134290,26873856⟩,12,false⟩,⟨⟨58471526962,43486543872⟩,29,true⟩,⟨⟨162604306,120932352⟩,11,true⟩,⟨⟨289074322,214990848⟩,15,false⟩,⟨⟨1776072639538,1320903770112⟩,26,false⟩,⟨⟨87707290834,65229815808⟩,28,true⟩,⟨⟨5481705682,4076863488⟩,24,true⟩,⟨⟨812104498,603979776⟩,26,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_494 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (2277298+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (2277298+3359232*z)) : Q P (2277298+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=85) (by decide +kernel)
  have eqn : 2277298+3359232*z=5636530+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨5636530,3359232⟩) (clock:=9) (gs:=[⟨⟨31669714,18874368⟩,21,false⟩,⟨⟨142513714,84934656⟩,20,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_152 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (701362+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (701362+3359232*z)) : Q P (701362+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=69) (by decide +kernel)
  have eqn : 701362+3359232*z=4060594+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4060594,3359232⟩) (clock:=9) (gs:=[⟨⟨35043967378,28991029248⟩,30,false⟩,⟨⟨1796277109042,1486016741376⟩,23,false⟩,⟨⟨14370216872338,11888133931008⟩,26,false⟩,⟨⟨114961734978706,95105071448064⟩,29,true⟩,⟨⟨505202936914,417942208512⟩,18,false⟩,⟨⟨4041623495314,3343537668096⟩,21,true⟩,⟨⟨1419280678738,1174136684544⟩,29,false⟩,⟨⟨1596690763570,1320903770112⟩,26,true⟩,⟨⟨4380495922,3623878656⟩,27,true⟩,⟨⟨473093567794,391378894848⟩,29,false⟩,⟨⟨33264391474,27518828544⟩,22,false⟩,⟨⟨630791422354,521838526464⟩,31,false⟩,⟨⟨78848927794,65229815808⟩,28,true⟩,⟨⟨182520658,150994944⟩,24,false⟩,⟨⟨26282971954,21743271936⟩,28,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_269 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1240498+3359232*z))
    (below : TriplingAgreementBelowWith (weight L) P (1240498+3359232*z)) : Q P (1240498+3359232*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=52) (by decide +kernel)
  have eqn : 1240498+3359232*z=4599730+3359232*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨4599730,3359232⟩) (clock:=9) (gs:=[⟨⟨6461074,4718592⟩,19,true⟩,⟨⟨827016850,603979776⟩,26,false⟩,⟨⟨103377106,75497472⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_828 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3816370+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3816370+10077696*z)) : Q P (3816370+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=154) (j:=35) (by decide +kernel)
  have eqn : 3816370+10077696*z=13894066+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13894066,10077696⟩) (clock:=9) (gs:=[⟨⟨29977333138,21743271936⟩,28,false⟩,⟨⟨719455995442,521838526464⟩,31,false⟩,⟨⟨21853475861554,15850845241344⟩,28,false⟩,⟨⟨303520498066,220150628352⟩,25,true⟩,⟨⟨6661629586,4831838208⟩,29,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1368 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (6304690+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (6304690+10077696*z)) : Q P (6304690+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=142) (by decide +kernel)
  have eqn : 6304690+10077696*z=16382386+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨16382386,10077696⟩) (clock:=9) (gs:=[⟨⟨1963669042,1207959552⟩,27,true⟩,⟨⟨15709352338,9663676416⟩,30,false⟩,⟨⟨70692085522,43486543872⟩,29,true⟩,⟨⟨47128056850,28991029248⟩,30,true⟩,⟨⟨11183708818,6879707136⟩,20,true⟩,⟨⟨39764298034,24461180928⟩,25,true⟩,⟨⟨1397963602,859963392⟩,17,false⟩,⟨⟨53019064018,32614907904⟩,27,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_2097 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (9663922+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (9663922+10077696*z)) : Q P (9663922+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=93) (j:=128) (by decide +kernel)
  have eqn : 9663922+10077696*z=19741618+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨19741618,10077696⟩) (clock:=9) (gs:=[⟨⟨1183161106,603979776⟩,26,false⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1380 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (6359986+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (6359986+10077696*z)) : Q P (6359986+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=59) (j:=162) (by decide +kernel)
  have eqn : 6359986+10077696*z=16437682+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨16437682,10077696⟩) (clock:=9) (gs:=[⟨⟨492574258,301989888⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_138 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (636850+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (636850+10077696*z)) : Q P (636850+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=157) (by decide +kernel)
  have eqn : 636850+10077696*z=10714546+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨10714546,10077696⟩) (clock:=9) (gs:=[⟨⟨642147634,603979776⟩,26,false⟩,⟨⟨4334496562,4076863488⟩,24,true⟩,⟨⟨61646176018,57982058496⟩,31,false⟩,⟨⟨131660338834,123834728448⟩,21,false⟩,⟨⟨1053282710674,990677827584⟩,24,true⟩,⟨⟨52013961010,48922361856⟩,26,true⟩,⟨⟨914307922,859963392⟩,17,true⟩,⟨⟨184938531634,173946175488⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_741 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3415474+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3415474+10077696*z)) : Q P (3415474+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eqn : 3415474+10077696*z=13493170+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13493170,10077696⟩) (clock:=9) (gs:=[⟨⟨101084626,75497472⟩,23,false⟩,⟨⟨454880818,339738624⟩,22,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_372 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1715122+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (1715122+10077696*z)) : Q P (1715122+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=83) (by decide +kernel)
  have eqn : 1715122+10077696*z=11792818+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨11792818,10077696⟩) (clock:=9) (gs:=[⟨⟨5654167858,4831838208⟩,29,false⟩,⟨⟨1590234706,1358954496⟩,24,false⟩,⟨⟨457987595410,391378894848⟩,29,false⟩,⟨⟨57248449426,48922361856⟩,26,true⟩,⟨⟨1831950383410,1565515579392⟩,31,true⟩,⟨⟨2060944181650,1761205026816⟩,28,true⟩,⟨⟨33925006738,28991029248⟩,30,true⟩,⟨⟨25443754642,21743271936⟩,28,false⟩,⟨⟨203550037138,173946175488⟩,31,true⟩,⟨⟨3180469330,2717908992⟩,25,true⟩,⟨⟨305325056818,260919263232⟩,30,false⟩,⟨⟨257618016658,220150628352⟩,25,false⟩,⟨⟨32202252082,27518828544⟩,22,true⟩,⟨⟨8481251602,7247757312⟩,28,false⟩,⟨⟨915975173170,782757789696⟩,30,true⟩,⟨⟨64404504370,55037657088⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1830 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (8433586+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (8433586+10077696*z)) : Q P (8433586+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=95) (j:=68) (by decide +kernel)
  have eqn : 8433586+10077696*z=18511282+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨18511282,10077696⟩) (clock:=9) (gs:=[⟨⟨8875393426,4831838208⟩,29,false⟩,⟨⟨39939270418,21743271936⟩,28,true⟩,⟨⟨14977226386,8153726976⟩,25,false⟩,⟨⟨1872153298,1019215872⟩,22,true⟩,⟨⟨39939269266,21743271936⟩,28,false⟩,⟨⟨319514154130,173946175488⟩,31,true⟩,⟨⟨4992408658,2717908992⟩,25,true⟩,⟨⟨479271232306,260919263232⟩,30,false⟩,⟨⟨404385102226,220150628352⟩,25,false⟩,⟨⟨50548137778,27518828544⟩,22,true⟩,⟨⟨13313089810,7247757312⟩,28,false⟩,⟨⟨1437813699634,782757789696⟩,30,true⟩,⟨⟨101096275762,55037657088⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_318 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1466290+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (1466290+10077696*z)) : Q P (1466290+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=132) (by decide +kernel)
  have eqn : 1466290+10077696*z=11543986+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨11543986,10077696⟩) (clock:=9) (gs:=[⟨⟨49813781266,43486543872⟩,29,false⟩,⟨⟨597765375442,521838526464⟩,31,true⟩,⟨⟨16604593714,14495514624⟩,29,false⟩,⟨⟨56040503698,48922361856⟩,26,false⟩,⟨⟨448324029586,391378894848⟩,29,true⟩,⟨⟨7005062962,6115295232⟩,23,true⟩,⟨⟨22139458354,19327352832⟩,31,true⟩,⟨⟨1383716242,1207959552⟩,27,true⟩,⟨⟨24323122,21233664⟩,18,false⟩,⟨⟨66418340914,57982058496⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1776 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (8184754+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (8184754+10077696*z)) : Q P (8184754+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=49) (by decide +kernel)
  have eqn : 8184754+10077696*z=18262450+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨18262450,10077696⟩) (clock:=9) (gs:=[⟨⟨4378044466,2415919104⟩,28,false⟩,⟨⟨7387950034,4076863488⟩,24,false⟩,⟨⟨33245775154,18345885696⟩,23,true⟩,⟨⟨35024355730,19327352832⟩,31,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1290 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (5945266+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (5945266+10077696*z)) : Q P (5945266+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=123) (by decide +kernel)
  have eqn : 5945266+10077696*z=16022962+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨16022962,10077696⟩) (clock:=9) (gs:=[⟨⟨46094081842,28991029248⟩,30,false⟩,⟨⟨276564490642,173946175488⟩,31,true⟩,⟨⟨311135052178,195689447424⟩,28,true⟩,⟨⟨1920586546,1207959552⟩,27,false⟩,⟨⟨17285279122,10871635968⟩,27,true⟩,⟨⟨51855837490,32614907904⟩,27,true⟩,⟨⟨2489080216978,1565515579392⟩,31,true⟩,⟨⟨233351270290,146767085568⟩,26,false⟩,⟨⟨2362681612594,1486016741376⟩,23,true⟩,⟨⟨2800215244594,1761205026816⟩,28,true⟩,⟨⟨5761759762,3623878656⟩,27,true⟩,⟨⟨30729385522,19327352832⟩,31,false⟩,⟨⟨810247474,509607936⟩,21,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1572 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (7244722+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (7244722+10077696*z)) : Q P (7244722+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=88) (by decide +kernel)
  have eqn : 7244722+10077696*z=17322418+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨17322418,10077696⟩) (clock:=9) (gs:=[⟨⟨8305383250,4831838208⟩,29,false⟩,⟨⟨56061336466,32614907904⟩,27,false⟩,⟨⟨23650876306,13759414272⟩,21,false⟩,⟨⟨189207010450,110075314176⟩,24,false⟩,⟨⟨99664598098,57982058496⟩,31,true⟩,⟨⟨1345472075314,782757789696⟩,30,true⟩,⟨⟨53214471730,30958682112⟩,19,true⟩,⟨⟨99664597810,57982058496⟩,31,true⟩,⟨⟨49832298802,28991029248⟩,30,false⟩,⟨⟨138579346,80621568⟩,12,false⟩,⟨⟨42045999922,24461180928⟩,25,false⟩,⟨⟨8305382674,4831838208⟩,29,true⟩,⟨⟨16610765266,9663676416⟩,30,false⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1329 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (6124978+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (6124978+10077696*z)) : Q P (6124978+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=58) (by decide +kernel)
  have eqn : 6124978+10077696*z=16202674+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨16202674,10077696⟩) (clock:=9) (gs:=[⟨⟨6554681650,4076863488⟩,24,false⟩,⟨⟨3884255794,2415919104⟩,28,true⟩,⟨⟨26218726930,16307453952⟩,26,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (70066+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (70066+10077696*z)) : Q P (70066+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=126) (by decide +kernel)
  have eqn : 70066+10077696*z=10147762+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨10147762,10077696⟩) (clock:=9) (gs:=[⟨⟨2432715922,2415919104⟩,28,true⟩,⟨⟨36946873234,36691771392⟩,24,false⟩,⟨⟨1330087436434,1320903770112⟩,26,true⟩,⟨⟨295574985874,293534171136⟩,27,true⟩,⟨⟨262733320594,260919263232⟩,30,false⟩,⟨⟨1182299942674,1174136684544⟩,29,true⟩,⟨⟨55420309810,55037657088⟩,23,false⟩,⟨⟨2992696730002,2972033482752⟩,24,true⟩,⟨⟨14596293682,14495514624⟩,29,false⟩,⟨⟨4618358578,4586471424⟩,21,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_744 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3429298+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3429298+10077696*z)) : Q P (3429298+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=52) (by decide +kernel)
  have eqn : 3429298+10077696*z=13506994+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13506994,10077696⟩) (clock:=9) (gs:=[⟨⟨12952088722,9663676416⟩,30,true⟩,⟨⟨7285549906,5435817984⟩,26,false⟩,⟨⟨1619011090,1207959552⟩,27,true⟩,⟨⟨19428131890,14495514624⟩,29,false⟩,⟨⟨6147182386,4586471424⟩,21,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1230 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (5668786+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (5668786+10077696*z)) : Q P (5668786+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=84) (j:=92) (by decide +kernel)
  have eqn : 5668786+10077696*z=15746482+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨15746482,10077696⟩) (clock:=9) (gs:=[⟨⟨1887446674,1207959552⟩,27,false⟩,⟨⟨30199146130,19327352832⟩,31,false⟩,⟨⟨135896157586,86973087744⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_91 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (420274+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (420274+10077696*z)) : Q P (420274+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eqn : 420274+10077696*z=10497970+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨10497970,10077696⟩) (clock:=9) (gs:=[⟨⟨629167762,603979776⟩,26,false⟩,⟨⟨5033342098,4831838208⟩,29,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_820 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3779506+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3779506+10077696*z)) : Q P (3779506+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=120) (j:=93) (by decide +kernel)
  have eqn : 3779506+10077696*z=13857202+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13857202,10077696⟩) (clock:=9) (gs:=[⟨⟨6643954738,4831838208⟩,29,false⟩,⟨⟨11211673618,8153726976⟩,25,false⟩,⟨⟨3228962002066,2348273369088⟩,30,false⟩,⟨⟨79727456818,57982058496⟩,31,true⟩,⟨⟨5605836850,4076863488⟩,24,false⟩,⟨⟨3737224594,2717908992⟩,25,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_976 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (4498354+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (4498354+10077696*z)) : Q P (4498354+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eqn : 4498354+10077696*z=14576050+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨14576050,10077696⟩) (clock:=9) (gs:=[⟨⟨6988612402,4831838208⟩,29,false⟩,⟨⟨7462937170,5159780352⟩,18,false⟩,⟨⟨251590046482,173946175488⟩,31,false⟩,⟨⟨83863348786,57982058496⟩,31,false⟩,⟨⟨251590046770,173946175488⟩,31,true⟩,⟨⟨27954448786,19327352832⟩,31,false⟩,⟨⟨196776658,136048896⟩,8,true⟩,⟨⟨6633721810,4586471424⟩,21,true⟩,⟨⟨83863347346,57982058496⟩,31,true⟩,⟨⟨377385063058,260919263232⟩,30,true⟩,⟨⟨10482918418,7247757312⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_1705 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (7857586+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (7857586+10077696*z)) : Q P (7857586+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=96) (by decide +kernel)
  have eqn : 7857586+10077696*z=17935282+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨17935282,10077696⟩) (clock:=9) (gs:=[⟨⟨12898839826,7247757312⟩,28,false⟩,⟨⟨464358233746,260919263232⟩,30,false⟩,⟨⟨881555084434,495338913792⟩,23,false⟩,⟨⟨110194385554,61917364224⟩,20,true⟩,⟨⟨6449419666,3623878656⟩,27,false⟩,⟨⟨12898838674,7247757312⟩,28,false⟩,⟨⟨12243819538,6879707136⟩,20,true⟩,⟨⟨309572127442,173946175488⟩,31,false⟩,⟨⟨3134417790610,1761205026816⟩,28,true⟩,⟨⟨232179095602,130459631616⟩,29,true⟩,⟨⟨928716381586,521838526464⟩,31,true⟩,⟨⟨10883395090,6115295232⟩,23,false⟩,⟨⟨17198451154,9663676416⟩,30,false⟩,⟨⟨34396902226,19327352832⟩,31,false⟩,⟨⟨604633042,339738624⟩,22,false⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_49 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (226738+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (226738+10077696*z)) : Q P (226738+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=96) (by decide +kernel)
  have eqn : 226738+10077696*z=10304434+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨10304434,10077696⟩) (clock:=9) (gs:=[⟨⟨2470274866,2415919104⟩,28,false⟩,⟨⟨9379324882,9172942848⟩,22,false⟩,⟨⟨42206961970,41278242816⟩,21,true⟩,⟨⟨5558118418,5435817984⟩,26,false⟩,⟨⟨1600738104466,1565515579392⟩,31,false⟩,⟨⟨200092263058,195689447424⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_778 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3585970+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3585970+10077696*z)) : Q P (3585970+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=65) (by decide +kernel)
  have eqn : 3585970+10077696*z=13663666+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13663666,10077696⟩) (clock:=9) (gs:=[⟨⟨818895250,603979776⟩,26,false⟩,⟨⟨64775890,47775744⟩,16,false⟩,⟨⟨518207122,382205952⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_292 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (1346482+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (1346482+10077696*z)) : Q P (1346482+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=143) (j:=59) (by decide +kernel)
  have eqn : 1346482+10077696*z=11424178+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨11424178,10077696⟩) (clock:=9) (gs:=[⟨⟨2738710162,2415919104⟩,28,false⟩,⟨⟨21909681298,19327352832⟩,31,true⟩,⟨⟨54159058,47775744⟩,16,false⟩,⟨⟨433272466,382205952⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_805 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (3710386+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (3710386+10077696*z)) : Q P (3710386+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=116) (j:=146) (by decide +kernel)
  have eqn : 3710386+10077696*z=13788082+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨13788082,10077696⟩) (clock:=9) (gs:=[⟨⟨206587954,150994944⟩,24,false⟩,⟨⟨348617170,254803968⟩,20,false⟩,⟨⟨1568777266,1146617856⟩,19,true⟩,⟨⟨65365714,47775744⟩,16,false⟩,⟨⟨522925714,382205952⟩,19,true⟩]) (by decide +kernel) (z-1) live below

theorem ray2187_70 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (323506+10077696*z))
    (below : TriplingAgreementBelowWith (weight L) P (323506+10077696*z)) : Q P (323506+10077696*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=82) (by decide +kernel)
  have eqn : 323506+10077696*z=10401202+10077696*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨10401202,10077696⟩) (clock:=9) (gs:=[⟨⟨155842066,150994944⟩,24,false⟩,⟨⟨1246736530,1207959552⟩,27,true⟩,⟨⟨59843351602,57982058496⟩,31,false⟩]) (by decide +kernel) (z-1) live below

end CollatzConjecture.Row314CompSixRank
