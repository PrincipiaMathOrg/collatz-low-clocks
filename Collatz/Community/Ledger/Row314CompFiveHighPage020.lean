import Collatz.Community.Ledger.Row314CompFiveHighCore

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompFiveHighCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray59049_19193 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (44222770+136048896*z)) (large : base*unit≤fee (44222770+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (44222770+136048896*z)) : Q P (44222770+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=59) (j:=108) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=36) (j:=36) (by decide +kernel)
  have eq : 44222770+136048896*z=316320562+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨316320562,136048896⟩) (clock:=8) (gs:=[⟨⟨65518251914674,28179280429056⟩,32,false⟩,⟨⟨7960467607636402,3423782572130304⟩,31,true⟩,⟨⟨884496400847794,380420285792256⟩,31,true⟩,⟨⟨1023722686162,440301256704⟩,26,false⟩,⟨⟨15920935215304114,6847565144260608⟩,32,true⟩,⟨⟨2653489202550706,1141260857376768⟩,31,true⟩,⟨⟨1727532032914,743008370688⟩,22,true⟩,⟨⟨808867307602,347892350976⟩,32,false⟩,⟨⟨15995666962,6879707136⟩,20,false⟩,⟨⟨147416066731954,63403380965376⟩,30,true⟩,⟨⟨409951449010,176319369216⟩,12,true⟩,⟨⟨2047445370514,880602513408⟩,27,false⟩,⟨⟨18427008334258,7925422620672⟩,27,true⟩,⟨⟨6910128125362,2972033482752⟩,24,true⟩,⟨⟨269622435250,115964116992⟩,32,false⟩,⟨⟨227493929746,97844723712⟩,27,false⟩,⟨⟨85310223634,36691771392⟩,24,true⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_22093 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (50904370+136048896*z)) (large : base*unit≤fee (50904370+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (50904370+136048896*z)) : Q P (50904370+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=93) (j:=74) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eq : 50904370+136048896*z=323002162+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨323002162,136048896⟩) (clock:=8) (gs:=[⟨⟨1858394051506,782757789696⟩,30,false⟩,⟨⟨66902185848754,28179280429056⟩,32,false⟩,⟨⟨16725546455986,7044820107264⟩,30,false⟩,⟨⟨508038473600722,213986410758144⟩,27,false⟩,⟨⟨63504809200018,26748301344768⟩,24,false⟩,⟨⟨1568019980242,660451885056⟩,25,false⟩,⟨⟨2352029970322,990677827584⟩,24,false⟩,⟨⟨903179508605074,380420285792256⟩,31,false⟩,⟨⟨301059836201746,126806761930752⟩,31,true⟩,⟨⟨451589754303442,190210142896128⟩,30,false⟩,⟨⟨84673078931890,35664401793024⟩,26,true⟩,⟨⟨508038473591506,213986410758144⟩,27,true⟩,⟨⟨36578770098615730,15407021574586368⟩,30,false⟩,⟨⟨2090693306962,880602513408⟩,27,true⟩,⟨⟨522673326514,220150628352⟩,25,false⟩,⟨⟨1176014984626,495338913792⟩,23,false⟩,⟨⟨2477858733010,1043677052928⟩,32,false⟩,⟨⟨68829409234,28991029248⟩,30,false⟩,⟨⟨12544159833010,5283615080448⟩,28,false⟩,⟨⟨294003745714,123834728448⟩,21,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_23427 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (53977906+136048896*z)) (large : base*unit≤fee (53977906+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (53977906+136048896*z)) : Q P (53977906+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=142) (j:=180) (by decide +kernel)
  by_cases base1 : z=1
  · subst z
    exact meet inv (i:=69) (j:=99) (by decide +kernel)
  have eq : 53977906+136048896*z=326075698+136048896*(z-2) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨326075698,136048896⟩) (clock:=8) (gs:=[⟨⟨1876077652402,782757789696⟩,30,false⟩,⟨⟨607849159386034,253613523861504⟩,32,true⟩,⟨⟨14246464673170,5944066965504⟩,25,true⟩,⟨⟨72122727408562,30091839012864⟩,21,false⟩,⟨⟨5628232957330,2348273369088⟩,30,true⟩,⟨⟨92645810002,38654705664⟩,32,false⟩,⟨⟨4221174718162,1761205026816⟩,28,false⟩,⟨⟨2110587359122,880602513408⟩,27,true⟩,⟨⟨16884698873266,7044820107264⟩,30,false⟩,⟨⟨3165881039794,1320903770112⟩,26,false⟩,⟨⟨151962289902514,63403380965376⟩,30,false⟩,⟨⟨312679608850,130459631616⟩,29,true⟩,⟨⟨16488963730,6879707136⟩,20,false⟩,⟨⟨22512931813810,9393093476352⟩,32,true⟩,⟨⟨2814116475826,1174136684544⟩,29,false⟩,⟨⟨2501436866482,1043677052928⟩,32,false⟩,⟨⟨5628232948114,2348273369088⟩,30,true⟩,⟨⟨7123232324530,2972033482752⟩,24,false⟩,⟨⟨4221174707218,1761205026816⟩,28,false⟩,⟨⟨277937429266,115964116992⟩,32,true⟩,⟨⟨2501436863890,1043677052928⟩,32,false⟩,⟨⟨37990572370354,15850845241344⟩,28,false⟩]) (by decide +kernel) (z-2) live large below

theorem ray59049_24280 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (55943218+136048896*z)) (large : base*unit≤fee (55943218+136048896*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (55943218+136048896*z)) : Q P (55943218+136048896*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=116) (by decide +kernel)
  have eq : 55943218+136048896*z=191992114+136048896*(z-1) := by omega
  rw [eq] at live large below ⊢
  exact leaf tar inv (f:=⟨191992114,136048896⟩) (clock:=8) (gs:=[⟨⟨736418198962,521838526464⟩,31,true⟩,⟨⟨58251830194,41278242816⟩,21,false⟩,⟨⟨13255527583666,9393093476352⟩,32,true⟩,⟨⟨122736366514,86973087744⟩,30,true⟩,⟨⟨54549495730,38654705664⟩,32,false⟩,⟨⟨131066616754,92876046336⟩,19,false⟩,⟨⟨174755488690,123834728448⟩,21,false⟩]) (by decide +kernel) (z-1) live large below

end CollatzConjecture.Row314CompFiveHigh
