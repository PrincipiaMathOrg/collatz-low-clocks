import Collatz.Community.Ledger.Row314CheapOneCore

namespace CollatzConjecture.Row314CheapOneSplice
open Row314CheapOne (cheap_leaf)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray729_110 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (63442+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (63442+419904*z)) : Q P (63442+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=86) (j:=108) (by decide +kernel)
  have eqn : 63442+419904*z=483346+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨483346,419904⟩) (clock:=6) (gs:=[⟨⟨5561865010,4831838208⟩,29,false⟩,⟨⟨400454281522,347892350976⟩,32,false⟩,⟨⟨34638317682994,30091839012864⟩,21,false⟩,⟨⟨492633851491378,427972821516288⟩,28,true⟩,⟨⟨13684273652530,11888133931008⟩,26,true⟩,⟨⟨129747187224370,112717121716224⟩,34,true⟩,⟨⟨16218398402866,14089640214528⟩,31,false⟩,⟨⟨34172098744114,29686813949952⟩,40,true⟩,⟨⟨75085177906,65229815808⟩,28,true⟩,⟨⟨28832708519218,25048249270272⟩,35,false⟩,⟨⟨194620782507058,169075682574336⟩,33,true⟩,⟨⟨40090645810,34828517376⟩,16,true⟩,⟨⟨9610902839602,8349416423424⟩,35,false⟩,⟨⟨43249062776626,37572373905408⟩,34,false⟩,⟨⟨109474190152498,95105071448064⟩,29,false⟩,⟨⟨16218398541106,14089640214528⟩,31,true⟩,⟨⟨28832708510002,25048249270272⟩,35,true⟩,⟨⟨266969523250,231928233984⟩,33,true⟩,⟨⟨355959364402,309237645312⟩,35,true⟩,⟨⟨2346411826,2038431744⟩,23,true⟩]) (by decide +kernel) (z-1) live below

theorem ray6561_3669 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2113426+3779136*z)) (below : TriplingAgreementBelowWith (weight G L) P (2113426+3779136*z)) : Q P (2113426+3779136*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=118) (j:=110) (by decide +kernel)
  have eqn : 2113426+3779136*z=5892562+3779136*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨5892562,3779136⟩) (clock:=6) (gs:=[⟨⟨60271778098,38654705664⟩,32,true⟩]) (by decide +kernel) (z-1) live below

theorem ray19683_6061 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (3491218+11337408*z)) (below : TriplingAgreementBelowWith (weight G L) P (3491218+11337408*z)) : Q P (3491218+11337408*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=106) (by decide +kernel)
  have eqn : 3491218+11337408*z=14828626+11337408*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨14828626,11337408⟩) (clock:=6) (gs:=[⟨⟨101115910450,77309411328⟩,33,true⟩]) (by decide +kernel) (z-1) live below

theorem ray19683_9545 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (5498002+11337408*z)) (below : TriplingAgreementBelowWith (weight G L) P (5498002+11337408*z)) : Q P (5498002+11337408*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=151) (j:=132) (by decide +kernel)
  have eqn : 5498002+11337408*z=16835410+11337408*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨16835410,11337408⟩) (clock:=6) (gs:=[⟨⟨459200420146,309237645312⟩,35,true⟩]) (by decide +kernel) (z-1) live below

theorem ray19683_11339 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6531346+11337408*z)) (below : TriplingAgreementBelowWith (weight G L) P (6531346+11337408*z)) : Q P (6531346+11337408*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=83) (j:=145) (by decide +kernel)
  have eqn : 6531346+11337408*z=17868754+11337408*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨17868754,11337408⟩) (clock:=6) (gs:=[⟨⟨243692886322,154618822656⟩,34,true⟩]) (by decide +kernel) (z-1) live below

theorem ray19683_19383 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (11164690+11337408*z)) (below : TriplingAgreementBelowWith (weight G L) P (11164690+11337408*z)) : Q P (11164690+11337408*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=106) (j:=125) (by decide +kernel)
  have eqn : 11164690+11337408*z=22502098+11337408*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨22502098,11337408⟩) (clock:=6) (gs:=[⟨⟨153441063730,77309411328⟩,33,false⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_1907 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (1098514+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (1098514+34012224*z)) : Q P (1098514+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=44) (j:=112) (by decide +kernel)
  have eqn : 1098514+34012224*z=35110738+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨35110738,34012224⟩) (clock:=6) (gs:=[⟨⟨2553802283314,2473901162496⟩,38,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_11040 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6359122+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (6359122+34012224*z)) : Q P (6359122+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=99) (j:=118) (by decide +kernel)
  have eqn : 6359122+34012224*z=40371346+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨40371346,34012224⟩) (clock:=6) (gs:=[⟨⟨367054502194,309237645312⟩,35,false⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_13283 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (7651090+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (7651090+34012224*z)) : Q P (7651090+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=161) (j:=85) (by decide +kernel)
  have eqn : 7651090+34012224*z=41663314+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨41663314,34012224⟩) (clock:=6) (gs:=[⟨⟨378801017650,309237645312⟩,35,false⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_17342 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (9989074+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (9989074+34012224*z)) : Q P (9989074+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=136) (j:=182) (by decide +kernel)
  have eqn : 9989074+34012224*z=44001298+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨44001298,34012224⟩) (clock:=6) (gs:=[⟨⟨1600231463218,1236950581248⟩,37,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_28383 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (16348690+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (16348690+34012224*z)) : Q P (16348690+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=189) (j:=189) (by decide +kernel)
  have eqn : 16348690+34012224*z=50360914+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨50360914,34012224⟩) (clock:=6) (gs:=[⟨⟨457879214386,309237645312⟩,35,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_30996 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (17853778+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (17853778+34012224*z)) : Q P (17853778+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=167) (by decide +kernel)
  have eqn : 17853778+34012224*z=51866002+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨51866002,34012224⟩) (clock:=6) (gs:=[⟨⟨1886253635890,1236950581248⟩,37,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_34558 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (19905490+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (19905490+34012224*z)) : Q P (19905490+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=110) (j:=110) (by decide +kernel)
  have eqn : 19905490+34012224*z=53917714+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨53917714,34012224⟩) (clock:=6) (gs:=[⟨⟨980434966834,618475290624⟩,36,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_35429 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (20407186+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (20407186+34012224*z)) : Q P (20407186+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=88) (j:=126) (by decide +kernel)
  have eqn : 20407186+34012224*z=54419410+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨54419410,34012224⟩) (clock:=6) (gs:=[⟨⟨1979115526450,1236950581248⟩,37,true⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_39862 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (22960594+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (22960594+34012224*z)) : Q P (22960594+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=161) (j:=226) (by decide +kernel)
  have eqn : 22960594+34012224*z=56972818+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨56972818,34012224⟩) (clock:=6) (gs:=[⟨⟨2071977417010,1236950581248⟩,37,false⟩]) (by decide +kernel) (z-1) live below

theorem ray59049_49315 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (28405522+34012224*z)) (below : TriplingAgreementBelowWith (weight G L) P (28405522+34012224*z)) : Q P (28405522+34012224*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=128) (j:=147) (by decide +kernel)
  have eqn : 28405522+34012224*z=62417746+34012224*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨62417746,34012224⟩) (clock:=6) (gs:=[⟨⟨283749700402,154618822656⟩,34,false⟩]) (by decide +kernel) (z-1) live below
end CollatzConjecture.Row314CheapOneSplice
