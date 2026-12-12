import Collatz.Community.Ledger.Row314CheapOneCore

namespace CollatzConjecture.Row314CheapOneSplice
open Row314CheapOne (cheap_leaf)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray531441_243024 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (139981906+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (139981906+306110016*z)) : Q P (139981906+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=143) (j:=181) (by decide +kernel)
  have eqn : 139981906+306110016*z=446091922+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨446091922,306110016⟩) (clock:=6) (gs:=[⟨⟨28841586789682,19791209299968⟩,41,false⟩,⟨⟨61598193661234,42268920643584⟩,31,false⟩,⟨⟨1752126397475122,1202315964973056⟩,39,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_247398 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (142501330+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (142501330+306110016*z)) : Q P (142501330+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=170) (j:=132) (by decide +kernel)
  have eqn : 142501330+306110016*z=448611346+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨448611346,306110016⟩) (clock:=6) (gs:=[⟨⟨14502238700338,9895604649984⟩,40,false⟩,⟨⟨10876679025202,7421703487488⟩,38,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_258515 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (148904722+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (148904722+306110016*z)) : Q P (148904722+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=140) (j:=216) (by decide +kernel)
  have eqn : 148904722+306110016*z=455014738+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨455014738,306110016⟩) (clock:=6) (gs:=[⟨⟨29418481727794,19791209299968⟩,41,false⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_287941 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (165854098+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (165854098+306110016*z)) : Q P (165854098+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=110) (j:=124) (by decide +kernel)
  have eqn : 165854098+306110016*z=471964114+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨471964114,306110016⟩) (clock:=6) (gs:=[⟨⟨953572660786,618475290624⟩,36,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_288392 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (166113874+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (166113874+306110016*z)) : Q P (166113874+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=148) (j:=124) (by decide +kernel)
  have eqn : 166113874+306110016*z=472223890+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨472223890,306110016⟩) (clock:=6) (gs:=[⟨⟨15265560340018,9895604649984⟩,40,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_301344 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (173574226+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (173574226+306110016*z)) : Q P (173574226+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=137) (j:=137) (by decide +kernel)
  have eqn : 173574226+306110016*z=479684242+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨479684242,306110016⟩) (clock:=6) (gs:=[⟨⟨7753365402418,4947802324992⟩,39,false⟩,⟨⟨3876682701106,2473901162496⟩,38,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_347801 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (200333458+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (200333458+306110016*z)) : Q P (200333458+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=161) (j:=96) (by decide +kernel)
  have eqn : 200333458+306110016*z=506443474+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨506443474,306110016⟩) (clock:=6) (gs:=[⟨⟨130974202303282,79164837199872⟩,43,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_372923 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (214803730+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (214803730+306110016*z)) : Q P (214803730+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=104) (j:=112) (by decide +kernel)
  have eqn : 214803730+306110016*z=520913746+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨520913746,306110016⟩) (clock:=6) (gs:=[⟨⟨67358220456754,39582418599936⟩,42,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_375931 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (216536338+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (216536338+306110016*z)) : Q P (216536338+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=207) (by decide +kernel)
  have eqn : 216536338+306110016*z=522646354+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨522646354,306110016⟩) (clock:=6) (gs:=[⟨⟨16895565052210,9895604649984⟩,40,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_422386 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (243294418+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (243294418+306110016*z)) : Q P (243294418+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=166) (j:=131) (by decide +kernel)
  have eqn : 243294418+306110016*z=549404434+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨549404434,306110016⟩) (clock:=6) (gs:=[⟨⟨8880286148146,4947802324992⟩,39,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_469824 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (270618706+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (270618706+306110016*z)) : Q P (270618706+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=182) (j:=247) (by decide +kernel)
  have eqn : 270618706+306110016*z=576728722+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨576728722,306110016⟩) (clock:=6) (gs:=[⟨⟨37287766646578,19791209299968⟩,41,false⟩,⟨⟨31461553108018,16698832846848⟩,36,false⟩,⟨⟨18643883323186,9895604649984⟩,40,false⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_469972 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (270703954+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (270703954+306110016*z)) : Q P (270703954+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=182) (j:=163) (by decide +kernel)
  have eqn : 270703954+306110016*z=576813970+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨576813970,306110016⟩) (clock:=6) (gs:=[⟨⟨18646639126066,9895604649984⟩,40,false⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_486890 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (280448722+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (280448722+306110016*z)) : Q P (280448722+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=136) (j:=136) (by decide +kernel)
  have eqn : 280448722+306110016*z=586558738+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨586558738,306110016⟩) (clock:=6) (gs:=[⟨⟨2370207225394,1236950581248⟩,37,true⟩]) (by decide +kernel) (z-1) live below

theorem ray531441_508794 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (293065426+306110016*z)) (below : TriplingAgreementBelowWith (weight G L) P (293065426+306110016*z)) : Q P (293065426+306110016*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=171) (j:=163) (by decide +kernel)
  have eqn : 293065426+306110016*z=599175442+306110016*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨599175442,306110016⟩) (clock:=6) (gs:=[⟨⟨4842379355698,2473901162496⟩,38,true⟩]) (by decide +kernel) (z-1) live below

theorem ray1594323_58757 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (33844114+918330048*z)) (below : TriplingAgreementBelowWith (weight G L) P (33844114+918330048*z)) : Q P (33844114+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=198) (by decide +kernel)
  have eqn : 33844114+918330048*z=952174162+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨952174162,918330048⟩) (clock:=6) (gs:=[⟨⟨10260297029170,9895604649984⟩,40,true⟩]) (by decide +kernel) (z-1) live below

theorem ray1594323_69704 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (40149586+918330048*z)) (below : TriplingAgreementBelowWith (weight G L) P (40149586+918330048*z)) : Q P (40149586+918330048*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=127) (j:=241) (by decide +kernel)
  have eqn : 40149586+918330048*z=958479634+918330048*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨958479634,918330048⟩) (clock:=6) (gs:=[⟨⟨661007526368050,633318697598976⟩,46,true⟩]) (by decide +kernel) (z-1) live below
end CollatzConjecture.Row314CheapOneSplice
