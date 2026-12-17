import Collatz.Community.Ledger.Row314CheapOneCore

namespace CollatzConjecture.Row314CheapOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem ray729_259 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (149266+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (149266+419904*z)) : Q P (149266+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=130) (j:=92) (by decide +kernel)
  have eqn : 149266+419904*z=569170+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨569170,419904⟩) (clock:=6) (gs:=[⟨⟨6549442354,4831838208⟩,29,false⟩,⟨⟨419164312114,309237645312⟩,35,true⟩,⟨⟨7368122674,5435817984⟩,26,true⟩,⟨⟨12732116071474,9393093476352⟩,32,false⟩,⟨⟨9824163634,7247757312⟩,28,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_357 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (205714+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (205714+419904*z)) : Q P (205714+419904*z) := by
  exact cheap_leaf inv (f:=⟨205714,419904⟩) (clock:=6) (gs:=[⟨⟨55480114,113246208⟩,22,false⟩]) (by decide +kernel) z live below

theorem ray729_413 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (237970+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (237970+419904*z)) : Q P (237970+419904*z) := by
  exact cheap_leaf inv (f:=⟨237970,419904⟩) (clock:=6) (gs:=[⟨⟨16044850,28311552⟩,20,false⟩]) (by decide +kernel) z live below

theorem ray729_548 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (315730+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (315730+419904*z)) : Q P (315730+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=101) (j:=47) (by decide +kernel)
  have eqn : 315730+419904*z=735634+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨735634,419904⟩) (clock:=6) (gs:=[⟨⟨8266546,4718592⟩,19,false⟩]) (by decide +kernel) (z-1) live below

theorem ray729_600 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (345682+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (345682+419904*z)) : Q P (345682+419904*z) := by
  exact cheap_leaf inv (f:=⟨345682,419904⟩) (clock:=6) (gs:=[⟨⟨93228850,113246208⟩,22,false⟩]) (by decide +kernel) z live below

theorem ray729_653 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (376210+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (376210+419904*z)) : Q P (376210+419904*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=106) (j:=44) (by decide +kernel)
  have eqn : 376210+419904*z=796114+419904*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact cheap_leaf inv (f:=⟨796114,419904⟩) (clock:=6) (gs:=[⟨⟨36643553074,19327352832⟩,31,false⟩,⟨⟨20034862681906,10567230160896⟩,29,false⟩,⟨⟨15026147011378,7925422620672⟩,27,false⟩,⟨⟨54965329714,28991029248⟩,30,true⟩]) (by decide +kernel) (z-1) live below

theorem ray729_656 {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (377938+419904*z)) (below : TriplingAgreementBelowWith (weight G L) P (377938+419904*z)) : Q P (377938+419904*z) := by
  exact cheap_leaf inv (f:=⟨377938,419904⟩) (clock:=6) (gs:=[⟨⟨25482034,28311552⟩,20,false⟩]) (by decide +kernel) z live below
end CollatzConjecture.Row314CheapOne
