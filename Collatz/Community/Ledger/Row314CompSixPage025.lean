import Collatz.Community.Ledger.Row314CompSixCore

namespace CollatzConjecture.Row314CompSixRank
open ThreeLowPairRank (Q)
open private leaf meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray59049_52901 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (243768754+272097792*z))
    (below : TriplingAgreementBelowWith (weight L) P (243768754+272097792*z)) : Q P (243768754+272097792*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eqn : 243768754+272097792*z=515866546+272097792*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact leaf inv (f:=⟨515866546,272097792⟩) (clock:=9) (gs:=[⟨⟨586279493938,309237645312⟩,35,false⟩,⟨⟨586279492498,309237645312⟩,35,false⟩,⟨⟨11872159728274,6262062317568⟩,33,false⟩,⟨⟨329782214674,173946175488⟩,31,true⟩]) (by decide +kernel) (z-1) live below

end CollatzConjecture.Row314CompSixRank
