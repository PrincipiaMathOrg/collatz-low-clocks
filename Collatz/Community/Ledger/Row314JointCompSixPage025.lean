import Collatz.Community.Ledger.Row314JointCompSixCore

namespace CollatzConjecture.Row314JointPrice
open ThreeLowPairRank (Q)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ray59049_52901 {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : ThreeRow224Price.Live (243768754+272097792*z))
    (below : TriplingAgreementBelowWith (weight E G L) P (243768754+272097792*z)) : Q P (243768754+272097792*z) := by
  by_cases base0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eqn : 243768754+272097792*z=515866546+272097792*(z-1) := by omega
  rw [eqn] at live below ⊢
  exact c6leaf inv (f:=⟨515866546,272097792⟩) (clock:=9) (gs:=Row314FootRank.b59049_52901) .of59049_52901 (by decide +kernel) (z-1) live below

end CollatzConjecture.Row314JointPrice
