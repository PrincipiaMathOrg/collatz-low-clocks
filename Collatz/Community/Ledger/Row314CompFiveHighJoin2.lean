import Collatz.Community.Ledger.Row314CompFiveHighJoin2Sub0
import Collatz.Community.Ledger.Row314CompFiveHighJoin2Sub1
import Collatz.Community.Ledger.Row314CompFiveHighJoin2Sub2

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node9_2 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (6706+20736*z)) (large : base*unit≤fee (6706+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (6706+20736*z)) : Q P (6706+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6706+20736*z=6706+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_2 tar inv _ live large below
  · have e : 6706+20736*z=27442+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_11 tar inv _ live large below
  · have e : 6706+20736*z=48178+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_20 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
