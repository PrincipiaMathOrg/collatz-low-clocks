import Collatz.Community.Ledger.Row314CompFiveHighJoin0Sub0
import Collatz.Community.Ledger.Row314CompFiveHighJoin0Sub1
import Collatz.Community.Ledger.Row314CompFiveHighJoin0Sub2

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node9_0 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (2098+20736*z)) (large : base*unit≤fee (2098+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (2098+20736*z)) : Q P (2098+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2098+20736*z=2098+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_0 tar inv _ live large below
  · have e : 2098+20736*z=22834+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_9 tar inv _ live large below
  · have e : 2098+20736*z=43570+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact node27_18 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
