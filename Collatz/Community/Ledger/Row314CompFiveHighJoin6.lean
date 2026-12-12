import Collatz.Community.Ledger.Row314CompFiveHighPage002

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem node9_6 {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (live : Live (15922+20736*z)) (large : base*unit≤fee (15922+20736*z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (15922+20736*z)) : Q P (15922+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15922+20736*z=15922+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_6 tar inv _ live large below
  · have e : 15922+20736*z=36658+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_15 tar inv _ live large below
  · have e : 15922+20736*z=57394+62208*(z/3) := by omega
    rw [e] at live large below ⊢
    exact ray27_24 tar inv _ live large below

end CollatzConjecture.Row314CompFiveHigh
