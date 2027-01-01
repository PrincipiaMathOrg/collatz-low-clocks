-- Row314DecoupledRankClosed (part lean-899e48a83006).
-- Row314DecoupledRank.coupled_collatz_iff / coupled_open_steps_iff with the `leaves`
-- hypothesis discharged by Row314CompFiveLeaves.leaves. Every other hypothesis is unchanged.
import Collatz.Community.Ledger.Row314DecoupledRank
import Collatz.Community.Ledger.Row314CompFiveLeaves

namespace CollatzConjecture.Row314DecoupledRankClosed
open Row314DecoupledRank
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Below)
open Row314CompSixCuts (Six)

theorem coupled_open_steps_iff {R S F M Checked : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (big : 2 ^ 77 < L)
    (six_paid : ∀ h, h % 16 = 3 → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (off_shield_paid : ∀ h, h % 2 = 0 → ¬ S (parent h) → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (checked_paid : ∀ h, Checked h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (six_named_paid : ∀ h, ((h % 2 = 0 ∧ S (parent h)) ∨ (h % 8 = 7 ∧ (F (parent h) ∨ M (parent h)))) →
      Six h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      CoupledRemaining R S F M shieldFee offOneFee middleFee Checked L ReachesOne :=
  Row314DecoupledRank.coupled_open_steps_iff fb big Row314CompFiveLeaves.leaves
    six_paid off_shield_paid checked_paid six_named_paid

#print axioms coupled_open_steps_iff
end CollatzConjecture.Row314DecoupledRankClosed
