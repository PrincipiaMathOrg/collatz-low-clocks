import Collatz.Community.Ledger.Row314OriginalWallet
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.RayFortyOriginalBridge

open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank Source Purchased Live)
open Row314Ray40ThreeGates (Funded)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

/-- Transfer the original-budget support to the successor-rank Below. -/
theorem pay_if_supported {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (support : Supports old b (old b)) (below : Below rank P b) : Q P b := by
  apply Row314OriginalWallet.pay_if_original inv _ below
  intro retained current
  apply (Row314CertifiedBudgetRank.step_iff (M := fun c => ¬Live c) inv b).mp _ current
  intro previous
  apply support P inv
  intro c positive unit fee
  apply previous c positive unit
  exact (Row314PrepaidRank.le_old old c).trans_lt (fee.trans_eq retained.symm)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = ThreeHeightSixGateCertificates.value Row314Ray40Expanded.caller t →
      ¬Funded t) →
    ¬Supports old (parent h) (old (parent h)) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h source purchased funded _ below
    exact prior h source purchased funded below
  · intro rest h source purchased funded below
    by_cases hit : Supports old (parent h) (old (parent h))
    · exact pay_if_supported inv hit below
    · exact rest h source purchased funded hit below

end CollatzConjecture.RayFortyOriginalBridge
