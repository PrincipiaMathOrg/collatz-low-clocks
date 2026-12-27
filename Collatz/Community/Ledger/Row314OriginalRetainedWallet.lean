import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314BatchMixedPrice

namespace CollatzConjecture.Row314OriginalRetainedWallet
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Active)
open Row314CommonRank (Below)
open Row314CostedPointed (K)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private stock Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

/-- A genuine upper bound on the donor's original stock suffices on every retained own-one row. -/
theorem cheaper {b d fee : ℕ} (row : b%576=82) (retained : ¬Discounted b)
    (wallet : stock d ≤ fee*d) (fit : fee*d < 2^30*b) : old d < old b := by
  classical
  have sb : old b = K*stock b := Row314CostlyTerminalLift.at_retained retained
  have sd : old d ≤ K*stock d := Row314BatchMixedPrice.ceiling Extra d
  have lt : stock d < stock b := (wallet.trans_lt fit).trans_le (oneLower b row)
  exact sd.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)).trans_eq sb.symm)

theorem at_active {b d fee : ℕ} (active : Active old b) (retained : ¬Discounted b)
    (wallet : stock d ≤ fee*d) (fit : fee*d < 2^30*b) : old d < old b :=
  cheaper (Row314CriticalOriginal.two_original active).1 retained wallet fit

/-- Original Below removes the Active assumption from this straight-or-crossed single-wallet buyer. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d fee : ℕ} (bp : 0 < b) (bu : b%9=1) (retained : ¬Discounted b)
    (below : Below old P b) (dp : 0 < d) (du : d%9=1)
    (wallet : stock d ≤ fee*d) (fit : fee*d < 2^30*b)
    (paths : (Meets b d ∧ Meets (9*b-1) (9*d-1)) ∨ (Meets b (9*d-1) ∧ Meets (9*b-1) d)) :
    Q P b := by
  classical
  by_contra bad
  have active : Active old b := ⟨⟨bp,bu⟩,P,inv,below,bad⟩
  have pay := below d dp du (at_active active retained wallet fit)
  apply bad
  rcases paths with ⟨left,right⟩ | ⟨left,right⟩
  · exact (meet_labels inv left).trans (pay.trans (meet_labels inv right).symm)
  · exact (meet_labels inv left).trans (pay.symm.trans (meet_labels inv right).symm)

#print axioms cheaper
#print axioms at_active
#print axioms original
end CollatzConjecture.Row314OriginalRetainedWallet
