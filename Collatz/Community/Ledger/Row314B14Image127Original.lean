import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314B14Image127Original

open Row314Floor127PromotionAudit (caller buyer caller_chart caller_residues ordinary previous_floor)
open Row314CommonRank (parent Paid)
open Row314PaidCrossed (Crossed)
open Row314SmallerTransfers (Meets)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

/-- A genuine linked Foot gives the 127-image its physical price on every natural lift. -/
theorem original_price {j : ℕ} (foot : Row314FootRank.Foot (buyer j)) :
    stock (caller j) = caller j :=
  stock_floor (caller_residues j).2.2.1 (ordinary j) (previous_floor foot)

private theorem admissible (j : ℕ) : 0 < caller j ∧ caller j % 9 = 1 := by
  rw [caller_chart]
  constructor <;> omega

theorem straight {h j : ℕ} (foot : Row314FootRank.Foot (buyer j))
    (rate : stock (parent h) = 2^65 * parent h) (cheap : caller j < 2^65 * parent h)
    (lower : Meets (parent h) (caller j))
    (upper : Meets (9*parent h-1) (9*caller j-1)) : Paid stock h := by
  have price : stock (caller j) < stock (parent h) := by rw [original_price foot,rate]; exact cheap
  exact Or.inr (Or.inr (Or.inl ⟨caller j,(admissible j).1,(admissible j).2,price,lower,upper⟩))

theorem crossed {h j : ℕ} (foot : Row314FootRank.Foot (buyer j))
    (rate : stock (parent h) = 2^65 * parent h) (cheap : caller j < 2^65 * parent h)
    (lower : Meets (parent h) (9*caller j-1))
    (upper : Meets (9*parent h-1) (caller j)) : Crossed stock h := by
  have price : stock (caller j) < stock (parent h) := by rw [original_price foot,rate]; exact cheap
  exact ⟨caller j,(admissible j).1,(admissible j).2,price,lower,upper⟩

#print axioms original_price
#print axioms straight
#print axioms crossed

end CollatzConjecture.Row314B14Image127Original
