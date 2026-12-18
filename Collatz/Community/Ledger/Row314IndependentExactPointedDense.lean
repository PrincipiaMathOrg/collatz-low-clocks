import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314IndependentDensePayments

namespace CollatzConjecture.Row314IndependentExactPointedDense

open Row314CommonRank (Paid)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TwoFamilyIndependentPointed (fee Keep weight)

private noncomputable abbrev mark : ℕ → Prop :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Checked

/-- The actual selected-terminal discount admits a full paid subray
in every row-index progression, including marked buyers. -/
theorem dense (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → Paid weight h := by
  obtain ⟨r,e,ray⟩ := Row314IndependentDensePayments.pointed 330 h0 d A odd
  refine ⟨r,e,fun v fam => ?_⟩
  letI : DecidablePred mark := fun c => Classical.propDecidable (mark c)
  exact ray v fam mark ThreeRow224Closed.scale (Row314TariffBottom.ceiling Row314FootRank.high)
    Row314CostedPointed.K (by decide +kernel) (by decide +kernel)

#print axioms dense

end CollatzConjecture.Row314IndependentExactPointedDense
