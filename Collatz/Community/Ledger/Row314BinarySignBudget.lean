import Collatz.Community.Ledger.Row314BinaryIntervalProduct
import Collatz.Community.Ledger.Row314OriginalPriceWindow
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.Row314BinarySignBudget
open Row314CriticalOriginal (old)
open Row314BinaryIntervalProduct (Low)
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow

/-- Read the two finite shortcut products in the class selected by the actual charged coefficient. -/
def Reading (B : ℕ) : Prop :=
  ∃ n r, Low (2^1029) n r ∧ Accepts B (82+288*r) (2^(n+5)*3^2)

theorem selected_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (hit : Reading (82+576*t)) (below : Row314CommonRank.Below old P (82+576*t)) :
    ThreeLowPairRank.Q P (82+576*t) := by
  obtain ⟨n,r,low,read⟩ := hit
  obtain ⟨u,hu⟩ := (actual_membership _ _ _ _).mp read
  have address : 82+576*t=82+288*(r+2^n*u) := calc
    _ = 82+288*r+2^(n+5)*3^2*u := hu
    _ = _ := by rw [pow_add]; ring
  have period : 2*t=r+2^n*u := by omega
  have buyer : 82+288*(2*t)=82+576*t := by omega
  have paid (a : ℕ) (pa : 0<a) (cap : 2^1029*a≤82+288*(2*t)) : P a ↔ P 1 :=
    Row314SignBudget.small inv below pa (cap.trans (buyer ▸ price_floor t))
  have walked := Row314BinaryIntervalProduct.physical inv (2*t) n r u period low paid
  rw [buyer] at walked
  exact walked

#print axioms selected_original
end CollatzConjecture.Row314BinarySignBudget
