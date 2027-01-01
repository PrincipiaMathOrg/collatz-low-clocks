import Collatz.Community.Ledger.Row314Exact62FourReadings
import Collatz.Community.Ledger.Row314Exact62Coupons
import Collatz.Community.Ledger.Row314Exact62Original

namespace CollatzConjecture.Row314Exact62JacobiBuyer

open Row314Exact62CouponCore
open Row314Exact62FourReadings (four selected_contact)
open private buy from Collatz.Community.Ledger.Row314Exact62CouponSwitch

/-- Use the donor selected by the four three-square exceptional-shape tests. -/
theorem funded : Row314Exact62Original.Funded := by
  intro h t addr
  rcases Row314Exact62Coupons.total t with direct | ⟨contracted,expanded⟩
  · exact buy addr direct ⟨0,0,rfl⟩
  · by_cases positive : four (upper t+1)
    · exact buy addr expanded ((selected_contact t).1 positive)
    · exact buy addr contracted ((selected_contact t).2 positive)

/-- The coefficient-based selection returns to the original comparison for every natural cofactor. -/
theorem original (n : ℕ) (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Exact62Original.buyer n)) :
    P (Row314Exact62Original.buyer n) ↔ P (9*Row314Exact62Original.buyer n-1) :=
  Row314Exact62Original.original funded n inv below

#print axioms funded
#print axioms original
end CollatzConjecture.Row314Exact62JacobiBuyer
